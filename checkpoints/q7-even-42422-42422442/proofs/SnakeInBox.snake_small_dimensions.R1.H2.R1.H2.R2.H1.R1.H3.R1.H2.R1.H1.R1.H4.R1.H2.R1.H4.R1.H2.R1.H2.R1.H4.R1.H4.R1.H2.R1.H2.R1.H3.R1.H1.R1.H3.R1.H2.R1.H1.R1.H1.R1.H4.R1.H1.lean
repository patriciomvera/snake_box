import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s23404 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 9371909845535072895004) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 134702322573461) (lf 138001864130628) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441649815) (lf 114359276273686) (lf 119311441649815) (lf 119311441649815)) (lf 139104933028083)) (node (node (lf 13624254603) (lf 131954281152576) (lf 13624254603) (lf 13624254603)) (node (lf 4362575925) (lf 8707529810309797806088) (lf 4362575925) (lf 4362575925)) (node (lf 794719) (lf 1071971072872398928) (lf 794719) (lf 794719)) (lf 1121531563521933496)) (node (node (lf 153933104447496) (lf 8855355989767643299894) (lf 153933104447496) (lf 153933104447496)) (node (lf 57729259987013) (lf 7305577262904345001996) (lf 57729259987013) (lf 57729259987013)) (lf 7449927719) (lf 3309863)) (node (node (lf 12416524455) (lf 9372081032898448162936) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 9002749776382260445198) (lf 114912724033677) (lf 114912724033677)) (lf 139104396091597) (lf 3178869))) (node (node (node (lf 4630814725) (lf 7527172394363048755240) (lf 4630814725) (lf 4630814725)) (node (lf 1499191) (lf 1130537660177088582) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 7305793448880598712356) (lf 66526426882121) (lf 66526426882121)) (lf 69827109511223)) (node (node (lf 122891) (lf 2064508) (lf 122891) (lf 122891)) (node (lf 8523341879) (lf 8560036922513145774088) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457315920) (lf 9076689904751377694788) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1139548161054703804)) (node (node (lf 1564823) (lf 8855355995265201438784) (lf 1564823) (lf 1564823)) (node (lf 57729796874249) (lf 82472767504396) (lf 57729796874249) (lf 57729796874249)) (lf 66528037642313) (lf 3547567)) (node (node (lf 8560118005452542083208) (lf 1130538755527983112) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7449665551) (lf 828744804740546580) (lf 7449665551) (lf 7449665551)) (lf 8523735087) (lf 3506557))) (node (node (node (lf 2617368583) (lf 138549740404776) (lf 2617368583) (lf 2617368583)) (node (lf 9076626847213796245654) (lf 16846225512) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354476007624) (lf 135250937036836) (lf 136354476007624) (lf 136354476007624)) (lf 140204310421719)) (node (node (lf 82814444134824463330082835) (lf 9371810776238875213870) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 21475369022) (lf 7674737322161552801800) (lf 21475369022) (lf 21475369022)) (node (lf 1990887) (lf 114362497499206) (lf 1990887) (lf 1990887)) (lf 3187075)) (node (node (lf 125356406538405) (lf 8855401035659521736776) (lf 125356406538405) (lf 125356406538405)) (node (lf 119310502109321) (lf 1071957875780075532) (lf 119310502109321) (lf 119310502109321)) (lf 128108474212521) (lf 3539279)) (node (node (lf 16040452239) (lf 1130534357884059662) (lf 16040452239) (lf 16040452239)) (node (lf 7583965257) (lf 7674728321559367811092) (lf 7583965257) (lf 7583965257)) (lf 62129856946281) (lf 1277980))) (node (node (node (lf 1122313) (lf 105565196386356) (lf 1122313) (lf 1122313)) (node (lf 499755) (lf 7969624018563054534664) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 891820490707484740) (lf 2056395) (lf 2056395)) (lf 66528440295513)) (node (node (lf 98966046916740) (lf 8855355988668131672116) (lf 98966046916740) (lf 98966046916740)) (node (lf 1630279) (lf 8781695088973470040072) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 135253889826896) (lf 15638241477) (lf 15638241477)) (lf 3408153)) (node (node (lf 100617059360903) (lf 9372062994310682837068) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772246155) (lf 118756651761676) (lf 15772246155) (lf 15772246155)) (lf 16040943787) (lf 3195235)) (node (node (lf 12282405043) (lf 1130531059885998102) (lf 12282405043) (lf 12282405043)) (node (lf 52232775720983) (lf 90170020102166) (lf 52232775720983) (lf 52232775720983)) (lf 7986913395) (lf 7527136358968959959068)))) (node (node (node (node (lf 1138823) (lf 105564391079976) (lf 1138823) (lf 1138823)) (node (lf 101716973625493) (lf 138004548485228) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 129752439291926) (lf 135804116164759) (lf 135804116164759)) (lf 139104933028021)) (node (node (lf 909820592747806859) (lf 112163608428616) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8389107765) (lf 7969669054559328321544) (lf 8389107765) (lf 8389107765)) (node (lf 1040479) (lf 1071975470918910040) (lf 1040479) (lf 1040479)) (lf 1121530463204868280)) (node (node (lf 237595) (lf 136351656640566) (lf 237595) (lf 237595)) (node (lf 44535120453641) (lf 8707529812508821061644) (lf 44535120453641) (lf 44535120453641)) (lf 16040927463) (lf 3522863)) (node (node (lf 128105521160359) (lf 1130485978969063432) (lf 128105521160359) (lf 128105521160359)) (node (lf 130305886822541) (lf 8560036925811680657422) (lf 130305886822541) (lf 130305886822541)) (lf 1080994218402152652) (lf 3162487))) (node (node (node (lf 13221568645) (lf 9150485872852442087464) (lf 13221568645) (lf 13221568645)) (node (lf 11437512784544503480342) (lf 13959299099) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288969) (lf 8781541981979301953572) (lf 6510288969) (lf 6510288969)) (lf 69826975162423)) (node (node (lf 11745222791) (lf 139654083887216) (lf 11745222791) (lf 11745222791)) (node (lf 17114341567) (lf 891813890416492552) (lf 17114341567) (lf 17114341567)) (node (lf 15101305049) (lf 9076734940747651481668) (lf 15101305049) (lf 15101305049)) (lf 2089087)) (node (node (lf 1581213) (lf 138551351017536) (lf 1581213) (lf 1581213)) (node (lf 128106595147973) (lf 7969732107153134878732) (lf 128106595147973) (lf 128106595147973)) (lf 108807456308923179341512744) (lf 3260741)) (node (node (lf 128654538793098) (lf 138001058463756) (lf 128654538793098) (lf 128654538793098)) (node (lf 12322920488879407022094) (lf 7231862348601457147924) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 140203907735783) (lf 3408255))) (node (node (node (lf 4765048839) (lf 9372026945722454507560) (lf 4765048839) (lf 4765048839)) (node (lf 101717107974313) (lf 1130537662861443182) (lf 101717107974313) (lf 101717107974313)) (node (lf 778323) (lf 12349390886) (lf 778323) (lf 778323)) (lf 140204310323383)) (node (node (lf 12013723795) (lf 136351119769646) (lf 12013723795) (lf 12013723795)) (node (lf 1613893) (lf 108860778528776) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 9076843028238220197958) (lf 7315726437) (lf 7315726437)) (lf 3318163)) (node (node (lf 1368103) (lf 117661435084876) (lf 1368103) (lf 1368103)) (node (lf 128107132035209) (lf 7305793435686459179020) (lf 128107132035209) (lf 128107132035209)) (lf 136904835670185) (lf 3211609)) (node (node (lf 12953444521) (lf 1130485979774369812) (lf 12953444521) (lf 12953444521)) (node (lf 132506252353741) (lf 7969885233938512265236) (lf 132506252353741) (lf 132506252353741)) (lf 1657386792662171728) (lf 138548935098396))) (node (node (node (lf 598025) (lf 131953475846196) (lf 598025) (lf 598025)) (node (lf 1564861) (lf 76974940848136) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 1062957276547874884) (lf 8389402717) (lf 8389402717)) (lf 1693419988130267224)) (node (node (lf 5838659591) (lf 9372062981116543303732) (lf 5838659591) (lf 5838659591)) (node (lf 127008023060679) (lf 130851011411976) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 130856380121176) (lf 15906676901) (lf 15906676901)) (lf 3440925)) (node (node (lf 1035923583082487942) (lf 136355548954736) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535388872717) (lf 134149814779916) (lf 44535388872717) (lf 44535388872717)) (lf 68727060930667) (lf 3342691)) (node (node (lf 16308953267) (lf 1130538756467507222) (lf 16308953267) (lf 16308953267)) (node (lf 65426781003847) (lf 936849887629803542) (lf 65426781003847) (lf 65426781003847)) (lf 16443662515) (lf 109961632350236)))) (node (node (node (node (lf 1089541) (lf 117659019165736) (lf 1089541) (lf 1089541)) (node (lf 134702859460773) (lf 1130512371275055172) (lf 134702859460773) (lf 134702859460773)) (node (lf 8191327264458147414166) (lf 828753601907441700) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9298276040563618513076)) (node (node (lf 112710479093899) (lf 131955086458956) (lf 112710479093899) (lf 112710479093899)) (node (lf 12685058205) (lf 82472499068936) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 15839199340) (lf 17114587351) (lf 17114587351)) (lf 2089211)) (node (node (lf 10478164980977407000588) (lf 9150548930943806783542) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 48933703852101) (lf 6051207673089068548108) (lf 48933703852101) (lf 48933703852101)) (lf 16577847527) (lf 3424567)) (node (node (lf 15637749925) (lf 1130511267736879112) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132620) (lf 1071957875914293262) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1957999) (lf 3424633))) (node (node (node (lf 11074183301) (lf 8855355982071061905448) (lf 11074183301) (lf 11074183301)) (node (lf 101717107859607) (lf 1130533263338471512) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509769) (lf 8560262117887677497380) (lf 123709622509769) (lf 123709622509769)) (lf 136905775538391)) (node (node (lf 5435940873) (lf 98967723868206) (lf 5435940873) (lf 5435940873)) (node (lf 1564847) (lf 12349145096) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 9076843027138708570180) (lf 843877) (lf 843877)) (lf 14093884496544365527102)) (node (node (lf 15033958556) (lf 9372026958916594040896) (lf 15033958556) (lf 15033958556)) (node (lf 114912455614601) (lf 7969741114352389636108) (lf 114912455614601) (lf 114912455614601)) (lf 136905372803303) (lf 3211591)) (node (node (lf 11142328850567594852366) (lf 1130533258238197772) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510223433) (lf 882806691967041556) (lf 6510223433) (lf 6510223433)) (lf 140203773452463) (lf 92369446043676))) (node (node (node (lf 13355786375) (lf 105564793733166) (lf 13355786375) (lf 13355786375)) (node (lf 136902151184565) (lf 16846323828) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810643) (lf 8781587019075087368230) (lf 1810643) (lf 1810643)) (lf 9372063017957968363702)) (node (node (lf 1946329107) (lf 9372080992216517935150) (lf 1946329107) (lf 1946329107)) (node (lf 1459221259681832964) (lf 9076734907762302648328) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 7852630117) (lf 8560262142076933308496) (lf 7852630117) (lf 7852630117)) (lf 3514795)) (node (node (lf 10847144912192706764806) (lf 139651667968076) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8560226109437932765320) (lf 7969885229540465754124) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9150634525732254580904) (lf 3375457)) (node (node (lf 12886327464) (lf 1130531059751780372) (lf 12886327464) (lf 12886327464)) (node (lf 131956429430988) (lf 8560226080294565445652) (lf 131956429430988) (lf 131956429430988)) (lf 132507192107217) (lf 8855220867485170778140))) (node (node (node (lf 92368171745412) (lf 109963377180726) (lf 92368171745412) (lf 92368171745412)) (node (lf 1564851) (lf 8559928836122088685576) (lf 1564851) (lf 1564851)) (node (lf 8389369885) (lf 1044943977549987910) (lf 8389369885) (lf 8389369885)) (lf 136905775456473)) (node (node (lf 12282159239) (lf 7896071254737473241142) (lf 12282159239) (lf 12282159239)) (node (lf 126458200129735) (lf 6051171644292049518604) (lf 126458200129735) (lf 126458200129735)) (node (lf 9003074085041038983332) (lf 129757942218856) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178789)) (node (node (lf 22542605918217) (lf 139654620758136) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947084) (lf 82472901722126) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 110016824881924623630630988) (lf 3309929)) (node (node (lf 64324987297813) (lf 138001058676774) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 12349259798) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2007157) (lf 9150503880653881835548)))) (node (node (node (node (lf 2483134469) (lf 7379517376979811090472) (lf 2483134469) (lf 2483134469)) (node (lf 9002857885867424759956) (lf 1130534361507938372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 891813892295540772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1135043461982748852)) (node (node (lf 112159649513604) (lf 1753174) (lf 112159649513604) (lf 112159649513604)) (node (lf 4362592311) (lf 90169080578056) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600517712) (lf 16510287990) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14020088513050675216444)) (node (node (lf 12684861589) (lf 9372080996614564446262) (lf 12684861589) (lf 12684861589)) (node (lf 48933166948361) (lf 7305586270103599759372) (lf 48933166948361) (lf 48933166948361)) (lf 16577781927) (lf 3440961)) (node (node (lf 12416524425) (lf 1130531058946473992) (lf 12416524425) (lf 12416524425)) (node (lf 7449747527) (lf 114358739402766) (lf 7449747527) (lf 7449747527)) (lf 7584210991) (lf 3219847))) (node (node (node (lf 1105927) (lf 117659019165736) (lf 1105927) (lf 1105927)) (node (lf 135801968320663) (lf 14496235547) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687688) (lf 8781695104366632828964) (lf 123159866687688) (lf 123159866687688)) (lf 140204444672183)) (node (node (lf 149538950201356) (lf 7896026214343152943150) (lf 149538950201356) (lf 149538950201356)) (node (lf 175926223028284) (lf 8560172030501967134728) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892581) (lf 7969930297422576746566) (lf 1892581) (lf 1892581)) (lf 1148555360443547838)) (node (node (lf 1315106070263537668) (lf 117661166649416) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 119311039013061) (lf 936849886958714892) (lf 119311039013061) (lf 119311039013061)) (lf 136905372803301) (lf 3457357)) (node (node (lf 16040452267) (lf 1130494775464869902) (lf 16040452267) (lf 16040452267)) (node (lf 925777) (lf 1071957876316946452) (lf 925777) (lf 925777)) (lf 1144046262788374702) (lf 100066027552796))) (node (node (node (lf 11208417415) (lf 136351119769646) (lf 11208417415) (lf 11208417415)) (node (lf 1116998273120780456) (lf 6124949611188743929864) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827019) (lf 8707908129171172032550) (lf 1827019) (lf 1827019)) (lf 9372058511608756486326)) (node (node (lf 99516339626117) (lf 109963242962996) (lf 99516339626117) (lf 99516339626117)) (node (lf 112163609419908) (lf 8781623031379431981064) (lf 112163609419908) (lf 112163609419908)) (node (lf 7852564517) (lf 127557308317776) (lf 7852564517) (lf 7852564517)) (lf 3490065)) (node (node (lf 127005338443943) (lf 9371909871923351961676) (lf 127005338443943) (lf 127005338443943)) (node (lf 630859) (lf 9076734909961325903884) (lf 630859) (lf 630859)) (lf 16040960235) (lf 3490145)) (node (node (lf 16107700392) (lf 1130494776001740822) (lf 16107700392) (lf 16107700392)) (node (lf 16309215443) (lf 8707908119275567382548) (lf 16309215443) (lf 16309215443)) (lf 16175177961) (lf 100066027552796))) (node (node (node (lf 109962438189188) (lf 138550679928886) (lf 109962438189188) (lf 109962438189188)) (node (lf 2056371) (lf 7231790284410349322248) (lf 2056371) (lf 2056371)) (node (lf 16980353229) (lf 13289062470) (lf 16980353229) (lf 16980353229)) (lf 136905641238713)) (node (node (lf 1543675913) (lf 7896107283534492270646) (lf 1543675913) (lf 1543675913)) (node (lf 126458200121478) (lf 6051198665889813790732) (lf 126458200121478) (lf 126458200121478)) (node (lf 7047274567) (lf 130857722298476) (lf 7047274567) (lf 7047274567)) (lf 3326245)) (node (node (lf 1333122667058085896) (lf 9150666042126304673878) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 130305886871749) (lf 7305649321597894688782) (lf 130305886871749) (lf 130305886871749)) (lf 132507057873101) (lf 3285391)) (node (node (lf 101716973740181) (lf 1130531060959739942) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 8560181045397803286550) (lf 119311441748119) (lf 119311441748119)) (lf 13724936103172250681444) (lf 136349911810076))))) (node (node (node (node (node (lf 1106053) (lf 9150666010240467468316) (lf 1106053) (lf 1106053)) (node (lf 103916265447589) (lf 138001998348358) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 118757322850326) (lf 135804250415255) (lf 135804250415255)) (lf 136905641320629)) (node (node (lf 11476787339) (lf 136352327729216) (lf 11476787339) (lf 11476787339)) (node (lf 4362575901) (lf 81372987424776) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 1107999869891428432) (lf 8523620447) (lf 8523620447)) (lf 1121531563521802424)) (node (node (lf 1261056275651919880) (lf 9150503894947532996662) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 40136939708425) (lf 7674512144379207122956) (lf 40136939708425) (lf 40136939708425)) (lf 7986798663) (lf 3326247)) (node (node (lf 11342766217) (lf 1130480481410842632) (lf 11342766217) (lf 11342766217)) (node (lf 130306155323533) (lf 9076536752677232869390) (lf 130306155323533) (lf 130306155323533)) (lf 139104127590605) (lf 3195253))) (node (node (node (lf 9463472261) (lf 109962437656616) (lf 9463472261) (lf 9463472261)) (node (lf 65424633159703) (lf 1130538759688732742) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401673) (lf 7969876235535350530084) (lf 5973401673) (lf 5973401673)) (lf 66528440148023)) (node (node (lf 385039) (lf 2080894) (lf 385039) (lf 385039)) (node (lf 8523341871) (lf 8707610875103090622472) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401323098192) (lf 108864805060676) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 1139548161054572732)) (node (node (lf 1826967) (lf 9150503900445091135552) (lf 1826967) (lf 1826967)) (node (lf 57730333745161) (lf 6125057699778824273932) (lf 57730333745161) (lf 57730333745161)) (lf 66528037642281) (lf 3178821)) (node (node (lf 11745452171) (lf 16845438984) (lf 11745452171) (lf 11745452171)) (node (lf 12322920488879407054918) (lf 7674521155976508391444) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 110621361578709332567834670) (lf 3539325))) (node (node (node (lf 4764852231) (lf 139649252048936) (lf 4764852231) (lf 4764852231)) (node (lf 9076653869361651826838) (lf 1130534364192292972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 891813892429758502) (lf 778333) (lf 778333)) (lf 140204310421687)) (node (node (lf 10134659219) (lf 112161863598126) (lf 10134659219) (lf 10134659219)) (node (lf 21475369020) (lf 7969885227341442498568) (lf 21475369020) (lf 21475369020)) (node (lf 1990891) (lf 8560262136579375169606) (lf 1990891) (lf 1990891)) (lf 3195139)) (node (node (lf 125355601207428) (lf 9150548940839411433544) (lf 125355601207428) (lf 125355601207428)) (node (lf 128106595131529) (lf 1098979473544347660) (lf 128106595131529) (lf 128106595131529)) (lf 136905372803273) (lf 3359063)) (node (node (lf 96218744414351) (lf 1130537656418992142) (lf 96218744414351) (lf 96218744414351)) (node (lf 7584096337) (lf 7969876226739257507860) (lf 7584096337) (lf 7584096337)) (lf 62129856946257) (lf 117658213859356))) (node (node (node (lf 73735) (lf 109963242962996) (lf 73735) (lf 73735)) (node (lf 516147) (lf 8559919828922833928200) (lf 516147) (lf 516147)) (node (lf 1126021967398977738) (lf 936856486981271620) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 66528306077785)) (node (node (lf 98966516703364) (lf 131953475846196) (lf 98966516703364) (lf 98966516703364)) (node (lf 6912925767) (lf 127552476479496) (lf 6912925767) (lf 6912925767)) (node (lf 15638241445) (lf 8707908156658962727000) (lf 15638241445) (lf 15638241445)) (lf 3424537)) (node (node (lf 127005875364007) (lf 123159664394326) (lf 127005875364007) (lf 127005875364007)) (node (lf 128656552321162) (lf 8707908114877520871436) (lf 128656552321162) (lf 128656552321162)) (lf 15772246187) (lf 3228003)) (node (node (lf 12148170899) (lf 1130533258909286422) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 91269531746326) (lf 65426915254343) (lf 65426915254343)) (lf 7986896979) (lf 105563585773596)))) (node (node (node (node (lf 1204359) (lf 109962437656616) (lf 1204359) (lf 1204359)) (node (lf 134702591025317) (lf 138004682702958) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 130851950936086) (lf 135804653068487) (lf 135804653068487)) (lf 136905641205941)) (node (node (lf 1155085) (lf 1638472) (lf 1155085) (lf 1155085)) (node (lf 8389107741) (lf 8559964864919107715080) (lf 8389107741) (lf 8389107741)) (node (lf 15101321431) (lf 14497022040) (lf 15101321431) (lf 15101321431)) (lf 1024123)) (node (node (lf 221203) (lf 138550679928886) (lf 221203) (lf 221203)) (node (lf 57730333745223) (lf 8781316788803793485836) (lf 57730333745223) (lf 57730333745223)) (lf 16577798375) (lf 3391797)) (node (node (lf 128104447402121) (lf 1130493675550572552) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898132676) (lf 8781397854696597929998) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1135039063399416012) (lf 3252619))) (node (node (node (lf 10000375941) (lf 9371846801737359360040) (lf 10000375941) (lf 10000375941)) (node (lf 101717107957927) (lf 13959651408) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967257) (lf 9076689887159191650340) (lf 8120967257) (lf 8120967257)) (lf 69826975031351)) (node (node (lf 95667109314694) (lf 138555109113976) (lf 95667109314694) (lf 95667109314694)) (node (lf 12819292335) (lf 936849886690279432) (lf 12819292335) (lf 12819292335)) (node (lf 15101305041) (lf 114362363281476) (lf 15101305041) (lf 15101305041)) (lf 14093884496544902529118)) (node (node (lf 1843357) (lf 139650862661696) (lf 1843357) (lf 1843357)) (node (lf 110514274869385) (lf 8781388846397831544844) (lf 110514274869385) (lf 110514274869385)) (lf 108807751456828358694338600) (lf 3293509)) (node (node (lf 1433647) (lf 1130511268005314572) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 7305649324896429572116) (lf 1712209) (lf 1712209)) (lf 132507192058031) (lf 3441023))) (node (node (node (lf 9597689991) (lf 9372062974519473537064) (lf 9597689991) (lf 9597689991)) (node (lf 136901614297269) (lf 1130538762373087342) (lf 136901614297269) (lf 136901614297269)) (node (lf 680011) (lf 7969876236634862157862) (lf 680011) (lf 680011)) (lf 140204310192311)) (node (node (lf 14161207443) (lf 138550143057966) (lf 14161207443) (lf 14161207443)) (node (lf 1459221259950293061) (lf 7969930263337716285448) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 7852597349) (lf 127556637229126) (lf 7852597349) (lf 7852597349)) (lf 3350935)) (node (node (lf 56628540153895) (lf 131955086458956) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107668906121) (lf 7969876222341210996748) (lf 128107668906121) (lf 128107668906121)) (lf 9150666052579048063176) (lf 3277145)) (node (node (lf 16174669993) (lf 1130494775867523092) (lf 16174669993) (lf 16174669993)) (node (lf 132506252353737) (lf 8560181044298291658772) (lf 132506252353737) (lf 132506252353737)) (lf 1657386792662138960) (lf 139648446742556))) (node (node (node (lf 4899282953) (lf 138550545711156) (lf 4899282953) (lf 4899282953)) (node (lf 1548467) (lf 6051171642093026263048) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 13154844740) (lf 6510321693) (lf 6510321693)) (lf 136905775554793)) (node (node (lf 5838921751) (lf 9372080995515052818484) (lf 5838921751) (lf 5838921751)) (node (lf 118210990497927) (lf 134149546344456) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 134154915053656) (lf 16443547845) (lf 16443547845)) (lf 3473693)) (node (node (lf 1035927981128999046) (lf 138554572243056) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 59928820162573) (lf 135249326424076) (lf 59928820162573) (lf 59928820162573)) (lf 68726792478797) (lf 3178857)) (node (node (lf 1089971177462849682) (lf 16845553686) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 47834326425623) (lf 1044936278686892054) (lf 47834326425623) (lf 47834326425623)) (lf 16577880275) (lf 112160655638556)))) (node (node (node (node (lf 872488965) (lf 138549740404776) (lf 872488965) (lf 872488965)) (node (lf 134702322458773) (lf 1130522266879852612) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571222) (lf 7969741127546529169444) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1135043461982863540)) (node (node (lf 112710479093893) (lf 136353133035596) (lf 112710479093893) (lf 112710479093893)) (node (lf 16980091061) (lf 828752500516749320) (lf 16980091061) (lf 16980091061)) (node (lf 1827031) (lf 1108016362565845102) (lf 1827031) (lf 1827031)) (lf 2056435)) (node (node (lf 10478164998020038606868) (lf 9150593966940080570422) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 57729796874309) (lf 6124994649384040972300) (lf 57729796874309) (lf 57729796874309)) (lf 16040911047) (lf 3350935)) (node (node (lf 101716168319113) (lf 1130512367248523272) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854107422429315212) (lf 12349194254) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826572574823) (lf 3449251))) (node (node (node (lf 13221666949) (lf 9150503887250951602216) (lf 13221666949) (lf 13221666949)) (node (lf 135802102669479) (lf 1130534362850115672) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930391) (lf 8781623046772594769956) (lf 136904298930391) (lf 136904298930391)) (lf 136905775538359)) (node (node (lf 5435924489) (lf 8855247898978539700270) (lf 5435924489) (lf 5435924489)) (node (lf 17114325167) (lf 7305793433487435923464) (lf 17114325167) (lf 17114325167)) (node (lf 942181) (lf 127556503011396) (lf 942181) (lf 942181)) (lf 140204310388927)) (node (node (lf 29139809902597) (lf 9372062987713613070400) (lf 29139809902597) (lf 29139809902597)) (node (lf 128107668906183) (lf 91268860657676) (lf 128107668906183) (lf 128107668906183)) (lf 132506789404873) (lf 3260743)) (node (node (lf 11142328850567594819598) (lf 1130537656284774412) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 663625) (lf 891813891221798932) (lf 663625) (lf 663625)) (lf 1144046262788374758) (lf 92369446043676))) (node (node (node (lf 10134610055) (lf 112161863598126) (lf 10134610055) (lf 10134610055)) (node (lf 136901614280873) (lf 16846340214) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810635) (lf 114360350015526) (lf 1810635) (lf 1810635)) (lf 9372063017957968232630)) (node (node (lf 1946329093) (lf 7527091336166825705524) (lf 1946329093) (lf 1946329093)) (node (lf 125907840344261) (lf 114358336749576) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 118761215164496) (lf 7315693637) (lf 7315693637)) (lf 3547567)) (node (node (lf 10847144912193109417990) (lf 8855401037858544992332) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8560262138234951729288) (lf 8560181039900245147660) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9150666052579047833768) (lf 3408225)) (node (node (lf 16107552936) (lf 1130534358286712852) (lf 16107552936) (lf 16107552936)) (node (lf 131956429430984) (lf 114359142055956) (lf 131956429430984) (lf 131956429430984)) (lf 16175194349) (lf 9371729701549977747484))) (node (node (node (lf 109960357789828) (lf 112162400469046) (lf 109960357789828) (lf 109960357789828)) (node (lf 1564843) (lf 9076437670186895654920) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 1062958376059502662) (lf 15101305037) (lf 15101305037)) (lf 136905775456441)) (node (node (lf 14429642887) (lf 9150449851752004452406) (lf 14429642887) (lf 14429642887)) (node (lf 117661167575174) (lf 828740406157099020) (lf 117661167575174) (lf 117661167575174)) (node (lf 1892455) (lf 130857453863016) (lf 1892455) (lf 1892455)) (lf 3195173)) (node (node (lf 57727112241189) (lf 139654889193596) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082885) (lf 6125057700878335901710) (lf 114912724082885) (lf 114912724082885)) (lf 13429734148749317144652) (lf 3195245)) (node (node (lf 11363464594523139899412) (lf 1130511269750145062) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 103367511405016791359471638) (lf 7305793441184017317910) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 68727597867123) (lf 9298077833243826683932)))) (node (node (node (node (lf 4630618117) (lf 100066832859176) (lf 4630618117) (lf 4630618117)) (node (lf 9002839869819446395028) (lf 1130537660042870852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 972878685588357156) (lf 1777753) (lf 1777753)) (lf 2023543)) (node (node (lf 112160656171146) (lf 1835104) (lf 112160656171146) (lf 112160656171146)) (node (lf 4362592303) (lf 828753600028393480) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517712) (lf 7674737355146901635140) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14020088513050138345532)) (node (node (lf 14832345237) (lf 109964048269376) (lf 14832345237) (lf 14832345237)) (node (lf 57729259970569) (lf 7969669056758351577100) (lf 57729259970569) (lf 57729259970569)) (lf 15503777959) (lf 3473729)) (node (node (lf 15637881001) (lf 1130533257969762312) (lf 15637881001) (lf 15637881001)) (node (lf 5436399631) (lf 118756785979406) (lf 5436399631) (lf 5436399631)) (lf 8523735147) (lf 3391869))) (node (node (node (lf 2617319431) (lf 123156577386536) (lf 2617319431) (lf 2617319431)) (node (lf 7010591510958326464662) (lf 16846094424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354476007638) (lf 127554355527716) (lf 136354476007638) (lf 136354476007638)) (lf 136905775440087)) (node (node (lf 149538950201352) (lf 9297978763947629002798) (lf 149538950201352) (lf 149538950201352)) (node (lf 175926223028284) (lf 8707745983091911983112) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 8560226107782356140102) (lf 1925349) (lf 1925349)) (lf 1148555359906676926)) (node (node (lf 99517145063557) (lf 131954818023496) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107132035269) (lf 972878683977744396) (lf 128107132035269) (lf 128107132035269)) (lf 132506789388489) (lf 3490125)) (node (node (lf 12819226791) (lf 1130511268139532302) (lf 12819226791) (lf 12819226791)) (node (lf 5436448841) (lf 1098979474081218580) (lf 5436448841) (lf 5436448841)) (lf 1144046262788341934) (lf 105563585773596))) (node (node (node (lf 13355901063) (lf 138550143057966) (lf 13355901063) (lf 13355901063)) (node (lf 1116998273120764072) (lf 828739306377019400) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 2056415) (lf 127554489745446) (lf 2056415) (lf 2056415)) (lf 2039929)) (node (node (lf 810733704834072708) (lf 7896107282434980642868) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1026932878649892996) (lf 9076770936559321677832) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6778560549) (lf 129756331606096) (lf 6778560549) (lf 6778560549)) (lf 3522833)) (node (node (lf 100616656707719) (lf 9150666036628746534988) (lf 100616656707719) (lf 100616656707719)) (node (lf 876619) (lf 114358605185036) (lf 876619) (lf 876619)) (lf 15906726091) (lf 3514795)) (node (node (lf 1466419) (lf 138001058545686) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 127553281785876) (lf 14430134419) (lf 14430134419)) (lf 16175177937) (lf 7896026204447548293148))) (node (node (node (lf 1006739467) (lf 139650191573046) (lf 1006739467) (lf 1006739467)) (node (lf 2056363) (lf 7674512142180183867400) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 972891881070067792) (lf 14832738461) (lf 14832738461)) (lf 136905641107641)) (node (node (lf 5972877333) (lf 9371846809433940754486) (lf 5972877333) (lf 5972877333)) (node (lf 1646665) (lf 6124985642184786214924) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 135255768875116) (lf 7047274535) (lf 7047274535)) (lf 3162407)) (node (node (lf 1333122667058069512) (lf 9372026971011221946454) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 112713566560397) (lf 7969732108252646506510) (lf 112713566560397) (lf 112713566560397)) (lf 139104127639757) (lf 3375473)) (node (node (lf 134702591025331) (lf 1130533259983028262) (lf 134702591025331) (lf 134702591025331)) (node (lf 122610110881991) (lf 108861718052886) (lf 122610110881991) (lf 122610110881991)) (lf 13724936103172250681396) (lf 138548935098396))))) (node (node (node (node (node (lf 1138821) (lf 9298275991627431346204) (lf 1138821) (lf 1138821)) (node (lf 103916265447573) (lf 138003206307928) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164807) (lf 8707908120375079010326) (lf 135804116164807) (lf 135804116164807)) (lf 139104664576181)) (node (node (lf 13624270987) (lf 138551351017536) (lf 13624270987) (lf 13624270987)) (node (lf 8389140541) (lf 7231799291609604079624) (lf 8389140541) (lf 8389140541)) (node (lf 778327) (lf 13960151120) (lf 778327) (lf 778327)) (lf 9187586568371679461560)) (node (node (lf 153937533648916) (lf 9371864823832450269238) (lf 153937533648916) (lf 153937533648916)) (node (lf 48933703852103) (lf 7969660049559096819724) (lf 48933703852103) (lf 48933703852103)) (lf 7986798631) (lf 3457321)) (node (node (lf 15637749927) (lf 1130481580922486792) (lf 15637749927) (lf 15637749927)) (node (lf 130306960629957) (lf 90169483231246) (lf 130306960629957) (lf 130306960629957)) (lf 9298240007368016167116) (lf 3277173))) (node (node (node (lf 10000343173) (lf 7896107275837910876200) (lf 10000343173) (lf 10000343173)) (node (lf 11437512784544503578646) (lf 16845946950) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901719) (lf 7969885242734605287460) (lf 8120901719) (lf 8120901719)) (lf 69826975260759)) (node (node (lf 3154239499) (lf 136355548954736) (lf 3154239499) (lf 3154239499)) (node (lf 12953575607) (lf 91268592222216) (lf 12953575607) (lf 12953575607)) (node (lf 15101321433) (lf 7969930296323065118788) (lf 15101321433) (lf 15101321433)) (lf 1139548160517701820)) (node (node (lf 1564815) (lf 9298077853035035983936) (lf 1564815) (lf 1564815)) (node (lf 114912455614661) (lf 828752500785184780) (lf 114912455614661) (lf 114912455614661)) (lf 108807751488355205487820872) (lf 3195205)) (node (node (lf 15772016811) (lf 1130481581190922252) (lf 15772016811) (lf 15772016811)) (node (lf 12322848423588385046542) (lf 8559964871516177481748) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 140203907735787) (lf 3359103))) (node (node (node (lf 2617434119) (lf 9150548923247225389096) (lf 2617434119) (lf 2617434119)) (node (lf 9076653868811560468630) (lf 1130537662727225452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 936849888703545382) (lf 761939) (lf 761939)) (lf 135805995245751)) (node (node (lf 12013707411) (lf 9371864819434403758126) (lf 12013707411) (lf 12013707411)) (node (lf 1581247) (lf 8560181037701221892104) (lf 1581247) (lf 1581247)) (node (lf 133056612319460) (lf 118760544075846) (lf 133056612319460) (lf 133056612319460)) (lf 3219847)) (node (node (lf 1026919682362613892) (lf 9371909869724328706120) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 128107668971721) (lf 1107986672799105036) (lf 128107668971721) (lf 128107668971721)) (lf 136905372803241) (lf 3424599)) (node (node (lf 131403384938639) (lf 1130538755930636302) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085556937) (lf 8560172037099036901396) (lf 123709085556937) (lf 123709085556937)) (lf 62129856913489) (lf 131951865233436))) (node (node (node (lf 73733) (lf 112162266251316) (lf 73733) (lf 73733)) (node (lf 516139) (lf 8707493781512778776584) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 972885284000301124) (lf 1810525) (lf 1810525)) (lf 1693419988264583256)) (node (node (lf 1237015) (lf 9298239976024551850036) (lf 1237015) (lf 1237015)) (node (lf 5839052807) (lf 9003074032256896827400) (lf 5839052807) (lf 5839052807)) (node (lf 16443613413) (lf 127557845188696) (lf 16443613413) (lf 16443613413)) (lf 3490073)) (node (node (lf 127005338427527) (lf 136353804124246) (lf 127005338427527) (lf 127005338427527)) (node (lf 1679437) (lf 127552744914956) (lf 1679437) (lf 1679437)) (lf 9224444023324234301610) (lf 3260771)) (node (node (lf 16308936883) (lf 1130534358420930582) (lf 16308936883) (lf 16308936883)) (node (lf 48934106488855) (lf 882806692101259286) (lf 48934106488855) (lf 48934106488855)) (lf 16577896691) (lf 9298023790048298139676)))) (node (node (node (node (lf 1204363) (lf 112161460944936) (lf 1204363) (lf 1204363)) (node (lf 134702591025301) (lf 138005085356148) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 134150485868566) (lf 135804116066455) (lf 135804116066455)) (lf 139104664461493)) (node (node (lf 1946263563) (lf 1671244) (lf 1946263563) (lf 1946263563)) (node (lf 12953559221) (lf 8707538817509052563464) (lf 12953559221) (lf 12953559221)) (node (lf 17114603743) (lf 1071984267011932264) (lf 17114603743) (lf 17114603743)) (lf 1040507)) (node (node (lf 1286173) (lf 139650191573046) (lf 1286173) (lf 1286173)) (node (lf 48933166964745) (lf 9076464693983683182604) (lf 48933166964745) (lf 48933166964745)) (lf 15638257863) (lf 3506485)) (node (node (lf 12416524453) (lf 1130494775062216712) (lf 12416524453) (lf 12416524453)) (node (lf 8117504253868195217548) (lf 891813890819145742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1135037413930598604) (lf 3277175))) (node (node (node (lf 11074117765) (lf 112161460944936) (lf 11074117765) (lf 11074117765)) (node (lf 135802102669491) (lf 16846028880) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901705) (lf 108862657576996) (lf 8120901705) (lf 8120901705)) (lf 113038991888536552793096246)) (node (node (lf 1006739465) (lf 139654620758136) (lf 1006739465) (lf 1006739465)) (node (lf 1564855) (lf 1044936277747367944) (lf 1564855) (lf 1564855)) (node (lf 15101272273) (lf 8560262135479863541828) (lf 15101272273) (lf 15101272273)) (lf 14093884496544902529086)) (node (node (lf 1843393) (lf 9150548936441364922432) (lf 1843393) (lf 1843393)) (node (lf 119311039013063) (lf 90169349013516) (lf 119311039013063) (lf 119311039013063)) (lf 108807751488355205487591464) (lf 3342661)) (node (node (lf 61026049777679) (lf 1130512367516958732) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223437) (lf 90169885884436) (lf 6510223437) (lf 6510223437)) (lf 140203907735727) (lf 3473791))) (node (node (node (lf 10134560903) (lf 98967723868206) (lf 10134560903) (lf 10134560903)) (node (lf 136902151184567) (lf 16846274670) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608356753915930) (lf 108862791794726) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 135805189939383)) (node (node (lf 945853788350218387) (lf 139649654702126) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1459208065542299652) (lf 8560226073697495678984) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 7047258181) (lf 129755660517446) (lf 7047258181) (lf 7047258181)) (lf 3449251)) (node (node (lf 10846928735012546469894) (lf 136353133035596) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 8560262142083443769540) (lf 8560172032700990390284) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9150666052579048063144) (lf 3391835)) (node (node (lf 16174817455) (lf 1130512368053829652) (lf 16174817455) (lf 16174817455)) (node (lf 123159329734856) (lf 108861583835156) (lf 123159329734856) (lf 123159329734856)) (lf 1657386792527921232) (lf 7527055294175667142684))) (node (node (node (lf 110512261111943) (lf 139650057355316) (lf 110512261111943) (lf 110512261111943)) (node (lf 1548459) (lf 6124958618387998687240) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 936857586492899398) (lf 8389369933) (lf 8389369933)) (lf 136905775554777)) (node (node (lf 12282159251) (lf 7527136373262611120182) (lf 12282159251) (lf 12282159251)) (node (lf 127007083520135) (lf 135249057988616) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443547813) (lf 135254426697816) (lf 16443547813) (lf 16443547813)) (lf 3490077)) (node (node (lf 1035927981531652230) (lf 139654083887216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928551661581) (lf 6051198666989325418510) (lf 59928551661581) (lf 59928551661581)) (lf 68727060930661) (lf 3211625)) (node (node (lf 1482805) (lf 1130512369127571492) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 1062950677196406806) (lf 65426780905495) (lf 65426780905495)) (lf 16577880243) (lf 7896125283639350624284)))) (node (node (node (node (lf 2483101701) (lf 98967321215016) (lf 2483101701) (lf 2483101701)) (node (lf 6936804533563976614036) (lf 1130531062973005892) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076770979996205891734) (lf 8707610890496253411364) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1117027414004498612)) (node (node (lf 85771370446980) (lf 138552156323916) (lf 85771370446980) (lf 85771370446980)) (node (lf 16980091037) (lf 7969732104954111623176) (lf 16980091037) (lf 16980091037)) (node (lf 2089183) (lf 15973417070) (lf 2089183) (lf 2089183)) (lf 2056427)) (node (node (lf 10478164998020038606860) (lf 9371954895824997842998) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 44535120437257) (lf 828744804203675660) (lf 44535120437257) (lf 44535120437257)) (lf 16040911015) (lf 3375425)) (node (node (lf 128105521160357) (lf 1130517864806744072) (lf 128105521160357) (lf 128105521160357)) (node (lf 8707854109071898083468) (lf 107761669537806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523751535) (lf 3506553))) (node (node (node (lf 13221798021) (lf 9298077839840896450600) (lf 13221798021) (lf 13221798021)) (node (lf 135802102669463) (lf 1130537661385048152) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762043081) (lf 118758262374436) (lf 136903762043081) (lf 136903762043081)) (lf 140204444672231)) (node (node (lf 149534520999944) (lf 9297969756748374245422) (lf 149534520999944) (lf 149534520999944)) (node (lf 2089151) (lf 7674728314962298044424) (lf 2089151) (lf 2089151)) (node (lf 942187) (lf 129755526299716) (lf 942187) (lf 942187)) (lf 1148555360443678942)) (node (node (lf 1315106069458231300) (lf 112163608428616) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 119310502125705) (lf 882806691430170636) (lf 119310502125705) (lf 119310502125705)) (lf 136904835915977) (lf 3293511)) (node (node (lf 11745452199) (lf 16845471756) (lf 11745452199) (lf 11745452199)) (node (lf 7584096337) (lf 936849887495585812) (lf 7584096337) (lf 7584096337)) (lf 9372026984762366017710) (lf 9297915703657241051164))) (node (node (node (lf 11208351879) (lf 1425454) (lf 11208351879) (lf 11208351879)) (node (lf 864792845495992488) (lf 5460866824533992112136) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 2056413) (lf 8560262118987189125158) (lf 2056413) (lf 2056413)) (lf 9150697582724241866934)) (node (node (lf 3557007381) (lf 7527136372163099492404) (lf 3557007381) (lf 3557007381)) (node (lf 112713432342661) (lf 8560262102494514708488) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 8707908152260916215888) (lf 7315693605) (lf 7315693605)) (lf 3408145)) (node (node (lf 100617059377319) (lf 9150548943038434689100) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262142083443769480) (lf 9076689873965052117004) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9150666052578913616040) (lf 3440993)) (node (node (lf 16107700398) (lf 1130537656821645332) (lf 16107700398) (lf 16107700398)) (node (lf 1080987069898653896) (lf 8560262109091584475156) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16175194345) (lf 7527082315773431414812))) (node (node (node (lf 900812293645844612) (lf 1490998) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 2056383) (lf 78074452492296) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 1071965575314260038) (lf 16980386013) (lf 16980386013)) (lf 136905775325369)) (node (node (lf 14429905047) (lf 9371810780636921724982) (lf 14429905047) (lf 14429905047)) (node (lf 126457260597382) (lf 78074720927756) (lf 126457260597382) (lf 126457260597382)) (node (lf 7449944167) (lf 134155988795496) (lf 7449944167) (lf 7449944167)) (lf 3227941)) (node (node (lf 57727112241161) (lf 9150593984532266614870) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306155323595) (lf 828752500919402510) (lf 130306155323595) (lf 130306155323595)) (lf 13429788191944845590604) (lf 3244397)) (node (node (lf 11363716799950764785684) (lf 1130512369261789222) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 103367511432038939215052822) (lf 8560172038198548529174) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 68727329415221) (lf 9371864809538799108124)))) (node (node (node (node (lf 2483200005) (lf 7896026211044618059816) (lf 2483200005) (lf 2483200005)) (node (lf 9002857884217955877012) (lf 1130538759554515012) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769431) (lf 1071957877390688292) (lf 66526963769431) (lf 66526963769431)) (lf 69827109511283)) (node (node (lf 112160656171140) (lf 1966192) (lf 112160656171140) (lf 112160656171140)) (node (lf 8523358271) (lf 7674593206973476683784) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 7969885260326791331908) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 139104664527037)) (node (node (lf 990895282651824268) (lf 112163071557696) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 57730333810761) (lf 8559964867118130970636) (lf 57730333810761) (lf 57730333810761)) (lf 9076870068535266164902) (lf 3506497)) (node (node (lf 15637749897) (lf 1130534357481406472) (lf 15637749897) (lf 15637749897)) (node (lf 7449747471) (lf 127552879132686) (lf 7449747471) (lf 7449747471)) (lf 7449960495) (lf 3416479))) (node (node (node (lf 4764803079) (lf 131952670539816) (lf 4764803079) (lf 4764803079)) (node (lf 9076653869361651925158) (lf 1130533264412213352) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006221000) (lf 9076870031144286797860) (lf 136354006221000) (lf 136354006221000)) (lf 136905775440055)) (node (node (lf 149538950184968) (lf 9371765740242601426990) (lf 149538950184968) (lf 149538950184968)) (node (lf 175926223028284) (lf 8781532959386884407304) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990885) (lf 8707800060372300988486) (lf 1990885) (lf 1990885)) (lf 9408965512754617893054)) (node (node (lf 125906229469349) (lf 138551887888456) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912455598217) (lf 1044936278015803404) (lf 114912455598217) (lf 114912455598217)) (lf 136904835899593) (lf 3359055)) (node (node (lf 11745419407) (lf 1130531059349127182) (lf 11745419407) (lf 11745419407)) (node (lf 6510223437) (lf 12349243412) (lf 6510223437) (lf 6510223437)) (lf 1144045712696983726) (lf 109961632350236))) (node (node (node (lf 13356032135) (lf 139649654702126) (lf 13356032135) (lf 13356032135)) (node (lf 516157) (lf 7231754255613330292744) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 130853024677926) (lf 1728715) (lf 1728715)) (lf 66528440393833)) (node (node (lf 85771907383428) (lf 9371846808334429126708) (lf 85771907383428) (lf 85771907383428)) (node (lf 125357748953220) (lf 118756383326216) (lf 125357748953220) (lf 125357748953220)) (node (lf 15906709733) (lf 130855843250256) (lf 15906709733) (lf 15906709733)) (lf 3358995)) (node (node (lf 127005875314855) (lf 9298239989218691383372) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772262603) (lf 8560262104693537964044) (lf 15772262603) (lf 15772262603)) (lf 15906726059) (lf 3539297)) (node (node (lf 3691421747) (lf 1130511268676403222) (lf 3691421747) (lf 3691421747)) (node (lf 133055269986450) (lf 828752501456273430) (lf 133055269986450) (lf 133055269986450)) (lf 16175145169) (lf 9150404801462079504412))) (node (node (node (lf 9597722763) (lf 112163071557696) (lf 9597722763) (lf 9597722763)) (node (lf 1126004373065187498) (lf 7969660047360073564168) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 16980353181) (lf 1044949475108126800) (lf 16980353181) (lf 16980353181)) (lf 136904835801273)) (node (node (lf 5972877321) (lf 112162400469046) (lf 5972877321) (lf 5972877321)) (node (lf 44535120453701) (lf 828743704692031500) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986864231) (lf 135256305746036) (lf 7986864231) (lf 7986864231)) (lf 3211559)) (node (node (lf 101716168335525) (lf 9372063005305799114848) (lf 101716168335525) (lf 101716168335525)) (node (lf 130305886871693) (lf 8560027918612425900046) (lf 130305886871693) (lf 130305886871693)) (lf 139104396091621) (lf 3457393)) (node (node (lf 99517816152213) (lf 1130537658029604902) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110881943) (lf 7969930271034297679894) (lf 122610110881943) (lf 122610110881943)) (lf 13724918087124272316468) (lf 139648446742556))))) (node (node (node (node (node (lf 1204357) (lf 9372062967922403770396) (lf 1204357) (lf 1204357)) (node (lf 134702859493557) (lf 138004280049768) (lf 134702859493557) (lf 134702859493557)) (node (lf 118211661586583) (lf 127553416003606) (lf 118211661586583) (lf 118211661586583)) (lf 139104933028069)) (node (node (lf 13624500363) (lf 139650862661696) (lf 13624500363) (lf 13624500363)) (node (lf 4094074909) (lf 7674521149379438624776) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 1044953873154637912) (lf 8523604055) (lf 8523604055)) (lf 1121531562716496056)) (node (node (lf 153937533648904) (lf 131953610063926) (lf 153937533648904) (lf 153937533648904)) (node (lf 57729796874311) (lf 8559955859918876213260) (lf 57729796874311) (lf 57729796874311)) (lf 6912794663) (lf 3359023)) (node (node (lf 101716168335497) (lf 1130484879457419272) (lf 101716168335497) (lf 101716168335497)) (node (lf 121509793800333) (lf 7674593210272011567118) (lf 121509793800333) (lf 121509793800333)) (lf 1135039063399416036) (lf 3309941))) (node (node (node (lf 11074084997) (lf 8855337967672552390696) (lf 11074084997) (lf 11074084997)) (node (lf 11437512780695877238806) (lf 1130531063778312272) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769417) (lf 8560181053094384680996) (lf 66526963769417) (lf 66526963769417)) (lf 69826975260727)) (node (node (lf 11745222795) (lf 138554572243056) (lf 11745222795) (lf 11745222795)) (node (lf 1581247) (lf 882806691161735176) (lf 1581247) (lf 1581247)) (node (lf 15101321425) (lf 8560226106682844512324) (lf 15101321425) (lf 15101321425)) (lf 9335178535360133824700)) (node (node (lf 122058542596238) (lf 136352327729216) (lf 122058542596238) (lf 122058542596238)) (node (lf 119310502125765) (lf 7305649320498383061004) (lf 119310502125765) (lf 119310502125765)) (lf 108807751488355205487820840) (lf 3227973)) (node (node (lf 15771984011) (lf 1130494775330652172) (lf 15771984011) (lf 15771984011)) (node (lf 12322920488879407054862) (lf 82473304375316) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 132507192090799) (lf 3383707))) (node (node (node (lf 4764917767) (lf 9371909852132142661672) (lf 4764917767) (lf 4764917767)) (node (lf 106115288719541) (lf 16846258284) (lf 106115288719541) (lf 106115288719541)) (node (lf 761931) (lf 1071957877524906022) (lf 761931) (lf 761931)) (lf 140204310323415)) (node (node (lf 14161191059) (lf 131953073193006) (lf 14161191059) (lf 14161191059)) (node (lf 1581241) (lf 8707754990291166740488) (lf 1581241) (lf 1581241)) (node (lf 1876069) (lf 8707908146763358076998) (lf 1876069) (lf 1876069)) (lf 3293443)) (node (node (lf 125356406513796) (lf 9372026963314640552008) (lf 125356406513796) (lf 125356406513796)) (node (lf 119311039013001) (lf 12349177868) (lf 119311039013001) (lf 119311039013001)) (lf 132506789159081) (lf 3490135)) (node (node (lf 8781505959233624260750) (lf 16845488142) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178579145) (lf 107762072190996) (lf 132505178579145) (lf 132505178579145)) (lf 62129722695761) (lf 136349911810076))) (node (node (node (lf 335881) (lf 1474612) (lf 335881) (lf 335881)) (node (lf 516123) (lf 9076428662987640897544) (lf 516123) (lf 516123)) (node (lf 6510321741) (lf 1044942878038360132) (lf 6510321741) (lf 6510321741)) (lf 1693419988264484952)) (node (node (lf 3691175955) (lf 9372026952319524274228) (lf 3691175955) (lf 3691175955)) (node (lf 12027736550504451858438) (lf 129751499767816) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15906676933) (lf 129756868477016) (lf 15906676933) (lf 15906676933)) (lf 3391773)) (node (node (lf 1035927981531660455) (lf 139652339056726) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 59928820162629) (lf 130851279847436) (lf 59928820162629) (lf 59928820162629)) (lf 1941613) (lf 3309923)) (node (node (lf 12282388627) (lf 1130537656955863062) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 891813891356016662) (lf 65426915254295) (lf 65426915254295)) (lf 16443662547) (lf 7527172387765978988572)))) (node (node (node (node (lf 80273610948740) (lf 1376296) (lf 80273610948740) (lf 80273610948740)) (node (lf 103915996881045) (lf 2056376) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571270) (lf 135249997512726) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1135043461982863588)) (node (node (lf 5167620109) (lf 117661435084876) (lf 5167620109) (lf 5167620109)) (node (lf 16980123837) (lf 9076473698983914684424) (lf 16980123837) (lf 16980123837)) (node (lf 1843423) (lf 15570763880) (lf 1843423) (lf 1843423)) (lf 2072827)) (node (node (lf 10478020865789331144716) (lf 8265105215404137693238) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57729259986953) (lf 81373255860236) (lf 57729259986953) (lf 57729259986953)) (lf 15638257831) (lf 3359031)) (node (node (lf 11342749833) (lf 138001058430984) (lf 11342749833) (lf 11342749833)) (node (lf 8707800064226900869260) (lf 936849887092932622) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1135039063399366860) (lf 3342711))) (node (node (node (lf 13221601413) (lf 7896125290236420390952) (lf 13221601413) (lf 13221601413)) (node (lf 135802505339063) (lf 1130531064315183192) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691900407449987498056) (lf 114360215797796) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 140204444672243)) (node (node (lf 5435940877) (lf 139654889193596) (lf 5435940877) (lf 5435940877)) (node (lf 17114325175) (lf 1071957875511640072) (lf 17114325175) (lf 17114325175)) (node (lf 1013431976714764496) (lf 118760409858116) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 14093884496544902398014)) (node (node (lf 15101075613) (lf 9371909865326282195008) (lf 15101075613) (lf 15101075613)) (node (lf 128107132035271) (lf 828753600296828940) (lf 128107132035271) (lf 128107132035271)) (lf 108807751488355205353373736) (lf 3162439)) (node (node (lf 11142328842320922066958) (lf 1130531059214909452) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 663629) (lf 91269397528596) (lf 663629) (lf 663629)) (lf 140203773485231) (lf 3506559))) (node (node (node (lf 11208302727) (lf 100067235512366) (lf 11208302727) (lf 11208302727)) (node (lf 136901614297257) (lf 1130538762775740532) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827037) (lf 8560226090190170095654) (lf 1827037) (lf 1827037)) (lf 9372063017957968363734)) (node (node (lf 1220629) (lf 9372026949020989390894) (lf 1220629) (lf 1220629)) (node (lf 11953940561512800755716) (lf 8707800026287440527368) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7047258149) (lf 135253218738246) (lf 7047258149) (lf 7047258149)) (lf 3482023)) (node (node (lf 10847144907794660253702) (lf 138552156323916) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7969930299079227113608) (lf 107761535320076) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8855486620552901755048) (lf 3318163)) (node (node (lf 16174817449) (lf 1130522263658627092) (lf 16174817449) (lf 16174817449)) (node (lf 131955422757064) (lf 7969930269934786052116) (lf 131955422757064) (lf 131955422757064)) (lf 132507192107241) (lf 95667980976156))) (node (node (node (lf 110512261111941) (lf 105565330604086) (lf 110512261111941) (lf 110512261111941)) (node (lf 2056381) (lf 828740405888663560) (lf 2056381) (lf 2056381)) (node (lf 6241755165) (lf 972886383511928902) (lf 6241755165) (lf 6241755165)) (lf 136905775554745)) (node (node (lf 14429642899) (lf 105565330604086) (lf 14429642899) (lf 14429642899)) (node (lf 127008023044231) (lf 5460875833932270125068) (lf 127008023044231) (lf 127008023044231)) (node (lf 15369543845) (lf 9003074085033454960744) (lf 15369543845) (lf 15369543845)) (lf 3522845)) (node (node (lf 1384489) (lf 138555109113976) (lf 1384489) (lf 1384489)) (node (lf 100344237589254090412032012) (lf 6051207674188580175886) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 68727060930637) (lf 3260777)) (node (node (lf 33538661720085) (lf 16845668388) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151174) (lf 1071957876451164182) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9224480056519836713138) (lf 8855355975473992138780)))) (node (node (node (node (lf 4630585349) (lf 7084369471799921393704) (lf 4630585349) (lf 4630585349)) (node (lf 9002857885867424759972) (lf 1130533261996294212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061472918) (lf 91270471270436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1135041812513980596)) (node (node (lf 918820095354028164) (lf 139651667968076) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1135012671898681500) (lf 8707601867903835865096) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1843297) (lf 16376070260) (lf 1843297) (lf 1843297)) (lf 2072701)) (node (node (lf 10537312397) (lf 9298276005921082507318) (lf 10537312397) (lf 10537312397)) (node (lf 57730333745221) (lf 7231799293808627335180) (lf 57730333745221) (lf 57730333745221)) (lf 16577781959) (lf 3408193)) (node (node (lf 128104447385737) (lf 1130522262853320712) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436432455) (lf 9076734911060837531662) (lf 5436432455) (lf 5436432455)) (lf 69826572574767) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 9371864816135868874792) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 135801968418967) (lf 1130538760896692312) (lf 135801968418967) (lf 135801968418967)) (node (lf 136904298930377) (lf 8707908128071660404772) (lf 136904298930377) (lf 136904298930377)) (lf 140204444672215)) (node (node (lf 1225023080049508360) (lf 7084369475098456277038) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1581121) (lf 7969876220142187741192) (lf 1581121) (lf 1581121)) (node (lf 1594336947366314084) (lf 130855037943876) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 1148555360443678910)) (node (node (lf 10773348927599102173188) (lf 8855355999663247949896) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 128106595147913) (lf 891813890684928012) (lf 128106595147913) (lf 128106595147913)) (lf 136904835915945) (lf 3342663)) (node (node (lf 11745452175) (lf 1130493675953225742) (lf 11745452175) (lf 11745452175)) (node (lf 794705) (lf 1044936278552674324) (lf 794705) (lf 794705)) (lf 1080995317913796782) (lf 95667980976156))) (node (node (node (lf 13355835527) (lf 131953073193006) (lf 13355835527) (lf 13355835527)) (node (lf 1116998273120780468) (lf 5534653800828964536328) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1827027) (lf 118758396592166) (lf 1827027) (lf 1827027)) (lf 9372063017957162926262)) (node (node (lf 99516339626131) (lf 105565196386356) (lf 99516339626131) (lf 99516339626131)) (node (lf 125358017413317) (lf 8707836055084459556872) (lf 125358017413317) (lf 125358017413317)) (node (lf 7852564549) (lf 9076843033735778336848) (lf 7852564549) (lf 7852564549)) (lf 3457297)) (node (node (lf 96218610196615) (lf 9298122895628379537484) (lf 96218610196615) (lf 96218610196615)) (node (lf 8560262142083443753096) (lf 108861046964236) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7449976939) (lf 3473761)) (node (node (lf 131954281660584) (lf 16845537300) (lf 131954281660584) (lf 131954281660584)) (node (lf 5839151123) (lf 118757188632596) (lf 5839151123) (lf 5839151123)) (lf 16175194321) (lf 98966515908636))) (node (node (node (lf 109962438189190) (lf 131953610063926) (lf 109962438189190) (lf 109962438189190)) (node (lf 1466539) (lf 828743704423596040) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 1107994372333289542) (lf 15101304989) (lf 15101304989)) (lf 136905641238745)) (node (node (lf 963870385950048390) (lf 109963377180726) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1035945575462789254) (lf 5534689831825006821388) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7986815079) (lf 135255500439656) (lf 7986815079) (lf 7986815079)) (lf 3309861)) (node (node (lf 57727112224777) (lf 9371954913417183887446) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082829) (lf 7231862345302922264590) (lf 114912724082829) (lf 114912724082829)) (lf 139104396091627) (lf 3162479)) (node (node (lf 101716973740197) (lf 1130522264866586662) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 107762206408726) (lf 119311441748167) (lf 119311441748167)) (lf 68727597867061) (lf 131951865233436)))) (node (node (node (node (lf 4630683653) (lf 9371810772940340330536) (lf 4630683653) (lf 4630683653)) (node (lf 9002857885867424645268) (lf 16845930564) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288983) (lf 12349374500) (lf 6510288983) (lf 6510288983)) (lf 69827109511255)) (node (node (lf 1171471) (lf 2031736) (lf 1171471) (lf 1171471)) (node (lf 4228309039) (lf 7969741112153366380552) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 8560181070686570725444) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1139548161054703836)) (node (node (lf 1237135) (lf 7896125303430559924288) (lf 1237135) (lf 1237135)) (node (lf 48933703852041) (lf 9076473701182937939980) (lf 48933703852041) (lf 48933703852041)) (lf 1908841) (lf 3522881)) (node (node (lf 128105521160329) (lf 1130537656016338952) (lf 128105521160329) (lf 128105521160329)) (node (lf 5033746447) (lf 130851414065166) (lf 5033746447) (lf 5033746447)) (lf 8523735143) (lf 3441021))) (node (node (node (lf 1543626759) (lf 136350717116456) (lf 1543626759) (lf 1543626759)) (node (lf 9076653869361651925142) (lf 1130534363923857512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867454570696) (lf 130852890460196) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905775308983)) (node (node (lf 1543675923) (lf 105564793733166) (lf 1543675923) (lf 1543675923)) (node (lf 175926223028284) (lf 107761266884616) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925351) (lf 9076734941847163109446) (lf 1925351) (lf 1925351)) (lf 3162371)) (node (node (lf 98967322140804) (lf 139651399532616) (lf 98967322140804) (lf 98967322140804)) (node (lf 128107668906181) (lf 1062950676525318156) (lf 128107668906181) (lf 128107668906181)) (lf 136904835899561) (lf 3457359)) (node (node (lf 16040452263) (lf 1130533258372415502) (lf 16040452263) (lf 16040452263)) (node (lf 7583965261) (lf 7305793440084505690132) (lf 7583965261) (lf 7583965261)) (lf 1974385) (lf 112160655638556))) (node (node (node (lf 7305658333200028598407) (lf 100067638165556) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 499763) (lf 7674476113383164837896) (lf 499763) (lf 499763)) (node (lf 2056403) (lf 135251071254566) (lf 2056403) (lf 2056403)) (lf 66528440393817)) (node (node (lf 98966516703378) (lf 112162266251316) (lf 98966516703378) (lf 98966516703378)) (node (lf 125358017388676) (lf 8707908112678497615880) (lf 125358017388676) (lf 125358017388676)) (node (lf 16443580645) (lf 134154378182736) (lf 16443580645) (lf 16443580645)) (lf 3375385)) (node (node (lf 127004935774343) (lf 9372026965513663807564) (lf 127004935774343) (lf 127004935774343)) (node (lf 13758980235) (lf 9076770938758344933388) (lf 13758980235) (lf 13758980235)) (lf 16040943819) (lf 3162467)) (node (node (lf 7717969971) (lf 1130522263792844822) (lf 7717969971) (lf 7717969971)) (node (lf 1761367) (lf 7305649325995941199894) (lf 1761367) (lf 1761367)) (lf 1085498367919587536) (lf 9371765730346996776988))) (node (node (node (lf 11476770955) (lf 1572928) (lf 11476770955) (lf 11476770955)) (node (lf 1548349) (lf 8559955857719852957704) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 1062963873617641552) (lf 6510338135) (lf 6510338135)) (lf 1121531563521933528)) (node (node (lf 5972860937) (lf 7896125297933001785398) (lf 5972860937) (lf 5972860937)) (node (lf 48933166964805) (lf 7231790286609372577804) (lf 48933166964805) (lf 48933166964805)) (lf 7449927751) (lf 3260711)) (node (node (lf 92919941079177) (lf 9298276037806919712880) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306155323589) (lf 8781388847497343172622) (lf 130306155323589) (lf 130306155323589)) (lf 132507057823949) (lf 3482023)) (node (node (lf 134702322573477) (lf 16845684774) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415303) (lf 8560226081394077073430) (lf 135804250415303) (lf 135804250415303)) (lf 13724936103172250566708) (lf 9150548916650155622428))))))
set_option maxRecDepth 524288 in
private def p23404 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe42735c18300e139a60cc80709ccf012c0394e6580e2398e00280aa9cc336742944e5f80520d041214e5d81ee001c0384e5b803e36346988e589a8f367429542398472351a115c16b02d208ac0dd4dc58a2e371272cc4cd05a1346e68d82b89b9714641198dca9caf179c2318e5581960f72729c67b087936c602c82391b61394626586631b79393e1f282e69c9b08c469b4e4b80ae0be2709c5191c25102e02e8d42880b102c2024e498e0612dc38987689b9f016c6e74d7780b6103417b4799890635da3b9c7990ee5391e01280749bff13846ff4e45805201ca721c2c703b139062f2864e9c7f13742ac85cf0b1138f601280729c77143419b82f48ec318b43b087029c7318fc20a4e37833e01da71ac02500e138ce25d85b69c63117422c840e9c5f008c0384e2d804601ca715c3431c3138a6163807f04b6096415681f9840a07e413e4e278aae15ca6e7c50d0666373a0c2c1bd030938961118dd51c0237a66f48734870f0e1c1bd8462880b10142314e23835602aa710c0830351387e31784c49c3b00f46fe478f8652153a3b0c7130f1d1cae3cc8761096d1b26364872a8f131e5c3c44e1b8a1a0ca470cc4e10aa101f603e80aa80ff00ac08b807f0129385e08b80dc9c2b15642c44e13846605aa708c01705a1383e2ac85b69c1b173c28485b69c170f7c704c22101ed381e0d2827c9c0b005c20b4e038a0a088c0a84dff806637fa700c50702a135b62878d6c9bff0cfc16e4dfd8a060f8c1734dfb833201da6fcc5e10c5937de0018d109beb028c0a74df3822e37c60018def801603726f6c7250e6137ae10680e09bd31d3c3804de788b20e2a6f2c1b90bbd0ff626185bc87f30ff41fc84629bc714ac6f0cd930ed5377e261860e882f135c1684415882a115c20b4d4980ba35226eec5e509d613126edc4eb1b35376601581171b51375e1118dcc9bab140c1f682e68487013403a4241848209c41214dd389be19dc2a84dd189be19e42a84dcf88020bda6e6c4fb008a05426e5c5e50cde19526e4c19f1b8f0d2c03b421f80ae0bd210dc21f04d6086a69bc05d1a6d37161ff82f090d72184142828110d5026601180710012026230cc02d027d184e06180da8b1f186425e86128b17163c25d858a9b8709bc13486ba9b830f1423983949b7f17dc4944dbd89f214aa6ddc4ef028d36e603e80949b6f13ac3084db5855608ea5a1cb3b167a198c5a14db3803204d232bc07d0131194e32984c10cad36c628c816c9b5f11cc16f4dad8ade336a3c9c493081d1c463c987109b5719443278239082136a603e80968f071e643c14da780920b9a3c2c7790f0936960f0827c9b4700cc06e4da18a2a13126cfc0cb07f20f726cec5bb0ed5366e1a0802905b9366626286930bd6118a3cfc5090a9904e637b81388f231e7c33286cd8d9a1e426cbc01900422bfa6cac6f11b271e5c3974d91809a01ca2f3c6930bcd363e2668313059d179e2f384629b1b133418b852a9b17030c06e409d892a0ad435d409b8136001404e4d899b0212726c3c6910922192c35c4d5f8536357a6c2c68d0c3e1aaa6c1c49f1b030afc6bfc7590eb61c726bec55901c51a9634882a90d75064e23c86a481c71a3c35186a50bca139426240df81be001c0714079804e13b41058193028901de03c800300ed1b1601982d88d87000436286c29af7157c1b14d7380b635ca6bcc6910c5e1ae422b85ee9aef127c3588d759a1a1d42371c7930dc535ce2068d449ae30acc35e4d6f89c20b5a6b6c231031205aa6b5c4cf026935a60c08d67846205aa0c2c50f030a05a26b2c1e904f9358e0f0823c9ac300cc0704d5f850a0afa6aec7970ed5340e68187c69ab7030c07b46bd8d221af23c3c4e7070a0b7a3bbc7970eed1b2636487869ab31bcc3b64d5789de00d416d46f38f321bca6aac401065a0bca6a9c32f1aa3143417a46f9818a09f2365c6cb0df106ee0dd81b504f9353e04787c48e971de43a54d4d83fe13b42f486168f5b13a42c4473f8f5a1cfa6a5c69102da145428c86bc9a93146c17a4d478a3205aa6a2c51705f1350e28d82f89a83146c0b6478b88e60f141c6473d8f4e1cf23bac78b0ee934fe239838c9a7b11d469dc2931a731a3c35247258f321c9269bc51b02d51d0e3d387429a6b1b9c3a946cf8d9e1cfa699c79b0ea51d1e3ad87468e8b1b343a246f78e561d3c37b47498e4a1e643a446b78d221ada698c7250f321db2697c5f705121a62696c5590b0d34ae28885b29a53142c2a54555897219422a9c55309721552693c4c1098616ca692c4b9097616ca376c6ed0f411e9628886508ef7165469185cb0f4a1e9c3bd477d8d9e1df2691c68d091216543554d1f850e347a685c68d0b2a342a690c35f08c5344e3458d129a3f1a2c23885f70d31347614c8d149a371c5c373c79d0dcd1b6668b82ba8da31b4436c470b8f3a1c2a68cc10908e2044a68bc79b0e2d34560ee82249a2711c434c4d1189d60b723afc6f10b771e5c37d45b98b7212fc2dd471f85761b4e369871e8e131b4c38446c18d821d7c25b47ad8efe1eb2383c7a70e0d343e09d81a08f371e743cd4d0d8f4e1e92685c29d09121ac4684c2bf1a0f1e943d387148ddb1b443764d058dce1e7436a4d03811e224a680c3b50587120424f42c18586097416044a386ba0e2a250c4a30886128267fc2990581) (q (ReplayFast.packedGroup 6 0x3b16762827c82db01540b64ed3856a1ae2768c48d0d711e7602a879c9d9f07b409b4ecd805a050a75dc4ef1d75065601881948e5f136c39745e98bd207aa765c4ef006a050a6b3c0591acd051601884ed04260512764c32705b93b1e277803505bd3b162b081a89d87031c1ee4ec1898612ec30a4ebf818608240704e4d82fa393275dc03505b93ae6002836287f70fec1fb84629d670dcc2314eab835a0e52754c4ad08713a0e270833b1d053a9e0198d109d0700bc7414e85822e36e20cac19509c639ce10481449cc7016c6a84e4f89b60b3a71dc35d0ac938a6286854e9c47078411f4e178bba07626f6c67d068a154a115cded045612e40a14e098a3605a26f6c203027d37ae7318072887f0f7c256843e9a870b3c69885289a5f13b40a24bdd97ba1db261ec44f082530e625c82f49867009c03a4c2b8e5a1b2c09b4c2789b604d437b82d0984b138c0a14c23868e01da610c5dd0a9d2f7e0288e3a97bb1bcc09b4bab804e01c25c2c33100e52e0e0e0807c8e5f00843978136872b13ec0ba814e871f0e3c2298394838b16ec0e28e01001a38220e2c507009216ec711814e82db071428a816c8f3b07143ce4b819ce636aa5bdc76d0e4a0ebc6c74b7983da037a166c0471c9d02965c28c2f07360b340524b6f87ca2f72052cc2f07360292593c49d089a1d4a0c3c34d005239aa052cea71d5202945938187009e3a9c5b78070964f2c9c60c4b77834a13125bac3e70c592dbe0148d4306992c9e052804f1a852bc639089ed9a6214924dbcd250f3d02965c280a5185e0e6c166cea7066e30b2052c0a5073630ba052cc17185e3a9c1668eab136e2dbc0528c27066a30c2052caf10cb62dd419a89ed17be30641638c2b014a2eac7148eb8814b13ec02080bf003e37b45938eb31b1e1c8c2dd8001014a054a5bacc2500a230ca5b7ce87015e2ca419a8b26936f30bc6168051136d2db6028807096570d9c6c74af195e20cd46104af1984a0cac61149b7873a30e417c86610a2e144c61e42cd9d563a9c17d8c2f16560d2c19b83431c2e26dc5b98b7b16f22ddc7428507059a2dbc1f282e70e621ccc392876301f62db4012807100162dd46978af11c522e0c33c8b809a5f006c20b8deb17010b36283804d1d0e382c578800700220da407b8221059a1c8c2dd8153035634bc2ea81d29c2f30bc1cd8ea716560cdc1a58c251d563aec0118e8717be38bc00580fb1c2d3af624784ae9d773a9c5958337185e3ae60578b269d6f06ac0e94eb5855e09f2615c2210446096433a8c2a9d670d9404c4ded808237b2595cb2b17093a86693865896572cac7508c2e9d6311d434f4e179c2e2eaa757c4e70b092dfe26485c70a492cae60b8ea70656014417d8c2f16562df45bb84fb099a2dd43b38af11b561c943b685250b8a2dfc756c51305f12cae5958c1e98670e7417c851318652cae61780510ece0e7417c8513015e2caa737c4cd1cdd30861a08c209d57066460f4ea9866a30b26fcc473071530e61ce82f90a2630e26f6c07b003637b26d5c01b1b552e0e32d86731706088c6fc4ea7970a01dc74a8c2f03320e6c60c4ea584d20912751c02909c20b6a750c39b18593a7e28586730aa13a760ce80769d3700a402880729d33007c20b4e8d83c60332720c50b0cd639026f6ce8d1b5514be6f682e68a5b060c02787a6896314bc258852c9d2f1dac2924e9580a20bca3c6c0510f193a4e32a864f055a3a4624a812681130d7c04447018d8e1c02747c72505993a3600087229ce734c47124e599c4a133400f8e518eda1c941684e25899a14a26f4cde91c0136ae1b48d8e9b0b1a242f28686985334bc5bc839d185134be1cd839916fd1e9e0df879d8a2a05a23cbc51b05ed1e3628682f68eff13942c447798a3236aa115c18104551da60158e728ecf008c7344765809639a23adc30b1ca11d660248e248227121c6c241098212044a08ac1090229043e084810e8223042408846ad8d1a1ab2357c68d0d5d1aae34686aa8d171a2c69746998d161a6234dc68b0d351ac634686b08e430c5c72c46ef8e421bba36dc7210db51d3e3ad87588e771d6c39d46e58eb61b92363c74f0d8d1cd63a787348e731dfc39c47058efe1c1236bc77f0dad11363ce844c81831e9c060470f8f4e1c3a3b1c7790f1900063cb8000896f1da425b474d8ece12da36ec765096d1afe3b184b6889b1d3422640c18dba0302000c6bf00011b1e36380009d17130c2c34e898a260bc2743c04d1c5d38060248e009c3b0c3470e4db389aa36ca6e1c48d1b85365e00e8d9683271a3c0c94d5580b635526b4c0591ad117be34985ee8d6b1a4435a46b98d221ae235dc6910d75159634a85648d471a3c35146a18d1e1a8234fc68f0d3d1a9e34786a69a270a2c689423980b208e26bbc5171aed35b602c8d6c830b01540c24d87855e361a04ec6910139350602e8d409d0b010c0248b729d070e0416d4e818b7e16ca72dc3171cb539fe0c38e4c9a8f13ec6a381509cfb013c0c181bd02d11a1631f86849cf717042924e798cba37e273bc029065601d273ac05105e9396600f8e589ce7045c06d800d012939c628982f49cdf13dc6a38dd69cd7013c7354d5d80e200a41a646fb89f21bec6ae8dbc9c170134038472f83da0382389c04f030e384a381c7130e051bee37d872f02a2382c1734e6d86be) (ReplayFast.packedGroup 6 0x40a6814903f809a03da81ec0590f4d40ee026804b024d39760268e5ca073013c0b5503785f614aa0adc0f102b540d67058765024d40ce31f903181ea08fa817c285053a0afc38a8d0d1dd918a631386291d2f1b0474b502d80ee2ac254cca9902e62b8a815c0671561015624a82b500a940a60f180c304291a661428698a04f192c35e50258c123ce2811cd1b021d40862888658a03f02b4558501d8c1604f410d4fa3813a16947d1413b8276085280dc5830d4d05b668d8fa480ab01540b68fd0a03316040c94eed89123bb280bc45108ba0e4a80ac36d18c5404e34d86ed1f4d40462278f068da31b4405d500b8c363b4a084c4710516402c08450038152400a7a1c0d91e85403e2bf84f0a01b3a1c093500b8dda344a804c05902d1352e06b80d9001d01566d88d4b00aa3a42719c4b91c6505b60b68d4b00b2049a803c15700da0682802c27704da085a801c0a7001d40060f285ee9fff085c10c8ffd8062050a7fdc299057d3fe608286e50e3935e60f286031af13fde7fa82de9f9b078c00746498c923f327facfdb000600a417c83548da31b4438e4ff386ba0d7c0d44ff188760d527f7c1a3038d3fb601783569fd72ddc13e4c25805a30927f4c05706a53f9e02a816a9fcb174c04e4fe383ca09f27f0c4bd097219527efc02f05bd3f7600680f68ebf1d7c09b4fdb86ae0d3402882f89fb3008c70580711faf012c7484fd583ee09f27e9c25303b13f4624a86b49f9f16c42624fcd8c8613126d6c3d11b5935c624a8d709f9718e47694fc9855a09f278dc56f1e3513c616984f09f8f13142d3816304793f1603381068b4f18cc31e84c48457169c2d584c482fb05f411547998d1a1e627e1c17f1d953df627d8f7c9ebb0a147ae4b8186262e0273dc4f51cf53e762658f9c83e313640f84f6589c23d92775c2871dd53aae01d8eaa984f0084613410b803e0b42060c10b01813b9e1508ee69f530a4c7d44fa785163e9a7cac4ed1f29393e0108e4e9dab012476a4f6189da3d823c7c50d0f1d3f0618c8e049d9300cc7644dd5808e37521c2c4e90709031610080c49f7f13ac7d04f27851e3c9a79cc47d1e713a8e1a18ea28f2f01743cb4dbb806a36ea7dec46b050e10ac24e8d351ea53be614584710dce1e6c0848ef91a253eee0aa8db49dcf121c7734fb9890e0a7430f8f2905813ede24682af0d713ed623983c9095d3e962378fa49f67120c24e4fb188fe11ac24e4faf8b5a02727d6c41f09413eae24e86af9aea1aba769c4951da53ea630486a09f4f11c408a4fa5811e045235bc2b30b5a1ada70fc6351c3d3e8e15a8495013a1ae42d48e1e9d230ad47484e51804e063c78e4385805a051a131c379070a118a114c0171ca1089e1148263044d168e2ab85a2818b03142f4439580760e52397c6f30e5d3e8601982de9cf7132473d4d5b809a356a7cfc3ff0ca53e7627b865d0a5507c60f881369f3710d43434f9980060bd27cbc1f110293e560c68f609f2737dc17a4f91831a0862730ce61029d1bde26d86f69857136c0108c2a8def008437b4c2b882e07c46154f8f8042136c09a46f7859e1bdc09a4f8d899a0b3a7b6c3251ed93e2e0168f1c9c57142c7154f898bb213742c44f878bb213747144f858a2216da7c1c02501b93e0627185dd0322153a7bac4eb1ee93dfe3af81349bdb17740cd8dec8a0314042e2831302e62e027bec4c902ea14a27bdc47105161a6a704c05d1c113de670984129ed3139c014833d1ed138362ac8e0c9eef18042f74f7586720b5a7b9c4c30b193dc601e82e69edf15646d04f6d89ce3da27b5c4f70cc214aa7b4c37f05b53d9e25f858c9ecb0cfc33e85509ec7237c06a87ea827304e416747bd8f7a023c4444f61841605027afc5790afe13127aec4691e093d6e249863f01ea104a7acc2bd1eaf1c4438c4f558d2a157c2314f5388d63baa7a8c0ef01e6003a7a7c57d0aee13127a6c6050c1a13127a5c4831dc635d424e4f49898212e430a4f4786ae0d3c28682f89dc70a847714f45894202e436dc6db0eb93d0e049811c9e83117422c84129e7f0f4c1c74f3d994e2b341818cba9e77156c1b14f39852a1a8a788c47d1e21305654b8c3702ea305279bc4ed028d3cd61598f338c6e3cc624886b89e5f05541204f2d8b5a0acc35d4f2b85763ca668386ae9e4f11d469c41678a32059a792c4690d153c8e1ed80cc9e430a3c69c4f1f88a2104a78ec4e902851b8632c8686836306c437083a69df3033c77c4f1b88da1a6a78cc5eb07b93c5e27481409e2b18e435c4f138e0e06c2771c4831dc53c4614a8d389e1f18243514e1589ca3852786c1611b693bf62438efc9e170a743574eff89123bfa3a3c74707e11e563a787949e13078410c4f0788b20e420adc15b04753c1615d8d170d353c0e22e83909e0313ac16d4eff8b2a1ac277ec61f0d5d3bee29185cc9df317c410c4ef786b20e9a750c5111d413bd620e84a09de714443274ef18a2e0bc2777c48906b21cfa776c5a10d613bae06a81088e7f1ac439f83a69dd31b343d54ee78c561aba772c0eb04493b8e31086ae8e133494284854e8dc31c243a041018dc204023a3c7470f5d3b8628b8e748e771cec3d04edf89da050276ec36308c51b8637386e0827f00c409f4edb89c6050276cc05b05e53b5e01381428f1b0cdc3c6478f89c21e3a76ac507029d))) (q (ReplayFast.packedGroup 6 0x17d42b785691a1a393c35687230b261b0246dc8dd1e52236a8b0c1ed098e04e66358c91183e15bc0108138a2bf457c31f86391289457e47c863711f53ca614e84871e5244028aec04f1c8d456e8ac853d0a7224ea8acc6710ce6138429e8c6b0a16322c8abc2ff06322ac473a8c78a2ab09a41358d770f2e08ea8a9c3d319a5454622b84aea29719cc29e853f22a2452a357c4830d5d454603b902aa29f0f4c642514b825a452a8a6cab1063231aa8a5c6710ce614f429f8c8b2262226a8a4c4731bce12ba8a3c28f0d41451623884991a66344a88fc609223d450e1da8595228334042e4877d0ead44fe21584a0a27b0a3c80c513b8a1a0bc289ccd7f057d44de2bd8e3a88df0a0415e441d88fe107424e411188de0442886c283221907c600e81f09ea70a1c7a946fb80921bea0e2c053038944d61488d4b1f9a087245bc2a1116d346e1418d1aa24f10048935133853a0a6c14c88bca26310a4411512f956e0c4c56a512d801a037268dcd1b022944262709108a25713ac16f5129915e41443e5512780b60bda892c00900060252891c51b09893f7e1c48fde989f05dc0b88c4e834f069c2b25121954e0c045545107a20a2adc8838ad4a23f0a4c35346af8d5e127a88ec27104d2085a88dc4a1223335fc1605117818e037288ac47d0d4d444e1a882d3098944467638350a21f0a743cc510d85162212885c31b1949109e42584271055442601782dca20b441465683031985441e1808ac2a20b0c3c18d8c9ca207119c48e5101850a0afa87fc4e90b1943361488d4b1f9a433287ece251a623e3287dc51b1ebd377e2728ddf0b1943e627082dca1ef11a4494492d8c4218ac49650f5853a3622879c46b08ce1faa3edc6210fb543c623587b29f57120c7d550ed83c643b27b9c4bd1ee543be2be858105bd43b613c81e5208943ae1488fcd1a96086276bc4e91dad3d9e25c8f66a1d311a423584670fe5439e234846b0ff5405680a8c7ea1cb32e4668830f1595438e27382d69fbf139c7ef50e184e209a410e50df855e190c84f4fd586da222275ac283050a1f22618c051186530461018fd495371a440f08eb49527323c549817302ee2a6a549ca9302ea3042609cc31182605cc0bb8a9e98272a540ba8c12986330c456a817118a94376275860ea1b7125c09850d988d2119c49250d7852243567e6827ca1a7130425c860ea1a310ac49350cf88d2119c4a750cd823a003c22880cca197107c21589648f2b10ac33346d18da20b02332c6650f2a12827eec0091fb9432614e8d099a123bf211bc237024d385679c8e151e21431e7658f170c320e3a696c4dd1a5918462768610a18b32145a380b315613cfe08b8f3ea18713b430b4237846e09f2762c00d03ce3b1280ec2532039414e14a9052a1830ad47e58f3301ed42f607390ba846f08dc85e4d1d853234726d4c0231b511c36002870ca17f181c35050bd819242ee2f681eaa173070c12250b789ca185a774cee90ccd42d61408d0aa1670b541c950b182e62b32857c12903b107d614081f4a15b145c6cc50ab877602f2854c4c107f93d5e7fd8f57044d429e127823ca14b13ac30a50a389d21612850c08506c5039e006800b0155030607380c08ddb0a2c37640db8056036a84fc1e9047941f614e907ca13b2b4c84dcbd301f2300284cc00d000e025a84bc00d012d425614082be82db0a0c0b6505b86b20ebc1d350278b021a7a76ac6070d3d347e15790268f471434262470d800602aa380c2ad20b51bbe02487011da91b960e081d484cb1bbc84a41b38dca1c320d7c1b304ca06ba377c6ef0f46347a7acc5f10d0534767ac8d1ca12b11c47754d2f8baa0272376d0510dda3c6a68bc2a11dfd25f60bb8c8e92eb0a1468b82b8922b001c0058070921f00b469745ff805a00ac10a45fb8bf6243c48a45fb8bf625f431189768bf718843158974896717fc25985faa1272ce455580ad171d3f3e14e8efe9f233e4410e45af8b5e3f3a848c4cf026d423e6c5906aa11b08640188216a0db045c836508b8ca6326280fcb47203e2e4a844c1cb04b13f1e1558fc6a10f11141f8508594ea2b241cd8ad2a107068c0488088a103130c25f86549e1b03c4786507f89ca161a83ecd090d6141ae10a906b028541ee2748586a0f3078430586031f8d381e34a8e06a0ef12fc2c340ed81e203b40074fe38d263f8a83ac2931e1d41ce717802300120252838c5f30d813d0e23d82911e853b963118ee4a0df0f6c231413b8522036409d5033855a40ca836d06b1d9a0852829c47d1e2202742ac90529e2b0abc78a506b842a13b410c50698246395a0adc2ad02b53f260f08fc8a0cf085c2748ffea0cb3fcc13e42bf853a0afa831cd0d1ddb0a8c7765061809601c282fc493024d1216242873d0e860e9c22583f0a0bb150c3444d179a2e344a818c1e12061416e24980f5024d416627284df0bbd29be0598a6ea0af382c717804f04891cfe244873ea0ab05940e350539da6027428880e29bdf38d40128dee8223023c088505185163e9268cc28b1a31413e1ec86310c064002489c34900ed243e489861f121d41361808ac09faf01347eb4371877e0dc2825c0f913ad404e14584712025412607d8a8295332a6455250478a161942822c3dd08c5410e1518efc82030a2c0808d1883fb07f413e5041878202ea732c04b1cc9) (q (ReplayFast.packedGroup 6 0x28d432e85250eda1dac3928d93229a37544e78ebf13bd25ee0138347048505a60b48145148228ec5268a1f1226393c52386911a4a133401c8ffd12f63b344da836d1f1a1c8c3928d930eda37546de89eb184a387481e89fe9c3b05d470589a2984b1a5434980271b4228ce4d1899582ea27fa4bdcffd0022050a489c9130c4905a649d81690b821dda0b4c169097224ec51d89130a06051401c8ffd0c4a243c292876d141e1c944a0894794a2287c8a689d6928300c4739493b828a29020b4c1690f3d244e3088a0e9093393c50447779c9e291a0b4c14509d205a452385c1148105a60a284ed0c4a13a42638503007205a451e85250ed6364c6ea83a113c6047c4df4169828a244c2768625007205a44b484351275189652085a38cba29420b4c4ed098e244c0a280391ffa29042ab85030d2214943b58d930eee37541d086c10bc2279c4e18053128218944a385a310920d1c0d5899f02d205d44fe494192823dc41a3899e9227140c0a28039145e284c266879f09d213b45188a350b82155c2f0865d1d2d1e7e34a86930989051672483451226138c7fe868f1c9e17748a5879f0a9a13cc285814513a628cc2ab8995184a25ec50e8a4f146e3f044b4896b20e21c8a612c4d309a2286a4bdc55708b60b8422f850b081e13cc3488a3b07c638744bc897b0e6a18743a64a3388be116c170840f148a28c46128cfa932b39241a284e31226393c7fe85dd0f3e15342858145132a1a3c348859512a215bc4b949d38d261a3c307414580723ff450c8a331486292c00b84d31c3a1cc43928417021629240a289d2a297392427186950d2614d42624e05943e38145284e498bba26541e74c958b3216844a349139ffa244c4d14c258cbe0f8c4b2499587163ff423084551c9e30941c94039932a00e417d8ebb192930ce33e844087173ff42308455071a3e2c1c5499585f63ff403b48bd9ffa3b2a45cc65b0d261a4450988b92296287245cc65b0cba28047f38a1a84f7155c2e08572807300e417d8ebb143d00e634a827b08c21a4c22d827508aa1a4413c9163099a0c6c4ca872b215a13142798513186600e402d805700a20bbc4c48245038e26144c689a1133a088c0d688b9117a054c2cd86251c9130ce8b1831b05f6268c7fe8c32932b458c189831706360bec7fe9169186226528b4c4ed09d212e4266827504f2087c61c803900b601740288989131a265c4cd899f130a13ec8af899d0aae06b425b89a122ae08ec70b44b78bc2088c25b91678e06054a8b2cffd00e9458e520916189c61e8a8afc6950d22144c2eb85b29c2f1a4c34885171c2d448e00b8b2a8e571a5434991228ad715ac395515b8d261a4428c864ea2b300c475f51578d261a4433a914aa29b0c0474c4fe78d261a3c7f3514b8a2e0ffc32750c38cc6363283dc4cd06363842511ca210cba288a308c6930d1e082c33d8610a03f1a4c347820b21853ff60c68a0e9fcf082c3084f818d261a44327865107be08846f44f0f8c3e294a6f4cde905751e8e34a86930f453ade01686569c9f176c7274e6186da0b3a727c6950d1e41ea70bc3ff0cb1369e26485c10a4d32565128c91943e0c0c4d14c2788023b62610c6950d22144c2de490f899a132c50d48dd9d760f1476348db809218e23b4c02905b11ca627d852a8d93082430c463989f639822cbc5970f3114f614984751e1d12d615486b882cf082c487403d8ce600f40b38ab109670d0c74e41678ce219cc6458167007a19cc2598c79065235da259c03d0ce614f464284b3096906460c88c2489673a0c0568b46807b19cc3388c8b09662ac401e816781fa2fc201ec673007a321463586710966059c09c86391ae60d3a31cc50b1aee31e431c854f0baa1ab61cc8c948c7305bc0c88c27183d00f63398c6b0ce2322c3358c9709662ac47e0872d0d96005c26b81390a16177401e854f1f0205bc60f81f1026e2ef40f680fd17e21da42bac11f203d00f63398c6b0ce2322c3358c9709662ac47e087231b26059c09c832f0a9231e401e82bb189203f411c8bf0807b2ac401e85dd1f821c8c2dd83e517e208e462485070aea307c7fe8ab10beb03fc5de457582e23adc0a744b382ce19ac3398671191631ac64b81390a1612cc642814b8692052a259c4b307be1e3463c83e517e21e3463c853d873612d608f8b928967067426b8bdf18f212cc16587231b260aec6248239009e2fc471a80fb177912ce1b2836901322d1a15dc5071b4d059e3398c6b0ce2322c28582fb22ad052e0ce8c20826719c43398c8b02661384339914c82734564099c53f0a7a208c33984e3183e19ac33984e309c204e40a581330272452c29f84e109ba131c339866b0cb6325c6358c9105a21c9c39487750f0a17e425a857506ce385c642414b898e196c64b8c6b183e008425986c905a104e68ad84e109ba138c2638673027219ac339853d09c61374270914b22b6246c14284c70c36059c15d814a82cf31ac6488c1f0ade1bda0a5c63922b6142c33586730a7a138c26e84e10a7e131c6358c971922307c2fa856f0ad2393c39186c102ce31240a586ad07be457a0b3cfe71a6e059c5c98c79037e0e8464a46ad82e2141c558878d18f118e629e8639127e186c3358673098e14f427184dd09c2456c8a59161123618fc31c88db050a0aee14e82bb18d6325c6488c1f0e2a) (ReplayFast.packedGroup 6 0x407c4cf456b82920eac1c58eb7073a26120a9c05102a505261659163059605245168417a2be29320b3c175007618e20a4ca2d0eee059c20b85b3134615ac3928777099200e47fe826f04f2280400b81491f1a18444d4456b89ea170426480390eda14947be89f10e5613b450686631a920cb4502441782ce16cc27a87770b82132401c8ffd082e1db43b587250b76407c2b585a31322267c0a48e9913061b244c345a3a03e1c943bb84c900723ff42d18eab13e627f40a48e99134e1b244e545a38eee1c9480f80390b4613244fe861d0f0706ac1ca461d9436270c0a4805700fa26ca2d1c7250be2381220bc777099200e4292865b1fce1ddc01c869508c2116c22a85a30c3a198c52990ad22ae16d44fb8f7d082e22e230ec99f149e3df42da89fc8b47196c7f385a282cf16cc27a87770b82132404c80391422264c50181670e4a1db47be852513ea196c2da8fe71445059e01c8ffd029226b40b386191442082474c89cc8c230d9404d906d0c3116ce04c8a25004e014419891648ad73ff422d845f0a3634dc02e8e4d04660bd417c832d0825105e4cb832d22d10b2e04c8a248453105c69890c2828b013c0384099813208a2085c6950a121a442d940998d2a1a4430e80990a1217542d94099943e02641b3836902160e2c2c289b11d6e0e6c4df40998c3a02640a28691059607042dc42cb873626f20a2c09902160e2c17080391ffa051449b8351004e418404c81450c3a3ff43488d251d9a0e6c2b589a4828b0264085838b0c22171c5234099906218740a2810b07161a54348878314820e6c04c8eb7134e05d44c182cb135102667fe89b9134a05d404c8984906316fc520856b8d221a5430e8783143e0e6c6d587250eda15aa3c1c1bf0ecb14542de456b941e287c26684f90072271c165856a8c3b0e6452646118d2a1a3c851459d8716161634a868f21fd0b2e0138764828b287c085838b00723ff434a86930d1e1a440a2801f0596134c2c284e304520d9c4108835106e0b3c262872309e614d4284850b0a6620cc41885c30ad2292c30e86c08b0b0b2c0a2810b071600e47fe868f0b0a13e4420882d0ade396226bcb2b1a62135a2c2ca2706ce20b2165c10b145a042c1c580391ffa167430888230b0a0b2c51e45859ffa1a54349868f1f1613a44d784c50a661612308cffd06d220b22cec14502160e2c27c80391ffa20b41df8e5889af13e42e38e24828b0514114c10b1459052600d8e60828b275c0a4836706d208a40a242cb89c63ff476689b0845300c47fe84e31d9a3ff478e89b0828b0da41b3814513523ff47c58a0882d338bc4d841459ffa042c1708039028a208a0a4c10b07163ff4416414584520d4209fc4ed13a5042e09f841b028a042c17083530072222a085c10b00f2283a085c13f028a042c503816913a2135c07d89e0821704fc01380391ffa13e448781491436042c1668e0b13cd042e01c87310e4a042c4ea8a0d02d33ff4114414982d20b2c0a4859d007213e409f82cd0e621c947fe8229128d167609f803909f20b3439a877108be0b8422d841b01ca1044331869304ea1a4413c823b0cb214445058e7b10910526165813f0cc6243c0138ffd0292382c4ed414989f2009c09f80391ffa1a54348859d09ae052411489c90e421c943b685251cf616fc69589e489af009c7fe8e0a8597135c09f81450595167670589dc8597198c0a9845b05c2106c22f840f009a27a41f182ca89af116c170813f0836117c2078663028a0f94165c67f12c905a60278153804e3ff403841499c9e278a09fca0f14761844528816914a628ec0a280390cea0b2c0a48153027e27420a9ca1509ae16d44fc80490a0e1a3c3488e990e4616ec6c98783057614441ef8a3f0ca608840a985a10b3a25c48388972829319d42da814913fd16d634986910a3208cc32841498b7e0524308890f09f219d401c8ffd0d2204fc4bd82bb07be194c110893b1c0205d42da8913229a1c943b6856b068e10f2489cc23132116d66118986859728ec33a814500721a543498691027e0b2c27c89890c9e19441ef8403044208cc4e7804912260aec2da87370356459a4e7c9f31396276474c852f808e14ba4c4c51913fe144428c8a3b0c2200e40a28675027e0b2c34889130442194c1ef897b0575244e51d86111276244a4bdc97b0e6124ee4bd86fc9227012451d8611121e13e401c81531276244c3b6897b8e4a251a49dc5991499244e348856b068e325452642cb8d2228544e88e990e4616ec6c9878309e6146428889f9147e012415d83df0596194a3c1c6930d22193c32883df04660aec4fc413f9ffa082409f456b946614a2165c22102a616842cc896c8453009c104891501c105a60a282e102d216fc50782cb045228bc4e7835284530b2c50781690b7e140c0a280390c220d1c50f82291332267c266865d0a4a1db43b587251b2645346ea898722b22622114c169143e0514520850300721334114856a8597283c0b48a3b0596287a2b5c5bf0072244c29242cb927613342df89df1ffa25ec308850300720b2c4a08a13133e261c32e89ed1d310b2e26680391ffa12e42748d670596267c52289fd1c2234c47be42cb899a178432e85250eda1c943c1907b059617e42b5899a9427019c41149df88b6186c22f82e108323aa24e7c02714261334281803900f2)))) (q (q (ReplayFast.packedGroup 6 0x184e01c89ef143e008450786930d1e13dc33083170452396c6c68a5113ae1db410680c30e5e00ac85b89d885ef279c17b851b0a1a290448886130646268c4efc0291b21184e4f382f70a36143448889ff0c2627a44d1491194a6290433089ff0836116c13a827908be27ac209824507ce088c48880fb13ca19fa17bc41b13ce294c01c89ef08b6117c4ef8a41099e0bdc7b5876b0b7627b44f584131bae1e5c4ff49ed93ce277c17b8a0f13d2268c3098d6913fd184e01c89ef14a629042678f6b0eda1bcc00a813703da1dac2dd84f70836283c01d80ff02a2275c1108ea70066184c33f812904ad27a602d8e4485ef279c52989df1482198427b841b141e116c22f8323063a268c51680511ce23da410f82f7149a291c4e384131b4e39fc3b589ff0b7606b4020814e93bf1a5434989de93cf145c4f38e751345279e6bb89eb141e455c07e8a3a93cb3a9c4eb49e38d261a4482349e18d2a1a4c18582ff1482287c28789df89c213124eec03913de0c1418582ff145a290450f8e831ed226d46d98a4693b7144434986910f4a19641ef82e7061600f452049398972193a0c2ca0f02de00e44f786950d26116c22f8077134605dc0b88a4113fe06146b6850f138e27ac26284e1143e276c6f685dd147620ec18c8a5308260f9c49c49db816228b24ecca1f148e118422a89b507263f52161c3b70585275613b826d042920ee2a9850b0266153a2b5c56b102920e641d841f1071274e1418ffa93a3187c78549cf8786446a4e6c48d0d69272e14182be93930abc35d49c5892a1a924e1c2471ac5270621589368b2f0a8c2cb49bf8906212241bc8371dc526f654c817102ee316a4ddccc119ba0e845cc473f85461684051873e93730c1c1908ab293670b1c54949b198fa318c1808c6c935f0a843cc4937926e3d4a4d6c4810935121624287509357107c6c449a9861e2ad24d3c2b51e652696051905a934334d47a9499f81aa04124cec5811e21265e2ee83d2932b0e4c2ed838c9327186c711497b853a25ea4c8c6770cf62ab24c7c295023926260a1821a930f11e483a49858c120a4c10c4983a2420c3c18d8c6092f70a04684496599560db45ad4947850a3fea49dc1e1048e0a9411d49379a6a1282489d1391f65243e14290f4917b0a747d548b98bae0272424c3bd093d20de6ba8498906b11d475e483390660e841cc8b86906731441cd8b8a906311d4417c48d095d208630b86888f67122c208478988ea122c257477787da2c6a393d105061a0c8c18c8c9e8db30bfc1858ab88d930c5c56246858636413230ec1cd026118661b48367202518460118fec8b4714442e98e0e8b3b0d242ee85528b1313dc18b84cd0cc22bc22c2c4b9097e16222b5c0d50f6514960c08e1289db133c294438b80420b42165c63b081d05a61f289ea82a70a2c36c8f7a82930d0c03b4039917a00e209fc995148102665268399144900e601c8ffd02920eac04c80610596458409f81531c12146c69b805d0e56088427687a7037a352417c835707be0ffc0b4838b14320e744dd438ba2461c8c39287890eda0e2c524839d13850e2e1c5839d149613dc73c438b9382271432e8e7a82d328fc1ce89bc82a70b2c8b081531481059e0e08c2082a704fc04c814907560e2c01c8ffd0d2a1a442e384c902a627cc27d817500763df40b3876b035616ec0a8816906d626ac7668eb7097226ec75585bd143105a611082cb22c20264030814907560e2c01c8ffd0d22208441b83570836385c45c8a1d106618ac21a882e82a700e404c813f0292171c89187250eda3df44ff413f8b3a052409f8a1706d226c404c83ab071602c475b89be827f05241d5838b0c3a0b2c8b0814907560e2c3088099002e0184165916102920eac09f835707163ff434884cd1b1e1c8c39285bb0eda054c41b859d099a054c1658099007205a44fd84fb00761ca40a882210c42385c67d4169899a054c16580390e5613b45228f9d19f6455c5044153859602640a483ab071600e47fe81750b0a28244fd901f22ae01743d38a4519f6290c27b865d0b8a149209fc2cb22c202640a483ab071600e47fe88210b0a28f40ba8d4913f5026604c813f22c2289209fc2cb02920eac1c581530c3204fc2c2899a827f01442ce813f13623ff4717413f82d21a142b5859d0d2a290c289813f099a05241d5838b0d220da46d587250eda3a0434986950a2613142768a4500a200e429284fb0b4627ea2cec14907561672342c6950d26285c50c84e90a2613120b4c14907560e2c0b4861d8b0a285a0b4c03909ea05242e284cd0ad604fc292876d0e4a36ac02883ab07163ff42c28168827f05241d5838b0cb604fc30e86630b0a291230ec69508c2116c22a8a31146a13a432e90ad146d15ae02880271ffa15aa30cc15302920eac1c586118b0a28f20a9cffd02a616ce0138b6c8b471cac2768ffd1a6e146c17c85a3140a198c342894c8b473ff422d845f1c9a3de22b5c33500e9054e0a9814900723ff434a8693133226744c88513098a13b44cf856b0b66260c2d18b7f0eda1c9474c89870c3208244c745a38b4626622d9c5c7099236ac392876d0a4a168e27d898d00ba1e9a2b5c65d0cc626844cb9157131d054e0a480390aae170c0a989991322132427a83670ad6260c6d587230e4e1c943ba876d0ae22dfc360898f0be6) (q (ReplayFast.packedGroup 6 0x3f7c16f84eb0d4d06162ad808106c505a624886370d69059e1258d62829f141c1dc8b7b09d904d60158e8482671a543488764813300cc87c407589023ef2029c1ad008218e2023c4f909d900760c28053148200745128a0f08b6117c02380750ce619f4099840f1476062418682ff1346287c0cf8029048501d60238053148200745128a0f08b61a4422f8099026a01d451d830d060a268c516819f1d4638ac2a9884b084e0f24207842112ed01d603a80531482283c00e8a25008e04d4270845b0d22117c74f8a53029e27ac20c83ed108d04d650f82fd05fe28b46f68a3a8133011c0298a41003a2894507845b08be04d428589e3013208d42088075038904d60238053148200745128a0f08b6117c09a840f083201d40b4814f9cbe268c1848ded145904d6529814f008e014c520801d144a283c0b38189026907167b28168831327ac529827504f20c344f089a313fe09140cf82231039059e0a7804700a6290400e8a25141e35b44ff8167108a188470086fd0de610f451d830d13ba268a0b4cdc91921059e0298a41003a2894507819f13460c3409a414f80a6290400e8a2507be026452983e3026b10f451d40998d261a44285864e808f014c520801d144a283c348804707be04cc04c89ff0312456c4158f0f1051026650780531482066c04c41338ce619f452983e3147502660298a4101322934284804707be0074512803913de1a5434986911056131426384e1143e04d437e8e01044218ac32c8a528133014c520801d0d22164403a882b0132165451685dd104d01d60298a410336283a023c053148200745128a0f00ea04cc52684ff008e1cdc381816713fe01240a7819b0d221684415416788b6117c6b68419082219d42da404785760b9c4ff80471ada27aa099c07500a6290400e8a25141e00e44f786950d26116c22f8509033637442628a51098e138450f8c2b13ae04d439882bb13fe35b48ae8419026616d209ac725071501d60298a41141e066c4124053803a2894507803913de116c348845f099e071451d830b026a29340298a53081e0f8c3308945128601d4412824f0b2a166c31488f880a7283c01c89ef00a605cc0bb89ff0e26268a029c135149a007451281c514760c2c507869100a616d44ff8f810972059c3298221046a05a46f44167803a289409a8a4d038a28ec18584f907be059c15d4053861613e401c89ef099e196c337852b14a21db43b586f31b2607c416683a113ae27ac4e380c3046a014c37d80f713fe0f7c3898f71134504d600e8a25038a28ec18584f9141e00e44f7869308b61a4422f839513fe145409a877904661c4c3378659134629441ef81771ee237843ad4395861600e44f784cf02e601241ca8a531ed637846fe4395809200e44f78173061613e426785111f02196c3948d470ed608846c989da838b071448889a2838b283c09a86750b6a27fc03a801d144a13e41878f81097214445268399145a059c21f8f7082cf00e44f786950d1e1cd43b884ed0b7e17042c38a46826b01d400e8a25141e116c22f8a531222268c187813513d610641f68759104a06044ff4135803a289448889a3061e00e44f7801514a601d4267816713fe07146de81350442380437e82f78de635aa0e2c30f09f21dac2dd8d93072a3dc41ef80a3038a271a09ac01d144a0c3c01c89ef002a13e4267869105ee188c7b88d9502690bde6f4861f11f5059e01c89ef099e00745128a0f0d2208c40c0830f09f220ac40c862b0c42378c7b84075941e00e44f781770e5d00760c28a0f05ee28ec0b3801d148214346e78dff1eca27ac4eb819f01f2268a00ec167141e184c00e8a2d0642268c0288029033201d200eca0f05ee28ec0b3803913de133c20b89d7003a1bcc3b686f50eea279c529915f149a1bdc27b803913de133c28f86950d1e3dd431285271b4e16fc7578a468def00e44f784cf06ca0dfc13d8a46882f00e44f784cf02ce0bdc51d846108aa3b2427386c5148e0d9437b89b5072236cc37a877504f6105a37bc1670d8a184c1c08a2d0642268c0288e2c8c2700e44f784cf02ce0bdc51d89e714a6283c23084550c261bdc4f5872b003a275c76484e70d8a0e446f98e2d022e268c06f80151d9d1cae37886f30b761db46eb8f9d13fe2944275872a803b00e44f7801d0d261a3c09b81f103da294433d8db68def0bdc51d816713ce294c507803913de449c20084b91ca63b2452889d71f3a35640f846139222268c30989eb2096059c17b8a3b1d9212e4362821f0702271c05689b48c270bdc6aa8a3a82cf0bdc51d89e714a6283c50f861302ce37b452084f7007227bc26d84ad0882196c295876d0de63e3a0b3ca2d0c26202c48889a30c2600e44f78a1f09b600844f38a53141e06040cd89ff1482141437b83650162350c4e385c502ce293237bc9e714a6283c0c089ff033629043098a1f05ee28ec34a868f0dee0d9c5238f670b1a449c27289eb0c4a39ba37bc0390dee27ba488cdfb141d184e50f8a0f0c26290418d872f9bf6268a309ca1f05ee28ec507861313460c5451684ad1865184e28682f71476283c01c89ef04de09e4028819f1c8e374c4eb821d1f2e294217bc9e714a6116c13a827908be106c17b8a1f0c2627ac20983e70f2e27fc122822311f20c5c18c8a410f1a268a309c2f713ce294c3098e631481) (ReplayFast.packedGroup 6 0x30561a6802906a930462488f2c972f42346c54b8b8c1614e43444b878a2e142c1aa48c5939623125c2cf230b252dfe2c8905a96f733642e08cda96b30e6c6694ad196b22b440568b9696eb157c8504b6d924e36fc46b4b2b87860ef449049bf849626fa578c45118792a6e0f0824495332b241cc8ae894a71d3c1db84a094a314ac2504a4f8cfe083434341fd807207f24d4cf3d0d0a26a464d48b7853a0a8c45b4a4d9ac200941a945938562164a525cc8b17e203f45584a4995a62e640568b5a948f0ba42624963876e32120afc2ef02be14724aac1e7047523fe00683db1db923c60288b849077119c4a848118016000c070473581f22ef235bc067102118d686589628b5b058c39a414f8042053a139c5ad04e63cb422786b70c6a18bc41d888f9e9e3b5241dce1f1ae120062f58e548fdb11ac23387ec8fff24bc49688f08a33146432c417ba0a234d40bd474d897a3a2a0a5c6830d12052c41d46bf8d7e389a363c6c70e991f6e3ff87db10010cee19d83908c4325644aa862111fd1f0e447808f0f851e1603b8a928dbb15143404639899218e22fec5fd0f0a1b72349c6931ac915ce2b986bf8eea1afa522c6491da520be1e5882e948744947164a3f81f6339251bc069208128d621b905c86e315bc1b84a338562049a518c069215528be23983c5105f10dc4174a2d869a145c7ed4a27895a2b72512c4ad195d288e24089e494430a7c68a4a1f9e860a440f0824b1e123c3422f8d4b2006420a50ec5990361286e1db84b6943334cc89f479188561e420e2cfe30389110e1db8442942b078477c4a138b420eb477740f78c6a2732064c0c901ed284688c8d00941f360442440f780b203da505c3ad0b42443a504c3b50b2a443a353c6a722011ad628b86b4940f13ac16b4a058afa451a35ac2f91ae6015c74845ef83d23dda121d0751f520a4c3048451089e15f42bb82431c3e09c42f786b50b523d3a318c63b0c621312500c1a301d9105e20b8f0a93ff169413949fd89263d4409349fb8bce13124fcc0910126003a166c5a905991a2e15a864b206103be1ed80ef01ae3a3220ec469083a1a2a4a2c4950465062614a847d03121aac0198fbf05be139c4a249f78cf61a8a4fac35d098927ce16381a093e3180411549ef8a2e087a4f6c2d905ae000c61c49e981d620724f3c19b03320d5a4dfc1e120651d968928f468c5311cc314426f851a3692130c22304dd06c6051829b076e12040d88d830586098478987508e7f120438a871d0e7a1d3c1d384470935199e3808e928b27400c09344b78856446a221c9e7088e1cfa1f7c9e31a6a1d920bdc46d137d05e622284430c3e0fba05dc02b212e037201fc52300ce3bec2e58107017605ec0bc86690cce155c2c9803f09b212da4f3c2a3076e1e662d0879893cb0a6c6c149e388ce26fa119c2a9051e11e411949e187ce0f8c5f349dd98ae088c60146a78e3a1d3c38a8d0d053a120c23486a71eb9236646c80d50fd1052e285814b027216724edc183207125062f0865f16e913be277818d128127660c78baa808b011470149d789160be24e8cc1513a231640b88ade93a305dc0b98aa2938f312460f81711561270e6478c4902e6307a4dec9bd1532305c0ba8c3a936b122c2198fb4935b0a644d1c48113430edc6c1498fa2322632367c6cf1abd263623482c29317187c77e84251dd1011e187804692ef18cc0f4823e8f2311a42fb87910d15251614a91149287137c26e869e9223001c00180f6887f10fc7a948fb93423402412c24b104907c634981f091f3120c4e846d9861a1b6213dc4c904f51a161898684909713d46d348478b9e34b2276c49309d9117e003845e908b0a944e1459d833a16720c2c37d030920ae01c898a840b00e44f74119840a046406f48298046415a413c29120d920961559078903b0a0468e417d807205f240cc0391821202e248845b0d711ea6248828f055208ce11986a48e830aa4799471f88d221020d8c29b0886111c1d381b10e82098438f4153853a054a3bcc1dd03e91dc680c829502611d961438fa48eb311d425747398d3e0a4c30a473787ba3b7239ac2ab048910fe3738753087d1cbe78f84ae8b0f09242c3472b8b7a177a394c48d1f691c0e2468f2c8df705cc4c6441d9a66107237bcadd180603e45eb46db88f2409a367c4690e3a1d3c16146bb876e26b2358c11f1b691aae23e898e8d4f1ac42e1849e8c8f0c4c6a14629878a12ba312c4751f6a0f242c08f06884f109c16046138a0e2e02139c57704e61aec22784591a7209b42b2427384d209cc69c84530ac90b3632382cc8b6b1434725458782aa358a1c9c08f0f950cee1e883d306760e4a2adcbe9176a03e455543a58db22aca04bc0090006025a1b7c1a5226d02de1ac83af0dae1ce436780b706de0e9403082c905c20d4a295c6db017513fe20f849c846708cc35c44ed87b603bc209445f801a002c875445b8c8e1904262443f883e3ec2213cd7f0939108614e8efd082f341c4e543978d1a0e5c1cc844d0f521aaa1cad03f000e36421c5c2851e090b3624886b484f30a4c3514275891a11d435c82330d7509be00a817100763dfc0a842438d46113c70f86b8846714446be8d38842b02d46828114842310dc2a1867e83e309e4347826f0072085430b402d805a084479b41c58caa2a6c3274189805e))) (q (ReplayFast.packedGroup 6 0xf5423384b7142222921eac03f07aa414c1ea82a50d710f5624b803f054a0f4404d83d5013e2d6c2b9c467011e1eec16186eb13890f56152849707a200fc7488ed308060aa466942a5807e304405b403f807e120488c880a807f0edc2b9803f0252220444389e30ea2343439e82a51a2e21ba152c2a50e0100fe3528573092e04c401f88a301361f044f187530dce119c24b808f07de3e945ad825d07aa219c35784350c36217201fc8a30d1e02dc23389e30eae1d5436b87050efa1b8c36686ed0f2a06ac3e38965007e07243d8479593c61d4c37387511a1a3e9412e8efe8ddb22943e289c1106e21a443b81c38e0203d413781c312751a962b986a50d7304a424b858b110236b444246a5813616e624b858b07a2336c5ad8d4f011e15bc3e445738ae61666094887e8ae702dc1e6c4970c390a962ca82a4857b0aac6d240c596a22c145948b3116ba2d2c283830102e6396205bc0b710a6110c15e80b7018a04a4235846521d21ea43fa435b9dd62192062c0b7057a125c06283b707a21e641ad874112be16e42cc8cdc86b70af405b80c5076e1e64240849f0ea21d5c39e86d70efa028c2408497076e224444988970b3228dc2e58d87085629441d488890a3e148c02a806105c220346af89f2818b02dc15e8443018a1d0444b40c5857a02dc22180c50252120444a8893112e1efc4e28fbd0b521a8443240c5857a02dc0948d43057a02dc2218493054e028c1db82c30ea21d4c3aa873d0f361b3424085bf1126225c3df86a50f4a45147bd86b90b22131c2f9861b07520e9c3ca84f906b615ca05bc3ad079a02dc06282bd10ae216c37681290f6d0f3605b80c5057a0f344628741115222bc37681290f95231615e80c5016e228409488c512ca1bb421588a492cb10ac3e348c589421d4c3738964879b119c2cb88a702f604a43e240b7857a031405b885b0902202c3a986e7025241443db42a38f6e05ec42d40b78886031415182bd0e82231420d8129092e026c1c98b5b079a150c23391290902028c05b48c5857a23141514965a0a21f02462c741092e04a404d8965072623124b2c491094123165b08b5b086a0f32436c0a316fd0a8e151812905790a8e06282bd0926259415188c5014621b2462c8b919a50a8e06288c501460a8a4b2c493057a0a9c20d84a10ea21cf44b286a50d7216442018e91054b027c15249658836231625087511a1a3bb4451486d8546120440586a50dd71d442c8886c8547120440582a30ea61b9c21586ea90db1cf4152486b8e6a2ac2236c46d06c5217630482510d05212616389c6881f341c20740c5877a0af409480c5057a026c424885508ce1e62424c393058e2d1a2b1c08f0f6d1246831875088db158c13e42bf857e2322062c3ad057a1d0424b80c5055310ac44f40c5855232543d4847d0136124435c86410d4a14446c3828f0d1e03142d286a10f4a3d3c85d8a0504fa37747108e9108062d84673836d195d031624882a90d721a942888d870e820a3c3478d3507a2383c2b08cd3228e336c13e84031d8207ec0628965187a156a151c2a314250dc623683709017119c42442a5875a202a107cc510aa507f610781fc84df0a94137404782ee011a2f7c6330bdd21661958e9a909f012c71745878556161a1cbc489072d191e266864684530c5c11444d785fa135a350c9ff052611bc7a684510d4215f47a7845b20011fce14282830fe51f36141907c857b0edc15e446f85263d3435142bf9a0225a215ec2bf11860afc15e887f09022254234828513c90afe15e887f08de1f34233848110921d74369885b050a0afc42e446f90fe0af42378467090221243a8875d0e7a1b4c68f884f10b511be43f82bd08ce12042378849050a1d443ae873d0da6347c67f8878909f251c427446f8536119c2408a0e857b35ac15e88530886254215ec86b08ce0af46b5887f090221243ae86d310ba0a742378859204a213242cc86b10fe12dc42c486b9ad621fc3e6c29b08ce120450588490eba1b4c237886d1ad226fc43542bd9ad621fc15e89cb0f9a1204235849f0eba1b4c46249cb8f7e0a0c2358a22857b35ac43f8467057a1204424875d0da61edc4e5885c857b119c2408a0b10921d7436987cb05360a0c15e4d6ba0a6436a68fc4931a3e1c042c88d6a9ae30a4c30686a08f330a8c3cc4d6b813e202a41bc42b090620da6b4c4b7115921ee829813090d733fc43d4361a09e182c26241a786c2069a3f2ceb50fca21aa08ad10d022934ae81d8d2a9acf0b1c6454d6580520b7a6b1c435007a1a0a6afc3d12221098628282608f4b16943d247358e6a2fc26aac06f1a8f0b541a846eb92c226048288806816f02dc3754d159a2a1052405c4811ded1e96154880a87fb1e9428883fc9a8710ac4a64d358b723e147984d3388ce253240dc8431e96206a698c2e90a161052696c44f1bcd34ae71a8bab043534762488d1e8aab12f42aa4d1587b21942684c8111c79341e6d884109a03165c4b84c95801a001c07389fc9923324434442cb88a2113c1654c91869a30f41aa4c518c7604e42a74c3d805244aa61ccc8f156205d46244c33985e31f40b98c448beb2ac42fa8c8a985712f4260854e984b38a420a4097812e38b2610c04b1bd520866c2882097fb2f3c56580f917f91f9614482870fc9305e191831715692e5e3048b971309) (q (ReplayFast.packedGroup 6 0x4161e8810508fa239445982b7092e110c43d88e688fb25ac4c38110820b04144268111130e232a082c111020a11f43ae86d319fe217a23ec111020a0adc0c484971132269c3b8817b888623aa082c6552232107c23f8987077a11144858cff02f603ac38c86e312e60a8c0828fa308fa1c7a32ac899134e261c221897287a31b3c32a884d08d226fc1e846a18aae1afa346c2b703a9195632a89a71132199623483ee8cab44cc14284691345192623f8299050a11a44d5460982ea2dca2fccaab155a0c4c553455d8b7215722f6c26b1d4916e62dc8c1706b516e6188831d063e2ae22b9cacd21ca0c2c560455da25e2b2a166cff522550a866448bb901fe2aba061c0c31b4506a61508293013a0b342d481a88a47157c6d044ff8a46262a24dc7810bf10b3616686a088fb033c80e4371850a0dc439d8f1a84eb0a4c13a44678c923eda210c43707963af21f4c6051e9d03de2d480f6874b192435e435b994e334418c8acc85cb096c15e825885c7441c39383a4857f31ac5a38369190906a676981a90ca90446088888c854b008432342a193fe027476985a90c8619247a78d70848f035446f417985c60b9436340b7816e04444a840b782f20a9405b8111007e226420f81cf1202273c47641cf883e120c150862b02f611147d540b782f202dc34781cf08fa0a5415f83e902f20a940888499083e091c4e785ed11c10afe24c80b7022205e415281cf052a1a3c7888f390be20afc7e4855d0efd0afe20f82bf139e256c4bd88e0857f107c491861f165619920e7c2bf039e107c15280b702f20444156835b05260784125891d21e62e5c4c988bc86b7120c088835b08d61f843f787d50502165483e435b877a1d443a9875d1a1a1b9c369835b212a0a7477f88e0839f0a940bc8111084243cc0e744219242256c21087ee857f0a940bc8111007e254c48f87ed14110a96094803f02220a944a490f3077a1d446868ee711f90a9624c80b702f204a4147868f0222119c87983bd0ea61b9c1528609057e3ea2152d0f30549119e0888891083e119c23587f10786187c25087511a1a348a233c1111122073e1de87511a1a253430f8d22816f04440bc803f016e11a44ae8957083e073c4e790d8839f02dc09490e8816f05e401f8899016e04441de875d0da6073c1608924839f044420f81cf0d4e091e088891c839f120c490890f12b902de094803f022205e444c841f016e253c0e786a710f9073e49087f3122502de01f811111320ef43a88d0d1dce21cc088803f1132225408883bd0ea602dc2b9828d08ce1efa05bc3bd0ea6126c1468247016d05e60bc883b09fd05e62dc84ff08ca073c088803f113205e483a812911be440c2f6d0950e3a1d3c0c4c3b71f5905e601f8111039e13fc2dc8899083e125c0948d33031210ec88188f9053a1eac3d7898b0e8a1d3c28f81791dea0b8418383ab069a24d22dcd0cf09fd05ee77380eb02f513fe27f81cf022204a448e41cfa1e6073c27fc111007e0fbc4a441cfa1e613fc24c8111007e125c1de87530dce16e415281cf123916e624c84ff022216e443e87bf051a0ef43a987511a1a225423388731dce25422dcc499077a1d4c2b9c6e702220a9227fc111093221f41de87511a1a04444a8811109fe410c0e688c289ff0444449435b86b61f8224dc3bd0ea61b9c1524467849628520d4c09d0b4a3ebc76982b50d2217b413e81a91c421a32153cd4b0239073e153828f039e18241288fa920ea419c2ec85db089e078c0f286810d1234ac7a784390a2e0d447638da30435109e14986091f52092c0f0857d0aee419c2d386dc87ab03b42c943d187de22621dec47f09fd0446213811108ce00fc1de83d1113211fc20f849b0ea21cf42b99053077a0f547d7809d10da21422b9d0db07a3044401f85730b720a3c094809b077a125c1e88b5b0ba3023c3e043d1813a0f442e890bf1f4516e644c847f083e04a42dc8faf0d6d16e604d83bd0b711ade23383bd09361d4439e809d0b2204a404d86b7011e22e45ad46b7934a1eda2b9c57310fd0f5604e859107a915ce09481110932107c1de803f092e026c21d8cd316c20f4404785731f5e028c3db468d9fba3a422cbcf850b6e14544224499807e2262248c0eb144111360d182bc82230444213c03f1132119c1f7c47f083e109a1f4c609057e447a1d6ca011f910afe7e4824b0aba1eb4802413b83c2092409d80ed1f75044643f811111450a8e0758fc484cf1b9c3a982c2822304a4088417b8c561d1a088c17b075a0fa404d87c108ce120c20f849d0ea234347738875083e023c151811103922d6c1338b6085472d6c5b081cf04cf308c5348067101d05ee1de83e908ce120c20f849d0ea234343a9873d02f60a8c13387c485470fa40e6841f0546119c2418491093905ee0bd88a08223120c20f846709321d4c37387511a1a3e9408883ef04ba033c77e82bf11c6165c45842bf848e07844c282be87d300fc24b83bd01361f0c5ad83d113c61d5c36b83bd039e1adc05e42678d1a0d642ca8d231dfe0e8c1f4826708991ae6496861f11e51abe2e98f108d4b1a1c11f823d0a8a14c4804456f853a0a6448244b780ce29421adceeb11a900fe01f888c854b0d6c3df40b78f3622543df88931e4a2854432403f876e00fc05b8f3505490f562338885110215bc8a042a5854a) (ReplayFast.packedGroup 6 0x2260f68055011202a40de880f13862764353408983da015415880890193417c0e288988113125c098828d007e07b402a82b101121a24340840304722444847827703ca40840e34089892e04c4146803f011208e43438123122203248474123892e041621a8104811302240268bab1386203a044c03f0c1617c40918497130e07b402a8c390a56362c0f883b70f62022441c8481228a204a044c2b113fa022429784350d0e1034204838706a514ae488852b0a5f125c082452b85aa10d41a9840d0d0d143e7c1821a8a07423484743f98a6a1c2428781c68763241c07583b080bf0ac4093805f08b20cb4193838c8763107c48381cf0a5624c215ec5951255082e05380a921d644d41298142838b228c0e78874832734b4093413b81223d0c0e58f1d1ebe174c105403f822207b402a8193039a072c01f83b1092e07b402a8193039a04c47a1803f07be10ec8658a3b05220ac40d581e1057a06ec0d181b70372315c076813b173633a402081c507f20e7466943f98b7e0f1c6fd85dd0bb63bc456e8ce519ce33140ba830f0c71071660183df19da2a6c1f6840b198904ee09d81e105223c340e243b184b20fe2105c117104e275482a8fcc838b352c8354193822207b402a81c5036e02a4053803f07be0ac424b843b219628ec0c98f4321ad064e0e2849703da015404f819302610716088803f07be07b402a82b1092e082c04e8ed3037216c40e28291051a04c2105c03f07be07b402a83b1210604a40ec813b0ca6082a1cfcced073e277443844b7831e066481443d195c62a0c5738abf15a6171c1e84383990a02c45c9420ba1063d0c1ef84970876432c5cd83831806082c25b811717ae322c07c819915b912de5b090cd015a014456e43839476420c09d847b052212dc08b850306ee0e0a281c12321da41a47c844b797360a4408e8b611ab602b456e4499839204c2220c1e1051a06ec49d43f987be125c21d90cb19150ec601f83df2196125c21d806d9ace04c202fc15700da017a1cfc49705f60ec48a9437f8392436a105c3df092e10ec8658043980633141f68cec807f00fc02181ed039a0152021c499007e125c02186350876359a021c03f008607b402a809f032707241db837e808707b402a82b120be00fc1058193025207240218ed308060aa41c1c3b719a5010e24b82a90086110403b8b9b19a602c456e40438552439c17d83b706fe28a45158cd30802100c2408cc119c2010c1d0839f0a06337459382e71a4e34944db85e30e66183c66c876319be19744b889af0c59082e01f81ed00aa0eac105809f03920dfe15484b7101d082e0c9803f025207b402a81c90562417c10582a91acd082e380841b0806308c76982c721ce40ac32441c386aa30548304193807e064c1638962832707b402a803f08f20a341b282b1092e070c0c983d305f61a8c790860d0c0a15ec1bf8383098a022427982e913fa00441548caf1736331402182e71d1e1cc20c9c1ed00aa0ac40e1905f007e1a3c23c828d07f20dd40c941c3892e07b402a83d305f602a401f868f038611e44a2849306ca082c1548f210af60dfc1c1811f08de32bc5b08c030caa13cc174801b19ca33142978f8c8cab34c46a98d150821082e24b81ed00aa0f4c34781c308f2251414681290926106c1a28339068e1a8c7908375070641bc80181c90caa1a9c106820b006d1a9e0de8c388cab43c4324c81b107d190e5cd8b59198902260d18088807f07b402a8497113200fc2d1c0ef026115c63b9857081df0ac40778f432006420c4fe4597897a12e432c4561858e2fc2295cff919fd13c629885d50bb2112e71d84c4881f3d7c25143d1803e43f21d4cd41081d0aee234896a84df11ac3e741d3a27a04420d7c4691195046e149901880ab215402a8866820b0edc8a740c1938e3b6c61c40639f9a41aa02ac64900aa04447698495046607f40948691051a0ad404e8f850ac209f40ed8105023642041ef859103a605bc873889d07860aa425087510eae1c1c39e86d70f821204051852b0caa28dc0d783a70752018c032808d089637a415d87310d86034406041fd858e22e44b1411b8b2e158413741058e82125425a809d0b463ea430d8f15025202742c8889921ce04140758874820b107c35340558c92041408d805503a906a604f89fc80ab125c09881a903a2107c1ef8291092a0ad434883b7014601540f0811108f6118423182911e8a022c08e80d707ba190c7694055883e015408841a9892e04c444c90d107a200fc0e88055835243dc02a847b052214ac32a80610116047415a869111723f9469783911fe607f40fc81a0823719240ea84971f9604c402a81d105223e8c305853909763f2c4d3849504a6407409e8b8b08be085c08d81a1087240fc8768fe509e2428474846a7876e028c242c4850d751a3635c87fe8d17187c3ee452b876e028c29586ba8cab0edc0518f4488c31184832464b8c462462324c4431145090e4ac8623120906a612181a887a30ad43808d1d0d16192c07a8a9b04921e720d8c90d0c92259a082c1b1020a286c46441b187a2041450d81b10886164404e88e888fb008c6dc43d187a2041450d8a1d088625a40d4897087a304143678a1b12dd041642a8a1d020905ee50e88ca820b0f44082868d056e125c08887711f9611f40bd88b488fb26fc44c91190311))))) (q (q (q (ReplayFast.packedGroup 6 0x31c0704093a0a607f2048c08b012602440d480b883fb07f414482010426082c2348d87135a2422109c20103fa11a444c83bd0eba1b4c160820b80ea249a100c1fd20161e420fec96f143601d449440a1a1b601d601c8867092a01d4119811080eb125410581ab025201d43a08fcb096a027444c861b0b2210fc1db87b9083e12843a8874308fe03ac84380a080eb04a403a41e783ce0f5203ac1fd040222ac21587c9126e0f0c03a420b84162514088407580ea25fa105c1fd00aa04a4105821311321d04100c21704320f0c10087c68433200c2158f2514a61e8210bc26512d20f0c1548936842701541058469025210fc20e83bd0ea21c3c3fc87b7092a04a47e584b50c3612443dc420b825201540ff87fa8403286479241ff88d6099c7a941f79ebe0f1c1c841f1829a1f6a0f2d0bd046d0286075841f08fe0282082c1050f71028635d84850ea21d54050870f0e861b8c11383f107ea0a8c08383d700ca1bba0e7c281083e0edc4f488bb0536028c0e741e38ae21db20e7c73f0571072662a8c4b06362a7a0e2c1c511ad06c60d889330c4623d20e2c0d50fc506ee35a8ed2829b053440386230fbd06e645b88c1053e23d206bc01501ad06d6354868c83630f7c35c41a5883616e20c9ca4d01c1059628b8e4a82c323344958a1d12d905664bb8f2f048208fc3ce816304d60dbc26286072035055e5bb8564829b18ac345414383c23eea09dcab112fa307a091cc6d07da320a08ec5d5038d042e7b385de820b023c43940ef8556058454d40d982c62a6a06bc03b02e21d7c0a640c9802a04da044cac907da2bb2036c37706fa177a02cd10705c61c9c36c86c8807300e4088404399a630041f28cc0807f0c246614039807207b402a81cb03da015401c803f039a261c7d7849700b2092c0218077122a150c1e3861d01de3d0c44c903f20c239ac03880c90112107c2c980a500a201b4672817318ad01b622b83c70a8619ec33a8341200234b42e9851d1ebd010e01f8059049607b402a8039039a261c7d7849700da0074021829101de3d0c44c84390112107c56e80d719ca14e429886790bba0bc4105864281af05d40bb8c57186a07dc0dd406d807e016412581ed00aa00e40e689871f5e0ac424b8543078e01b444c808902620a4423d8f43019226f40de81bf081606d484185df06a23f8c7af838902ca0a9a064c2b110323c746f2406d839a168a02cc1ed00aa00e401f81cd1f5e0ac486d80ef1e8601b402c9083019201dc0388543078e014406b860b0c0608ac1db89ba819307b402a803f0072073486d8f4300b2420c03680ef05223ebc15884970192007421c8b8b028603644e381b51fc6435427881650dc1036624b84392262322a064c1ed00aa0ac401f80391f5e073486d80ef1e8601b402c90830a86032406bc2910d0243ac2cb81431ffe40140f2822b20aa1962064c3c70a86182c301822b0bbe04ec1db8a48811311fc24b871f107212743ae86d30582205c0e7881e80ff1144781404383da01541e68039807e00e476981ed00aa0ac46bc809d0b5e04e430589a7092a125c0218253039204f480e86890262036406b84390b26401c8604043807242bc01f8ed303da01541588d79013a16bc09c860b092a125c09882511a5606fc61c880e807307b402a803f008601b424b8499007e125c0f680550562010c01c806d83c20ac41488a1f1c0e209201cc24b03c204c41468e07104a140c10b80390881018e33b821a808700fc02182511fa5017e67b8ccb07da301a021c043007e261c0f68055092e018c14880ef1e8601b402f85490a6e14fc21c82dd0d0619640f2874d1e7e086202fc04303da01540318f4300da117c801908321d6055c01f8987039203bc44c841f08f60a4415884970d121a0421c861b1d42071c13b8219019e01fc02f80e5011212841da83b0811307b402a81c9083e11fc3a8874307e211143aa86e302060ec404482bd117a06c44b94089973e02b45b3406d807e07b402a804300c603bc44c841f08f60a44158860b0c0601b42a485370cd619dc00e84c51fd60d740f1820120d204744fc8157073d01b601f860b03da0154021806301de226420f8f43056201b405380a9036e352c0f890d680db180c077806d0d0e2e6c32c90210a2e33a41d08cc480db420c301860b1e8603bc1488987092e19b421c808902b201b2044c29105622ddc26286951c0e435c0ff900680db125c21c8365056212fc83f806d096e0d1c1a0819280db13cc17d816f0562068401c8d4d042609f40dc851d064e0cb41c183d080c707b402a837f008742bc02140598522029c0548d4b00c5010e01f81ed00aa125c098808900b2047c0de81b7101e010c01e868300da10e41a2896280db125c0828682808700fc0f680550562182c335867700da105444c841f008501b614687a317be09f40ff884880b307b402a82b10192022424b8131051a00fc0f68055056201b4085850304ee071c1fc805902d5042e044803f0e1234940858d631221042e6c5898880db02240f68055092e04c4146803f130e19dc08581231132107c0364123856203cc09181c707f205aa091c6770cd6180c3058277034a2ddc84785ff20fe143471882cb0675042e01f86030c1607b402a82b1051a261c0df8509108e042c3848feb03fe048c743834906860e3a091c849101d) (q (ReplayFast.packedGroup 6 0xf2c16b80cd0396093c25686a50c7e455444c809b01be056c05581271b620504030818f017a236421182a3018902f615d87e90f7a02f20a0c0df01360a8402c88d90f7a2bbc1d08b00819b12ec16b826d0aca116422e81a7028212b40e8809b047204646fd8037019908e60e8826d04d209ac3438239037a047c11d4239838e08e4093421782523c4401685390bba14c42a284c5042e07440988b7708ea3ac42b2867708b212ba10bc5390a6204a4262802d1e42451c0e682c5049a114c33b866b0d4a09dc2b241298c0217bc228869e821f14c429c802d0db64064300826d089500b6016807482070b347ed402d8bae11d475e802d0b9e19dc758402d805a174c758406591ee03ac44c402d886e175c14a853d08ea181c30083830cda19ec74486af0ba6037c69c826b04d200b403288990206060c6cd823d05720e540878a43071d043e4d88129042e0fb4075829f01aa2f2c1898bbe820708046dd8d1105ae06840178523072101961c185d3074500b623a85d3083600b46dd8ddb1a220b5c01783910abe368454981a1104500b623a85d31a7209fc79386af1d120194251838f1b4200b40e891251c5a0682032c8d90fd2037c1d1816f11321ef404d810f16122c0c5868b01160e2bfc37483ed09ae1b8c032810287473c9c0e8439f9e22451c75881308707181c4f8437f80e201dc028834c84f705cc6d986f50eea09ea1bbc09b168d0dd602b8eac83c713242ab81e31095099e043827c83cb079413e425181da2554007423f8cee177a01fc23f04a200fc1338ac286df187c3254217842e0c4c1838bf286b712f449c4091812220fa1a3c34701fe03ec52b434795ee03f452a433b8ac6230a171c4db026d0b2e47180d50fed0aee15d8bbf17960c5c5e442bb85762f5417f8bc485770c2c15d42c396ba2d2c1808b5083ff07fc5bd85c30b8a33c215ec0fd064603fc5d242bb86022f0a15cc2b90576335c17e8cb085770c1c1808ca8857332fc650831319910ace6378be701fa2aa2154c16f0f090a8e2e88f6283a73e9404781d2853f0eec469429b923a023c3f14295891610cc3ac428d980e2b8c07c8bda85132fa455580fd18f50a0621b835484f309e45388b8902e22df213cc27914da05cc535427982ee1822137c55f0721099e128830715a909966178c4f21622a72128c23f007e0c741828ac4807f0c8418f803e847f15cc8728323061a32ea11bcc8d02e6311a119c3351d29087610e81e104b1089e4f08c76844b0abc1d24201840226a434289b88433139c7d0421797fe2fe417e8bf4842729e453d831314fd082e6348c7f06d22cfa100c9a904020c5417e8ac484032ae41848c9e83ff33e467985c719b90446088868883fb0a7479540e187b603820f9c47504f107a66bb805b1ce23f420dac2530d0d06c60da81b1125d079e21b83c50eb1077e11284fb03be17f20eeced30c5e0274288888f1f45050e1248142817b02f4682810e83a7341451841cf8f3e118a0d7c4b920ed06a66268be307da317a0d2c51b1cf90366155864d01b100e601c842e83133f6c175834c82f7016c026835082d3306c5b78c1882c3012c7f44159814e03b2094c3af07661f9a088c03d1eb21a62071c03d1da502de3d8808f101902a61598ed0812715740d2809306b60c5465640938642442a048c8410bee205203ac039113501562fd80398072219c0ff87c100aa00e4433405580aa166403a90950e3a1d3c4c68055114101d64c7811080ab01d405b899d0b32038c84a87150e3a34343a780551f9e07f202ac0e30906166484a8129050241f438a8d0d1e1613f438d86d70e2e1c2c01c8075016e015434b80a90cb60ac40498161120e077431383b70b3602440ac4161a16a16620acc6ab019e1de40f984d90d82126a054c2b70926024c1db80a88253038c2cc90950e3a1d3c0c4889881c701d445140cd83ce03b40668592815311ec12b8f391e2232147a484e51d820dd44fd40938e0202a407a82ab08f6125c14a80930c7e05644fb8f5b1c7213b47a083d913f21aac6b09017071a160c2bd8a4707a5024e14a82ab08f63ce47888ec11e92160c071861503d242e4349405580aa05840498f530dce1d4c0d740938252024c3e74161825205a403a80b7012601540e9847902f6120c790826f02c2159c3a986e71ea6450c3e8417b8252024c02a80750fa6233c23588fa825304a40b4c09300aa05a40d481cf212a1c5c3738f530f9d05a60bd8169039e015484a871d0e9e06be04981af0585073e04988be82f701d404988c102d2263c468416982d205ec0d4c09300ea23320bdc09300aa22fc85a88c682c30edc24f40938886024a050c0692059024e02a8093025201540b0828908d201d4050892a82c301540b081290127024c161875300ea1b9c7a987fc82c3125c0988161022205a603a899d016d058603a8160822301d44b940a189020a6c4d0409380ea11ac3fe40758072219c050809320a601d40888faf013a269c7e58ed30b22226430d8665039d044603a898f012601d482981a9113218dc0b4859102f625ac088847b056a0f0c4e782c1083610a438a871b127a1cf436b877d0902284404885c9088e159c1d383a3013e0b8474890831c6242cc7a8417b85821c743a7817b03fb0aec16141a9883e273c15d83ee80eb01d443f409380ea125c04981308173) (ReplayFast.packedGroup 6 0xba42498473086213b430883570b260b4c1bd8407039d04c60b580a1111603cc175833309da27e40a084931f6a04c20b5c0f31822124c7cf811d9f6a01d2079c0f30396028444583c7023a1c0c6978fd91fe104760e581cd04b203cc050888b078e04740958054823b194c12c8899056241cc0e38131091e049c09a81c1023a156c0b58aa917ce03e45d9416b87da0e645f7411d98ee320c1cc8c9281e7072c0ed80a1111607241e380f305aa074c1a740f3911614cc15881dd023e03cc7a8816b034604720eec88b0926164c1ed81d30821076e050888b03920f1c01f81d3886201d20e4c4930562008c705884f024d071e7ee8911012902860e581cd04b202820d6c0b1015e296a050c2fb03960282035c06b111500fe1aa803f1115016e02d8eac80ab015484541a784162cd41b38b3882bf118c042812682b70d44100888a80b30164445415987ea11241f9412d85220a9a087cd3b01bd036e8698086817b426406d4087817a33d40438cfc817b02f432e866319d902f667b865f19c9021e3308cea80cb11448a8403789161cba016c075025a00b403a8475084100b606280bd00ea14f401680370db63d8c2e88eb10aee15f404d806504aa151416b88d9010e19d431888991de2108c1614087817a01d429e80c5006e1b6c0168f6311b20eec03485d10136019412a85450cfe021c2568a5e810f37ec032402d817a01d429e80c501be00dc758857d0db6019412a8545005a10dc16b8087095a0664109810f17820c845e2410f86360c545e8408781361ef4587402d817a01d401b8eb10aee15f436d853d00ca09542a2867f0c6200b416b90ef1aca0f2c029cb871fe900b602980bd00ea00dc758857d0aee14f403282550a8a19fc31880c501be00b423a86a31b861b6c0b780870796279a043c5bf01363bc415d87bd15fe2c2c5838afb160224fc26685a111b5014e05e80750a7a01940c08254806f02f403a853d00ca09540c085bf017a01d4032867b0a7a031406f866f0c02181c12a854502de00b40438f4f098a177c0d383c9079637ec0c6809b05ae056401b811f1ea2014c76c805911b1021e2df80bd00ea00b4032866f08ea19ec29e80c501be180430382550a8a05bc347865b097e14742478fb5095e026c1e582d7021e057c0438073000a0d8c231840702b606b40d9c5d1111906b657f8b0515ee2c1c5868afb062e39ba0adc09b02b63d8c2e88b6082b703ec1518b17163a162458f40878d2e16fc03a8475091e12fc34788ff0bd2026c28e84f301be05bc0ac811f0242101c0e5846306c600140438f3704fa1a7402988d900d2056c54a81c9156e2b545308ad915ae0db413d415b80d2026c0ad8aa115c229c453181ad0675056e72d8abb14ba2af42e881e280a7014c0ad81b280a7026c3de8aff16162c1c57d8aef00a62c220adc1c706460c645e2415981be05640ad81b3057a071e53f831714f106ce5ea8a7d06362f0a0adc09b00d2056c0e48adb14c22a24111810482b703ec5458a850b122a3a0acc09b01be23643de8147868e2c12087c2f30012002c39b40c5825601d2032c0750256019403a85dd095a01940a0810f04e616fc05e80750a7a037c1e4809b079611d40168d850d121a1c30382d7028e34e40e5826b00ee3b7c01b84a7018a18c40d38f511709031603b80df1de21464062815a828f176c0324141825a01d2087c0650bba043c03285bf017a01d429e84ad091e0f2c1e48475005a1a1c6c286890c76181c7a784c505ae34e413681d10aca11741d481590342051c001870d05ea05020acc16f01be026c7708c21031e031415d87bd15fe2c2c5838afb15de2cfc029c4d300a5031606f809b11b20a8c0628b35062e2cf2087c065017a01d423a848f0796043c61085db1a7209a41ca8126821f019405e80750a7a037c256847503ba0f2404d83cb0bba1a1c2cb8ef105ae016446c87bd15f9019603a84751d7a043c0d980bd00ea10dc0ac8545052a226429e812b01be074c1ca806511b2071c0758be917ca0c4c5f541c790be03543ec406597622edc5d08bb5062601920acc10f00ea14f40ac843700ee04ac0d981c703a7037c0ad88d900d217e20e3c1590bb201d4016823f1d61043e0168581021e177a0d9c075086e00b416b90e320b23ac20acc83500e904a60b181d0817b02f42bb85811f1201d40968129049e074409480bd084e093c78b80750b0204ac04d80df055a123c23a857d0aee169c01685db095e10dc4fb8dfb21c600dc0ac8231037a049a0acc26d055a17b40ac81c6825301d405e85810256109c156812d0afa15dc2d386870d02106c21b84330be218047a7812902ba429c12081db01ca1f0410b81d301aa267c0d981f483a7237c14181d310c5085e46b82871236074c48e4129a1c61a043438f170251056e04d8afd14ee2edc5d8831b0f7904a603b809b01be04a42b58afd14ee01a43de41298136019c154899114b61e5c4c187bc817b3c4401680bd227a043c2ef83c9026102f605e80cd1a7102f605e8129073e181c26285a7005a085c2ef8f110136109c135826904da0a3c06f813102b6093c7ca81d102c6071c2f683cb05ae37ec01b815882b713142d38fc7047a05740e840bd817a033623a8074817b3c447908131005a34e4136856508b209fc134826b1e42069c25d82170bbe0eac78884270b7e))) (q (ReplayFast.packedGroup 6 0x77464f448f891e329a239c4730926125e15d8cca892b319413a8c608927093411f8ce488e7328c239849184ea32ca247c23f197512361ed82750576326a0d0c13d07760682245c4311a41121e1d783b9129512160d081cb1a8104e626f81390d050db61b6894a87b70f6c6528c9d04da32b21edc3db1972093466843db847a0a54661407587b601d21e1c3c300e902a60548074890734f403a42ff85fe01d218dc31b00e90c2e185807486470c8c03a42fd85fa01d2071c0e300e912063d9807486a30d4403a447f944e01d20e4c1c900e911f64da807488f734fc03a44799bf201d223bc62900e901960328074806f00dc03a41e783ce01d223ac75900e903de07b807488e7289403a446f946a01d2236c82f00e911ae517807488d31ca403a4211842201d2233c62500e9117e418807488bb452403a445791ba01d2228cfb700e9112e6d780748893370403a44478f1601d2222c48b00e910ce2198074886f10dc03a4443891a01d21e4c3c900e90f161e28074888312bc03a443f895601d221dc4a900e910e62538074886b11dc03a443188e601d21fcc3f900e910be03a89c90ab2119a216c4a500e909be03a851508e63dbc13784c4885701d423985091c1a128c2db4429930218ac48b40b98172118a213c6f708464124548442381fe03f45d3442180a23ab21f7c3ef00e90d4e256807480b30d4c02c441f9b3a40da20ec82b0df62662208c075007e0eac1a8440d97e20f9463c412f825e01d2204c5530776152a201c633213d01060208df487b70f6c3d941cd839a20f21fcc31707ea289415e8ce487eb08ec1618cb2862f0c5c56e43f3851e09ac0ee8ab287e3154c1dd8d2886af099c1ab43ef895a056a1f4cdf11c7907ae15a81ea87b300b468143d781f22c6a1eacc8f18d6093463c43d3995e322c662824d033e33921e8ce150b15029e0538fee878f121c0fe4319863232bc1e38adc80af015c0ad420b82b606848898ec6839f082c0e743cd83a20ac437c81b7024d0f2e348849508c50f0e2398e6c815314242a9854f0e1204e405442b985420ae44a5425198c631b40ce825086af0d5c65543bb8786066c1dd8c8484a3094455543c38786066c2a084e1079631ac1618ab08797066c2a08997095a322a18cc31904ee0b0c65143c784a233121e1c53f0b390c26282830887830f046528ab504ee326a1e0c3c10586094465c43c1958208fc56543bd880a3bc2054c9cd015238ca1ddc54105510ede14f8ae68487187c12143b58722342a10ec21d04b50ece1d38ab1190a09cc11c8c791c36323a1d8d0e115350eb61d883ad053e0a5455643b198c62aac15e8c7c875b2a9c11c8c66874f2ac4635829f19090e961c890c880c719f4031426784ce08f41398abe84cf2b2414f8ca28417099c23141c5838a037c5b68bba834f092410d412b841604ac0d343a38492163a1c9c32705b10e4614187c081ab03543e0438399ca08e4669437f86fe32bc669829f15b90dfe1bf8cab051e2afa1bfc1dd05862b4a06dcd5101b60bd21bdc069020d0d9e63e8c63049a31b21a8c31506a209dc13d8ce486af2b4c1288cc086ab179485243519592330466584ad047633120f2c29703c905560f0858702aa0eb4846806f1c82343a191c4371f690c8619a833315250c7e1cc839b17210c761e580748503133400d82d081c7038c140431b8562123c8064319957e08fc564431795c60aec55f431595ba2b8c13a8ac886270c4c5ae8b53047e2d32189c313169609345a8431384ea0aec5a4431187d207ca187c0511c5d0b6e01482db097239d2186c76b05cd0c2e03287b2817b045c05e4309808a088c3b0430780060b72113c3e5044d0c16141902285fb0f2c17e430386fe024a180c86b1f7e024a17fc4370c510bf6218878885170a2c3e042fb87ce2c62173c2fb0a510b4617d82d0859f0bec167403985f600e2166c2fb05cd0b1617d84b085870c6444542bd8636222a15dc31711150ae61dd888a85530ecc44542a7885a222a150c3c111150a7e18a888a852b0c4c445428f863e222a13ec423111509ee187888a84ef0c3444542758616222a139c309111509b6183888a84d70c1444542518606222a126c301111508fe17f888a847b0bf4445423b8646222a11cc321111508de18e888a8463148444542178726225a109c2ad04a1053e183814e837344cc0dc4201819a11ba0fac409100107ce0f9807483d709d403a41e38a7a01d2060c16f0181053e0b9814e83bb0c4444541db8e7234e20e7c46d08c507362ca884280d301a444541c98a3601744eb41ada12606b45378af2838f08dc60e41a39e920bd20b5c425020d04d65fe813501f603fc5434135979e2e8c07e8a7a8127024c1ab888a826310944a4412b86d64052087cf11021d035606a886681e7109449340a19cba41840934007800e01562478074800f04c407983890142222c1e382b1000e01d40959125038e3d1c23e8126800f04c40a080f3071215fc2c080a111160f1c003843b056204ac89281c705f2049c23e85d902b5001e15884c10a660154869812b224a071c09381cb1d9a38bc0de81b7026a36e412c821b000e2a4c14b81eb0122283413e40559f5e422402a40f381e604c4050888b078e0ac403a848f018a071c09383750b6a177a098c1cb0142222c07982eb078e38bc0b5813100ea) (q (ReplayFast.packedGroup 6 0xc742d585df1ece07ee02a8322826b150c0168123063a024c1a68fdb00a210842ef87671ece0c8c22c8446810700d42a18123063a020c4888055023a04d4108912b03960c0a09ac597026a28b2041c54302460c740418d73182a00fc0e58e0a836b072c12a408382460c74032879305d208442a18f9b02820ac40e5825506c2081c029c1fb1c0d00d62a1802d02460c740298211010613ac0a08035026a11f40da861721523dcc2ef41b5824606d40e84035863a048c0418053042213ac0a380370069051e3868146826b24440a34035805a22640918543063a014c04182a5007e350410884eb06020b543088ff5006600d417884c1026a099430b81b5075e20b2180c123063a014c108808309d6051a152c21109d60c740918029028f112c24c4083863a048c0418141028d014e0418123063a0504029814793ce0742029c0530c76150c18e81470976139c395414780a611f418e83bd0a86050421a802d0246359416f803f0c2200cc6b9833b068e051a029c54302460c742cb8a2d00aa04746b2805305bd020e091831d093210d4218809b0282074409185430d0e0c742188c911ae610d40a0846f089e1154041830100a227641958d41005a05bc19d8b39005a050419d85bf054a174c579839d16810cee14d85d106750a9609582a505360cee19d8217205e253a152cb3d165e2c9459a84fb0549020e0a08123063a150c648846f0d0e35cc180805113b20cac016865b0b7e3994073807d015604940b78f83010607940f6843707ae2edc162876d0e4a1bcc2488af91b562ea2248cd97212110de63e8c2f058a365c2678bdc87af09e4162876d0e4a0f5c07d872117c90f5e59d8dab18c909e664380fb17d5051e0a383d714c1099613c8c1304ca0f9c05880af14ad10ce1418285100910a6343863d02050eee1dd8cc4880700a478043e98776331424b8ca28777124c2488cae871b11f47df846e862304dc6ac82e685e30bc456880af016629ca178ca67161a03fc5af42cb8622120a15cc0cd07790a4627b85271b3a0112126c35319b108ce02a812682470d4c031867d086e10cc09184a90466336456982bd05e232aa119c23305e2065a119c29f052a2b8a0cbcabf047232ca091c35300c619f421b8dfb04f5018e1a98063086610dc119913b08520d5c11982b9085210dc219804d072a01dc71682ad03160eec29b847b080627d2031c433086e08cc89d86710852093444c80770a8a018c68484a5093a048c06282ca80c708cc126843700ee14dc1dd81970cee0ae4218842900c6401488e83e905223f8c262835d022e0e32126c433086e08cc89d842906ad08ce2148437075a10cc11984370852093215cc43706a60ae42198429227608cc1d644a9886608ca253cc01052a301a252cbe917ce08f45f242b9886e10a41a98357094a0d4c21b80770a8a0ae464244a5886e10a41a9824c893b2ed45d8823d176510a624e843706a610a4250cc85191e09b463c449d896637fc435811f086e43e401784b306a606b224dc3dd070d10a6219843705e1100624d8bfa85970a8416542ef86ba0d7c26282ef001d0ef622281d30881093612683bd047a0a54665424d9956093466c43b384b20eca13dc27b094210041398ae284f73364660827b15a5100613684a0876f01dc1d94367876e0d9a1deccab194609b4659424d849a33021dbc3b7047a0a5463843b798ce09b46304373819a250a1b7c36f08510c1e34889c908c63d545ba8a4505a6112200cc22300320c1c5638acf04da2b7a183c307047209cc663430799aa09ec65e422386a600645738ccd04ee339a00cc01915ce0c1c1618222860f0edc66d422386a6339a00cc49d003210041838d49196a12941118ebb13a1088e6a48c590446309c6e28c0519f6011437e86f305e211141fb80f9070e3aec5ec8b63186e3b2400984c7097204dc17a81ed1021088e6a48c590862338c1478cd506e60ef467d82231db222641f38c04844714142228463080e301411180450dfe1d8c07c894117b23a9c67744a5834632d224ec9ed1969100651e8a1709c21e8a183c01915762b7c0d1c4e1060e354200cc0691576266c00c8ad7046e2b3c2008ae51d4e2a04503843106e60ef467d81a3088a118c20380fb1519100600c8ad7046e2b3c4cd840119f60b661de851705ea000c16c43bd88620dcc1de440180322b5c11b8acf1336147c4f6843106e6352455181a307be111475d846313a2101c1798a8c8347226476c83e7151900664f682f11d762a5c2678401151a0ffc67d83f7086611141ef899b0a3e0e1c5328d4900322a8c4e880450dfa1bcc09b81ed05e62b946fb81a285e7197424e42f185e60bc425c8306872700a41c944a1999608e4564449f84b62a6c12c43b184b60ec412c426b84d6334c56e8273198909ae135828f04ee3302135cac904d62b4a24ec5e106110fd62848408862f0c5c1fa8ce5057a32ba24dcbf7047a300224ac061213a08e4146410f819a043a107c495041d12366b782d70ed20b6425c8f99007d0f6e24683da8933015422043f388620e3422c844087830f041f983c109322adc11e8ac289330f04139829f1939125624a8c87047e319a24ac2e1049a1252107c20f18e1055e262822b02ad083e63082bb18dd04e62a9820f02723092247cbbd01f62fc2246c48f046e1232247c48f04d6) (ReplayFast.packedGroup 6 0x5040f28df307620eda0e7c16f03ea44ec22281ce83eb3aec0b781c51a9226f20f2cef11b8a111422041cf9c3606843c741c580a239da0e1ce2f0125069e153837a8343048c08e418b869e0f020bfc1d30615032626780c882d30384240416788621e7c17c84c500160d748224165873e120c1aa415f87e20fd47e8414b8a1a1022080c243120618ac4b040db8cb6014477080da816b051c25d8e33006a16f201ec05508ed006e00d8431084a0f7c09583e107ce0f940758055028203146f880b502020acc1138a03004a38d47c1911702de0034231803d069a31c41bc8c730b8e0b141c3876d0ed62cdc37985bb1b6637340b48fc3188500f601e818b04262422080cdf11a8a102c0dd82410fb223bc20b890c816b37c46418d4518d9006e21283df025604041f383e501d603146f880bb01be07b40a5828918da2ce471a88590f1a05bc6318c7d0036133414087230e5a16ec3658dcd026e02d4622414b818a02ec6f8814107be04f459b8d45168904f614d813d011e0efc3fc802d0fed04f64a687eb11fa0a0c7e583c712a104062128be9018a033c05d80df162a04f43f580b3020225340f1894e827b0da41b58be504322fb2095ca4b025600a409c82dd10b2399c688841509663a4438086890aa904e613e8898825704ac15d823f027203ec13c8bdf17cd04e6095823f057631e40288e3d17be2eda095cbe501f62ec471e80511d3a083a085c3cf012f0c7403480c507920c742ee85db0216025c6fd835302be1da409c839f090604f40958312827b3d2473a413982be0c741e48097027a3b8402880db0272340c59d413d827a052a0afc31d07921a1c3448ee1027a100c0a5c31d0775042e1a9831d0bba0f240858316827b0c741e480770ed204e42a2847282730a9c44f412b863a01dc1e4812a826b0a6c1d2821682570f6415383d2821727b418a4103891a024a07bd13b0631039e091816f00ee039c721814a81cf048c0b783f9024619e409c8e6306310376091845c816b05fc61740a39ece3dcc32740918b1e024464b40a1873a2e32041c39907422e3a01acfe51a5e020c01a81d308863ebc34880c51da60ad405081270876039c38680dd1e32057c055804b10d5028608f8ed303ea00d421d83cb063a05047d781d11b62177c0e981bb0146020c2d485a5016a0d8c7ee90df04160d0405040b5806a028c0418449068202d2071ca49015e02c453440b5863a06b2051c03503a60c740a085df08863ebc34881d1018a449404d8ed303762e0c6aa8e91012a07d42454083806a074c18e81410bbe16a42d28faf08861a4404180c51da606ec0e8809b0332444c0ad85eb070d020e01a81411f5e00b4041825908a208d415781d30886049c21d80e71e320c1a041c0c5063a066401a81d3113205042ef85a51f5e02d4041844905a62914071811f0f8221fc43a88a110aa0a6423880a31a3629d40598b9881c71f0443a80eb10fe228414c84711a3630040598a90816b00d40e9831d0bbe16a42d2839f1da606ec6ee815a81070c7401a81d30282177c2d485a508863ebc3488083055e1144124822d052e3b1478c843b039d020e0cc81d3088600b418e843b1da606ec7f0815b1b323ae416f4035863a05042218faf005a110421a8ed3056a00d46c38c95010609644f381991b4600fc6b98426810705047d781d1063a05042218441056a177c7d78035192a361c03283a91da619042d2845b086a11a422f802d0106437404d80a182562232041c443088210d404d861b056a119422f8691014207940e28e211d2206b40728d7300c2020c05a87dd020a2d0a05ac81d0fad020e8868082814304f428781a0806b0c740a0844308823b4c21a846508d2117c2ef85a9005a040c44c8ff51fb606ec2258ec7007e3f840308e6b1fae39a40388213001a03740d387e5006a020e04d81b3166e08541cd8b38806b322c21287f8805b0c740918543005a110c23489a701ee11b47e58ff5020600d410885df0d661ad407180a1033211ba01acff50f0e3f6a016c035063a048c03282ad1eb600b42378211049e08d405a402d82460c7401a8055023a01947ad8543005a092c214402d8216150c0918035005a208412780828217150c091831d006a015408e80651eb612e408140b58a86048c18e8055024e05940e14083863a048c0328543005a01541568f5b0882020c7fa8c15098218f4205821102ce185a041c44b060500d62a18123063a020c08580350126109c18e83bd086a115422280df1b460e3408c814104a60f3201ac10b08fa00d418e812301060ef421a809b06160bac2328543005a02d40a081cb1c6a0ac482f81c10bbe159c09a8b1d16ba03ec58341b580721d2416840b5863a048c0168543006a020c085847d077a119421a80370c760c2c17580b4822b07e406f40b580c2026c0a081cb13b2276c71a82b120be027c0e085df0ace04d405a81fb0daa06d4373879b022a1ed4145869a83f72be459480fb162106d604d8173026a2bec59880fb162504d614d85d10ade0e2c4a7410b83f6150c091831d006a04d45168597005a3fdc2d5810a826b150c091831d04221a1c09a84eb040e3fd4225844108b244ac103821109d6048c2a1868704ca180c0da42a5854a0bc43bb8b5085e30f8c17d42a5963e2d7c1f28b54836b05040da42659ebe055a103c543005a)))) (q (q (ReplayFast.packedGroup 6 0x2cc590802f0cad004e0629116800b2a4406c832d1522300c07f8ba715220d4c601823b0062303c1928bf7078a0034590801313d6292c21c843f000a00ec02e8be309f608a460685e5010a10147618462810b04b4042809880bb00c4607805d0a49003607380ad17c600341968d48801b039c5488c0304760f1400640e78266045c28f809318062a446008239027e01fc1c48df101be35146048ead149e303c2e385df0cc2039c4bc413f9522376409dc0b116e104ce5488c010472074c099840b17c504ce6008239064e2fdc00b81d3005600ec28f89eb09f610ec21681171be602ec88b836508c6191c756818503fd02b654880ad01b308ec05ec353180502b6548817509f60f14196832518062fdc00b8229181a292c10680bc80630cc419683c5084e00c40068b20807705dc0ba8be117e22f8c02e817c80630cb41988325065e301c2138a91015a00ec0bb817517c22fc45f1803102f900ee1968c03065e301c21c8331064a2fdc21384f70c362a4400b8229181a00ec5f1840b15e2104c5258005041a038201dca91002e133427b8c030cc240dc3b6876b0b761bcc1148c0d084e00ec0a88221149615847c7820d04aa06345f040ad82c202660568b70800b02641978c07064a2fdc1988a91078a300c21189eb000a000c015803116422f84096813301b2303a099c4051a8904b604b8d7b1e76302c60485c106d903660bb84cd002e13dc330903701970bdc3b640999806026442c8bf705762f7c603409998062a44161823b17ee301c007c099084d003608b80ba801704b4005800f001a032c04b826a8197002c01e407f878a032a005c00f001a01fc1f78353028205bc765812900aa0b4c0e9816f027e03640df87a704de04cc005849a81b3062409f807f0246003c0b785df01b2096409d413f80fe003c4de412980fe003c006827a81b305040948f5e80ff05040b7812d01b2037422280970246003409f8e192212142c2ec807f076e106407a8258827f04b40b780d9001a003c097c09706ad04b60a0818881b3025c19f80d8801f05bc00780ef82820742073c42512d10376091843c81b300b4299853b027d003e0b780c7086201dc1de80d902de01dc06380550562003c0a0831b024e013472e8e0b17560b541c780dd03123d7c0b189c281bb0d2c1f9400f80aa05bc03b800f02de012c5d581bd138603660b780d9007a01da06cc2c7024605bc12c80dd02c6036206ec12304b609640f082ab00ee074c1a080c703b23ebc7af864f10520e3a06cc16f01b2048c0b78259097e12e4522825b00ee074c44c83410696031c0068023071e07642e9811b0a3a186c06e88a31f7221fa06ec123115a25bc794892681b3048c12c842d055640d2065c4310779031e1e28076801f0d2c23b400d81b20034193803c801b0364073800d01ba003c0638321058e0622063c44708b211da007c3c508620ef4205400d81ce03641e2800d06520ccc1f9400d81ce036409682d3001e0ba428d800c801f10c4262835d03ed003606c802d028205bc09681c501ba2a4c12c82d301ce0b541e28431001a404473681670a2e0ab4076849e801b0364016814102de04b40e280dd01de0b4c073832708ce183c16a8f5f0a2e0bb4007800d07ba032a007c16f152603bc00780c70197015413140c784b2032c06385ed043904b606c80e701ba112487d89bd088e116419a847681cf05bc18780d9035e04bc09683c502de0744073809305a60e2411585de81cf05bc09781d101b206bc01a802d025a03741e2832703a6102c54980ef04b2096c15581e1023605ec807822b0bbe0784218837d1ebe145c2d68d9f01cd05ee205860f21a60d6c17c817b048906be097818982de0762097c16f061e036409680dd025e074c20589b2825f037406c847703922122096c0d9078a10c45ef8329066604bc096413f88621314207854c825f04bc1de8764825b0364194850d078a10c40b7812d098a128c2bc81d8825b0ccc19483c509ba1172077c13f083903760b78ecb01b9039e02a846281bb05bc06c81cf01ba0f1407782ed01ce2eac04940e782de12e417482ed03123e2c223835f0a260f1407384311ec2431c09681410246111c22c8567097205bc12c8225035e046c44c87c1221a21fc45190c902a622aa0d7c1f3035d0626766844881df05bc06c83c501ce073c06e84c509d211240c481d305f2070c2748449078a05ec0e9812302de431c892812f04b203bc1ad803503b1070e06c816f078a073c07384c509d211240c481d305f205bc892812f03a106260c481c281cf10c407341cf878a10c4286832909c61314073c35d09463e2c23d40dd81b2037419a81d3081630e206ec16f0b660f140b7809305a60b547668f1d202211da06cc0dd03ea03646a4816f186230e206cc2c703ea03740e7816f186203640f28353075903660b781f5186203740e780d902460c5a06cc16f03ea30c406e81cf01b210f418b40d982de096407a81f502de096c12c8c3101ba073c6a481f901ce075c06c89ef0ccd07e60b782591a923714156849e83eb03746a4816f00ee26f20f2c16f00ee073c06e831683af0aac24f40e78126025c0b781d681bb073c0b7913b0a1a11140f284e301ba025c204809701cd07962a881a10a9d03760e78d510006002c89d8e631a9210c40b78f8708f20e3c06e82ef09be) (q (ReplayFast.packedGroup 6 0x2afc28f827b024610f475d83df07fe2bb46a482f5137a2a946fb82f315d5004e00282bd047232ac6e28ce100263e4c66f401384720af46558ebb185e05dc091843d07be35241798c52801f002428f827b0006001425c800f057a08e46558ec90929003e28f827b0a2e146c28984c1003a2b4c5748aa515da0a542e28abf001e2bac265865d052204a46ab89bc801f12e426081231e92183c21e82d7019a120c1bc83fa80130024571800f00122b8c001812315a6004c1338dff1c32066c43540138006048c0048ae308122b4c10f8a75073a1754574400f95a614242868a988013000c0048cd9001e37fc84e400f80060d5c6e28ce11a92314c6a88cab002e0014035909d008a0e9c40886fd032a07b437982e3185d00260018009001e048c1ab814b0a1a0a7c10f8b95073a175465b400f84e600140018dff02461cd407c8bcd0336386a004c29f032e0024362849480130a7c0cb80030246001421e827b003a11141ff83f71d7633dc1318c3b1a92002400c400380060036135837f001a003c0098cd9051e2b8a009c23b046e2b4a007c26b06fe00341c18adc801b44ec2228441086235ba004cc5b09aa0982001c003062e025c00e8005084e3a9c019800904fa0a9c07e889915c60c54575844505b23db42658aed0cfe104c111839f09ee17844b4896f01c215a40f685fc801301a456e400380060b840078318800700140098009001a000c6a94013998a44ec1ef80970296196c56e8005149601ac339867919da33ac2f08d490612315a006c09721f20c640a580f7088a109c52586730026104a004c0fd159100160068c01012e00141e28009180e007c5fd8d5302962f7c00181231522300c16190f917ed007e0068c01000a0f1400f8a9104ee02f200fc009180e003460080050132031a004c00d180202f40068c01000a0f1415d827504762fdc5fd8859152100160068c010046301c02e805718060014548833d06622fdc5fd84cd09f200245f08021003e30343318229036a05cc1f18bf117c61c4c607401f801a300402e800515220cf45fb800917c200840118c0706622fec27c84cd00ae300c00f8ba70e421c945f8876d00b236340da817307be0f8c5f18dcb181d01660028a910046301c02b8c03001a300402e833d17ee2fc439087231b260cc45fd84f9084a19841668c0f00921c4c5f1401f80122f8402e800d18020014548833117f60cf45fb80571806008c603802500b205145f18173003e109444c8bf1041a05a202cc005152206645f8401f804213e42668d8d0eda1c941684009800a2a440048c0d00f22fc2004c0051522009c0118c0700ba0034600833117f613e419e8bf7099a015c60189eb0cc601645d3801f1cb606d40b783df07c610e421f8071122a418460780091e322dc423183a11af6302a02cc0051522063c0118057001a300402e800515220cc448a819304122fc2002c05700c2109c0118c07001a3004030800517f6015c02c8c03012e3efc606808517c205dc3ad8a4b0ed616ec2b081d9030207543c18be2810b015c0118c07001a3004030800508ae016202ec00d180202f40118c07057609d411d8bf717f60b6c5484023801a300404b802306920f3a02bc00d06a63002011c00d1802025c1e783451496066c2b081d8801b015c243802317ee0174006832917f60e642ea8c0a801b0eac0118bf700ba00c402b800d17f600fc1cc839b18162dc46b284b9038202d2006cc0700ba008c5fb832b152200c4213800d01662c8202ec05700462fdc02e8c07047209b411b8a9117f60e4c601405d80ae008c5fb8ea313da2a441398bfa80af008c5fb805700ba02145fd82731522052404cc19f17e1021602e80570046068c5fb405d80ae008c5fb8c07047209b45488e9b17f5015e0118bf7006200f2011c05700460b241d5829f08022f7c5484057804601741998bfb0732302c02b82c907560e6c5b880678baa0704215405d80ba2a4402b807f00460b241d5818b0b6a04ea02ec05700460d2c01e4057890e019c011805d00ae012c1a583ab00ca0cdc2408c03005a151c7178b2106d204c44a6405d80ce07740428c0280af2dc419b839b17f5008e603805701322dc40578b21004616fc2e38c090b8a01746054099980e015c03380ad034a2f8c27d8051090e02642df8b2113b22e040b98be0815b015c0338c0717f613e424385bf00460e641cd8b2118162dc45c0816f0382399202bc3ab094e301c164805716420e3c23d80b3015e11641af8a9116e211dc7288335009602ac5f08bfb037a053c5f140578772008a015c02b225a025201dc04b00ad008e1d584a7180e0b24011836500fe02b4548815b002e02c45b88375181613d4323840b007502b61d584a7004600f41d584a7066a2fec1cc839b18162dc40258b8280470eac253806700460cd45fd839b0159008e03380230756129c164834d00a239a45f840ad96e202660628da880cf2a440598b2101622dc46ec842701662c840588b711d6e2f8426d8dd9174e005c14f812303a6121c033803502820ebc44c82cf0e5a1b2c09b81ef129a2544864891c810b0eac042839317ee129c6e48bf0810b0eac5fd840104da3a8c603405d87a2026a01dc17517c500c61a08a91064e0ce4600833f0062351c05980b116422dc40628db880630d041938bfb067230041cd8b711522) (ReplayFast.packedGroup 6 0x504003800f00fe2264077802d004e03147d787c1221a21fc45190c9113d001e06281b3012e002401780ef000e003c016825b04b20aac0f080270052031404d8b6716ca2d6c596839d075e2bd441681bd02e62cca017c59101de001c007802d04b20aac062809b1f5e070438082331132039402d80f1005e106c01e810700c2013201ec6df0dc600fc686871902260b044954029812e080c40c8e0721fe3792013c0ef001e00b400382590556096c3478483023607cc1498577089a0d8c17281b700aa0bf4066868f1cae08ca003c02700c203bc0078043005a031404b8c85218a02c404d8007172607840de86b0804f009c558805501de03148398097190a2d1c05780b7172604740e080290095009e55880ef00120ac404b803d0bbe070429682331c16009c4e1403d801e015406289151f060024021802d012e3b5c2e9821b008230cc0e38399008a00a401e84751bbd011660c8c7102e6310a020c0ef0562025c02781bd0466006c020840a8087031406f80d51779010600781d301ea34dc017403f8dc61c641608882805f002400780971aba00fa004c009008216d4222800f066614ec299802d01de025c220811f08a62bc401782590c8a17640ab402f801e0024199802f0083003c0048333018a00f404d800f00120cdc02640098baa0022017c0c5023e010a004c02f018a010408f80090087005c6f78a4a801300bc04b8041023e003c0bf88990086031401e80ef056214ec299879f005a025c0db8115084e002421283af12990106007802f01de0ac401681ab012e371c19f811f036e06f42ec8041008a07b402582591032088402b8059073230b46268051159101665698c5319b630bc26a80d680af2ba462e8c3f00a3016406b404b98f21ab46424045801e00b412d80c1012101060078dc70a6600b4165810f04b621aa017c5d5005e003c299802d012e0b2c12d801a805f03bc01780971b8e4214007802d0baa012c11085d9067e0ac411981ab006e0644020805100ae07b402c80d70089016626d84d51969015e007802d04b60242028c09702e201160228d6d003500be0178149012e03bc15882331d0e0fcc02a8475001e00b40628faf0baa012c380889900a210940798d0312e210cc1e383e316ad014604b8642805f025c07782b10466062c0178d6d01de0ac411980c5018617d2017c5d5012e062c07782b10466003c01680a7009603b40178036809b025c01b404b812e096400d404590663132020cc29185d00de01b80e3149202cc53a4039812e177a01bc0e315e900a619a8076803f002c0918d6f140e1a2200ed02f1145003e03b8097001a000c09180dd01ea0eca004c00919a5002e091800b003a007c01f83db005201cc026800e804b269c09c401f8246002c00e801f00470fa4010c9df0005007e1d5801d0016048c1a8401d803a3b64001401d803e066400e401f80ee00760058123003e008422284310882007400183f9080e3aca010c3cf0205002e3398021033602a47e88c2b00460f3c0058e37015201a40e68ae88047048c71b800c804338dc00fc123012e0032008cd930b76141c008401b803631b40418c8080370c7c0508c748033133c188401180220542004c0010c8628e40008cc5000600241a18caf0616001444c83ed07d6015406284770882121c6d48465006a2d841cb836912a1004607582cc80130024000804b00063054734801b0006000460a8009009639a464540098002190c00280010616000c1a680190022006c44c83e5189a13ec07d80eb084a2f3427780a5099e05cc004401b8616103444c401980022e741cd8cca802300040c380028003000464580030002001419880170026006c44c40018026000c1988051000a000407d80111c6a38bc5e98b0f058e2264075842507ce0154062847702790046001832b0662279a000c00306560cc44f38003066e33941958caf0662334c0098051000a38d41818bab1c5e2f5c0088c3516c202fc6d58723113203a4000807b17360dd40d28ce90a02315a009c003066201441958337000a01fc01b80191c6a0c0c5d58e2f0026004400b8713004203ec6698caf186a2d8400f8c5680432f4c5e38bad161e2ebc00fc48706d213ec0b985bf0c8d0066001806f0032322c0288e68803300140018331066e0cac028807f077a10d403780210032033407d8663004a007c05d8023057d00963f58109129d008e0378e688033000c0378051066e0064010ce69191d00660b7800306620ef421a803700fe0f7c028832b0032334c65784870b7e0b143b687251b56026c5b040198032000a00fce69091d0066037816f003239a46354019899a006481b82c509f616fc2438c850e26314a00cc76f0e9600e2004c41f1b99000e0018dfb0011004e51f8bda8013004c00780090006006401288f107a900660078353002f123c6454013801e0d4c0018077033e04ac645400f800601dc007819f001232145ef8c79047a31aa007c00300ee003c0cc8c84801f00240018077001e0a540cc8c6a801f000c03b8199191d002600180770332000c42c800909661282004c0030ed2000c0148073009e01dc0b78e6710b20d4c7b483810012115c0078ce7198a2e6c62b8ce516c230d427c8db30de216ec020400f800637ec09540098966000e001835300060014004851f04f6003c0098ad3052a))) (q (q (ReplayFast.packedGroup 6 0xf0c0768f5110ea2264212862302f20562004c007019e3a44004809f21361b42009c003054208c41268ce4802311fc569400b86a62d6a003c65b0007050443f889f000e002c00180c50029000e01283650022000c00940118506006c14e84890f9a054c0fe89750b3e13442f086a08017227c00380110056008c005847105821c5c3cd8d130be200a2011c2851a16031401287fc8023227c0628007004a000c1da88ae800f227c00180c5006601041da8007129e22bc7e58879004e1f02003c0c500820ed41c880110046085c4d3809d1f963b4c44c8591020a186c14c894713d21c5438d870f0efa17242e587c10ada15a4003897480471f047d386e7112e1c5c7e589d310e500461ac85d106e1001e07581df1ead000e00180c503c6048c04d80df000e0a8c0088b6101fe2d1c0cc8a68800f026c0d98b0e8007078c06281230046000c005800701be3a742fa4027853205b2012cfcb134e048c235800300d20e540128adc80130d4c1e280310011001e0058123000e35dc01640018002009a01ac001029500ce0008486806300040af402f80aa10ba015c05505fd008e02a81e680430004372401f8002161200ec0551b31006e000896c8033000444e401580021fda009c001114d004615b803e80130024003400d80020752004c1e90005001e0118410800701540184001807a03140008141000600d442a887f003a2282000c1410006002417e8899000e00041bb4007800600d400640018012025c000811f0136001c0cc8036801f01545194009800600bc01a801f0db6046c760805c800b0ab411940018002000c0048341064e004c01e800f000a000c04b8ad31592007c01a839900222ba2002c01f0026000c01a800f00020024193803d012e00140258011a1523bca002c0550036001407c801f0026000c01a800f06b600640008009068200f421d802f000e0634124822f045a0084008828d14820052010c05508762eb410280158066046405c846105bd0046003816f0b7e00540658046801f0014000800300120d041938013113200bc003816f0b7e017c007801b07da32640c0818d03523104008876b008d006e00280f9003200040018009064e001c5e68c790492031406f40198002000c0048341064e004c0a08899007a00bc01a801f012e194c0dc800500be003c07c801903620fb40628cc103e202cc18240198282000c003816f003e16fc6678c9909f2063412b8c4103da005400c400980aa00f40008003000e00240108449008a174c1af8039024e00ac0cc8335003500e6001802f012e00ec055402b8042025c09280368043002401e8003005e00d4003802106ba020403685bd0a26013406280948043015400480010876025c23c802b0bce031401e80208057002404b84790b0215fc01e8001003e183c0628021a24a00ac03e80550ba60504001802f003e001c093827104d20ab47c88257070a006c19a805080130024062809a80130014004801311320004001802f000e05bc04b85bf0042060c0cc8335007231246478c8518d6184c63c4021818a000c017809702b603ac01a800702de16fc0108b4f16ca010c26682e7007a001c27984fb0596016406f818115f603e452c4043807a001c0b7876d0ed61bcc2dd8dcd00b206040c68a59164603e40218b7915f501660038a5b165e03e46a0815d15fa0b2c06f4039800600bc003816f0b7e060c0cc8335165e2cf459a8b15166e141c266801106190026009803d000600bc01a801f0012028c02c90a900710026062800880b3000c0178035003e028c77980388013000c01a801311320084017800702de16fc0048059000a2dac5a78b65099a0a445998181168d0166001803511320084001802f003e001c5b58b650cba2d1c1d18b688013000c01a8013113200840018035003e025c5b58b4f16b605341b786190011000602a8013000600bc01a801f012e11dc2208899086a016402d86530042026c15280630002024a031c055012e000c23a802f003e4374031405b80aa016404b8441086a004c23a8899000611dc0178035003e008404d82ad0466016c01c80a31bbe018e043889e80b722640018035003e3bcc1ba82a480b3015404b8475000611dc0178035097a1304261803d0b1a16f401c401380aa000c0178035003e025c0e9807f05fa01942098059002612f4322803d0b1a0ff401c401380aa007c001809702fe0ba40e98065082600d43288059077a00bc01e85bd0cce00e438687870025016602a8097000605fc17481d300ca104c0178035003e130c25d8651007a199c0a380138026024a010c141001b007c09a8d028007031404b80031486003413d910906ad000e01080c50006015400f809708ea0474154889f00d206cc06d8a5e8043016c01e8007004217540cd90f90e1a006a010c05b0042016202ec01f0b021b6c08d80391e9216f202dc007012e04bc0ce8dfb06cd0036001800c80b3025c13d405784920552024c25106cd0046024801080a31214003404f819a076a00dc097003501361e28d54808b10c44ca404382ee0322020c01f113900fe00381d8805b048c343402980c6044200fc0550342007a001cc270005007e091802d001600a4001801f0d0e35dc1f4403d8396001a018c477000500be2a3800680531514003402783320762007c089006100260808620800f) (ReplayFast.packedGroup 4 0x1c44772886f00260032003c0030012000400a800f000e2264212801903d60094086809b16c2037c0058b0f077e091a003c007019a0f1404e8ed30a2206ec0ad816506f20b4c2ac801c801f000c0038015000222642128009019a003c1b9801108be0cfc0f5809d1da6144400b802f0ab238fc12b801d06fa019c0d64017800e0e7c2f2804e802304341e28345013600945b0400f8a3e000444c80090032003c008401380ae050a008c0031256187c1dc877a801f000c21282c10e361c643be86cd0772173433485670be20e7a000c003003200041538013001e000c00c800100d20a9c1508010801f001c00d80010ed201dc00c82a1006a38dc08580488003003c00f81d30012043400082b9066201d47c18016801f003c00d81d3003e0024213810d024a1a3c6ec800d004a06dc08a8b46801f007c007800c803f008c013800d000e006c01280090052007c5a3812101ea095c149820100a607ca014c575000e002407a848304ad009e011801b00022d1c012c08f1119008e00d810d0135006e03f80158006006415082a700d2004474e8003054e004c00c400990fe4434450800300320b0438b86e71f4a2234238879b0d3217cc7bd85690ada159c7d3808d0116346406880d30e321b8c38a87430772342c451800901ca069c1e2844905aa)) (q (ReplayFast.packedGroup 2 0x444c800700c221fc16087190dc605ac0728005013a008474840058006006443f80011132001c03082c10e321b8c0b580eb01ca0a0c864890d000a027c1dc86d0800f000c43f800111320024864800711450026001801505060a1c13f825f04ba001c000889900121a3c00c8861110e3bf427f87ab1012) (ReplayFast.packedGroup 0 0x50406287c10006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23404 : (runProg 6 (evenMask 217) (s23404,get4 s23404 0) p23404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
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
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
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
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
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
  intro h12 h22 h24 h28 h39 h42 h64 h72 h76 h79 h80 h86 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R (R (R Z4341 u22 22) u42 42) u86 86) u106 106)
  have u81 := (R (R (R (R Z4342 u22 22) u42 42) u86 86) u106 106)
  have u33 := (R (R (R (R Z4343 u22 22) u42 42) u86 86) u106 106)
  have u97 := (R (R (R (R Z4344 u22 22) u42 42) u86 86) u106 106)
  have u8 := (R (R (R (R (R Z4806 u22 22) u42 42) u72 72) u86 86) u106 106)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s23404 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5182,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1343,(R Z6496 u28 28),Z1343,Z1343⟩,⟨Z2224,(R (R Z7376 u64 64) u128 128),Z2224,Z2224⟩,Z2973⟩,⟨⟨(R u65 Z227 65),(R (R Z5460 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1501 29),Z6759,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z7708 u28 28),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5676,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1821,Z6908,Z1821,Z1821⟩,(R u49 Z2588 49),Z3505⟩,⟨⟨(R u88 Z1020 88),Z5872,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1963,Z7092,Z1963,Z1963⟩,Z2774,Z3842⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5373,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1360,Z6592,Z1360,Z1360⟩,⟨Z2250,Z7522,Z2250,Z2250⟩,Z3006⟩,⟨⟨(R u39 (R u8 Z304 8) 39),(R (R (R (R Z5492 u22 22) u42 42) u86 86) u106 106),(R u39 (R u8 Z304 8) 39),(R u39 (R u8 Z304 8) 39)⟩,⟨(R u29 Z1566 29),Z6812,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7739,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z5721,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1837,(R (R Z6931 u64 64) u128 128),Z1837,Z1837⟩,Z2645,Z3620⟩,⟨⟨Z1039,Z6024,Z1039,Z1039⟩,⟨(R u39 Z1996 39),(R Z7177 u28 28),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u39 Z2807 39),Z3878⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5401 u42 42) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1410,(R (R Z6672 u64 64) u128 128),Z1410,Z1410⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z7566 u64 64) u128 128),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3037⟩,⟨⟨Z429,Z5541,Z429,Z429⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z6848,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3318⟩,⟨⟨(R (R Z931 u81 81) u86 86),Z5775,(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨Z1859,(R Z6988 u28 28),Z1859,Z1859⟩,Z2670,Z3688⟩,⟨⟨(R u88 Z1184 88),Z6156,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u8 Z2049 8),Z7249,(R u8 Z2049 8),(R u8 Z2049 8)⟩,Z2841,(R (R (R (R Z5095 u22 22) u42 42) u86 86) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z5432 u22 22) u86 86),Z141,Z141⟩,⟨(R u29 Z1470 29),Z6724,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),(R Z7688 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3060⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5621,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1765,Z6870,Z1765,Z1765⟩,⟨(R u113 Z2551 113),(R (R Z7817 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3433⟩,⟨⟨Z979,Z5815,Z979,Z979⟩,⟨(R u109 Z1917 109),(R (R Z7021 u64 64) u128 128),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2720 113),Z3767⟩,⟨⟨(R u93 Z1281 93),Z6272,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2196,(R (R Z7319 u64 64) u128 128),Z2196,Z2196⟩,(R u49 Z2895 49),Z5139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5316 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1347,(R Z6516 u28 28),Z1347,Z1347⟩,⟨Z2231,(R (R Z7391 u64 64) u128 128),Z2231,Z2231⟩,Z2985⟩,⟨⟨(R Z244 u77 77),(R (R Z5464 u22 22) u86 86),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1507 29),Z6772,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7714 u28 28),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5690 u42 42) u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1825,Z6912,Z1825,Z1825⟩,(R u113 Z2602 113),Z3543⟩,⟨⟨Z1024,Z5968,Z1024,Z1024⟩,⟨Z1969,Z7101,Z1969,Z1969⟩,(R Z2783 u86 86),Z3850⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5379,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1385 u28 28),(R (R Z6625 u64 64) u128 128),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u12 Z2260 12),Z7535,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3017⟩,⟨⟨(R u79 Z343 79),(R (R Z5505 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u93 Z1583 93),(R Z6830 u28 28),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2474 80),Z7746,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3211⟩,⟨⟨(R u80 (R u79 Z806 79) 80),(R (R Z5736 u42 42) u106 106),(R u80 (R u79 Z806 79) 80),(R u80 (R u79 Z806 79) 80)⟩,⟨Z1847,Z6952,Z1847,Z1847⟩,Z2651,Z3637⟩,⟨⟨(R (R Z1091 u81 81) u86 86),(R Z6060 u28 28),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨(R u39 Z2002 39),Z7205,(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2818,Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5414,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1441,Z6692,Z1441,Z1441⟩,⟨(R u45 Z2302 45),(R (R (R Z7587 u28 28) u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3043⟩,⟨⟨(R u65 Z446 65),(R (R Z5569 u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1712,(R (R Z6855 u64 64) u128 128),Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z7785,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3326⟩,⟨⟨Z936,(R (R Z5796 u42 42) u106 106),Z936,Z936⟩,⟨Z1863,Z6992,Z1863,Z1863⟩,Z2674,Z3726⟩,⟨⟨(R u88 Z1232 88),Z6172,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2070,Z7258,Z2070,Z2070⟩,(R (R Z2864 u24 24) u64 64),(R (R Z5100 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R Z5439 u22 22) u86 86),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u93 Z1484 93),(R (R Z6730 u64 64) u128 128),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),(R Z7692 u28 28),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u12 Z521 12),Z5651,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1799,(R (R Z6880 u64 64) u128 128),Z1799,Z1799⟩,⟨(R u113 Z2555 113),(R (R Z7829 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3454⟩,⟨⟨(R Z985 u81 81),(R (R Z5847 u42 42) u106 106),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1937,(R (R Z7035 u64 64) u128 128),Z1937,Z1937⟩,Z2736,Z3774⟩,⟨⟨(R u93 Z1293 93),Z6288,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2203,(R Z7345 u28 28),Z2203,Z2203⟩,(R u113 Z2928 113),(R (R Z5150 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5321 u22 22) u86 86),Z35,Z35⟩,⟨Z1351,Z6536,Z1351,Z1351⟩,⟨Z2237,(R Z7490 u28 28),Z2237,Z2237⟩,Z2994⟩,⟨⟨Z282,(R (R Z5477 u22 22) u86 86),Z282,Z282⟩,⟨(R u93 Z1532 93),(R (R Z6778 u64 64) u128 128),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2420 109),(R (R (R Z7726 u28 28) u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z693 u16 16),Z5695,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1829,Z6918,Z1829,Z1829⟩,(R u113 Z2612 113),Z3575⟩,⟨⟨(R u88 Z1028 88),Z5992,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1974,(R Z7124 u28 28),Z1974,Z1974⟩,Z2787,Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5386,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1394,Z6636,Z1394,Z1394⟩,⟨Z2273,Z7546,Z2273,Z2273⟩,Z3028⟩,⟨⟨(R u8 Z360 8),(R (R Z5514 u42 42) u106 106),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R (R Z6838 u28 28) u64 64) u128 128),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2490 49),Z7757,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5749,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1851,Z6964,Z1851,Z1851⟩,Z2659,Z3644⟩,⟨⟨(R Z1172 u24 24),Z6084,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z2035 39),(R Z7238 u28 28),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z2831,(R (R Z5073 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5420 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1452,(R (R Z6708 u64 64) u128 128),Z1452,Z1452⟩,⟨(R u109 Z2314 109),Z7608,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3047⟩,⟨⟨(R u12 Z460 12),Z5586,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R (R Z1736 u33 33) u42 42),Z6861,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨(R u49 Z2527 49),Z7797,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3337⟩,⟨⟨(R Z960 u17 17),(R (R Z5801 u42 42) u106 106),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1867,Z7002,Z1867,Z1867⟩,Z2678,Z3758⟩,⟨⟨(R u88 (R (R Z1248 u72 72) u86 86) 88),Z6212,(R u88 (R (R Z1248 u72 72) u86 86) 88),(R u88 (R (R Z1248 u72 72) u86 86) 88)⟩,⟨(R (R Z2080 u72 72) u103 103),Z7266,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,Z2869,Z5111⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z5444 u22 22) u86 86),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u93 Z1489 93),Z6742,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2339 45),(R Z7699 u28 28),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3086⟩,⟨⟨(R u79 Z555 79),Z5657,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6887,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2574,(R (R Z7836 u64 64) u128 128),Z2574,Z2574⟩,Z3488⟩,⟨⟨Z992,(R (R Z5851 u42 42) u106 106),Z992,Z992⟩,⟨Z1948,(R (R Z7067 u64 64) u128 128),Z1948,Z1948⟩,Z2755,Z3799⟩,⟨⟨Z1327,(R Z6408 u28 28),Z1327,Z1327⟩,⟨Z2212,(R (R (R Z7352 u28 28) u64 64) u128 128),Z2212,Z2212⟩,Z2946,Z5162⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5353,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1356,Z6556,Z1356,Z1356⟩,⟨Z2241,(R Z7513 u28 28),Z2241,Z2241⟩,(R Z2998 u106 106)⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R (R (R Z5488 u22 22) u42 42) u86 86) u106 106),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u29 Z1554 29),(R (R Z6805 u64 64) u128 128),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2456 u64 64),(R (R (R Z7732 u28 28) u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 Z709 80),Z5707,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1833,Z6923,Z1833,Z1833⟩,(R u113 Z2616 113),Z3616⟩,⟨⟨(R u88 Z1032 88),Z6008,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u39 Z1983 39),(R (R Z7151 u64 64) u128 128),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u39 Z2797 39),Z3868⟩⟩,⟨⟨⟨Z88,(R (R Z5397 u42 42) u106 106),Z88,Z88⟩,⟨Z1406,(R (R Z6649 u64 64) u128 128),Z1406,Z1406⟩,⟨(R (R Z2290 u76 76) u106 106),Z7553,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3032⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z5526,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z6842,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2506 113),Z7769,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R Z908 u17 17) u22 22),(R (R Z5768 u42 42) u106 106),(R (R Z908 u17 17) u22 22),(R (R Z908 u17 17) u22 22)⟩,⟨Z1855,(R Z6984 u28 28),Z1855,Z1855⟩,Z2665,Z3675⟩,⟨⟨(R u88 Z1178 88),Z6120,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u39 (R u8 Z2040 8) 39),(R Z7244 u28 28),(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,(R Z2837 u103 103),(R (R Z5090 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5428 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1464 u76 76),Z6718,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2319 109),Z7618,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3051⟩,⟨⟨Z502,(R (R Z5610 u42 42) u106 106),Z502,Z502⟩,⟨(R (R Z1760 u97 97) u106 106),Z6865,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u49 Z2531 49),(R (R Z7807 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3397⟩,⟨⟨Z969,Z5806,Z969,Z969⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7014,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u113 Z2708 113),Z3762⟩,⟨⟨(R u88 (R (R Z1253 u72 72) u86 86) 88),Z6244,(R u88 (R (R Z1253 u72 72) u86 86) 88),(R u88 (R (R Z1253 u72 72) u86 86) 88)⟩,⟨(R u109 Z2121 109),Z7278,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u88 Z2879 88),(R (R Z5131 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z5452 u22 22) u86 86),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u93 Z1495 93),Z6754,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2363 109),(R (R (R Z7704 u28 28) u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3093⟩,⟨⟨(R u12 Z567 12),Z5666,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6903,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u49 Z2578 49),(R (R Z7845 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3496⟩,⟨⟨(R (R Z1014 u24 24) u28 28),Z5857,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1956,Z7086,Z1956,Z1956⟩,Z2763,Z3823⟩,⟨⟨Z1336,Z6428,Z1336,Z1336⟩,⟨Z2219,Z7364,Z2219,Z2219⟩,(R Z2967 u42 42),(R (R Z5175 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5187,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1344,(R Z6500 u28 28),Z1344,Z1344⟩,⟨Z2225,(R (R Z7382 u64 64) u128 128),Z2225,Z2225⟩,Z2976⟩,⟨⟨(R u65 Z232 65),(R (R Z5461 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1503 29),(R (R Z6763 u64 64) u128 128),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),(R Z7710 u28 28),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5677,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1822,Z6909,Z1822,Z1822⟩,(R u49 Z2589 49),Z3506⟩,⟨⟨(R u88 Z1021 88),Z5956,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1966,Z7093,Z1966,Z1966⟩,Z2777,Z3843⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5375 u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1380,Z6596,Z1380,Z1380⟩,⟨(R u12 Z2251 12),Z7524,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3009⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R (R (R (R Z5493 u22 22) u42 42) u86 86) u106 106),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u29 Z1568 29),Z6813,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7740 u64 64) u128 128),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z5722,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨Z1838,Z6946,Z1838,Z1838⟩,Z2646,Z3632⟩,⟨⟨(R u93 Z1082 93),(R (R Z6028 u64 64) u128 128),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1998 39),Z7180,(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z2809,Z3879⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5402 u42 42) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1411,Z6676,Z1411,Z1411⟩,⟨(R u45 Z2297 45),(R Z7579 u28 28),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3038⟩,⟨⟨(R u65 Z434 65),(R (R Z5552 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z6849,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2515 113),Z7776,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3319⟩,⟨⟨(R (R Z932 u81 81) u86 86),Z5776,(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1860,(R Z6989 u28 28),Z1860,Z1860⟩,Z2671,Z3716⟩,⟨⟨Z1186,Z6160,Z1186,Z1186⟩,⟨(R u8 Z2050 8),Z7250,(R u8 Z2050 8),(R u8 Z2050 8)⟩,Z2843,(R (R Z5096 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),(R (R Z5433 u22 22) u86 86),(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u29 Z1473 29),Z6725,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7689 u28 28),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3066⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5634 u42 42) u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u39 Z1782 39),(R (R Z6873 u64 64) u128 128),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2552 113),Z7818,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3434⟩,⟨⟨Z980,(R (R Z5838 u42 42) u106 106),Z980,Z980⟩,⟨(R (R Z1920 u97 97) u103 103),Z7022,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R u113 Z2726 113),Z3769⟩,⟨⟨(R u93 Z1286 93),Z6276,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2197,(R (R Z7331 u64 64) u128 128),Z2197,Z2197⟩,(R u49 Z2907 49),(R (R Z5141 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5317 u22 22) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1348,(R Z6520 u28 28),Z1348,Z1348⟩,⟨Z2232,(R (R Z7394 u64 64) u128 128),Z2232,Z2232⟩,Z2987⟩,⟨⟨Z247,(R (R (R (R Z5466 u22 22) u42 42) u86 86) u106 106),Z247,Z247⟩,⟨(R u29 Z1510 29),Z6773,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2409 109),(R (R (R Z7717 u28 28) u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5691 u42 42) u106 106),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1826,Z6913,Z1826,Z1826⟩,(R u113 Z2603 113),Z3564⟩,⟨⟨Z1025,Z5976,Z1025,Z1025⟩,⟨Z1971,Z7103,Z1971,Z1971⟩,(R Z2784 u86 86),Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5381,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1388,(R (R Z6627 u64 64) u128 128),Z1388,Z1388⟩,⟨(R u12 Z2261 12),Z7537,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3018⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5506 u22 22) u86 86),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1590 93),(R Z6831 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2476 80),(R (R Z7747 u64 64) u128 128),(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 (R u79 Z807 79) 80),(R (R Z5737 u42 42) u106 106),(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,⟨Z1848,Z6955,Z1848,Z1848⟩,Z2652,Z3639⟩,⟨⟨Z1148,Z6064,Z1148,Z1148⟩,⟨Z2030,Z7206,Z2030,Z2030⟩,Z2820,Z3883⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5416,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1443,Z6696,Z1443,Z1443⟩,⟨(R u45 Z2306 45),Z7590,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3044⟩,⟨⟨(R u65 Z447 65),(R (R Z5570 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1733 u33 33) u42 42),Z6856,(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,⟨(R u49 Z2524 49),(R (R Z7786 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3328⟩,⟨⟨Z945,(R (R Z5798 u42 42) u106 106),Z945,Z945⟩,⟨Z1864,Z6994,Z1864,Z1864⟩,Z2675,Z3729⟩,⟨⟨(R u88 Z1234 88),Z6184,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2073,Z7259,Z2073,Z2073⟩,(R (R Z2865 u24 24) u64 64),(R (R Z5101 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5441 u22 22) u86 86),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1485 93),Z6734,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),(R (R (R Z7696 u28 28) u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3080⟩,⟨⟨(R u12 Z522 12),Z5652,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1800,(R (R Z6882 u64 64) u128 128),Z1800,Z1800⟩,⟨(R u113 Z2556 113),(R (R Z7831 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3455⟩,⟨⟨(R Z986 u81 81),(R (R Z5848 u42 42) u106 106),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1940,(R (R Z7036 u64 64) u128 128),Z1940,Z1940⟩,Z2742,Z3793⟩,⟨⟨(R Z1304 u81 81),(R (R Z6292 u64 64) u128 128),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2204,(R Z7347 u28 28),Z2204,Z2204⟩,(R u113 Z2933 113),(R (R Z5158 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5325 u22 22) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1353,Z6544,Z1353,Z1353⟩,⟨Z2238,Z7494,Z2238,Z2238⟩,(R Z2995 u106 106)⟩,⟨⟨Z291,(R (R Z5478 u22 22) u86 86),Z291,Z291⟩,⟨(R u93 Z1533 93),(R Z6795 u28 28),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z7728 u28 28),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z694 u16 16),Z5699,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1830,Z6919,Z1830,Z1830⟩,(R u113 Z2613 113),Z3613⟩,⟨⟨Z1029,Z5996,Z1029,Z1029⟩,⟨Z1975,(R (R (R Z7127 u28 28) u64 64) u128 128),Z1975,Z1975⟩,Z2792,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5387,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1395,Z6640,Z1395,Z1395⟩,⟨Z2274,Z7548,Z2274,Z2274⟩,Z3029⟩,⟨⟨(R u8 Z366 8),Z5517,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1594 93),Z6839,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2492 49),(R (R Z7758 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3255⟩,⟨⟨Z897,Z5751,Z897,Z897⟩,⟨Z1852,(R (R Z6970 u64 64) u128 128),Z1852,Z1852⟩,Z2660,Z3647⟩,⟨⟨(R Z1173 u24 24),Z6092,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 (R u8 Z2037 8) 39),(R Z7239 u28 28),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,(R Z2834 u103 103),(R (R Z5081 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5422 u22 22) u86 86),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1454,(R (R Z6712 u64 64) u128 128),Z1454,Z1454⟩,⟨(R u109 Z2315 109),(R (R Z7611 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3048⟩,⟨⟨(R u12 Z470 12),Z5589,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1750,(R (R Z6862 u64 64) u128 128),Z1750,Z1750⟩,⟨(R u49 Z2528 49),(R (R Z7802 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3339⟩,⟨⟨(R Z962 u17 17),Z5803,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1868,Z7003,Z1868,Z1868⟩,Z2679,Z3759⟩,⟨⟨(R u88 (R (R Z1250 u72 72) u86 86) 88),Z6220,(R u88 (R (R Z1250 u72 72) u86 86) 88),(R u88 (R (R Z1250 u72 72) u86 86) 88)⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z7271 u64 64) u128 128),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,(R u88 Z2870 88),Z5114⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z5445 u22 22) u86 86),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u93 Z1490 93),Z6746,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),(R Z7700 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3087⟩,⟨⟨(R u79 Z556 79),Z5660,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z6890 u28 28),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2575,(R (R Z7839 u64 64) u128 128),Z2575,Z2575⟩,Z3489⟩,⟨⟨Z993,(R (R Z5852 u42 42) u106 106),Z993,Z993⟩,⟨Z1951,Z7082,Z1951,Z1951⟩,(R Z2757 u22 22),Z3811⟩,⟨⟨(R Z1328 u28 28),Z6412,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2213,Z7353,Z2213,Z2213⟩,Z2947,Z5163⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5356 u42 42) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1357,Z6560,Z1357,Z1357⟩,⟨Z2242,(R Z7515 u28 28),Z2242,Z2242⟩,Z2999⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R (R (R (R Z5489 u22 22) u42 42) u86 86) u106 106),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨(R u29 Z1555 29),(R Z6807 u28 28),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2457 u16 16),Z7733,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 Z710 80),(R (R Z5710 u42 42) u106 106),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1834,Z6925,Z1834,Z1834⟩,(R u113 Z2617 113),Z3617⟩,⟨⟨(R u88 Z1033 88),Z6012,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u39 Z1984 39),(R (R Z7157 u64 64) u128 128),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u39 Z2801 39),Z3874⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5398 u42 42) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1407,(R (R Z6652 u64 64) u128 128),Z1407,Z1407⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z7556 u64 64) u128 128),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3033⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z5530,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z6843,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2507 113),Z7770,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3261 u128 128)⟩,⟨⟨Z923,(R (R Z5770 u42 42) u106 106),Z923,Z923⟩,⟨Z1856,(R Z6985 u28 28),Z1856,Z1856⟩,Z2666,Z3677⟩,⟨⟨(R u88 Z1179 88),Z6132,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u8 Z2043 8),(R Z7245 u28 28),(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R Z2838 u103 103),(R (R Z5091 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5429 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1465 u76 76),(R Z6720 u28 28),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2320 109),(R (R Z7622 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3052⟩,⟨⟨(R Z506 u76 76),Z5611,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1761 u97 97),Z6867,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2532 49),(R (R Z7811 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3399⟩,⟨⟨Z970,Z5811,Z970,Z970⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z7015 u64 64) u128 128),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u113 Z2713 113),Z3763⟩,⟨⟨Z1254,(R Z6252 u28 28),Z1254,Z1254⟩,⟨(R u109 Z2122 109),(R (R Z7282 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u88 Z2882 88),Z5132⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5453 u22 22) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1497 93),Z6756,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),(R Z7705 u28 28),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3094⟩,⟨⟨(R u12 Z569 12),Z5671,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1818,Z6904,Z1818,Z1818⟩,⟨(R u49 Z2579 49),(R (R Z7848 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3498⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z5859,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1957,Z7088,Z1957,Z1957⟩,Z2768,Z3826⟩,⟨⟨Z1337,Z6432,Z1337,Z1337⟩,⟨Z2220,(R (R Z7369 u64 64) u128 128),Z2220,Z2220⟩,(R Z2969 u42 42),(R (R Z5176 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5190,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1345,(R Z6508 u28 28),Z1345,Z1345⟩,⟨Z2229,Z7383,Z2229,Z2229⟩,Z2979⟩,⟨⟨(R u65 Z233 65),(R (R Z5462 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1504 29),Z6769,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R (R Z7711 u28 28) u64 64) u128 128),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3102⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z5679,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1823,Z6910,Z1823,Z1823⟩,(R u49 Z2590 49),Z3512⟩,⟨⟨(R u88 Z1022 88),Z5960,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1967,(R (R Z7094 u64 64) u128 128),Z1967,Z1967⟩,Z2781,Z3847⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5376,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1383 u28 28),(R (R Z6600 u64 64) u128 128),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u12 Z2252 12),Z7532,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3011⟩,⟨⟨(R u39 Z316 39),(R (R Z5503 u22 22) u86 86),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u93 Z1580 93),(R (R Z6817 u64 64) u128 128),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2468 80),Z7741,(R u80 Z2468 80),(R u80 Z2468 80)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z5723,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1845,(R Z6948 u28 28),Z1845,Z1845⟩,Z2649,Z3633⟩,⟨⟨(R u93 Z1083 93),Z6032,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1999 39),Z7182,(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2815,Z3880⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5405,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1412,Z6680,Z1412,Z1412⟩,⟨(R u45 Z2298 45),(R Z7580 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3041⟩,⟨⟨(R u65 Z440 65),Z5558,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z6850,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7781 u64 64) u128 128),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3320⟩,⟨⟨(R Z933 u81 81),Z5778,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1861,(R Z6990 u28 28),Z1861,Z1861⟩,Z2672,Z3719⟩,⟨⟨Z1193,Z6164,Z1193,Z1193⟩,⟨Z2067,Z7251,Z2067,Z2067⟩,Z2846,(R (R Z5098 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R (R Z5434 u22 22) u86 86),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u29 Z1474 29),Z6726,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,(R Z7690 u28 28),Z2329,Z2329⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z512,Z5648,Z512,Z512⟩,⟨(R u39 Z1783 39),Z6875,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2553 113),(R (R Z7822 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3437⟩,⟨⟨Z981,(R (R Z5840 u42 42) u106 106),Z981,Z981⟩,⟨Z1924,(R (R Z7026 u64 64) u128 128),Z1924,Z1924⟩,Z2731,Z3771⟩,⟨⟨(R u93 Z1287 93),Z6280,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2198,(R Z7343 u28 28),Z2198,Z2198⟩,(R u113 Z2921 113),Z5146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5318 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1349,(R Z6524 u28 28),Z1349,Z1349⟩,⟨Z2235,(R (R Z7396 u64 64) u128 128),Z2235,Z2235⟩,Z2990⟩,⟨⟨(R u8 Z249 8),(R (R (R (R Z5474 u22 22) u42 42) u86 86) u106 106),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u93 Z1527 93),Z6774,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2411 109),(R Z7719 u28 28),(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z671,(R (R Z5692 u42 42) u106 106),Z671,Z671⟩,⟨Z1827,Z6915,Z1827,Z1827⟩,(R u113 Z2604 113),Z3569⟩,⟨⟨(R u88 Z1026 88),Z5980,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1972,(R Z7119 u28 28),Z1972,Z1972⟩,(R Z2785 u86 86),Z3855⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5383 u42 42) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1390,(R (R Z6628 u64 64) u128 128),Z1390,Z1390⟩,⟨(R u12 Z2262 12),(R (R Z7538 u64 64) u128 128),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3023⟩,⟨⟨(R u8 Z354 8),(R (R Z5507 u22 22) u86 86),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z6833 u28 28),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u80 Z2479 80),Z7748,(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z5740,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨Z1849,(R (R Z6958 u64 64) u128 128),Z1849,Z1849⟩,Z2653,Z3641⟩,⟨⟨Z1167,Z6068,Z1167,Z1167⟩,⟨(R u39 Z2032 39),(R (R Z7214 u64 64) u128 128),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2822,Z3884⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5418 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1446,(R (R Z6700 u64 64) u128 128),Z1446,Z1446⟩,⟨(R u45 Z2312 45),(R (R Z7604 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3045⟩,⟨⟨(R Z455 u77 77),(R (R Z5571 u42 42) u106 106),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R Z1734 u33 33) u42 42),Z6857,(R (R Z1734 u33 33) u42 42),(R (R Z1734 u33 33) u42 42)⟩,⟨(R u49 Z2525 49),(R (R Z7790 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3333⟩,⟨⟨(R Z957 u17 17),(R (R Z5799 u42 42) u106 106),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1865,Z6995,Z1865,Z1865⟩,Z2676,Z3735⟩,⟨⟨(R u88 Z1236 88),Z6200,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z7264 u64 64) u128 128),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R (R Z2866 u24 24) u64 64),Z5106⟩⟩,⟨⟨⟨Z177,(R (R Z5442 u22 22) u86 86),Z177,Z177⟩,⟨(R u93 Z1486 93),Z6735,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),(R Z7697 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3081⟩,⟨⟨(R u79 Z550 79),Z5654,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1801,(R (R Z6883 u64 64) u128 128),Z1801,Z1801⟩,⟨(R u113 Z2557 113),(R (R Z7832 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3456⟩,⟨⟨(R Z988 u81 81),(R (R Z5849 u42 42) u106 106),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1943,Z7039,Z1943,Z1943⟩,Z2745,Z3794⟩,⟨⟨Z1307,Z6368,Z1307,Z1307⟩,⟨Z2209,(R Z7348 u28 28),Z2209,Z2209⟩,(R u113 Z2934 113),Z5159⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5345 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1354,Z6548,Z1354,Z1354⟩,⟨Z2239,Z7496,Z2239,Z2239⟩,(R Z2996 u106 106)⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z5479 u22 22) u86 86),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u93 Z1536 93),Z6799,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R (R (R Z7729 u28 28) u64 64) u128 128),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z695 u16 16),Z5701,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1831,(R Z6921 u28 28),Z1831,Z1831⟩,(R u113 Z2614 113),Z3614⟩,⟨⟨Z1030,Z6000,Z1030,Z1030⟩,⟨Z1976,(R (R Z7136 u64 64) u128 128),Z1976,Z1976⟩,(R u39 Z2795 39),Z3863⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5388,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1396,Z6644,Z1396,Z1396⟩,⟨Z2276,(R (R Z7551 u64 64) u128 128),Z2276,Z2276⟩,Z3030⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z5519,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6840,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2499 49),(R (R Z7762 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R Z906 u17 17) u22 22),(R (R Z5754 u42 42) u106 106),(R (R Z906 u17 17) u22 22),(R (R Z906 u17 17) u22 22)⟩,⟨Z1853,(R Z6982 u28 28),Z1853,Z1853⟩,Z2662,Z3649⟩,⟨⟨(R u88 Z1175 88),(R (R Z6100 u64 64) u128 128),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u39 Z2038 39),(R Z7240 u28 28),(R u39 Z2038 39),(R u39 Z2038 39)⟩,Z2835,Z5086⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z5424 u22 22) u42 42) u86 86) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1460 u76 76),Z6714,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2316 109),Z7612,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3049⟩,⟨⟨(R u12 Z471 12),Z5599,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1751,Z6863,Z1751,Z1751⟩,⟨(R u49 Z2529 49),Z7803,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3393⟩,⟨⟨Z967,Z5804,Z967,Z967⟩,⟨Z1869,Z7007,Z1869,Z1869⟩,Z2680,Z3760⟩,⟨⟨(R u88 (R (R Z1251 u72 72) u86 86) 88),Z6224,(R u88 (R (R Z1251 u72 72) u86 86) 88),(R u88 (R (R Z1251 u72 72) u86 86) 88)⟩,⟨(R Z2082 u72 72),Z7272,(R Z2082 u72 72),(R Z2082 u72 72)⟩,(R u88 Z2873 88),Z5118⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R (R (R Z5447 u22 22) u42 42) u86 86) u106 106),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z6747 u64 64) u128 128),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),(R Z7701 u28 28),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3088⟩,⟨⟨(R u79 Z557 79),Z5662,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6900 u64 64) u128 128),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u49 Z2576 49),(R (R Z7841 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3491⟩,⟨⟨Z999,Z5854,Z999,Z999⟩,⟨Z1953,(R Z7084 u28 28),Z1953,Z1953⟩,(R Z2759 u22 22),Z3813⟩,⟨⟨(R Z1330 u28 28),Z6416,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2214,Z7356,Z2214,Z2214⟩,Z2953,Z5164⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5357,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1358,Z6564,Z1358,Z1358⟩,⟨Z2248,(R Z7518 u28 28),Z2248,Z2248⟩,Z3000⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R (R (R (R Z5490 u22 22) u42 42) u86 86) u106 106),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨(R u29 Z1557 29),Z6810,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7734,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3202⟩,⟨⟨(R Z722 u77 77),(R (R Z5718 u42 42) u106 106),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1835,Z6926,Z1835,Z1835⟩,Z2626,Z3618⟩,⟨⟨(R u88 Z1034 88),Z6016,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u39 Z1987 39),(R (R Z7162 u64 64) u128 128),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u39 Z2803 39),Z3875⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5399 u42 42) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1408,Z6656,Z1408,Z1408⟩,⟨(R (R Z2292 u76 76) u106 106),Z7562,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3034⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z5531,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6844,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2508 113),Z7771,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3263⟩,⟨⟨Z924,(R (R Z5772 u42 42) u106 106),Z924,Z924⟩,⟨Z1857,(R Z6986 u28 28),Z1857,Z1857⟩,Z2668,Z3680⟩,⟨⟨(R u88 Z1180 88),Z6148,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u8 Z2045 8),(R (R (R Z7247 u28 28) u64 64) u128 128),(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R Z2839 u103 103),(R (R Z5092 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5430 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1468 29),Z6721,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),(R (R Z7629 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3054⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5616,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R Z6868 u64 64) u128 128),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u113 Z2549 113),(R (R Z7814 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3401⟩,⟨⟨Z971,Z5812,Z971,Z971⟩,⟨(R u109 Z1905 109),Z7016,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2714 113),Z3764⟩,⟨⟨(R u29 Z1255 29),Z6256,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z7309 u28 28),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u88 Z2885 88),Z5135⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5455 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6757,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2365 109),(R Z7706 u28 28),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3098⟩,⟨⟨(R u12 Z574 12),(R (R Z5673 u42 42) u106 106),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1819,(R Z6906 u28 28),Z1819,Z1819⟩,⟨(R u49 Z2586 49),(R (R Z7852 u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3500⟩,⟨⟨Z1017,Z5867,Z1017,Z1017⟩,⟨Z1960,Z7089,Z1960,Z1960⟩,Z2771,Z3829⟩,⟨⟨Z1341,Z6440,Z1341,Z1341⟩,⟨Z2222,Z7370,Z2222,Z2222⟩,(R Z2970 u42 42),(R (R Z5177 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5191,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1346,(R Z6512 u28 28),Z1346,Z1346⟩,⟨Z2230,(R (R Z7387 u64 64) u128 128),Z2230,Z2230⟩,Z2983⟩,⟨⟨(R u65 Z239 65),(R (R Z5463 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1506 29),Z6771,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2394 45),(R Z7712 u28 28),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3103 u128 128)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z5689 u42 42) u106 106),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1824,Z6911,Z1824,Z1824⟩,(R u49 Z2591 49),Z3536⟩,⟨⟨Z1023,Z5964,Z1023,Z1023⟩,⟨Z1968,Z7099,Z1968,Z1968⟩,(R Z2782 u86 86),Z3848⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5378,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1384 u28 28),Z6608,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2259,Z7533,Z2259,Z2259⟩,Z3012⟩,⟨⟨(R u79 Z340 79),(R (R Z5504 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z6829 u28 28),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u80 Z2470 80),Z7742,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3209⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R (R Z5735 u42 42) u106 106),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1846,Z6950,Z1846,Z1846⟩,Z2650,Z3635⟩,⟨⟨(R u93 Z1088 93),Z6052,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z2001 39),(R (R Z7187 u64 64) u128 128),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2817,Z3881⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5407,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1440,(R (R Z6688 u64 64) u128 128),Z1440,Z1440⟩,⟨(R u45 Z2299 45),(R Z7584 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3042⟩,⟨⟨(R u65 Z441 65),(R (R Z5568 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 (R u80 Z1649 80) 88),Z6851,(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨Z2522,Z7782,Z2522,Z2522⟩,Z3325⟩,⟨⟨(R (R Z934 u81 81) u86 86),Z5785,(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨Z1862,(R (R (R Z6991 u28 28) u64 64) u128 128),Z1862,Z1862⟩,Z2673,Z3722⟩,⟨⟨Z1200,(R (R Z6168 u64 64) u128 128),Z1200,Z1200⟩,⟨Z2068,(R (R Z7256 u64 64) u128 128),Z2068,Z2068⟩,Z2852,(R (R Z5099 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R (R (R (R Z5436 u22 22) u42 42) u86 86) u106 106),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u29 Z1475 29),Z6729,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2331 45),(R Z7691 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u12 Z515 12),Z5649,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R Z1789 u33 33),(R (R Z6877 u64 64) u128 128),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2554 113),(R (R Z7826 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3452⟩,⟨⟨(R Z984 u81 81),(R (R Z5842 u42 42) u106 106),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1936,(R (R Z7033 u64 64) u128 128),Z1936,Z1936⟩,Z2734,Z3773⟩,⟨⟨(R u93 Z1292 93),Z6284,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,(R Z7344 u28 28),Z2199,Z2199⟩,(R u113 Z2927 113),Z5148⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R (R Z5320 u22 22) u42 42) u86 86) u106 106),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1350,(R (R (R Z6532 u28 28) u64 64) u128 128),Z1350,Z1350⟩,⟨Z2236,(R (R Z7397 u64 64) u128 128),Z2236,Z2236⟩,(R Z2993 u106 106)⟩,⟨⟨(R u8 Z262 8),(R (R Z5475 u22 22) u86 86),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1530 93),Z6777,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R (R Z7722 u28 28) u64 64) u128 128),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z692 u16 16),Z5693,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1828,(R (R Z6916 u64 64) u128 128),Z1828,Z1828⟩,(R u113 Z2605 113),Z3572⟩,⟨⟨(R u88 Z1027 88),(R Z5988 u28 28),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1973,(R Z7120 u28 28),Z1973,Z1973⟩,(R Z2786 u86 86),Z3857⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5384,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1393,Z6632,Z1393,Z1393⟩,⟨(R Z2263 u42 42),(R (R Z7545 u64 64) u128 128),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3026⟩,⟨⟨(R u8 Z357 8),(R (R Z5508 u22 22) u86 86),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1592 93),(R Z6835 u28 28),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2482 u128 128),(R (R Z7753 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 Z819 80),Z5742,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1850,(R Z6960 u28 28),Z1850,Z1850⟩,Z2654,Z3642⟩,⟨⟨(R Z1171 u24 24),Z6080,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 (R u8 Z2034 8) 39),(R (R Z7226 u64 64) u128 128),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,Z2828,Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5419 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1448,Z6704,Z1448,Z1448⟩,⟨(R u109 Z2313 109),Z7606,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3046⟩,⟨⟨Z459,Z5583,Z459,Z459⟩,⟨(R Z1735 u33 33),Z6858,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2526 49),(R (R Z7796 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3335⟩,⟨⟨(R Z959 u17 17),(R (R Z5800 u42 42) u106 106),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1866,(R (R Z7000 u64 64) u128 128),Z1866,Z1866⟩,Z2677,Z3756⟩,⟨⟨(R u88 Z1245 88),Z6208,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R (R Z2079 u72 72) u103 103),Z7265,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,Z2867,(R (R Z5108 u42 42) u106 106)⟩⟩,⟨⟨⟨Z183,(R (R Z5443 u22 22) u86 86),Z183,Z183⟩,⟨(R u93 Z1488 93),(R Z6737 u28 28),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2338 45),(R Z7698 u28 28),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3082⟩,⟨⟨(R u79 Z551 79),(R (R Z5656 u42 42) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1811,Z6884,Z1811,Z1811⟩,⟨(R u113 Z2558 113),Z7834,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3458⟩,⟨⟨Z989,(R (R Z5850 u42 42) u106 106),Z989,Z989⟩,⟨Z1946,Z7054,Z1946,Z1946⟩,Z2748,Z3797⟩,⟨⟨Z1324,(R (R Z6400 u64 64) u128 128),Z1324,Z1324⟩,⟨Z2210,(R Z7349 u28 28),Z2210,Z2210⟩,Z2942,Z5161⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5352,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1355,Z6552,Z1355,Z1355⟩,⟨Z2240,(R (R Z7500 u64 64) u128 128),Z2240,Z2240⟩,(R Z2997 u106 106)⟩,⟨⟨(R Z295 u72 72),(R (R Z5480 u22 22) u86 86),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1552 u86 86),Z6801,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2435,(R (R (R Z7731 u28 28) u64 64) u128 128),Z2435,Z2435⟩,Z3158⟩,⟨⟨(R u80 Z708 80),Z5705,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1832,Z6922,Z1832,Z1832⟩,(R u113 Z2615 113),Z3615⟩,⟨⟨Z1031,Z6004,Z1031,Z1031⟩,⟨(R u39 Z1978 39),Z7150,(R u39 Z1978 39),(R u39 Z1978 39)⟩,Z2796,Z3866⟩⟩,⟨⟨⟨Z87,Z5389,Z87,Z87⟩,⟨Z1402,Z6648,Z1402,Z1402⟩,⟨Z2285,Z7552,Z2285,Z2285⟩,Z3031⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5521,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1606,Z6841,Z1606,Z1606⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7765 u64 64) u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z907 u17 17),Z5757,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1854,(R Z6983 u28 28),Z1854,Z1854⟩,Z2663,Z3651⟩,⟨⟨(R u88 Z1177 88),Z6116,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u39 (R u8 Z2039 8) 39),(R Z7242 u28 28),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,(R Z2836 u103 103),(R (R Z5088 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5427 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1462 u76 76),Z6715,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2318 109),(R (R Z7617 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3050⟩,⟨⟨Z491,(R (R Z5601 u42 42) u106 106),Z491,Z491⟩,⟨(R (R Z1759 u97 97) u106 106),Z6864,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u49 Z2530 49),Z7806,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3395⟩,⟨⟨Z968,Z5805,Z968,Z968⟩,⟨Z1870,(R (R Z7008 u64 64) u128 128),Z1870,Z1870⟩,(R u49 Z2682 49),Z3761⟩,⟨⟨(R u88 (R Z1252 u72 72) 88),(R (R Z6232 u64 64) u128 128),(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨(R u45 Z2096 45),(R (R Z7277 u64 64) u128 128),(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u88 Z2876 88),(R (R Z5120 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z5450 u22 22) u86 86),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u93 Z1493 93),(R Z6753 u28 28),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),(R Z7703 u28 28),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3092⟩,⟨⟨(R Z562 u76 76),(R (R Z5665 u42 42) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1815 u97 97),Z6901,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2577 49),(R (R Z7842 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3495⟩,⟨⟨Z1005,Z5856,Z1005,Z1005⟩,⟨Z1954,Z7085,Z1954,Z1954⟩,Z2762,Z3818⟩,⟨⟨Z1335,Z6424,Z1335,Z1335⟩,⟨Z2217,(R (R Z7361 u64 64) u128 128),Z2217,Z2217⟩,Z2959,(R (R Z5174 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5372,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1359,(R (R Z6568 u64 64) u128 128),Z1359,Z1359⟩,⟨(R u12 Z2249 12),(R (R (R Z7521 u28 28) u64 64) u128 128),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3005⟩,⟨⟨Z300,(R (R (R (R Z5491 u22 22) u42 42) u86 86) u106 106),Z300,Z300⟩,⟨(R u29 Z1564 29),Z6811,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7735,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z5719,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1836,Z6930,Z1836,Z1836⟩,Z2628,Z3619⟩,⟨⟨Z1035,Z6020,Z1035,Z1035⟩,⟨(R u39 Z1990 39),(R (R Z7169 u64 64) u128 128),(R u39 Z1990 39),(R u39 Z1990 39)⟩,(R u39 Z2804 39),Z3876⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5400 u42 42) u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1409,Z6660,Z1409,Z1409⟩,⟨(R Z2293 u76 76),(R (R Z7563 u64 64) u128 128),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3035⟩,⟨⟨(R u1 Z408 1),(R (R Z5535 u42 42) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6847 u64 64) u128 128),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2511 113),Z7774,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3317⟩,⟨⟨(R (R Z930 u81 81) u86 86),(R (R Z5773 u42 42) u106 106),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨Z1858,(R Z6987 u28 28),Z1858,Z1858⟩,Z2669,Z3684⟩,⟨⟨(R u88 Z1181 88),Z6152,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u8 Z2046 8),Z7248,(R u8 Z2046 8),(R u8 Z2046 8)⟩,Z2840,(R (R Z5093 u22 22) u86 86)⟩⟩,⟨⟨⟨Z139,(R (R Z5431 u22 22) u86 86),Z139,Z139⟩,⟨(R u29 Z1469 29),Z6723,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2323 109),(R (R Z7632 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3055⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5618 u42 42) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1763 u97 97) u106 106),Z6869,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u113 Z2550 113),(R (R Z7816 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3432⟩,⟨⟨Z972,Z5813,Z972,Z972⟩,⟨(R u109 Z1906 109),Z7020,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2719 113),Z3765⟩,⟨⟨(R u29 Z1267 29),Z6268,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2189,Z7311,Z2189,Z2189⟩,(R Z2887 u128 128),Z5137⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R (R Z5457 u22 22) u42 42) u86 86) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1500,Z6758,Z1500,Z1500⟩,⟨(R u45 Z2383 45),(R Z7707 u28 28),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u12 Z580 12),Z5674,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1820,Z6907,Z1820,Z1820⟩,(R u49 Z2587 49),Z3503⟩,⟨⟨Z1018,Z5869,Z1018,Z1018⟩,⟨Z1962,Z7091,Z1962,Z1962⟩,Z2772,Z3830⟩,⟨⟨Z1342,(R (R Z6448 u64 64) u128 128),Z1342,Z1342⟩,⟨Z2223,Z7371,Z2223,Z2223⟩,(R Z2972 u42 42),Z5180⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23404 ok23404)
