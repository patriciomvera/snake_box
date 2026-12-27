import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s28280 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117660831105059) (lf 57349) (lf 57349)) (node (lf 3825541159) (lf 918820090991411228) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301325) (lf 107761535320076) (lf 121510062301325) (lf 121510062301325)) (lf 7315726417)) (node (node (lf 9740205152082650513412) (lf 783720904101576748) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071961176664227982) (lf 7822338316140471222316) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 8781695104366632828964) (lf 1761367) (lf 1761367)) (lf 9372063017957968363702)) (node (node (lf 10182981059645083369476) (lf 105563585773596) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279136297) (lf 85221681070094) (lf 66524279136297) (lf 66524279136297)) (node (lf 17114587295) (lf 17181802604) (lf 17114587295) (lf 17114587295)) (lf 3449251)) (node (node (lf 14966579351) (lf 12214403126) (lf 14966579351) (lf 14966579351)) (node (lf 55531042086981) (lf 140750642962500) (lf 55531042086981) (lf 55531042086981)) (lf 7986798631) (lf 3178821))) (node (node (node (lf 1335435) (lf 13087653934) (lf 1335435) (lf 1335435)) (node (lf 92919941079177) (lf 9150359766565317345310) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966988943) (lf 1153029266276384782) (lf 14966988943) (lf 14966988943)) (lf 66528305913909)) (node (node (lf 24740957888523) (lf 810743594935025710) (lf 24740957888523) (lf 24740957888523)) (node (lf 12282405043) (lf 1116991671688036404) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553853078) (lf 13153894456) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 136905775554793)) (node (node (lf 7822230220957683957892) (lf 116558836432926) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564827) (lf 1044920335634071572) (lf 1564827) (lf 1564827)) (lf 843877) (lf 3244303)) (node (node (lf 1351843) (lf 14362001480) (lf 1351843) (lf 1351843)) (node (lf 47833655336967) (lf 15838961772) (lf 47833655336967) (lf 47833655336967)) (lf 108807751456828358694338600) (lf 3391829))) (node (node (node (lf 13221568645) (lf 13691805772) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 6641602578033813061672) (lf 15772000427) (lf 15772000427)) (node (lf 5436448841) (lf 7305649325995941199894) (lf 5436448841) (lf 5436448841)) (lf 136905641074869)) (node (node (lf 918828891447050372) (lf 1144013269854871604) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 99517816152213) (lf 747682759421771784) (lf 99517816152213) (lf 99517816152213)) (node (lf 1663131) (lf 114362363281476) (lf 1663131) (lf 1663131)) (lf 16376496348)) (node (node (lf 12282159239) (lf 139649252048936) (lf 12282159239) (lf 12282159239)) (node (lf 4228309039) (lf 11007123492) (lf 4228309039) (lf 4228309039)) (lf 1925283) (lf 3490079)) (node (node (lf 99517413499013) (lf 136354475212896) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 90169080578056) (lf 57729259970569) (lf 57729259970569)) (lf 16040943819) (lf 3162467))) (node (node (node (lf 4764917767) (lf 783715955829489692) (lf 4764917767) (lf 4764917767)) (node (lf 1062944631225090188) (lf 810742495758942252) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135043605) (lf 891802890870915108) (lf 64327135043605) (lf 64327135043605)) (lf 136905775538391)) (node (node (lf 11745353871) (lf 963882476215304259) (lf 11745353871) (lf 11745353871)) (node (lf 100617327796375) (lf 698140415009931276) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832738461) (lf 135253218738246) (lf 14832738461) (lf 14832738461)) (lf 141304358969569)) (node (node (lf 253979) (lf 112161863598126) (lf 253979) (lf 253979)) (node (lf 9371810785588483047582) (lf 1098969578946330662) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 15638241477) (lf 3424565)) (node (node (lf 96218610196615) (lf 774704902646890524) (lf 96218610196615) (lf 96218610196615)) (node (lf 59928820162629) (lf 130851011411976) (lf 59928820162629) (lf 59928820162629)) (lf 7449960495) (lf 3342711)))) (node (node (node (node (lf 548883) (lf 10940039198) (lf 548883) (lf 548883)) (node (lf 57728185999399) (lf 6346436652957855711262) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886822541) (lf 127552744914956) (lf 130305886822541) (lf 130305886822541)) (lf 1657385143260479568)) (node (node (lf 11342520455) (lf 864785690750451747) (lf 11342520455) (lf 11342520455)) (node (lf 385069) (lf 9371909854331165917228) (lf 385069) (lf 385069)) (node (lf 12618104422856248672326) (lf 140748628885542) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 9372058511608756486326)) (node (node (lf 99516339626131) (lf 117658213859356) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524816023593) (lf 10403037198) (lf 66524816023593) (lf 66524816023593)) (node (lf 193520556818524) (lf 17181868148) (lf 193520556818524) (lf 193520556818524)) (lf 3178761)) (node (node (lf 15100797085) (lf 123157516910646) (lf 15100797085) (lf 15100797085)) (node (lf 97926681079912863791333380) (lf 1062958374113345606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257863) (lf 3162439))) (node (node (node (lf 872488965) (lf 12215148598) (lf 872488965) (lf 872488965)) (node (lf 92919873962120) (lf 7822203200455068467230) (lf 92919873962120) (lf 92919873962120)) (node (lf 16040681615) (lf 17181032462) (lf 16040681615) (lf 16040681615)) (lf 112434528969722038816768052)) (node (node (lf 42334217805837) (lf 95668450951214) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308953267) (lf 9371810780636921724982) (lf 16308953267) (lf 16308953267)) (node (lf 761931) (lf 1062963868517138488) (lf 761931) (lf 761931)) (lf 136905708437736)) (node (node (lf 47832446984211) (lf 139648580960286) (lf 47832446984211) (lf 47832446984211)) (node (lf 104465551409306) (lf 882790749182656534) (lf 104465551409306) (lf 104465551409306)) (lf 106994141370981130044981282) (lf 3277077)) (node (node (lf 1351717) (lf 116561923440716) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 1062977065811017832) (lf 15503909063) (lf 15503909063)) (lf 1117020816129425576) (lf 3490135))) (node (node (node (lf 11074183301) (lf 14362894422) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 7527046293573482151976) (lf 1417261) (lf 1417261)) (node (lf 15034097868) (lf 10066788374) (lf 15034097868) (lf 15034097868)) (lf 9150688575524852891828)) (node (node (lf 1171471) (lf 963870381587324982) (lf 1171471) (lf 1171471)) (node (lf 134152566751396) (lf 936833943771676680) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510321741) (lf 129755526299716) (lf 6510321741) (lf 6510321741)) (lf 14093884496544365527102)) (node (node (lf 118208171532435) (lf 105564659515436) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341871) (lf 1098968479434702884) (lf 8523341871) (lf 8523341871)) (lf 7315726437) (lf 3260709)) (node (node (lf 8412526037914533249156) (lf 6420178592157042720796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1663051) (lf 91268592222216) (lf 1663051) (lf 1663051)) (lf 7315693645) (lf 3457381))) (node (node (node (lf 11208302727) (lf 810734798842003486) (lf 11208302727) (lf 11208302727)) (node (lf 3154436111) (lf 7822239236948668891180) (lf 3154436111) (lf 3154436111)) (node (lf 12544308438262509764628) (lf 140748494667812) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 140204444672183)) (node (node (lf 12013707411) (lf 963886881576763476) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 882790748511567884) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338079) (lf 130855843250256) (lf 6510338079) (lf 6510338079)) (lf 17249018049)) (node (node (lf 1269899) (lf 136351119769646) (lf 1269899) (lf 1269899)) (node (lf 17181450430) (lf 114359611818040) (lf 17181450430) (lf 17181450430)) (lf 15906676901) (lf 3211577)) (node (node (lf 127004935774343) (lf 9150359765465805717532) (lf 127004935774343) (lf 127004935774343)) (node (lf 100344827939109294114947140) (lf 1153051256106614792) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 140203773485231) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 13087604776) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 9371702681051725103134) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132620) (lf 17181016076) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443662515)) (node (node (lf 2885804043) (lf 918828892922937388) (lf 2885804043) (lf 2885804043)) (node (lf 4362444841) (lf 9150404811357684154414) (lf 4362444841) (lf 4362444841)) (node (lf 135804116164807) (lf 114360350015526) (lf 135804116164807) (lf 135804116164807)) (lf 66528440295481)) (node (node (lf 14295474325) (lf 92369580261406) (lf 14295474325) (lf 14295474325)) (node (lf 499763) (lf 140747891392526) (lf 499763) (lf 499763)) (lf 141302345490641) (lf 3293449)) (node (node (lf 1843357) (lf 112163071557696) (lf 1843357) (lf 1843357)) (node (lf 125907840311429) (lf 140750777180230) (lf 125907840311429) (lf 125907840311429)) (lf 16040911015) (lf 3293511))) (node (node (node (lf 2483134469) (lf 12886237248) (lf 2483134469) (lf 2483134469)) (node (lf 127554691580040) (lf 9150395795362336374814) (lf 127554691580040) (lf 127554691580040)) (node (lf 1071978771065159878) (lf 107762072190996) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 136905641320629)) (node (node (lf 112710479093899) (lf 918841538044854318) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638579221) (lf 9150539929242110165056) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810643) (lf 15972810808) (lf 1810643) (lf 1810643)) (lf 1007723)) (node (node (lf 10256632915856606773254) (lf 100066832859176) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4094074925) (lf 1044920335768289302) (lf 4094074925) (lf 4094074925)) (lf 1876163) (lf 3293463)) (node (node (lf 88255274414894044227608610) (lf 139651667968076) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 44535120453701) (lf 140753058881640) (lf 44535120453701) (lf 44535120453701)) (lf 136355080077480) (lf 3318163))) (node (node (node (lf 1006706695) (lf 15033983072) (lf 1006706695) (lf 1006706695)) (node (lf 7315234829) (lf 6715398561528040243240) (lf 7315234829) (lf 7315234829)) (node (lf 16309199059) (lf 127553416003606) (lf 16309199059) (lf 16309199059)) (lf 69827109511223)) (node (node (lf 1215988393071165446) (lf 954868679756505152) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1499191) (lf 1044920334828765192) (lf 1499191) (lf 1499191)) (node (lf 6241755165) (lf 17181474884) (lf 6241755165) (lf 6241755165)) (lf 1153061708850118878)) (node (node (lf 118209782210711) (lf 117659287601196) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575583) (lf 91269867438118) (lf 12953575583) (lf 12953575583)) (lf 7315693637) (lf 3227943)) (node (node (lf 30239724199943) (lf 7895918118056491204636) (lf 30239724199943) (lf 30239724199943)) (node (lf 1679563) (lf 7674728314962298044424) (lf 1679563) (lf 1679563)) (lf 130307900154029) (lf 3457393))) (node (node (node (lf 13355835527) (lf 918821190502998046) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 7527136367765052981292) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510330671253) (lf 8560181053094384680996) (lf 121510330671253) (lf 121510330671253)) (lf 140204310421719)) (node (node (lf 7748434236364146507923) (lf 1144031961552699459) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220161174) (lf 1044920335097200652) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101321431) (lf 8707908152260916215888) (lf 15101321431) (lf 15101321431)) (lf 3162371)) (node (node (lf 10478164998020038606860) (lf 12080185396) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 614467) (lf 891820488761327684) (lf 614467) (lf 614467)) (lf 1892455) (lf 3522875)) (node (node (lf 8486322024707362447522) (lf 7822203199355556839452) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100344827939109294114897932) (lf 6051207673089068548108) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040911023) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 13087637548) (lf 1204359) (lf 1204359)) (node (lf 3825541129) (lf 7084324430306089467934) (lf 3825541129) (lf 3825541129)) (node (lf 14966988999) (lf 90169483231246) (lf 14966988999) (lf 14966988999)) (lf 1108019665060905138)) (node (node (lf 11476787339) (lf 1116987273641295907) (lf 11476787339) (lf 11476787339)) (node (lf 1369129474180087848) (lf 819754093060210740) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1108007568553951430) (lf 135251071254566) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1693419988264583224)) (node (node (lf 99516339626117) (lf 100066161770526) (lf 99516339626117) (lf 99516339626117)) (node (lf 1007679) (lf 891797948303196180) (lf 1007679) (lf 1007679)) (lf 15101305041) (lf 3244301)) (node (node (lf 303139) (lf 136352327729216) (lf 303139) (lf 303139)) (node (lf 1026937276495052932) (lf 1062963871671484496) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1908841) (lf 3293515))) (node (node (node (lf 4630814725) (lf 1597512) (lf 4630814725) (lf 4630814725)) (node (lf 7181033515) (lf 9371864810638310735902) (lf 7181033515) (lf 7181033515)) (node (lf 1071978771065127054) (lf 17181081620) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 16712114389)) (node (node (lf 112711552835717) (lf 107214463893556) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864341) (lf 9150539935839179931724) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827019) (lf 140753058463800) (lf 1827019) (lf 1827019)) (lf 140753864851676)) (node (node (lf 14429642899) (lf 116559507521576) (lf 14429642899) (lf 14429642899)) (node (lf 4362592311) (lf 747687708499165220) (lf 4362592311) (lf 4362592311)) (lf 1892547) (lf 3522845)) (node (node (lf 95119098552453) (lf 139652204838996) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120453641) (lf 1152999579059339272) (lf 44535120453641) (lf 44535120453641)) (lf 109412288176133265261412394) (lf 3473761))) (node (node (node (lf 1543626759) (lf 17046683683) (lf 1543626759) (lf 1543626759)) (node (lf 130303739076749) (lf 7822284270745919422504) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309182611) (lf 7305658340891777351716) (lf 16309182611) (lf 16309182611)) (lf 69826975031351)) (node (node (lf 11745222795) (lf 116561319460936) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508503) (lf 1107970729612066824) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832804045) (lf 127556637229126) (lf 14832804045) (lf 14832804045)) (lf 1148553160883421374)) (node (node (lf 1237129) (lf 98967723868206) (lf 1237129) (lf 1237129)) (node (lf 17114325175) (lf 11141341222) (lf 17114325175) (lf 17114325175)) (lf 6778560549) (lf 3195179)) (node (node (lf 88859811084653856798556166) (lf 7527028272577902870556) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663115) (lf 108860778528776) (lf 1663115) (lf 1663115)) (lf 15906480301) (lf 3277173))) (node (node (node (lf 7305658333200028598407) (lf 878296496611885096) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 855780147877691534) (lf 9150449846254446313516) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098999269653364884) (lf 130852890460196) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140204310323383)) (node (node (lf 29139004465157) (lf 94568469331996) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953558581) (lf 140747891376140) (lf 35737953558581) (lf 35737953558581)) (node (lf 17114587351) (lf 135255500439656) (lf 17114587351) (lf 17114587351)) (lf 3227907)) (node (node (lf 10551960965571011592206) (lf 123157382692916) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 1062957274601717828) (lf 1663171) (lf 1663171)) (lf 7986864231) (lf 3440961)) (node (node (lf 1384489) (lf 7084369465202851627036) (lf 1384489) (lf 1384489)) (node (lf 121510062301381) (lf 90169349013516) (lf 121510062301381) (lf 121510062301381)) (lf 7449976913) (lf 3539327))))) (node (node (node (node (node (lf 548869) (lf 10940022812) (lf 548869) (lf 548869)) (node (lf 2751782921) (lf 7822338307344378200092) (lf 2751782921) (lf 2751782921)) (node (lf 130306155323533) (lf 1153030365653811212) (lf 130306155323533) (lf 130306155323533)) (lf 893033)) (node (node (lf 9740205152082650513412) (lf 783720897659125804) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8781505959233624260750) (lf 9371864818334892130348) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003847) (lf 1153049058962374692) (lf 65426781003847) (lf 65426781003847)) (lf 9372063017957968232630)) (node (node (lf 10537312403) (lf 10469572636) (lf 10537312403) (lf 10537312403)) (node (lf 35737953542185) (lf 882790748645785614) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843297) (lf 135255903092846) (lf 1843297) (lf 1843297)) (lf 3482023)) (node (node (lf 12819095695) (lf 112162400469046) (lf 12819095695) (lf 12819095695)) (node (lf 46734412128261) (lf 936857584546742342) (lf 46734412128261) (lf 46734412128261)) (lf 6912794663) (lf 3195205))) (node (node (node (lf 1597579) (lf 12080930868) (lf 1597579) (lf 1597579)) (node (lf 128104447402149) (lf 9371720695450234617886) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040730767) (lf 127552879132686) (lf 16040730767) (lf 16040730767)) (lf 13724918087124272316500)) (node (node (lf 42333143932939) (lf 819750793317302307) (lf 42333143932939) (lf 42333143932939)) (node (lf 12148170899) (lf 7822284278442500816950) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 13288128568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141303956300009)) (node (node (lf 1237015) (lf 117658348077086) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 1071941933398343700) (lf 1466539) (lf 1466539)) (lf 942181) (lf 3293455)) (node (node (lf 1368227) (lf 15033172040) (lf 1368227) (lf 1368227)) (node (lf 12027736542807803314182) (lf 15973179502) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 136904835915945) (lf 3539285))) (node (node (node (lf 10000375941) (lf 14228414548) (lf 10000375941) (lf 10000375941)) (node (lf 11745452171) (lf 6715389554328785485864) (lf 11745452171) (lf 11745452171)) (node (lf 6510223437) (lf 90170020102166) (lf 6510223437) (lf 6510223437)) (lf 16443547861)) (node (node (lf 918828892453707914) (lf 107214598111286) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702322573461) (lf 85221278416904) (lf 134702322573461) (lf 134702322573461)) (node (lf 999920077649821850) (lf 8560226106682844512324) (lf 999920077649821850) (lf 999920077649821850)) (lf 2089087)) (node (node (lf 14429642887) (lf 95669054717996) (lf 14429642887) (lf 14429642887)) (node (lf 4228309023) (lf 1044925283906158628) (lf 4228309023) (lf 4228309023)) (lf 1990851) (lf 3178789)) (node (node (lf 125906229502117) (lf 139653010145376) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 8560027915313891016712) (lf 57729796874249) (lf 57729796874249)) (lf 1071986469458493610) (lf 3195235))) (node (node (node (lf 4765048839) (lf 878297595318222876) (lf 4765048839) (lf 4765048839)) (node (lf 129753983254668) (lf 7527082324569524437036) (lf 129753983254668) (lf 129753983254668)) (node (lf 12544308438262509879364) (lf 11006312484) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 136905775538359)) (node (node (lf 783713206178758790) (lf 963882483530252364) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968418983) (lf 738675560435449868) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810589) (lf 17181491270) (lf 1810589) (lf 1810589)) (lf 141304358969537)) (node (node (lf 1286299) (lf 116559910174766) (lf 1286299) (lf 1286299)) (node (lf 1581121) (lf 140748629696550) (lf 1581121) (lf 1581121)) (lf 15638241445) (lf 3359031)) (node (node (lf 127005338443943) (lf 7527046286976412385308) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388872717) (lf 134149546344456) (lf 44535388872717) (lf 44535388872717)) (lf 8523735143) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10603749406) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 6715371534432717832222) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898132676) (lf 129751768203276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986913395)) (node (node (lf 11342520453) (lf 94568939323436) (lf 11342520453) (lf 11342520453)) (node (lf 4362461225) (lf 9372062976718496792620) (lf 4362461225) (lf 4362461225)) (node (lf 12617996332616565440534) (lf 107763280150566) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 2039929)) (node (node (lf 117108525670547) (lf 123155772080156) (lf 117108525670547) (lf 117108525670547)) (node (lf 11511056563710617616424) (lf 1044920335231418382) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1585320401457348688) (lf 17181884534) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3211529)) (node (node (lf 1581215) (lf 136351656640566) (lf 1581215) (lf 1581215)) (node (lf 97926681115941660810297348) (lf 1071965573368102982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638257831) (lf 3211591))) (node (node (node (lf 2483101701) (lf 12214362166) (lf 2483101701) (lf 2483101701)) (node (lf 127554691580068) (lf 7895990176750040891422) (lf 127554691580068) (lf 127554691580068)) (node (lf 16040845511) (lf 1153052356020912142) (lf 16040845511) (lf 16040845511)) (lf 13724918087123332661300)) (node (node (lf 9887652997285959254020) (lf 95662344003630) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16308920467) (lf 1116992771199664182) (lf 16308920467) (lf 16308920467)) (node (lf 778323) (lf 1071971067906097208) (lf 778323) (lf 778323)) (lf 140754200477928)) (node (node (lf 30238650327047) (lf 94569274638376) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362575925) (lf 891797948437413910) (lf 4362575925) (lf 4362575925)) (lf 1892581) (lf 3162391)) (node (node (lf 29140078370853) (lf 117661435084876) (lf 29140078370853) (lf 29140078370853)) (node (lf 14430036103) (lf 1071984265065775208) (lf 14430036103) (lf 14430036103)) (lf 128108541542568) (lf 3359067))) (node (node (node (lf 13221666949) (lf 15033172003) (lf 13221666949) (lf 13221666949)) (node (lf 3020251173) (lf 7822194198753371848744) (lf 3020251173) (lf 3020251173)) (node (lf 1728595) (lf 107762206408726) (lf 1728595) (lf 1728595)) (lf 2023543)) (node (node (lf 25840603750411) (lf 105557948653632) (lf 25840603750411) (lf 25840603750411)) (node (lf 134152566751380) (lf 9127026696) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510321693) (lf 130855037943876) (lf 6510321693) (lf 6510321693)) (lf 115457101795695841518534718)) (node (node (lf 118209782145171) (lf 11543314476) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341855) (lf 1098968477287219236) (lf 8523341855) (lf 8523341855)) (lf 7852597349) (lf 3309861)) (node (node (lf 8412526040113556504708) (lf 6715326497336932417564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7181279307) (lf 8560036922513145774088) (lf 7181279307) (lf 7181279307)) (lf 7315497005) (lf 3178857))) (node (node (node (lf 13355786375) (lf 819741998096760862) (lf 13355786375) (lf 13355786375)) (node (lf 7449468967) (lf 9150404810258172526636) (lf 7449468967) (lf 7449468967)) (node (lf 134704470319301) (lf 107763145932836) (lf 134704470319301) (lf 134704470319301)) (lf 136905775440087)) (node (node (lf 14161191059) (lf 1144030866671910996) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 891797947766325260) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523604055) (lf 134154378182736) (lf 8523604055) (lf 8523604055)) (lf 17248821441)) (node (node (lf 1286173) (lf 139649654702126) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 1269816) (lf 1597507) (lf 1597507)) (lf 16443547845) (lf 3277113)) (node (node (lf 100617059360903) (lf 9371720694350722990108) (lf 100617059360903) (lf 100617059360903)) (node (lf 100344237589254090412032012) (lf 1153052355618258952) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040943791) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 11543085091) (lf 1335429) (lf 1335429)) (node (lf 31338833158153) (lf 6420241643651337650206) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854107422429315212) (lf 1153051256375050252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577880275)) (node (node (lf 9597722763) (lf 918841537910636588) (lf 9597722763) (lf 9597722763)) (node (lf 368681) (lf 9371810776238875213870) (lf 368681) (lf 368681)) (node (lf 118211661586583) (lf 127554489745446) (lf 118211661586583) (lf 118211661586583)) (lf 66528306077753)) (node (node (lf 12147925125) (lf 94568603549726) (lf 12147925125) (lf 12147925125)) (node (lf 499739) (lf 698140415546802196) (lf 499739) (lf 499739)) (lf 15101321425) (lf 3326217)) (node (node (lf 15101075613) (lf 116561118134336) (lf 15101075613) (lf 15101075613)) (node (lf 1026937276964839618) (lf 140750776918086) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 16577781959) (lf 3342663))) (node (node (node (lf 4630618117) (lf 12885450816) (lf 4630618117) (lf 4630618117)) (node (lf 127554691563656) (lf 9150404802561591132190) (lf 127554691563656) (lf 127554691563656)) (node (lf 999913480043151502) (lf 108861583835156) (lf 999913480043151502) (lf 999913480043151502)) (lf 16443662549)) (node (node (lf 112711552835723) (lf 963865983540813870) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864371) (lf 9150548936441364922432) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810635) (lf 16375513144) (lf 1810635) (lf 1810635)) (lf 17248985325)) (node (node (lf 10256777044238822162438) (lf 105564391079976) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074909) (lf 1071941933532561430) (lf 4094074909) (lf 4094074909)) (lf 1876131) (lf 3375389)) (node (node (lf 88255274378863047984037892) (lf 117661971955796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259987013) (lf 1071986464089030764) (lf 57729259987013) (lf 57729259987013)) (lf 7449976939) (lf 3375457))) (node (node (node (lf 1543577607) (lf 16643981347) (lf 1543577607) (lf 1543577607)) (node (lf 59926403915789) (lf 783718698971414568) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916691) (lf 135249997512726) (lf 14295916691) (lf 14295916691)) (lf 66528440148023)) (node (node (lf 1215997189164187654) (lf 963875879145463872) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 31339772796951) (lf 1062934733338279944) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101305045) (lf 1153055658179723332) (lf 15101305045) (lf 15101305045)) (lf 1153061708850118846)) (node (node (lf 118209782145159) (lf 123156845821996) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114341567) (lf 882796796832153638) (lf 17114341567) (lf 17114341567)) (lf 7315693605) (lf 3260711)) (node (node (lf 56628540203047) (lf 9371657643955939688476) (lf 56628540203047) (lf 56628540203047)) (node (lf 15772262603) (lf 107761266884616) (lf 15772262603) (lf 15772262603)) (lf 15906676941) (lf 3482023))) (node (node (node (lf 11208417415) (lf 954849988058832926) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 7822284272944942678060) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470204565) (lf 114360215797796) (lf 134704470204565) (lf 134704470204565)) (lf 140204310421687)) (node (node (lf 1220629) (lf 1144031966183538774) (lf 1220629) (lf 1220629)) (node (lf 1107986125593821334) (lf 1062934733606715404) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843423) (lf 129757942218856) (lf 1843423) (lf 1843423)) (lf 3187075)) (node (node (lf 10537312397) (lf 112162266251316) (lf 10537312397) (lf 10537312397)) (node (lf 680003) (lf 936856485035114564) (lf 680003) (lf 680003)) (lf 7986815079) (lf 3350935)) (node (node (lf 8486285992611741450374) (lf 9371729701549977747484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724082885) (lf 82472767504396) (lf 114912724082885) (lf 114912724082885)) (lf 17114718383) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 11677319203) (lf 1335431) (lf 1335431)) (node (lf 7046897705) (lf 7527046288075924013086) (lf 7046897705) (lf 7046897705)) (node (lf 16040730823) (lf 1153012773601722382) (lf 16040730823) (lf 16040730823)) (lf 2007157)) (node (node (lf 13624270987) (lf 1116987273641484332) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 7527091336166825705524) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 17181229094) (lf 999917328870719638) (lf 999917328870719638)) (lf 1693419988264484920)) (node (node (lf 117108525670533) (lf 105563719991326) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178124558540946620442) (lf 936833944576983060) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 17248821469) (lf 3293453)) (node (node (lf 319523) (lf 139650862661696) (lf 319523) (lf 319523)) (node (lf 8412670172895966150788) (lf 1071971070926241872) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8121032777) (lf 3375437))) (node (node (node (lf 9463472261) (lf 13690830883) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 9371909846634584522782) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770662473870) (lf 6125057705276382412822) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16712114357)) (node (node (lf 112711552966797) (lf 918833285130903604) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987297813) (lf 698134917183275016) (lf 64324987297813) (lf 64324987297813)) (node (lf 1826971) (lf 7674737355146901635140) (lf 1826971) (lf 1826971)) (lf 17181868268)) (node (node (lf 10671546503) (lf 117659019165736) (lf 10671546503) (lf 10671546503)) (node (lf 4362592303) (lf 90170355810340) (lf 4362592303) (lf 4362592303)) (lf 1892515) (lf 3359007)) (node (node (lf 125905692598437) (lf 123159664394326) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259986953) (lf 81372987424776) (lf 57729259986953) (lf 57729259986953)) (lf 16040960235) (lf 3490145))) (node (node (node (lf 2617368583) (lf 17046986878) (lf 2617368583) (lf 2617368583)) (node (lf 95119165653132) (lf 9150449844055423057960) (lf 95119165653132) (lf 95119165653132)) (node (lf 8929188018558074372242) (lf 91270471270436) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 113039213253971786519593014)) (node (node (lf 96217938911367) (lf 117658683621448) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633159703) (lf 140747891343368) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810645) (lf 129755660517446) (lf 1810645) (lf 1810645)) (lf 17249067257)) (node (node (lf 1220745) (lf 100067235512366) (lf 1220745) (lf 1220745)) (node (lf 12819226783) (lf 1044926383417786406) (lf 12819226783) (lf 12819226783)) (lf 107598678076773038304034852) (lf 3244337)) (node (node (lf 88859811120682653817520134) (lf 6420241642551826022428) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15772246155) (lf 114358336749576) (lf 15772246155) (lf 15772246155)) (lf 1067481769849749676) (lf 3211639))) (node (node (node (lf 1122313) (lf 810740296400142376) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260774) (lf 9371810775139363586092) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098995421161226388) (lf 134151425392676) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204310192311)) (node (node (lf 46731190509573) (lf 95667980976156) (lf 46731190509573) (lf 46731190509573)) (node (lf 66524279136309) (lf 698140415144149006) (lf 66524279136309) (lf 66524279136309)) (node (lf 14967038111) (lf 17181769832) (lf 14967038111) (lf 14967038111)) (lf 3260675)) (node (node (lf 10551960982613777399830) (lf 136351522422836) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1728707) (lf 1071964473856475204) (lf 1728707) (lf 1728707)) (lf 7449927751) (lf 3506497)) (node (node (lf 2751782949) (lf 7822284264148849655836) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323589) (lf 1153011673955860492) (lf 130306155323589) (lf 130306155323589)) (lf 909421) (lf 1597475))))) (node (node (node (node (node (lf 90119) (lf 10469531676) (lf 90119) (lf 90119)) (node (lf 7046766631) (lf 9150503880653881835548) (lf 7046766631) (lf 7046766631)) (node (lf 130306960629957) (lf 114358605185036) (lf 130306960629957) (lf 130306960629957)) (lf 893009)) (node (node (lf 1188989886728839174) (lf 878297596391964716) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 3154485289) (lf 9150539918246993887276) (lf 3154485289) (lf 3154485289)) (node (lf 65426781003799) (lf 11140530214) (lf 65426781003799) (lf 65426781003799)) (lf 9150697582724241866934)) (node (node (lf 12147925139) (lf 112160655638556) (lf 12147925139) (lf 12147925139)) (node (lf 66524816023605) (lf 891797947900542990) (lf 66524816023605) (lf 66524816023605)) (node (lf 1585320401457348688) (lf 17181818990) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3547567)) (node (node (lf 8191210140077751713934) (lf 116560447045686) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 55530505150469) (lf 13288824902) (lf 55530505150469) (lf 55530505150469)) (lf 16040927463) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 12080144436) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 6715398556030482104350) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040681671) (lf 130851414065166) (lf 16040681671) (lf 16040681671)) (lf 13724918087124272316468)) (node (node (lf 24740957888517) (lf 819750794189783086) (lf 24740957888517) (lf 24740957888517)) (node (lf 16308936883) (lf 7896071254737473241142) (lf 16308936883) (lf 16308936883)) (node (lf 778333) (lf 13959299128) (lf 778333) (lf 778333)) (lf 141303956283625)) (node (node (lf 30238650327059) (lf 123155906297886) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466523) (lf 738675561106538518) (lf 1466523) (lf 1466523)) (lf 827427) (lf 3178773)) (node (node (lf 1400995) (lf 16643981384) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 2097307) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 136904835899561) (lf 3359063))) (node (node (node (lf 11074117765) (lf 14227767363) (lf 11074117765) (lf 11074117765)) (node (lf 15772016811) (lf 7084324435803647606824) (lf 15772016811) (lf 15772016811)) (node (lf 6510223433) (lf 8560027923010472411158) (lf 6510223433) (lf 6510223433)) (lf 16443547829)) (node (node (lf 7527046286980775231620) (lf 954863182198366262) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 882790748243132424) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 8707800059272789360708) (lf 1810525) (lf 1810525)) (lf 14093884496544902529118)) (node (node (lf 14429905047) (lf 98967589650476) (lf 14429905047) (lf 14429905047)) (node (lf 8523341879) (lf 1062939682415673380) (lf 8523341879) (lf 8523341879)) (lf 1990819) (lf 3195173)) (node (node (lf 8412526040113757855906) (lf 139654620758136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12101532530700077023300) (lf 747672308692598792) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 1941613) (lf 3309923))) (node (node (node (lf 9597689991) (lf 107212853280796) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 7822230229749414133804) (lf 1433647) (lf 1433647)) (node (lf 12544200348022960848916) (lf 1044925280483213348) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 140204444672231)) (node (node (lf 1543675923) (lf 1117004865827602499) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418967) (lf 747682759690207244) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510338135) (lf 127557308317776) (lf 6510338135) (lf 6510338135)) (lf 141304358772929)) (node (node (lf 1302683) (lf 117659421818926) (lf 1302683) (lf 1302683)) (node (lf 1441187619047702584) (lf 107762541953080) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16443613413) (lf 3424567)) (node (node (lf 100616656707719) (lf 7822194192156302082076) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928820162573) (lf 135249057988616) (lf 59928820162573) (lf 59928820162573)) (lf 8523735087) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 13087522846) (lf 1106053) (lf 1106053)) (node (lf 3825541157) (lf 7084306415907579953182) (lf 3825541157) (lf 3825541157)) (node (lf 8117504253868195217548) (lf 130851279847436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577896691)) (node (node (lf 92368171745412) (lf 94562832375852) (lf 92368171745412) (lf 92368171745412)) (node (lf 385065) (lf 819750794525327406) (lf 385065) (lf 385065)) (node (lf 12618104422856248672278) (lf 1153029267886997542) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 66528440393833)) (node (node (lf 10537312389) (lf 136349911810076) (lf 10537312389) (lf 10537312389)) (node (lf 11511308765289750364200) (lf 1062934733740933134) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 193520556818512) (lf 3227913)) (node (node (lf 1843359) (lf 139650191573046) (lf 1843359) (lf 1843359)) (node (lf 125908377247941) (lf 1098987171132375110) (lf 125908377247941) (lf 125908377247941)) (lf 16577847527) (lf 3227975))) (node (node (node (lf 4630585349) (lf 13087719478) (lf 4630585349) (lf 4630585349)) (node (lf 1044928033423917192) (lf 9150368773764572102686) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14966907023) (lf 90169885884436) (lf 14966907023) (lf 14966907023)) (lf 16712114419)) (node (node (lf 9887797121270128132100) (lf 107214061240366) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8929043885775664726162) (lf 1008911876090298432) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825608356753915930) (lf 15570108472) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140754200461544)) (node (node (lf 47830836371463) (lf 95668786282536) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362575917) (lf 936833944711200790) (lf 4362575917) (lf 4362575917)) (lf 1925349) (lf 3211543)) (node (node (lf 55528894275589) (lf 123158993305676) (lf 55528894275589) (lf 55528894275589)) (node (lf 15503777927) (lf 1099005862830047336) (lf 15503777927) (lf 15503777927)) (lf 1117020816129425576) (lf 3391835))) (node (node (node (lf 13221798021) (lf 15033720928) (lf 13221798021) (lf 13221798021)) (node (lf 3020201997) (lf 9150359772062875484200) (lf 3020201997) (lf 3020201997)) (node (lf 5839167571) (lf 108861718052886) (lf 5839167571) (lf 5839167571)) (lf 69827109511283)) (node (node (lf 25840603750407) (lf 107215269199936) (lf 25840603750407) (lf 25840603750407)) (node (lf 1098977826827436180) (lf 10402988040) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241820749) (lf 134153572876356) (lf 6241820749) (lf 6241820749)) (lf 141304358953199)) (node (node (lf 100615985488007) (lf 112161729380396) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575607) (lf 1107975678689460260) (lf 12953575607) (lf 12953575607)) (lf 7047258181) (lf 3162407)) (node (node (lf 1368103) (lf 7084261378811794538524) (lf 1368103) (lf 1368103)) (node (lf 5167996939) (lf 9127264264) (lf 5167996939) (lf 5167996939)) (lf 15906726093) (lf 3359083))) (node (node (node (lf 10134610055) (lf 864777994370547742) (lf 10134610055) (lf 10134610055)) (node (lf 7449468943) (lf 9371765739143089799212) (lf 7449468943) (lf 7449468943)) (node (lf 117112149942421) (lf 1153029267752779812) (lf 117112149942421) (lf 117112149942421)) (lf 136905775440055)) (node (node (lf 12013723795) (lf 1008923977362178134) (lf 12013723795) (lf 12013723795)) (node (lf 855784546461073558) (lf 936833944040112140) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6376054815) (lf 135253889826896) (lf 6376054815) (lf 6376054815)) (lf 141303956119745)) (node (node (lf 10478164980977407000588) (lf 100067638165556) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 565315) (lf 127553751547960) (lf 565315) (lf 565315)) (lf 16443547813) (lf 3359035)) (node (node (lf 127005875364007) (lf 6715398554930970476572) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827885064449117683724) (lf 1152999579327774732) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 17114718439) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 11544059948) (lf 1597573) (lf 1597573)) (node (lf 57728185999397) (lf 6641602572536254922782) (lf 57728185999397) (lf 57728185999397)) (node (lf 8707854109071898083468) (lf 1153055654421626892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577880243)) (node (node (lf 11476770955) (lf 954857684640227372) (lf 11476770955) (lf 11476770955)) (node (lf 532525) (lf 7822338317239982850094) (lf 532525) (lf 532525)) (node (lf 135804653068487) (lf 129753513033766) (lf 135804653068487) (lf 135804653068487)) (lf 1693419988264583272)) (node (node (lf 14295408773) (lf 95668115193886) (lf 14295408773) (lf 14295408773)) (node (lf 1007677) (lf 738675560972320788) (lf 1007677) (lf 1007677)) (lf 17248821471) (lf 3178765)) (node (node (lf 1843393) (lf 117660629778496) (lf 1843393) (lf 1843393)) (node (lf 954875284410613892) (lf 13959913552) (lf 954875284410613892) (lf 954875284410613892)) (lf 16577781927) (lf 3424585))) (node (node (node (lf 2483200005) (lf 589859) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 7822284265248361283614) (lf 1400875) (lf 1400875)) (node (lf 1071971074081079438) (lf 114359142055956) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 16443662517)) (node (node (lf 95118293049477) (lf 1144009973803499566) (lf 95118293049477) (lf 95118293049477)) (node (lf 31339638464533) (lf 9371909865326282195008) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810587) (lf 16509747256) (lf 1810587) (lf 1810587)) (lf 17248919773)) (node (node (lf 10671546515) (lf 11274879016) (lf 10671546515) (lf 10671546515)) (node (lf 4094009373) (lf 1107970730551590934) (lf 4094009373) (lf 4094009373)) (lf 1925351) (lf 3391773)) (node (node (lf 88255274414891845003001860) (lf 123159530176596) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 40136939708425) (lf 76974940848136) (lf 40136939708425) (lf 40136939708425)) (lf 7315742795) (lf 3408225))) (node (node (node (lf 2617319431) (lf 16644333688) (lf 2617319431) (lf 2617319431)) (node (lf 95119232770189) (lf 7084369471799921393704) (lf 95119232770189) (lf 95119232770189)) (node (lf 16309215443) (lf 17181098006) (lf 16309215443) (lf 16309215443)) (lf 69826975260759)) (node (node (lf 96217938911371) (lf 112155286896675) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772698647) (lf 1071941932593037320) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101305037) (lf 114362497499206) (lf 15101305037) (lf 15101305037)) (lf 1153061708849987774)) (node (node (lf 7896026205551422750854) (lf 136350985551916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292335) (lf 891803996086911014) (lf 12819292335) (lf 12819292335)) (lf 7852564549) (lf 3309863)) (node (node (lf 88858040197222780681601030) (lf 6346436651858344083484) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980235) (lf 1153029265873731592) (lf 13758980235) (lf 13758980235)) (lf 15906676909) (lf 3178869))) (node (node (node (lf 13355901063) (lf 1116979577060089886) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 7896071249239915102252) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269653364932) (lf 127554355527716) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 135805995245751)) (node (node (lf 29139004465171) (lf 86871887822876) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107989974220062870) (lf 1071941932861472780) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 17114603743) (lf 130857453863016) (lf 17114603743) (lf 17114603743)) (lf 3195139)) (node (node (lf 990878240020267148) (lf 116560312827956) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1614019) (lf 13154607172) (lf 1614019) (lf 1614019)) (lf 7047274567) (lf 3375425)) (node (node (lf 8486322021408760414342) (lf 6715425576528734748700) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130305886871749) (lf 1153003977374351372) (lf 130305886871749) (lf 130305886871749)) (lf 1144045712696983726) (lf 3441023)))) (node (node (node (node (lf 1597575) (lf 11678277678) (lf 1597575) (lf 1597575)) (node (lf 7046766601) (lf 7822194193255813709854) (lf 7046766601) (lf 7046766601)) (node (lf 14027382927) (lf 9529917454) (lf 14027382927) (lf 14027382927)) (lf 66528306159669)) (node (node (lf 7453250302387237781643) (lf 1144008871808172067) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 9371810779537410097204) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 1153049059096592422) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1693419988130267192)) (node (node (lf 117110136348821) (lf 10603790366) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564851) (lf 10403086356) (lf 1564851) (lf 1564851)) (lf 17248821457) (lf 3162383)) (node (node (lf 352291) (lf 13690830920) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 1098992668690514000) (lf 1630279) (lf 1630279)) (lf 8121032745) (lf 3391821))) (node (node (node (lf 10000343173) (lf 13691543628) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 9372062969021915398174) (lf 11745468587) (lf 11745468587)) (node (lf 1712209) (lf 738672806019235862) (lf 1712209) (lf 1712209)) (lf 136905641205973)) (node (node (lf 774704907278172292) (lf 954862082686738484) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337380) (lf 698136016694919176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728715) (lf 108864805060676) (lf 1728715) (lf 1728715)) (lf 17181868252)) (node (node (lf 12282224791) (lf 123156577386536) (lf 12282224791) (lf 12282224791)) (node (lf 4362592287) (lf 882795697320525860) (lf 4362592287) (lf 4362592287)) (lf 1990891) (lf 3408159)) (node (node (lf 99517145063557) (lf 136353804124246) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874309) (lf 82472499068936) (lf 57729796874309) (lf 57729796874309)) (lf 15906726091) (lf 3514795))) (node (node (node (lf 4764852231) (lf 17046683715) (lf 4764852231) (lf 4764852231)) (node (lf 129753983303844) (lf 918826688061177896) (lf 129753983303844) (lf 129753983303844)) (node (lf 1744981) (lf 8560036937906308562980) (lf 1744981) (lf 1744981)) (lf 113038991888536552793096246)) (node (node (lf 10671480967) (lf 117660831105096) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407855654) (lf 698136016963354636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832803997) (lf 130855172161606) (lf 14832803997) (lf 14832803997)) (lf 17249067233)) (node (node (lf 10067542152) (lf 105564793733166) (lf 10067542152) (lf 10067542152)) (node (lf 17114325167) (lf 1062940781927301158) (lf 17114325167) (lf 17114325167)) (lf 15906709733) (lf 3195187)) (node (node (lf 88859811120685952352403462) (lf 6715389547731715719196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 8560226073697495678984) (lf 1679437) (lf 1679437)) (lf 1957999) (lf 3252619))) (node (node (node (lf 1188972292462395396) (lf 819747494782369827) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1071952929991475342) (lf 918828887084433452) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9003002017000365523092) (lf 135250937036836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 135805189939383)) (node (node (lf 46732801187861) (lf 98966515908636) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737953558569) (lf 738675560569667598) (lf 35737953558569) (lf 35737953558569)) (node (lf 2089183) (lf 134156257230956) (lf 2089183) (lf 2089183)) (lf 3293443)) (node (node (lf 10551960982613777399822) (lf 139650057355316) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1613893) (lf 1098986071620747332) (lf 1613893) (lf 1613893)) (lf 7449927719) (lf 3522881)) (node (node (lf 31338833174565) (lf 9150449837458353291292) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912724033677) (lf 1153012773467504652) (lf 114912724033677) (lf 114912724033677)) (lf 909417) (lf 107214463729699))))) (node (node (node (node (node (lf 548871) (lf 13087506460) (lf 548871) (lf 548871)) (node (lf 31338833174537) (lf 9372062967922403770396) (lf 31338833174537) (lf 31338833174537)) (node (lf 121509793800333) (lf 1153035863212032012) (lf 121509793800333) (lf 121509793800333)) (lf 860241)) (node (node (lf 1188989886728839172) (lf 819749693805658147) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 4362461229) (lf 9371900847131911159852) (lf 4362461229) (lf 4362461229)) (node (lf 65426780905495) (lf 1044926379994841126) (lf 65426780905495) (lf 65426780905495)) (lf 9372063017957162926262)) (node (node (lf 14295408787) (lf 116558702215196) (lf 14295408787) (lf 14295408787)) (node (lf 66524279119913) (lf 936833944174329870) (lf 66524279119913) (lf 66524279119913)) (node (lf 1585320401457348688) (lf 135256305746036) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3383707)) (node (node (lf 1302685) (lf 117659958689846) (lf 1302685) (lf 1302685)) (node (lf 97926090784102505085681668) (lf 1044943975603830854) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16577798375) (lf 3293509))) (node (node (node (lf 1089541) (lf 12214255651) (lf 1089541) (lf 1089541)) (node (lf 128104447385737) (lf 7527055295275178770462) (lf 128104447385737) (lf 128104447385737)) (node (lf 13624729743) (lf 135249460641806) (lf 13624729743) (lf 13624729743)) (lf 13724918087124272185396)) (node (node (lf 42333143932933) (lf 95662343831587) (lf 42333143932933) (lf 42333143932933)) (node (lf 12282388627) (lf 9150449851752004452406) (lf 12282388627) (lf 12282388627)) (node (lf 761939) (lf 1044949469739221048) (lf 761939) (lf 761939)) (lf 140754200477940)) (node (node (lf 47830836371475) (lf 136350046027806) (lf 47830836371475) (lf 47830836371475)) (node (lf 1400987) (lf 747682760361295894) (lf 1400987) (lf 1400987)) (lf 942183) (lf 3195157)) (node (node (lf 1466531) (lf 17046683720) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 2097275) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 136355080093924) (lf 3424599))) (node (node (node (lf 13221601413) (lf 14362001475) (lf 13221601413) (lf 13221601413)) (node (lf 15771984011) (lf 774711499716657192) (lf 15771984011) (lf 15771984011)) (node (lf 15101206733) (lf 9076536757075279380502) (lf 15101206733) (lf 15101206733)) (lf 16443416757)) (node (node (lf 918828892453707908) (lf 954870335600754742) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 99517749035156) (lf 891797947497889800) (lf 99517749035156) (lf 99517749035156)) (node (lf 6510321749) (lf 127556503011396) (lf 6510321749) (lf 6510321749)) (lf 14093884496544902398014)) (node (node (lf 100615985488019) (lf 100067101294636) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243487) (lf 1071946881670430756) (lf 4228243487) (lf 4228243487)) (lf 8929278100447367282850) (lf 3227941)) (node (node (lf 8412490009117514285188) (lf 6346391615862070296604) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12101532530700077006856) (lf 7674593206973476683784) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 7315742797) (lf 3342691))) (node (node (node (lf 10134560903) (lf 774706001822973982) (lf 10134560903) (lf 10134560903)) (node (lf 3154468879) (lf 7084369473998944649260) (lf 3154468879) (lf 3154468879)) (node (lf 12544308438262509879316) (lf 1107975676205924388) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 140204444672215)) (node (node (lf 3422740499) (lf 963886874261880899) (lf 3422740499) (lf 3422740499)) (node (lf 105015642742935) (lf 85221546852364) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523620447) (lf 129756331606096) (lf 8523620447) (lf 8523620447)) (lf 17249018081)) (node (node (lf 1269907) (lf 123156980039726) (lf 1269907) (lf 1269907)) (node (lf 17248559295) (lf 108862053597240) (lf 17248559295) (lf 17248559295)) (lf 15906676933) (lf 3178809)) (node (node (lf 127005875314855) (lf 7895981168451274506268) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928551661581) (lf 17180983304) (lf 59928551661581) (lf 59928551661581)) (lf 17114718443) (lf 3539321)))) (node (node (node (node (lf 1138821) (lf 11275624488) (lf 1138821) (lf 1138821)) (node (lf 2751766537) (lf 7822176178857304195102) (lf 2751766537) (lf 2751766537)) (node (lf 8707800064226900869260) (lf 135249326424076) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443662547)) (node (node (lf 1006739467) (lf 107213927022636) (lf 1006739467) (lf 1006739467)) (node (lf 532527) (lf 7822239238048180518958) (lf 532527) (lf 532527)) (node (lf 103367511432038389123694614) (lf 108862791794726) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 66528440393785)) (node (node (lf 12147990677) (lf 139648446742556) (lf 12147990677) (lf 12147990677)) (node (lf 516157) (lf 1071941932995690510) (lf 516157) (lf 516157)) (lf 193520556802128) (lf 3260681)) (node (node (lf 1581213) (lf 12885491776) (lf 1581213) (lf 1581213)) (node (lf 117111747289221) (lf 1107994370387132486) (lf 117111747289221) (lf 117111747289221)) (lf 16040911047) (lf 3260743))) (node (node (node (lf 1409392645) (lf 12885426211) (lf 1409392645) (lf 1409392645)) (node (lf 1044928033423917192) (lf 9371729702649489375262) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040648847) (lf 9932570644) (lf 16040648847) (lf 16040648847)) (lf 136905641320661)) (node (node (lf 95118293049483) (lf 918829992434565166) (lf 95118293049483) (lf 95118293049483)) (node (lf 1482805) (lf 7822338327135587500096) (lf 1482805) (lf 1482805)) (node (lf 1827037) (lf 15838576696) (lf 1827037) (lf 1827037)) (lf 1040507)) (node (node (lf 47832447049751) (lf 98967321215016) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575901) (lf 10403102742) (lf 4362575901) (lf 4362575901)) (lf 1990885) (lf 3277079)) (node (node (lf 88253503491431971867082756) (lf 136353133035596) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575395639430) (lf 1108013062084804712) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 136355080093864) (lf 3490139))) (node (node (node (lf 1105927) (lf 15033172035) (lf 1105927) (lf 1105927)) (node (lf 7315234853) (lf 9371720700947792756776) (lf 7315234853) (lf 7315234853)) (node (lf 14430150867) (lf 114359276273686) (lf 14430150867) (lf 14430150867)) (lf 69827109511255)) (node (node (lf 9961448981879698046982) (lf 918839882200670272) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134152566636692) (lf 9127813128) (lf 134152566636692) (lf 134152566636692)) (node (lf 6241820701) (lf 135253084520516) (lf 6241820701) (lf 6241820701)) (lf 141304358953183)) (node (node (lf 118208171532423) (lf 116559775957036) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575599) (lf 140748495478820) (lf 12953575599) (lf 12953575599)) (lf 7047258149) (lf 3211559)) (node (node (lf 30239724216359) (lf 7822131141761518780444) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328511995280900106) (lf 1044909887320424456) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 15906726061) (lf 3285391))) (node (node (node (lf 11208351879) (lf 107212987498526) (lf 11208351879) (lf 11208351879)) (node (lf 25841409253391) (lf 864785691287486508) (lf 25841409253391) (lf 25841409253391)) (node (lf 134705007206597) (lf 108862657576996) (lf 134705007206597) (lf 134705007206597)) (lf 136905775308983)) (node (node (lf 14161207443) (lf 1117010363385823299) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220161190) (lf 10403020812) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8523603999) (lf 17181573200) (lf 8523603999) (lf 8523603999)) (lf 1157564758855778496)) (node (node (lf 10478164998020038606868) (lf 105565196386356) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 581699) (lf 135250333057080) (lf 581699) (lf 581699)) (lf 15369543845) (lf 3391803)) (node (node (lf 6715398561535624495238) (lf 7527055294175667142684) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100344827939109294114947084) (lf 1153002877862707212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140203773452463) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 11543273516) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 6715389548831227346974) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027415751) (lf 6125057700878335901710) (lf 14027415751) (lf 14027415751)) (lf 16309182643)) (node (node (lf 13624254603) (lf 963864884029186092) (lf 13624254603) (lf 13624254603)) (node (lf 532521) (lf 9372062977818008420398) (lf 532521) (lf 532521)) (node (lf 135804116066455) (lf 134151559610406) (lf 135804116066455) (lf 135804116066455)) (lf 13872496543863466164280)) (node (node (lf 14295670933) (lf 98966650126366) (lf 14295670933) (lf 14295670933)) (node (lf 516123) (lf 882790749048438804) (lf 516123) (lf 516123)) (lf 141302345474257) (lf 3195149)) (node (node (lf 123158188507292) (lf 123158187999296) (lf 123158188507292) (lf 123158188507292)) (node (lf 1026932878448541828) (lf 1044949473161969744) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 15503777959) (lf 3457353))) (node (node (node (lf 4630683653) (lf 1335368) (lf 4630683653) (lf 4630683653)) (node (lf 3154485291) (lf 9371810767442782191646) (lf 3154485291) (lf 3154485291)) (node (lf 1071978771065159822) (lf 127553281785876) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 16712114405)) (node (node (lf 112710479093893) (lf 819754092724666420) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864357) (lf 954875276826345544) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827027) (lf 2097208) (lf 1827027) (lf 1827027)) (lf 16443613405)) (node (node (lf 12282159251) (lf 112161460944936) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 140747891458070) (lf 1564735) (lf 1564735)) (lf 1990887) (lf 3440925)) (node (node (lf 99517413531813) (lf 136353669906516) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874311) (lf 1152998479547695112) (lf 57729796874311) (lf 57729796874311)) (lf 7449960523) (lf 3440993))) (node (node (node (lf 4764803079) (lf 16643981379) (lf 4764803079) (lf 4764803079)) (node (lf 130303739125925) (lf 7527091329569755938856) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430134419) (lf 747687701855387684) (lf 14430134419) (lf 14430134419)) (lf 69826975162455)) (node (node (lf 10671480971) (lf 112163272884296) (lf 10671480971) (lf 10671480971)) (node (lf 65424767508519) (lf 1098963530357309448) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843421) (lf 8560226107782356140102) (lf 1843421) (lf 1843421)) (lf 1153061708313116862)) (node (node (lf 1237141) (lf 139649520484396) (lf 1237141) (lf 1237141)) (node (lf 12819292319) (lf 936839992360697894) (lf 12819292319) (lf 12819292319)) (lf 7852564517) (lf 3326247)) (node (node (lf 88859811120685952419553314) (lf 6420223628153316507676) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1925323) (lf 7674737322161552801800) (lf 1925323) (lf 1925323)) (lf 130307497500845) (lf 3195253))) (node (node (node (lf 13356032135) (lf 774711505823563816) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 8265006130714777223212) (lf 131403384938639) (lf 131403384938639)) (node (lf 990909030104334484) (lf 129753378816036) (lf 990909030104334484) (lf 990909030104334484)) (lf 140204310323415)) (node (node (lf 46731190509587) (lf 92369446043676) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 1098963530625744908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 134155988795496) (lf 1827031) (lf 1827031)) (lf 3219847)) (node (node (lf 1302559) (lf 117659824472116) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 1044942876092203076) (lf 1630403) (lf 1630403)) (lf 7047274535) (lf 3408193)) (node (node (lf 8486322024707295297670) (lf 9371756723147742019612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 7674584201973245181964) (lf 112713566560397) (lf 112713566560397)) (lf 7449976937) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 11677491246) (lf 1204363) (lf 1204363)) (node (lf 57728185999369) (lf 7895981169550786134046) (lf 57728185999369) (lf 57728185999369)) (node (lf 16040845521) (lf 107761669537806) (lf 16040845521) (lf 16040845521)) (lf 66528306044981)) (node (node (lf 1155085) (lf 1144008874291871788) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 918833285130944564) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108003719927611542) (lf 1153052357631524902) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141303956300021)) (node (node (lf 117110136283269) (lf 112160789856286) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564843) (lf 9933119508) (lf 1564843) (lf 1564843)) (lf 1153045214564942032) (lf 3211535)) (node (node (lf 417827) (lf 14227767368) (lf 417827) (lf 417827)) (node (lf 56630687899719) (lf 15570526312) (lf 56630687899719) (lf 56630687899719)) (lf 66527500509225) (lf 3457357))) (node (node (node (lf 11074084997) (lf 13690830915) (lf 11074084997) (lf 11074084997)) (node (lf 11611234443) (lf 6420241649148895789096) (lf 11611234443) (lf 11611234443)) (node (lf 53331750395977) (lf 7231862349700968775702) (lf 53331750395977) (lf 53331750395977)) (lf 136905641205941)) (node (node (lf 918820095354028164) (lf 963869282075697204) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93091568025198314593337364) (lf 738675560167014408) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728667) (lf 1153030369411907652) (lf 1728667) (lf 1728667)) (lf 17181802716)) (node (node (lf 14429708439) (lf 136350717116456) (lf 14429708439) (lf 14429708439)) (node (lf 8523358271) (lf 891802896575283236) (lf 8523358271) (lf 8523358271)) (lf 1925315) (lf 3440927)) (node (node (lf 125906229469349) (lf 139652339056726) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120437257) (lf 738665109437841416) (lf 44535120437257) (lf 44535120437257)) (lf 15906726059) (lf 3539297))) (node (node (node (lf 2617434119) (lf 17047249022) (lf 2617434119) (lf 2617434119)) (node (lf 129753983303820) (lf 6715398563727063498796) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327135158341) (lf 1153012775078117412) (lf 64327135158341) (lf 64327135158341)) (lf 140204444672243)) (node (node (lf 11745222791) (lf 954875276826345539) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 698139315498287116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810637) (lf 134153707094086) (lf 1810637) (lf 1810637)) (lf 17249067201)) (node (node (lf 237595) (lf 11677532206) (lf 237595) (lf 237595)) (node (lf 17114325151) (lf 1071947981182058534) (lf 17114325151) (lf 17114325151)) (lf 16443580645) (lf 3391797)) (node (node (lf 100617059377319) (lf 7084324429206577840156) (lf 100617059377319) (lf 100617059377319)) (node (lf 42336231399437) (lf 127552476479496) (lf 42336231399437) (lf 42336231399437)) (lf 8523735147) (lf 3277175))) (node (node (node (lf 1188989884648439812) (lf 107213658587176) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1071961176664260750) (lf 954857684640268332) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098999269653250196) (lf 17181212708) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9372063017957968363734)) (node (node (lf 10182836931262867980292) (lf 100066027552796) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023607) (lf 747682759824424974) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826975) (lf 135255768875116) (lf 1826975) (lf 1826975)) (lf 3326211)) (node (node (lf 10671546511) (lf 105565330604086) (lf 10671546511) (lf 10671546511)) (node (lf 46734412161093) (lf 1107993270875504708) (lf 46734412161093) (lf 46734412161093)) (lf 7986798663) (lf 3547567)) (node (node (lf 57727112241189) (lf 9371810766343270563868) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960662733) (lf 9395699724) (lf 130306960662733) (lf 130306960662733)) (lf 909393) (lf 116561319460899))))))
set_option maxRecDepth 524288 in
private def p28280 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15dc7064e0f88ca383c3d04e2d8be6361a24ac4951c59394e3ab85290ee61f1a3a6c74d0fd21c2403e442d885a130a1d7c37700ea0eba728c4d908f119760a282f28733012c1cc839708e239322c0c20700aa1604347865c9b17139c6c54e4f85721a3c7254e4d87a2130a21cc561044a16aa21ac435097210e2725c20705ae368c043471d8fd21c726fac2db090e37d4708476d8fe21db418d4e498b1237ba706c19b04063832723c4f30a3d3916306867e9c8715740424e1b85aa38426a3c1a31a8d1976043860b0cba386c3ab447f8cde0bca23dc47b096211fa720c66f093d38fe1d1878d81a61c843c64e3d897a12e424c4e3b9bc60d5471cc32304f11cae3f4872a9c6f14942908e3585aa076a203c375080d38ce1e88436810f066c0434e318a7214ec0124e2f86ee1574203c04708120e5a1fbc40707ee130a716c491098538ae27b84c29c5315ec1d14e2782e6010c05f4e258b1616a2711c74d0fd21c240004e218cbe151a70fc61106510ba617182e9065138762908db49c371dcc3f047c38fd61f0c29441f5834607d270cc70b00fd385e3c1807e9c17015c705807e9b9f066c02a80878b02373a042c5bb0bb500060428001010d125e12485da875f125c1d74e158e6a1cf2709c245065136e61bb83ae8f0736e43c14e118336160c0ed4e0f8fda1ed42834dc183360b546e080849c1b09a40ec4e0b8e261dcc3c98dca9c13182c32e47898f121e02703c58d0d9a3774702c53d0be91f2e2d083a31b5a1f2a701c26b03b136c638987730f260e8a250c3771b61127e24f84b709413806025815c9bff113c24e4dfd8c1a15ac2a34d1f86ea347a6fdc04302e637626fbc2db1bed2fde015802917ed37e62bf848707491c463d8871085eb164c03583ae85e70bcc18e82f49bef066c6fb47dd8ea21c863ee87209bef15dc02f81da9beb04cc3a9872f8f9e1cba08fc1bd023e0b3a6a3c0771a8d37ce09f84fb093937c608884dd08f1353e1ae8d4e9bdf15842d34d7f8cd235fa6f6c3d1086537ae21c84310136038a6f4c56f0395379e23684c29bcb024c05e4de386aa0bb2655c54500491a4e3498ce4995314ac29685f4994f329c65585f7195137866748ce50bee339a3c4c7e90f120e8a0d9c1990062094c0d9469399d61a4c65246878126038a341c6830a6e1a1a6efc1a303ef16540fb4d53869e354a3b8c7f906361dfc3b847658fca1d926eec58d0d9a1a026edc25d04c608fc05f4dd9812602fa6ebc16902c602fa6eac4510c311f5e3f587d69ba7069411f80249ba31b342fa4db580ae36d26e7c2d703b5373600d85469b97160c1d1c36f0745341e683869319691f663e787d89b930a841944dc78d1e32b26e2c32704b5370e0d185910a8d37060ed8dbf8efa1c226dec0651b4136ee04087458e8a36e63f5870a8eb71f743ad4db78efa1f2a6dac36f074602043c487e90e1136ce11e82789b6301041cc4daf8f6a14223f1c32f06c91c0638087e287130db41c44dad8fd21e226d5c4b5098210326d4c1990365369e1b6854d077a0e226d2c60f0985368e186874d0fd21d9a6d0c23d0132038a6cfc6470d79367609f84fb0309031e280835f0dad030e061800f018d366e27c867b0da9365632186330a8d1b963dd87bd0ef512a61a984f50dca1b542c684d70d7e16ec37b43f189ea36521f6c3ed09520fc26ccc4c70a09365e26d86390d8136563728d9386a61b5a3d3c48d0f4e1cfa6c8c4df0d7d363e1eb84fd0bce1b5c18f85c28def1af435f860d0aca151a37ac00b0dee1bd26c6c65f0daa12dc30c4d8b8a161b246c4c7ef0f65361e1ae86d89b0b15841c94d838ac6088c2d54d818a9e06ca6bfc3590da535f6235846f098535ee281819684e7026413980e29af30aa41944d7786ee16241d74d7585420bba6b9cd670ed105d60b181748ed71f3c3b54d7186ea0e626b7c375034201340124d6d89b2130a393c7eb0e4d35ae58784c29ad315bc02683968f0f1ec43c34d678fd61d1204ec1690139359626a83d1088e10326b0c1b90049356620e8d608e77356439d4d638bba09fa383c73b0e0e1ecc2854d61883609fa6afc1f70b22165436c4d5d8b2a07d26adc1a303ed35663f887b28217046c08580249aaf041c08a80249aab03846a9c23d04fd354626c84769a9f13f42f986d69a9b068c2cb81f68f0b1e1438cc7dd0e311ca63e7872894ef1b7c2ec8a769a97135c35f4d498fd61e0a6a3c59703e935163d987a58fe21e926a0c7350f691ea63de87a88f4f1c043d349d39a8228dc0c789d29a83062c6a04d438f0e1ec43a5476189be104a39bc7610fca1cda6a0c18713fd34fe11e8d2c9a7b0a3c4af4d3b847a09ea3e8c5870b4d16c611e85d7037609722d7c5af0a5616c2381c7030fa134e619182829a6f06940d383289a6b08f412f4d3387aa130a698c5d90d8134be3bb87358fda1cd2696c1b704b51d7e3bb87ed0ebd34ae1bc837b098520de41c8837004934a622684669a4f11342464d258542348e11e83289a430a544a54d1f8ad60e623e0c7430efb1fa43a647058e0a1df2379c6f30f8214a268ec44f08f108be0de822e9a371dd468cc7f10e75345e3fb87418f7a1d023f7c7f10fdd345604f825e9a271fbc3f887749a23255405489ae9a1f057c265832f02dd143e0b084e9067a05ea286c50f094a1432686c3d70861) (q (ReplayFast.packedGroup 6 0x3472751c13901e13a862b181c69d3f113c7154e9d854e0bc274dc5850b4d3a662c5856303ea07cc0e48d25038d3a5e18f825e8df31c6437c4e958ade071a749c06b01191ca63948748882b0104046420b8aee082c0ec440f881e12cc20a4e9184ee310e2c88d5a94ef09dc53b4c3f987e310a747c35705e13a3631685469d171ecc2844e89869a0da2743c5090df61ed23c6c05d1c5209b43c64e8585420b1a741c59503e53a061548dd49cff09142a34e798c0e31ca73ac4b7097a10da730c4bb098210ca727c47307351f2e2ba854d0f9538ee181897a9c6b13fc0c247858aa2023c0198251015a1e141c44e0d8b0a15742d44da787a2102a6c0c3590651357e26b86b883bb1d540ee4c6180be38d262ec16b032d316626984768f5b16ec3d64c578066369a623c5550715311638f80d2988313fc1ab8184987709a40ec45a18b42034a60bc0410fbb15841cb457184d21f7221ccc19188a30ec21c85710076056461e8c411cea305a620cc611882316416a8269130238ec4af4c459cc231ca61fc48718f930ee03587e91aee15c401d822b01191fb64c0812f134110e663987ed0ae200ec639815b1876357c2b08d7108720e5a61ec2251ccd1f262c386a11c8910e626c8c731abe056462184351b82161423c84391cea393c6168c7d0f9231ba61dc571007631cc0358d771b0202325f8cc5d18ca081462b47218a420e222d0c7210df115c660c85a11ce631cc2b887ed0fca1e246358bf9106b0f8c4ce478987a210322d0cc7302b215c43f685a1106a01646378c6b18ea2fe40198da70aea1e2241acbf1188a310461f857500ba00cc3c48da68b4331cc2b887ed02b201ac17a87e90b4201646358c7518fa316c41a8c628b43311461e8c3f188e30ec2a6805b0b4120d62a685a08fdb1fc40358d7718d60ef463a4571983201042b88561072e35c47398e0c8ae3056c73c857102b231cc41a87ec9cc3181c63a483580ba0dbc41a8c4318ea2fe46168575011e03940178e61074539f62b38e629cf711cc68f4e7980d637e46408c729ce701ac6bb45719ce601ac04485710ac210d473bc5850b5539d6631820118b539ce2b88d77008215841cb8d711c1b056c7064e558a020612727c5850ac21a842d347c998b603943e44e0d89b210d46e0858508f218e42d3457198e615c40358d5e8ae331cc6af8db90fd215c462d8e0d18ba081463243d587aa0272725cb3f098538de1f183889c3715742d54e0d9832316c02d826903b21d4439080d3011e2fe26fec05b04d215dc0ec4df98b1e36e2640c6070bfe32026d3c3e31b4d305e60b8c1918e2316a6fac05d18e1371e2b383969b8312dc25e84329b0308ac3f48d5e98e3372c2c1826918e11f7606987dd03b1357e63783b718e931c63c9875703b1317610d820118b929de2c881f28fe331bc1d88c6a8fcb12bc3f247ed8c0e31c23f5c4f31bd91fa62cb8db88fcb12cc21947df89961422077cd2b01dd0e661ba83988fa7081c6e047cf8dba29da2d0c5770b411f3602a8e4a8f93018c6fa47c78346357a3e2c3751ce51ef60288e548b030b5c2c047bb80aa393a3d8c0551c191ebe02f8e368f5b0dd46fe47ab86de37e23cfc0631c351dfe3468dc6895306646c043f189520fc20b7c15f02dd05f60b0817c836306640d841af833206ba0dac199036905c60af817082db057c0b6438786da0e1a0bdc16102f505e60b0817883bb066c0ee41d5833607521d2c36f074907660cd81d883af066c0eb46cb8d5e1b2a363c6af0d8d1b1635786c4874f0dbc1d346c98d5e1b2239cc77f0e711d663de87588ee71ef43dd46ff8ee61bfa389c7730e250f3e3d883ce8dfb1ec437e47918f621e42398c7b10e611c8e3d887228e371ec438d455b8fa6156a3cec7d30f3d1e5e3e987968f2b1f943ca46fb8fda1bea18dc7ed06351e663f6879c8b731fc42dc44ad8fe212b23b1c7f10ec51dbe3e787de853f1fac14f423b8fd608ea38bc7eb0e2d1bc63f486f08b731f342dc455b8f92156a294c7c70a511d763e28528895b1eac25647598f5e12b237dc7ad09590f3e3cc83ce86371dbc18d429f8eba0a7a11dc7590475002e37d800a8df31be400546f18de2002a37ec6fd00151bfe37f800a9c5301747144e1180c6384217ac37705e937a60d08de88367154c0d94dcb80c6372a6cec1651b3936161ba8d849b07162c6c1427380de09ca078c16701e107ce0d181f283e3068c0f841cb8342072a0e4c1a1039107160d081c4838f06840e341ef834607ba1cac37507290e6e1ba839a855b069c156445b86f6116a0c2c16503090e5e1ba839687270dd41c94d5d80e63572716c4fd1c590ebe2c983ae9b370d646cd4d4d80ee35326b4c3751ad134c626f8d30982f01740318c169ce70ff41cb4e7186460c7c1774e6f889e1262736c135004939ae31c86ee9cd312cc21b446f80820ddc2b584a1072e11bc2358e4c9ccf01a40464e65811e034a203c567080d34961aa8d248eaf1dcc3ab4e35841238d2731c3d1082136de2c685bb0a8d16861048691010e36dc2d04d5d83460bac6ae4e618dea1e2a72fc4bd094539761e884309cb71ed43d0c7ed0f41379e0bb819681df369426180ef08b511c62388de687170db41c541db8336076a71ac19b0aee38d20fbc07303460bac0fb4e598aea0e8a72bc0d90049380e0cd8e029cab) (ReplayFast.packedGroup 6 0xc9c12f84c102ce0c8425a816908260dd401281a304f631c475088851d6e3f345794eb7849a09445a24ea19d4209b41348b5e9d43130425d84b5097e2bfc1358d6a98e305a40b280e295a70c9c12f84c102ce0c8425a81691f862b4c75b82791d423f240d08d6f1712009420983771fa22b9456e8ae915d6016c63883b3076a2bc41138aba9fa309447e888849f930c84193825f1f863adc13c8ad30982059c25a81691f9a09447e48885004a0dd42098fd191220f9c7e7cb5304d22c0a7e6cae515ba2b8c134824f11093f26193825f15a6094440a4ea19f863a84128828d11092e260b3816917113a860fc8ea09d6f2b4c193825f098212d421184111d6d3a8657281fb040a2b8c7508af09d6f108c0b381691d6e09444488b7906ea009429983969d6f108c3028aec973336fc0404b89838e0684298802491270cf41b2489182ce05a4448889300492de65bc83e507c22ba25bccaed07ce2dca586cb0d0422081459c4b0d968607ec5ad4ad3864e097c0b3816915a6009457981a1168a093440a4ad3864e097c7e18b5d15e6130425a837506ee104c5bc8b890066160c0318ad3168a09342ac81fb112636a41f1874317321df461d842316192b4e5ae83771712160c1ba8b79006614c40e381f91d6e2ea41138ad3076a36d275bc1f916ba0ddc5c480630b060dd45bc83b31d6e018c2c1816902ca1d546fe81d9161a09940714fc382ce05a40d1802506ea0ddc2988fc315e62de45c480331f922d140e381f90442088c5698ba907823f2e2ba8db49f9314c42c8824d1f8a2ea47e381f90b553f1e1ba8b790ab209340198377171221e41128ad3076a3f1a7e2c37717120dd45bc83b3111d3f0e25a84c106ea104c7e2824f11263f2c7e184b509820dd4209824f11263f2c2c88fc915f13f2e1ba8591096a0f9c3018b7717023f2676486c09f8f015c7794fc58a620dd47e2825111260f9c59e81c70446180c5bb4fc595c6071c1118fc38c062bc2442c16702d2221444080249f83093c5714d9f89b6367a7dfc0a902e13ef60ef82308b83159c2b28474829f170426141498292053c0124fbb858a3e727dcc6350c8a151a7dbc4e71e2236242844fb58a6e14ac3244f11868a3c427d9c56b1cf635c47d8c0b702e93ebe25e84b909393eb60be8fab8e7614227d4c7ef1a320d2c7bd817d0bba032421d4fa789ee397c21d4a3789ce13a451b4fa586a20d7c3774cd787a2104a5eeccc317ba0ed466b4fa383ca0bca7d0c4e30d7d3e7e08782ce9f3b15b40e54f9b83c208a27ccc1e504513e5e27b83ab08753e561ae82818cce13e436a427d85020c7c13e4f7d89ee04e424e4aab83be0bca550c67b1ef92a665558aa105fe2a62555c30505f22aaa7c9c11108ed3e460ef8f8f9ce209ea797c3051e5d3e362cc86949f17193c6934f8986ba1b5a7c3c59503e103c622b80f09f0b12c424e4f8380de07ba7c0cd4708693dfe2f28f7a9efb05141784f7b869613bc3644f7987b20272775c5651dd6176a702c5371c093dde3578651053a1dc43634f758192358a7b9c56903893dc61d784349edf07147b6c56d0ad21b02788c4e71e213dae07984649ed31b9c7b3c63b0d793d962e286c09ec707ac6f146fd8dfa1d7279ec4eb1e793d8619f86c69ebf06dc15182c69e87135c27a86dd06b21afc36a86d70b9e3d0a7aec23d06ba09fa7adca7705e53d660db82c69eaf17943644f55836e08a27a9c2a105953d4631c8f4a9e9f159c6b84f4d897a10427a5c6e71e93135c35e4f47839a0b7239fc7650e7d3d162b583968d2f19443638f150d2d3d0e2c686f69e831fbc3644f3f88a603c239cc7390f451f9e38287e69e7b193c3634f3b84b615a40e44f39821e0b2a79bc1b71e663cd6359825c9e6706dc1644f31889e126a797c6210d313cb61d48546839f073c16e4f2b80de0092794c08904653c9e1d58143093d3c963b985049e470d2c3638f219a2e05f278fcda50c913c762e2825e9e370c8c12e4f19889e11d278bc6991e2b1c043fa4f138cb21b1a788c6510d8d1ea63d487f69e1f15b40e24f0d88f211d4785c04b1b8d3c26091864b05e13c1e0ef82789e0b158c0e24f038ab23ac2780c03f038d3bfe1068eb09dfb15842d54d739d860adc6b94efb8abe3bb277cc05100f900de01b874500010e662b083989def1c243be879e9deb160c0ec4ef39b763ac2778c0e905593a460378e909ddf00ac6dd8ed69ddb161435285a8988f11846234a7780de29da775c53d0c913ba604781d51dcf033c772c1250de93b8e384877d0f793b8602281c69d9f0ad40d7456f8ade3b3a76fc20f0aae0aec03e874503693b7611181c89db718441564ed98e2201f276bc54f1d613b56126892a9da714f429686489da300a402880809d9f01346b847298e5206d2766c27104153b2e2b087c49cf7012c73d47c5808e1f1274cc02d1b6910b61118e98884f109c2164e038afa380a761c2b71d853b262af86a50b4d3b1e1ee8ec58ab20e22761c557036938de2ac8e369d8315ec75fc0291b693af608b82ca87a70f4c2e14ebb85420bc26b9cd7306191ca639481009d7302046df81d89d6f1e441d14eb58b2e07ca759c05b0ae13ac6018824d1b5100de01b82b50369076e02f82d503b515c604785709d5f15b40e44ead85420d541784eab895e1272754c5631d4f16242d54ea5822e))) (q (q (ReplayFast.packedGroup 6 0x2fdc56c80ab15e22b445bb80291d6e2b4c5a18f030ab21d2c3888ed91de63b4402b8fc29db30ed476c4ad395a22b4c7dd805700a23f0e5c38fc1885e2c2a7ddc569010a0f7475b8ad916ee02043858d490712148420d8db5170d3bb60248fba838b06841928b89038a00540248fb905952fde0558bf7173d3b6620d8b869d6f08645b64bf78b0a0a642dd832704b612ec1908bf71d6e3bb436a8ed89ddb1614193825b053216ec36d8ed99b0638fa75bc5850ad2169a71fc327064217d4211827897ef161414c832704b615a42d384b50d461a8435e4ad5837216aa569c16902ce35bc20d87cb959a0e2e5ba83b5170902ae14c832702ce05a4055838b0f961ff46b7825b15b11ff620d87fd07820eec71847fd958e0ecc56247cb959a05a40b380ab0f7a35bc1c5821d07860eec5768bf718e62b4c5c147bd8f7a0f041e18b728f7b2b241de8ac48f0b17f45bd45998e1601f2055c0ab071717f45d141f38bfa2e2a055c7cb1c7e16643c2802902d2059c6b782990ad2068410e81630b762b54718836d0a9a108c20d8b05011e0144768870b0e12352438b877d0e3a0e2c1c487bd01a611741ee8b5504ca176c2c881f3049206e40db80ab004a048458c80f701fa1ff437a4ad58f9638fc2cc8ad50f0b05a40b38d6f15d217f457a802d0f09166671f87cb0bfa16645718af500561e1620d878515d532ae5748ad98ace32aa2ccc7cb043a00a42cc8ad916813ac63038aec9c7f181c5ca45999f9608742cc84c1097612d425f8e4b1dde17f402a805117162d54582823314ed2b6610e8eef0bfa01445d1842f16112b560148784957b130425d84308f971f2c2fe8ad48f1b023c3c647cb8f96086c56147cb85322b6c75b8ac515763ac420d8ac70aea2af456c87cb0d1a1acc56b4abd8b76163436684230bea2af4132808f00ba38fa3e5c4230f96017455e4ed784223b5a75bc299064e059c0b48d6f04b617f456a85bb0ace176c1fd8eb18c0e2b22718c41b16e132ae1fd8084976716ec6e148dd97221acc5c648db82ce05a446d88dd00492ea62b38b7896ff059c0b4854319552de61fd8396969f084c0414b1d82ce05a47184af7898212ec2c285890861299631c847890c70f8c4a64785843a3f2a14cc29917411526029807c8533218c193825f17520a6453284bf096a010401e84770982104c01f854904a22bdc1f38a81163a058c4f183250f092bde25f84b5008200f423b8251004e2ecc58b8af716f2253257bc5530332094420d8b7115ee3bfc5b24af786de1d0c3a3871908462c0c047805d0156253c07b86f094cb0a6456646058e8e1c643028a63811e02b23c2c0fd058e298a302c4231579152655d8041007e00f475b860315e215242c28ec915f1152656f8ae315d212d419284bf15ee0b3423e8a6485332bbc5d48863053218142a487850c06108c585478580ae009c301878516ee01345a1820f03662bce76c874a8f0b0ed43c24549804e106c5c3821d0a921c2c2118ef9160915262a484c102ce12ec25a84bf02d235246b381b31c9635bc5b883e707820e22569ced70e961c442178ef9160d1c361e1842f170d181614c86050c062e5a14ccba910c6009c14c8553041e3ac43a5871115a6224410785531d621d2c38887470e320944013807d000a014405683e50e192b4e14c8ba910c6106c10785531d621d2c3888027170a224602b807c8eb72e141dc8b948e1b2c1c2178b82853309444318027064e097c2608167096a12fc0b482990e1a07e45698d6f0092158c0de84130eb622441f38b6516a6015403e87090efa021c5bf860d0d4211dc324489182c6278c53184b5097e224458e4ad380f608a2386c29917521c343ad855f1dda2d3a3adc4b50d811c365d48863064e097c2608167096a05a46b780490ac63c14209870d04a22d445b2820315a51c36128832504321c3214cc2511752218c193825f0982059c25a832502d23f0410c8fc5053235bc02485631e0a104c386c2cb14923bb41f38b80853316140f9826503ea29dc10c8251064a2bf45798b4f011e1c3477d8fc30eb60b245268299060a29027e2cfc1175216141288863004e005425a84bf04463f2457e8fc7011e3f143858717015a0f741f38b3d009615846f78d851b8618bc23c4fc9884618146394fc79f822ea42c2825110c6009c57e808f1f8a1c2c38b80ad07ce2cf46f78fc30bd6356a7e2c219004e3be27e1c68b0432094401382d115e61c2c38787170ed602b41f38b3d00962c5418682b9169e1a945a44fc19b062cea3c2c3e70f09299623082bb14c92ece5d9804d00822afa5d9cac5007e2cf25d4c5fb17452d7620e8b9a968b13a47d64af3804e130425d84b5097e01f402b80531c962c940a287e895a70f9c52448b1815a001403e489181fa11dc54048858b1607ca431c32704be059c0b48ad3110a06846b78b89004a224443182511f81218e25a84c108260c9c0b1832115e62ecc5a2827b16ba09ac45880a910c52d1611185fd17512246193825f110a05a40b381a110320092442cad3064e097c0b3832102d23f0c442827b0346009475b8818910b3adc0b38169110a3f244488bb3168a09ac5ae81a3004a14e47e281f3175207e47e3489191220f9c0b381691fa2009429983971f993f461ba8fcd8bf62dea7e4caf31f8317ec57a4eb79d6e3f045794fc395a6) (ReplayFast.packedGroup 6 0x2d5c53b86f903f220d46394387838a1bb403f875b159101fe14c80ab038a1bb43c184c1064e059c25d816900fe0f741c38525086210cc721825b1ade0e2c37c871307c62dc47058b528e272bac7058ae48a4b059c0b488cd1ade2b0a1c3c07f07ba02ac0e286ed0f060a64260832702ce12ec0b48abb07c62b146b7825b0a4901fe14c80ab038a1bb43c184c102ce12ec0b4807f15762b1c1c38abf1ade2b1401983b1157a10cc56d86b315ae15541c487811b5a372c56086f9844629da1c3c6ed038a130425d8431064e06a412d82990156071437687830aba16ec2c28e431b5627640d7c2290b5501fe0e286ed0eb6071405586ed0f0601fc57581af0406083c5728d8315c506be02b816702d206bc5718d6f15862ba4040870b1a9238741c441af80ae0a642ae802b01021c2c3848d491b5a3b1457485ff15ea16ec4ec8dcb15c901fe05581c50dda1e0c14c84c1064e12d401483870352083c37c825b00fe10345b88e431d822dea03fc07f070e0c9c0d4825b14fa0dd414c86ed02ce05a40d7802503461c4c107802916aa2e4402a86b31de6155c5c641af864e06a412d820f00521bb40b1804b071e278453f8713163203f40008745035d1c4e107802900ae20d21c3c1c501561bb43c1829909820c9c25d84b5097e0e1c12d8e4b15a6015c014855d1d8202045a387090b76390c6d68a00870f00a40e2829901561bb43c184c102ce12d40b48d6f081a0e1c5b8871303f2088c5aa80550e4302043858d490712155446e471394ba080c6c18b54870f071401486ed00ae0e1c3c98713010207e41018219098212ec218843314ee2d421c3c1c501561bb43c1805702d2059c6b78029070e360c6e583a30e422d4a1c3c0571c2d01fe0e2829901561bb43c1824d00fe235c59d407f80fe1c246d6877d0e1609341248029038a0a6405586ed0f06157410c88d5070e3b0446b8b470b76390c500cdab13b2372c59c49d986ea161425a8325097e370c7e085a691af09242608167097612d40b48d6f081a14967218430870f352412682490982059c0b184b502d22cfc6b7840d16e2390c1b68389171614942aa8e03171a2d54776822316322764050838691ab08640e280ab0dda1e0c2608167096a05a402b805516aa2cfc6b78223081a297203fc6ed00fe015c5b38219000101fe014807e8f0713040b38163096a05a45788ad1172e2e1c01483b906de015c7e48783049a2d0c0d08d6f081a2ddc50088d511ae02840128049164238641c3cd490dea03dc1c3478395e22b445cb8b871f92015c1dc80290982059c0b184b502d238dc5a181a11ade10345bb8a0114fa235c012804903822c8454f80fd00fe1e0c1c34e3780ae0ee40148e369f93015c1dc802902ce05a41f18b771ade2d0c71bc20f106b387477946ed838a02ac7e48b970dda17fc5d546ed838a02ac7e48ad1172e2bc426084b50dda10345bb83bf10691be61df8e371db11bb614c85bb01563f24578816902ce0ddc37681a3004a0c9c2b38d6f04b62d0c0cc824d0bb6012c5908ad115e2009c0b183dd071e10bc585894f11f2205c028808f14c603dc37c4fc986ee1bb40e28299064e0c9425f855d1f9216ec6e18fdb0446096c2ed8dab1c921fa43308fd89fb715741bb85bb1b860c9425f8d471c1a198c7ecc62d0c313f5e5ba83bf17293f260e28fc917293f4e28f8369032d3c8e2778f229f9b05140ae4fc98bfe2e8a376c6ed15992b5620685da8ddb3eec3768aee911f02046df8e028ddb2b541bb86ed0b12223c01481c5098212d42068fc91f9a3f447e94fd58bfe2dca7e9cb57077e2d4a7e8c0550e9a380a7e6cb9b077e2dea7e4c2990aba0c9c0b381690b76176c2d5825b037206840124ad5838a1bb42c482990aba0ddc260832702ce12d419284bf02d2223c2068ad50b76176c12d81a1004a151c0dc8e0d1f8318b430c86a30d792b560148ad500aa0204384877d1c062e8a71bcd431c6d223e376816702d235bc4474ad596ae17fc5af488f8b1208a477e46ed838a02ac193816702d22bc45688b9716b6080c3768b771ade096c5a1822d1da91bb62ff8bab00aa080c01483e3077e020438587091a921df41c485210f623f020e2c0ab173e223c0e284c109761bb42c4843a8ddb223c19381c50dda096c14c855d15aa3f0a7e3cae516be2d543c68afe95ab06840b3816906ee2b540124ac3805200b4574488f82d20c9c376825b038a0c840b280e31b0609ea376c1c50532223c566855d064e0c847e3827b04fe162c2d585a703be2b0c20e80c909760c8425f816506d21bb437186a3071612644c0891d1346269c4d084e90cb23c8a7e3c1c5053215741908c711c7e3f0c2c483691f8b1ba42d34fc3898212ec21d4fbb840608645a84e3f9c7e0a3c14489489c7f250c14a895c9bdf15ec6da4bf7841e2b4e10c8b3a958710741c58a659a42263a447c55d096a12fc1fd8f0b0726176c29a8a651bdd18161068ac2838b0a642dd8bf715b22b4c2ae808507ba38fc0e28e7703f2223c55d8abf158a093478180310c09223e14c841b15b20e2c44748cd805600a4571488f853216ec2ae8e3f0346161425a8325097e169c44786bd0d46186441c8546911f0c84359862d06d2151c4478295119907162c28223038938fe2c284bb064212d471f85a70db61af435086d49db3083c7814ad38532)) (q (ReplayFast.packedGroup 6 0xa6403f81c50dda16b4193853304b606e458e81bb03422dfc23e85d10a8e0ddc1138221036e058c25d8321064a12fc0b2815902b6354429282ed09362364432886f1172230c46d80fd025e2c4a299c29900fe071437685ad02ce05a429981a1007e089c01283770dda059c0b48525106d14ce14c807f038a1bb42d6816702d214cc389881510322182299caef006601fc0e282990dda16b40fc847d0a7e2d041ee8f03049a1d1c38c8a630a6514fe4a5824d168114ce03f81c505321bb42d68b09064e0c846388423083a09ec112852488fb071414c807f08fa1bb404585ac8a4b2dd45cf83b3170911f60b3816908fa14c4299802488fb0a6403f81c50dda16b4193816702d21e04012853f08fa089c292447d82d2059c3c080250a7e0a642ed8aef02d2059c3c0802506ee0a6403f81c50dda16b40fc84c1064e12ec190825b04421e1c3c18b7116a615d4031847d0dda2d4c211857116051e1e1bb8b5b170e160c0318787084615c4585478786ee130419384bb064211f23c1c377064e0c843c1827b18e23a8445683b303e51e0e1bb84230f260ecc5aa8b050aee3aca3c0c299064e06842a085248ddb159c0208b788b5b16b437681a103462c3440746ed8dda0c9c03f8781007e096c3c1803d0f0e3b5456f4787897e12d401e8477007e1e1c1268aee8f0f058c1928a4b13aa03f41638a408f0700fc5a046ed80fe1e0401f86ed0436084459d47818dda059c0b480251022086c5b546ed973e16b614c84c1064e12ec190855d0b5616142c5858908fb09ec638843a838b01fc14c81c50b5a1e0c23e8b97044a1e1a23ec07f038a068c46e878316e6059c0b4882108fa00fc012837717060ecc43f821b16d111f63c181c50b5a208403f81a311ba2dcc14c85bb098212d42068327097e096c3c08c7304221bb4524803d148e0dfc2ed8a4b0aca11f2410c07f038a068c46e82990b5a16ec26084b5081a0c9c0b381690442096c04580250a62176a3c1c07f038a068c46e816702d21e0c41081f9044a0884420837710c3022c01248418c0e2ddc5a18b8707c600cc12685591b520ec46a183889043181c14c81c50b5a2e7c3c3ca77098212ec3c34783838a16b414c84c109761e0c53b860715e21e1e7ed84328f0701fc0e282250f0516b62d6878715e21f3e2fe8af48f0f01fc0e281a311ba16b43c3822110420c9c12d84c1096a103411081a311ba058c420886110c60ef43e747878b5a1e1c410cb9b0bfa2e5a3c3c07f038a068c2608167097605a43c3803f10411e1e03f81c50b5a1e1c26084b503462374206832704b61e0c43188619faa2dea410c02506ee10c23c3c24910421e1c3c04821807e2e223e7c24d16851e1e3c1824d190116b6260807f038a0a6425d855d044a162c0fa85ad08611e06576824d18e51c4e3898ae88b5b0c841928e730b5a0e1e0a2866f05e10716193832102d205943c381c504f6038a0e2c7870f02071437c83870c0e2e1a3c8c4c1097612d425f8aeb049a392a1c3c327070e096c14c88211c860dd46d54787864e0e1c12d81c500fe0a6419082790f222184750887710f209344408ed70e961e1c3e78c571f9d1f3e2b38041072e010458e88dd0f9e222a440cb0b04d22d6a3e7c5bb0bea181c14784450f9e2ec243ccb3904d22bf243bc5bb098212ec25a855d1c8616146d585f50866128443b8e4890c31e44190832704f21e041c3825b00fe13040b184bb096a2354299853b0a822204430824d0152028459f8b3915fa22bc02d8dab094210dc06987230eaa21e459c8b0d1bfa2d0a46ac1c50f220c841938279070e096c03f8299098212d446e840d11ae23544a1824d167a0ef45a148d5898212ec46a48dd82ce05a41ba80410049235e3c88327070e096c2608163096a103442048d59c8610da3c8c3270f020e1c12d81c500fe0a642608167097612d40b48aeb06ee10dc46a8025008210343c848d586420c9c13c8ae515ba09a440e48799c9217d443bc639106b1b6c35e47818f020e74193838704b6071403f84c1096a2bbc55e8821106a103443b83b707622dda43bc1631083267448180a9129520d60208793076e2e7a410c299064e0e1c12d81c500fe059c25a81690aba2bdc7218dab00823d3c01285a70c721af437486e714ca1114426479382ce05a441b47919c861e0e3038af08f0314fc193838704b60a6429884c1096a0dd456a4713849a2cf21c3c07f0982059c25d8169034200fc0128377086607140b481671ade130425a840d034201fc01f80250e260a641c38ae915ca0ec42c1806302d20594071826507461e4c3ab81d904022b9a1c3c16902ce068401f802506ee35bc26084bb070e2104218860708862ddc5c08851044e383477d8f4a8e270ddc5758b71070f0f8c42041c5870e2e0c0e286f9864e0c840b4816501c610bc13d46ed82ce05a443b88790049149612d85da870f2d5c03f816702d205940e280e304ca0e1c0d08d6f007e2dcc012852504022da2292c58300c607644088755044e1e445cb83b31b950e1e2c1806315da01fc193816702d2096c639824d03f6205440c81d9004a1d3c0208d671e062dca0e2cb5715da01fc1938167064205a413c8b0704d2208440e8025007e096c639824d128502ae1ce8abc80ff071403f8ac90dda2e0c02b852515da02ac3c184c1097610c421983871c16) (ReplayFast.packedGroup 6 0x20a0dac00d00fe011c000838b039a01145d080510aba01ec30281b50b0a06ba0dac02700aa0204384877d1b5a380c6e58b8a8003014403d8ba1000207340da40cf8026005401bc55d096a16ec2a387910be90006006807f008a033c023860500022dd45a08b6b0ab200da000c0cf001a01fc0228043162a011c58b8559004e18140b180010e1635246b38ec51b520f7412480c2836b1624006807f008a08a470d40cf96b201440068d770b1201fc0238ba10aba0c9c19083251fae35642d383871a99014603d8ba1019e01442038b9f07821ef43fe878481a30684022802480a32e7c067807b1742058c0b481b506ee181c0288027005a00ac410822d03e6031424b825918e5014630381b5019e082c02880d106ee0e7441080471c622dca028c0cf036a082c1bb80511042011c3c244978ace1f12105c4970c0e06d410580d188362d5c02a8605083610bc0688b068417125c028c607036a18143868ea10a9e014404087090efa082c4564497819e06d41bb88210086181c24b8b1b0bfa106c59144978c0a06d41bb8821019e01143038ba100021c2c6a48d670e26311c3d585bb083631cc5ce84a90aca125a3d5c3771042011403d832706421c3413f82330a7d1c36064854f8bfa130425d84b5097e2d746b543a5988e2d1c5a68b490b7618342b28dc283e72cf41188876836b033c0f981b5004e00b430383a5174106d630381b50e1a153a389c3dd0e2608b22a7cba110c62e0a0dacba10b76181400687ab036a0f742a78d490e26181c11647ab808a003430284c1097612d425f82490a9e359c254870d1c95153e15d870b01010aee0b4816500ae01540288b55160a09dc07141b5808a010c0238605036a1c2c00041b58c0a2e846b387ab162e2cf42a781b50bb60aec2b28b7c8f5735245d0870d1632311c5c6821f8aca176a0f9c0cf043e07cc386c6051f9515d612480c4874b375c116c40308122dca10fcba1004e00b401585fd043d07c62608163097612d425f81691c9607c45b8421f82c605a45bd8b4703e310240f4c259018903467718080819f01fc067806f01a222b4302807f019e01bc0688ba110ca07a40f8821f00521f3a10fc07f009e181404087090efa082c1358ba283e301fc0278af116b62eac014888e83d3230c0f488b9170d07a61dd821e81a3033c211807f019e01bc43280d103d22e1c5788b5b0052382a0f4c865019e03443028e230c0a219406780d103d215d46da80291d6107a63028865019e03440f48ba100fe01b40378b55165637dc5c7858d045a2e420f4c07f00de013c13281e9170e2d54711820a83d301fc02781e915e22d6c01485831d7107a603f804f0c0e2bb45ab80291732082a068c70d172e0eec5c140cf90ca01fc027801d0c0a2e84067856903d22e1c5828aeb011e087c76887090efa1c746fe8b5500e62cac06880d304ca09b45c585bb0b22370c0f881e5009e12ec25f83a509461fb23c8c78d045a1bda3c6c4bb06420c9425f86190d661b520f8cba10ad201fc00e85bb1b86164400d800d064a12fc0e481f11c0a19cc7dc8618843f0f0c5c183c111162dc20f4c07f009e18140f483bb0aea3afc2ba83bb1b62087c57347138a9a0e220f4c07f009e18145788b0b005222e404087090efa07a4598807316b6160c3d841e997422c2c578807f11721e345d585bb009e181401480810e121c746d6808f019e15a4432801d00f6048c3d58079175e16446e181e904ca0e962dd85f50ce619c43f680d0845b16ec6e841e99172013c302802901021c2438e8e64819f219403f804f0c0a2e84193832102ca371446688c301021c2c3848d671b5a08b41b781e904ca09e40f5827f00e607840678b4315e22c2c59881991de6093404786f50a42282409383a4819f0dbc03f804f0c0a233404087090e3a36b46e28575074a1c4c57e8ae3164a023c0678127025e21f4378471380fe013c302857517423bbc3038e9919562bb2116cb870f2212a459f41e98e2618144668ba110ca230c7e5807f00f608b40f48073009e18144668ba110ca230c04087091b5a1c2c6b3801b16862bc45858b311e063bcc3c687ab16ee155c5d58baf0f5a2eb2461cdc511722e1c1e183c117062dc456c81f291730eec5cf471390ca1c4c7e148af95fa38a45a3471390ca39845d08dc515b218144578a3f0f221c4c1da8a52915f3714144892a90cb01fc03b807b04622192456cb5b0bfa2d7a445c3fb1ad1219603f807100ee18144328881126a3a841e1841b10ff2d5c1348b0690cb0c8403f8071064e01dc13c892c8c0b18144328acc8c0b181410e8eb68c0b21943028acd1b063eea43cc327064201bc13f81f090ef011443b460590ca2fdc3028abe90ef15a412c81c690cb21944378b6b187a08045ac486590ca21be006803b00fd21964328b6d03f2399c1008b5a90cb07e4733821b040a2d42431c4031bad0a6626084bb00ca0a62394c55705761ca2430c20304d20b5477c8dbf03a92106193816302d202fc061804504b920de01d808c9043059c0b481a300ee0092408c559007236ec6d4479384ba13040b184b502d2030c05e80470815087e10f80008f0f09a44b0478389de05f2386c3b90e191e065cd8e0316ad16b60978659166915c668d83648a7f01dc75a45339a22243223ec16302ca065a14cc06b086507162c183a680ff)))) (q (q (q (ReplayFast.packedGroup 6 0x305c26c844f1c9901ee2b0839700ee35c46bb806789b20f4474f405182ce05a406840378c721af2000c001159a1814028807f064201a4193806504f2019c01b806b1742220403d8089126901ee29286ed10fe0edc5c24067811224b201bc05100fe01ac5d081f300d600da028c86f174212ec25f8863092e101c03d8b1d00d601a40328067093610e402885250b0a3f0a028c16902c602f41248dd707ba1814028808080f72e844378407092e218c0418085011a01ec1bb8821045501ee6eb8ba102d2058c05e824907ba125c302852500f62d0c5bb80518ab20142042c86f1742218c14c408390de375c5d0816902c602f42e885d710c6169c041808503e62af2042cba110de218c6eb816902c602f42e885d70b4e020c61e816709760c8419284bf02ca021401280ab0d4612641778155019e1b8c06240cf82ca059c25f84bb09320c8419282ef02aa02ac0b181970dc203160b2880d109220b42d6885e8157058c25d8321096a05947e9408582c612ec19084b502ca3f4c5d0816902c602f46eb85d70b4e059c25d8321064a12fc0b286a309320bbc0aa8829165e2d6416a82db16dd020e4378c3d09820c9c25d8321097e01ac6dc86f904f210dc2fa866702b21272040cb7116a637d4581407b82c605a405f83dd017a092403d854d00a239e203dc60716e5014601c80ce809f00e42ac8da8806f130425d8065087500065d0800100f600dc1c58ba90eb500de00080511742130419384bb06420ddc410808100fe01c413c8037086e0ddc000882116b21814028837700022084040807f00ea01c45d08321064e09e401b81e90106013c597886116d5020e57f8fd1161d02061bb80011042020403886f8810301ec5d084070102106c7eb4081898212ec21b8ba10002218a03dc001174218141938167064205a403d81e901060ddc410841d04f2106c75088a9004a013c03a886306420c9c13c8ea1114e22ac19280810e161c243be871d010a380c5728aff164e082c1768a8c810b130425d84b5097e2bd45af8d6b1dd22cca041c4bb015612d426084bf17420144000807b17522dc40418aeb03d2181403f804f01021c2c6b38ed91c961c3c3b587090efa15742548b8b1c062d542c582231dba21e42d482af05a21a2c1868b668107218c5d0407b898212ec03d843100f602ac5d08051010a03141d28b3f0b16068c000855d0c0a16ec0418b7106ea09dc2a340838106013c15d40c5815601ec0428001174218140b1816916aa01540d781a904b207c4062802d07ba1c820d7c07b01562d5402a808500022e843028b3f0106153c5b84083805602043858d4902c605a440880831d8901ee1bb800102d2059c0da802500020ddc4108051174206842c4855d00f606ba0dac08500a22e84717837700022084302832702c60c840b4804f00ea01c413c80371d4206d412c80c507ba15d401680810e161c246a4877d071208b429086b303b22d8a2bacb2916a62dec5b2857d0fa508b601683890a4215540ec8b60806f006c2c48377006d06d60da85ff16e61e040168b98836b058c0b48b4716f600ac408808104921c2c0628d491d8d02160da8605015601fc027801b003a2e84028855d15d600a404087090efa39840378b551c062e2c2dd85850a8e08b404244a983e601fa0dac605000202ac03f84a9036a013c00e8ba100a215741938321104201d4038839704f22b0c040870b0aea2b945708add10c22b9a2bac32506420bb40b2857516a62c9c57f836d07c6023c41d891f1dca260a2bac70d0aea2ca42bd8afa8e1b2d94580857b87c61e1a2bac321064a0b5443082ed16060f8c4c144a9809e00745c18aed104201d4038802916ae2cb4583886116d106d66d5807f003600740008ba100a21574193832109521624410807104f2257c75085bb0bea151c0da8e48895301fc0558051174207cc2ff8b8a815702ac0148aef17420004055802b005a12a459e854f8812375a254cba10002125e0b1816904b202f20f4c02b005a058c0b48ba915862cf420181e8874b088c43b40ab800202ac5d0816302d202fc2ec80bc874700746e6427783e62dfa116c5bb096a1e3436686f68417023c77340ab80fe0e740288ba103e602ac5d08051073a01fc0f980570c0a0204384877d00022ea4105822d00ae02043848dad1b0622bc3858d6715de3c0c5ba422d873a3f1c7508ef4841701fc0378e0b041507ce00d801d0aba0c9c19085bb0b0a151c2d585a7036a17d4042842303c209e20dac4bb06420c9425f865f0daa3b2430c4085898212ec04285f4819f0e246a18da8810b037c219408387ba15d2000cba100020214067800d00fe011401386050982058c25d84310806030c1248b8500ae020c38587091ace36b41d185210af636a45a340cf801a01fc023838a810b0004006807f008e0e2c5d08051036a162c25d84c1001a01fc0678277000215742198403010a0aec12480450086011c013860503e61c2c6b3822d162e2cf47678b64845b2e8402881b50b1612ec260800d00fe033c13b8001002a15742198403010a0aec12485dd008a010c02380270c0a08b44088b3e845b18145d080811b6a1c2c290857f1a92359c6d48b3d074a2c520dac1b50002003403f8045008e009c302816316a62ce45aa8057076a0204408870b0492352476380c2841737bc5af41f3804e) (ReplayFast.packedGroup 6 0x90c05883d4965b13dc5964d438bba032413e4d279f0209f268dc53d0a6a1a12688c5950d09341e46686c898e31b346384cb384863de2655c1a5034609ea640cf7b069613bc79041c7858e2eb40e346cb8cb21b2a445c2a10c7e18c44454c7184ea0bba0a6c5eb0be2151a0a3c14d028e009262bc0e10586310c039827896170a845854c47808601141674c4384fe09e42c881f4906b18ec41a4c418c761b6c3e74c3b8f521222586c4570985046608c8b0c97ef13dc5ac4bd78c961a525d8c437086a0f5c7964b3386ae2cca5d7cbad1dc20b1a57fc4ef069634643f78afe975b0b1c2b682ca9757192c2514181830203ba454c2a111512e76164856915752e6e115823300d2356a561c7ef0ed5074e0898ac283a3074c0e886fc9733011c6f24b978d0e00346f2440b89b2102a5c8c67b1d7520861508820971f06dc7cf4b8d815e3ca40124b578b0a2d5a5c5cd2f06c92e26329844d092f13b424b4b7b8bce2dea5c3c1411ec52e0e31d8b830dde3e82589c2bb018e14042c68b1297070b1412c8174966b070459a4b818b2217d25bfc6df06d12df627e86d70daa179c46b4b7b8bda3ee25bcc6450baa1aea5bbcaeb0be92c0e32581231605080e10c821d0406321a5b9c64f1e452dc622a86610c622af25b7ca7f0a8d2db60ac849e96030d2c2778b011ef5291e2f98e2d0b2a291a5b4c3b317ad2cf61a58b3c96cf10bc24f4b6585420bb25b0cda106512d7e3f7871296bb05641144b5b8f8e38d25acc3d108752d5e2c386d896ab3684343825e96a713dc2184b1789ee2c5a5a8c065011a003c07140e989fa07cc07486d6969b13b41a58713025e2c025a4c3491e792cf611e82791a7603242ee8b3d0f052d1e13f82790b222d0e03481f4968308cc11580691bbd2cfe0348c42967b345c7bd4b3b8cd20aea59cc35b1a452cd605a825a966719bc0a882f091b7137446d4b318c96048c17b4b2d9b82126a0f7cf871a9a07bc039849e83ef14041af81f6965719ec36c4b29896a3d940004b2782ae0b0a592c6411647045c167488191020b1a590c63f037e0b3a58dc3d10ade104a58cc24514fd2c5e52e849a962b0f5c2f385c2962734ac37b4b0f9c5a291c2ca827a961b06f41634ac3837a0b3a0fbc1f715862762585c1df05312c2608982c6960f2bc40cb48cd919a1fe2582c37f07d915d618e83230ae92c0e3b58b019a2e05ea57fc76b1e1205ea57ec4b1097a104a57dc159018a065a57bc1a714f92bd67bd8f750f052bc609f82c295df2b440cb4a8d8be62a32576c10f14c92bae120832895d31c1c4664ae7827639b2572c61b059d2b8e032808c94cb02ec5324ae1838618fc16747c781ba1f1a56fc1b704552b762278df095b3037c72b4ad782ce0a8c6914abf81b62afa56ac1c102260b3a084c10902320092569c32304f52b4609e82c29593346c0be4ac78b760972562c3230582096a3e3c0d7004907de0fb87c700de0312561ce910f8e01cc0c24ac186460b2255fc0d500492af6152861895770b241658049038d2a8615286311b192a361ae8d5494ff0f5c2e14a7d85460092532c4e102e90b3643b82cc91af19e446b4a5d897a10c2523c27b148e09fa529c2430505292e1ae86790ce6292669b8e7f0651291e03781f494830a94194452f8a5e14ac3424a3f91020b32500c0730f8d2786023839a8c27184c2a349d98a020d7c36c48db823a05d246cc5ef0a8d235e339854691ab09041e948cd8e0a0d92461c33d02f922e605d825e915f17a41e948ad817634d2454c3570651229e09784ed02f5223e08b847a9117151c33681ed05dd220619182608cdb198c336854690ff0a84747487d836e08ca43cc4f7086d21be11e825c8d2f0d1434b4865806a3b7a431c6af1b15218602a88608e1315ac384485f86923d5a2bdc3d10af520b62728d2680f71fa403d482186b22a82408c4571ef920360448f988ffb113c7c946b180aa3b3202dc05b187516e635885b8853f067c14f423b833a08ea1e7c371079d1e4619a87908ed713bc3b54713868a1c4a386c4f30e1912a627984a883e713f40f941f189aa07c23f6c5891df91be6683868d0d2232ca161c4ff0df102161618084810715ac04147e986ee20823e9c04d1d291f3e27186bc8f8b01dc3f447bd809a37a23d8c1630d82174c2e684c308aa151a3d6c3531b2636dc36a47ab869634643f784ef0ed605ec325812309391e9e26484430a151e462688fbe8f1b35a4203825a8f0f14742244785823605d23c0c26d1ef51dae1a586c68eb7045c32382ca8e43077c6f1471389d63c4a387c4f506b21b52386c3d1088e10da384c39309c23eca383c4ef1a321fbc0bd82d90d8d1be61ad80e10309181e2c984911b7116b627385088af739f420645758546082a2a7c4e50fbd15360a88c4089531354223851e892f1e9c0bd44398a020d7c36c813d1eb60312202c4e90d5e142c6c587b30bba34646a980c902f90fd628483a59b121b1a1c4c3551e0d0aee280835f0da90a6609e835705d909de31d86ba845b0c8c0db825c841709ec13f80931e5507ce2f686650da107c61e88447082107a60378dde80e301c421b41b5809611c47a741af8bb23642074c5e70a8d0346383817c80e31a1c0388430819f199471040c586be3952055c3f5080a130a042c0e91db5020e0258e4e810339cc27b85610942)) (q (ReplayFast.packedGroup 6 0x3902508c4e709d228427fec4b308613fee53d8fb714cd2e2e5c581709d4704147514a5d8b0e297251dc4e709d2139451d4ff989ce13a449447e3867a1f8a1fac4e906960fd27e3cfc712293fde27b849a887712dc21d4ff580ea36e27f9c017001a02f239dc73b0a153fc65338b4d14e92dbe0d38b6e93c310244f04b6f86460a945b74a3f947e0e527eccfd717a63f645ef44b3897a12cc23c4fef866a05ba792cf250fed0e961d2850a9e833d043d94e6786ae399a7f6c31d05912f1e00f80110181083e0fd820f178d3f760d08fdc9fd7138c3604285902a0a1440e4fe9867e218a741c06f1d053f9e26584c912093f961e08cc0915305944544fe384b23e7a7f0c68109453f7e19781709faf3f5c66383b519b13f760d2825c9fb73f5c5e98fd987662f627ebc3bb078232f2557c4c9098e2aba54ac4c9098e2a527e1cfc312213f5648e8f17131d3f4e2e280009d47115c7514f8391f20a1c47d4e839f063a0c75d4fd18992131c4d44cb5828a2d9252eca5d09453126624821904362f7a624cbcd043a32b25e7c55f0ac60b22559c6510cb22aca5e5cc49196a0b6c6424a03899613242638a02947f013451f4bc59f6e23fa102cfb90d81080e27383f48403080c100820504362f12100c203179608045e74fcf9f9e244a7ddc1a11f753f3e47a8791123d3f2e150835905d93f262b48f009d470a8c7514d5d9aba09f27e3c95b114e25927e1c9130522246a7e0c00f001a038a7dfc7a108c53eee0d182289f671cd43c84fad99aa33941dd8bda9f57159c1c949e18ace27827ccc3590ce63ac27c9c06b007e023239dc73b02f53e1e2748fab02f53e0616a8d7295930cf45644f7d91ae1b627bac91f015223d26c0c2a11b013dce0bf815c9ecb044c08287c6947f011c0258a3e9e573cac48d4f638ad20b3a7aec06d00de2d927adc8a712fd3d5e2278e9f082e126a53ec1631a6e29f41944f47863a1b62796c06d00ca0572795c913050e2452794c4e9067a0342790c33905b932c6642826b1961073e1a081ce9e2f13a419e8fac887712f421d4f138ee6143270ac4e5091118f66e28e15114d18be317863c9e1f10dc261845102993c260f98d909e0f136c6ca86bc9dfb3c0c77e42bf8c420afa781c35306d13bf674489c312f2062c1b4834f031e259c49284ef02c226241a2890b06663bf44e086511eee099c7914efd8666259c0b08989053a0d143578037136a37143998d190eda099c3c14ecf828207ac17947fd89ba1ff2011cecf0046151a172c5a30d5503b617280ec8c27007c00c80e2874734ac30984c280470e8c01180e29df70ab41944ef58baa18dc35d40ed81da3bce30a82ac9ddf0a7416fc34305bd3bb626d84749bfb04dc6fe4ee98c9603242ee8ee79f5e21e23c2c4dd016a1e12772c3331c453b8e1d4849e8d970d143654dd786aa375a770cf0f1ee61aea76fc34d1cad3b7614e82be9db713dc3d54e5382c6019a0ebc19b1ca6075a76cc45509853b5e226837f08c52e6e2958569173521e6224887896070d540ef834b09de1c8458182ee9d7f06e475f4ed58c5a1af2768c4231cc50afe19982bf1b893b3e010801b01c53b361ac84fd1d82179c36c4ec78b9e175446b4b1386be059469b86bf0b9e2c4a762c16500cd3b0627e854711ae17b436c4ebf8172096a75cc3530dc60da230bc61708ae0ab275bc2f91b853ad62ec8dbf1a613ace32886269d630aa41774eaf83be0d5459e42bd853a0af2734c4af1cd13a860ef83551a75341e19f8d069d330aac1944e95803e004405f4e8f8792130a746c22102b92bd668c87ef15e937561928dd49cff17743624e7d8656392a365c4eb0d9539e626d844f084e126a736c6391a61399e09e8e349ccb19bc355403789b600da72bc6e906d10afe07e82be9cab06e405c82629c9f00ec05f4e4b867e392618283649c6f1dd43f78f3c9c4719447114e2f9a321fbc3c18f7b019238ba70cc4df1c3137de1158df7046138c631c86a69c5f17741414e29827a0312711c34505f60a740b084ef0ed63c8c7bb87f5019208d43b28f4704f1388630686809c3b019c7da4e198ba618dc35c4b2b86b22caa6c8c4df1b221af42e685d31d19385e31984fd0f59383630e861f0a512cee36d8b3a98e3077c1c4827d064631c2705c35503be382c3a087f70ed63dec32585dd1f1d382e1a584ef0f0605ec064812315a7382c1c4417982f2048c55587210d9a2b4a705c3230e4137f615387209bef00fc7ce4df58c963d1a6f8c0f501f21bfa21cc669087137be0f582789bd303246f2c5f31eb9375e68c87ef15fe0c8c57a4dcd828a13dc6ff4dcb89fe37fa6e2c333099e03f40b74dc386720d92523c34f148d2bd61a58af4948f08f452348a78686229a523ca470be634ea62bc35b18ad1cfe39a816e85bf04bc27682df0e7e05ea39bc34f06d10afe39b82be8c7b18f42a34dbf84be09740228eae9b7708441078bce897312e42064ac386f60dd423a462b808a010c163462795861dd2291c62b0a46189a46cc5e911b136de3288f168aeb05342ba4db5973a1b026d8c2cb00920b226d6c173175d2c2636f8d4e837b06f45844dab868a1c1c3994d8d89de0d2c0bd4d8b8c8e35be26d86c09ad70d2c383478386961e0a6acc1c7007e0b1a529c5390b1a294c0124d558a02038416185f31c5a35461d78b589a93) (ReplayFast.packedGroup 6 0x146428984c2966f0dd459b47c18f823b0a5b4c3c116d11d1e1ba868b0d4a009c6668ccf056e0b5c3a34b75877e0ee465e4b6385423d625a7c19d033e0c6a561c4d915852cde5ba8d2a8d9f14e42a186cf0cfd2c4619f836495f314ac29a85da95e715742c380270b4d2b6e029802b169d267e3238ebc90cb11dc7a284788f5f135c7f34767849e08346d447518cd612623a2cd450a0d081e1038dce8ddb165433f45b38b1208c2291c26b0b66075a238c58303f6016c3e0804e88db01a401f8221011910ae2b58f12883303f44cf43f98b5a1b946e143af8bca218a1d1c3551ef90e6626b8f68861b0bfc6e1407b87a235b2013c6a3207201ec01381b3844a326a013c6a3004e06cc0edce5119c506ce81c86a30d4240ac013807b1ca240cc0d981f9083a2f9c0168c291a12326c77c8d830e1631fc6b38ec2836707e46698c8d17aa32fc6c1841d18da30840158ef900fb1d14761407b8d161a8c350902b2072009c03d81cd19a23424677807d1ca22f9c67183af083a40d4614407d83f2089c63f80391d861d0c3be807d075e338c2c1806300b6380c5dc407d9f02315203dc1f9087a40cc1e98227044a0ebc64d8cd11a1231fc62a803905aa017c76187430efa380c0ea8d0504d210bc6144027a0721a84351807d004e342464d82251b0640dc5f38c7f075e315403d80530096219461c40278d4601f401390372072089c0fc902b0d4234246718c7f056e155c0d987430efa1e7c0ac8c54836706c477f824f1822101c68040278d462e9435186a100fa342401383af18aa40e40fc902b0d1633bc63f856f08ba06cc15c8c3908da0e6421585ff1a0906ce16a830d0ece06cc3be87ae804f40ac35183af18aa0b5481c81f920221a2c15b8557004e35c422e830d03671da43b387d70efa076a013c0271ae501f61d1807d083a0ebc765902b0d4606cc59b8b1107e601ec5b183f915b601ac03f43f9805221821f9c04b008205720d9c07d07e601ec0d943f380fa02041d78e00874701f420e83af1d961a843518c1515f22fd45f6808100b22edc1d18bfd1b0601ec5fd804b10ca2fba1d1cecb0d4640ac03e83af17ea2be43508c15207207e434581cd05aa06cc013804d1ae62fea0d9c419075e404435085870d4635c41cb8ba907f20fcc2388d1d1aee006c20d83a280fb3b2c81c81f92056404435086a30d1606cc03e82270dda148c60a8c0317f6304c5fe82b70aae093c0d887430efa1e7c0ac8bf48e2f00c41268a630e321c6c290874b1dfd148e03e9039044e1a8c291803118fd148e808807d008235c481c86a30d4240ac0fc87171a12117434582b71d861d243ec85228e2f40e411386a318fd01f634586a30d424044815903903663b2c0fc87511936015460880290e9a1d443518ecb18221a2c3509011205640e40fc81b300fa00a464d80551a1215bc63f871195e63b0a03ec7510d463b2c60880290d161a84808902b207207e40d98c9b0e220f7402a8d0908ba0e3c03e870b0e2e359c3eb8ec318fe380c29182af039609245318bb9985222c62118d048e2334241cb8d69004e31fc761874b0e22009c02a807c8ea31a8c5f3471980b6298c38c87508e8f368c70841b39d9607e41128d8318fe342481d804b072e2ea41ee81b300563b0c3a3874b0e321c44448802b1806093445841b3976e2fa40d9824d00621d1c6b9871905a2298c5dc8e910bf62faa81dcbe719c630e402b8864a07340442c385aaa06f2f9c67183b919dd0f4e1e98ce2a06b00b464d886118a940ce5f38cd1077e33ba818c02b1ae539465f383b519a10f4e66883b119dd0e8e26c8e511a3a12dc22883a307a60c8c18f82ed0dae1a22293c2b7049e06c20edc6290a4e076a817cc77195e33f401c8ec2a05b093c027502b8d4632da814c2b71999409e2308c38919b23347b04f2589ce3c947b0502589d2142c6c4876aa04713c47985021896e147a1d2c4e70749405e26c8474a02b11144ce50118d42157435186ba9c1331f461f8e089fcf1bac35e4f1389a63472762c59d06021a7275ec2a11d7915d61528574900f18ec36044a589963f9c2638907094a2404403890d0c723b12403c4cb094a24047f388070bb24072403c4cb094a240426389071b1623f41958807121e404480b4807899612944808fe7100e3554784c28f11f5201e26584a512023f9c4038ec59a62407270bc6db1e11201e26584a5120223d419e9011098e241c323863911fa243419583050ef60d92252c4cb098e241c40188071fce131480684a5121e1b7c35f8e170d79129626584c7120e406c4868ec50ca223fc3258dcd09493b1625284cb098e241c7f38f130ed63b1447a44a58996131c483901b121a242432784a51e26217c788876b11f623fc56888f49e27404480a477b9e261dea80fc901203b0a5447c501b8dd200da80cc35d0da5405e28686e51c9540566c4850ca02717b427e8430a023132c2228902a01f17341e9500d8ba6190c360500b86963cf2804c32b1c911dc635782370ee2217a803c4e50a114016199816ea00701bc4424f1d8692080a457c245115d32ce06c8cb2963317ac58c4cab864e3c740004405869610123d8c4e30f61082e655820a9f5313bc7d44f77868a3dda5c5c32f17153a660b38e989e83139c7a08508a0032f4c1de8bde9cf70b2473d82c69fff0cd40b84e41828a))) (q (q (ReplayFast.packedGroup 6 0xc63c18d170d9100160028838804f13c424d401d869e36ca00ac34f1a7500160ed8375002a009c29c85310b4e0dd4002801d03b6005401382250066322c018822700aa07e43a38cd080670dd40ed8015003a00140138031044e015411281f90a720ddc1d880391922018c0198ce707a62bcc7648ced00ba33aa019c1db002a001400e8375004e08941d88c910062089c02a81f9205a1d0c3be879f02b2313a018cca10762329200ac033003a0014018822718fe076c02d80630066007400a81f906ea3344680902d009e1d0c614877d1c0622c202dc033000a00740d98030806700c429885390b4e1a8c764801d000a0894113801503b607e41ba80330b06016c03181b1010e1d3c6b381d918d6328466685530a4d076600e81f9000a00c411285310a72169c35181db002a089c76480330b06016c03180870e9e359c1ba81b106d615448168c1918c631ec63e860b05ae108c2918c78810f380c0ec8207010e32c42118c1c840f340c2118c268363332463b8cff195e33f401c805d8f82021a02dc1db003a00540028031044e089429c8ec90a62169c35180330b0607e41ba805b0e9e359c02e902f199101760ed801d002a00140188227044a14e476485310b4e1a8c019858303f2016c3a78d6706ea01742a9824f0362013c8148ca080bb076c00e8015000a00c411382250a723b2429885a70d4600cc2c181f900b61d4c3b7868b18c631ec63e82d702b23822027c24f08e100ce34583751916321462d8c95192e32642ac80390ece0adc305845e806300c40ed801506ea0ecc3018cc88063005467980311846013c60482510065013e1ba801519e60ddc29285fb19ea33ec20f85111a561004224403383b601746798375198e0014604803307ce023c53188190e2a098c38e846d01a609a464940318062013c2118cf4809f00c400a85fb19e500c60ed83b306ea00c42118cca806300541ba81db076617dc66440158b8a000400a8403074d00561e7820707fe0f7400e85c5000207e4002801506f20dd41bd84c30742107c67a8c0d044e30f463c803108423092018c031049a298c38d874b1b52013c290871919150e861bc820707fe0dec2e28001000a0f3c26183dd03b60dac1d084fd09e613dc21084ff085a3024611803300ba023c2418c5102b630dc072826d0ff61682241c159000910b600281db003a14e429882270b4e176429c854302b210b428b87c90d121f3c76f8196885b212461f842d049a2062216cc0f090e2fca1d0c01d03f2001400a8375198e300459b8227187a31ac6458ca10e2e0e821e7c20707fe076c1d98b3706ea17f420f8cca8743108460f42078b8a00041d341db800a00741bb8207191e089466c837503b632f2103c207003a0ddc6518c6f039a07e411583a119c50e9e2898448874314c429c85a70d160ddc1ba8cbd00723b243518cdf19c20b5c6b9438b86b231c2103c00506ee0dd465e801d044e33640edc3bd19aa2e1428984490bfa180c66e8cdb083e0ffc695405586ee0dd43f88c72803b005400e808d0009009e0138cc107663392013c3b70762331a002c5390a620ddc1ba80051fae16ac1ba8377000a3f5c29c80271d921f2c5ba8bb706ea0ddc0028fd70a6214e42d380270d463b241d081db0d1607e41c5801d002a0f3c1d3802d076a338466f860b0aaa31bc2168c8f00aa1d3410343a786ea0ddc0028fd707161f2c21e801d002a32f46678ccd0c161554635842d074e322c15c82d70b02231c2728483098e383a2aac02b1d86155c15b845f8e921f6431243cf86ea0ddc0028fd70a6214e42d380270d463b241d0868b03f20e2c16883cf199a117c8188c6a88bf0dd466685310a72169c345801d002a10b417983a70572055c61843cf85a20dd41bb80051fae14c429c85a7004e1a8c76483a10d1607e41c5801d002a00b41da8ce119be35cc637842d05e6323c3dd815718650e9e66787cd19150e86002837706ea328c1da8ca083b72dd4428402786ea0ddc0ed40058a720ddc1ba80051fb62ee45ef4005804e0e9c298853906ea0ddc7ed8bdf0b4e00145f481db0d461b6c5f2865911d5009e298853906ea0ddc7ed8bdf0b4e009c298853906ea0ddc7ed8bdf0b4e16ac5e683a703f21a2c5d48be30aaa00145ec83a1073e2f9430583cf0d86196c3ed87e10fae1d5c3148087056e2f241118bc0879f14c429c837506ee3f6c5ef85a717b200145f28be30c160e9c3458ba90aaa0e7c3e5873b079e2b0c3ff88eb06d60de41bd84df0c46130c3ea841f0de6177c5f043cf8f962dd422443a786ea0ddc0ed8be3175211845dd85310a720dd41bb8fdb17be169c00286a306ee2f645f2848702ae2ef2002cba90e762f8c5f48bd511d20dfc471800509fa137c69540059752117c1bf8b7511da131c40085310a720dd41bb8fdb17be169c2aa87cb087a2f645658acf06d623cc27380271b322f943d987b90afe182c2568703000a16dc2da8608800b1f0c3ae878b079e00141d34bd586ea0ddc7ed8bdf0a6214e42d3837706f613dc5ea4be986ea0dec7764bd5804e12625dccec903b52ede561844897530dd45e94b758e761f2c289c37906f6144a3e5c37706ea1f2c5e98bd907622f6a3e5c37706ea2dd41bb837519820ed466a473b86ee0dd43e546cf89d20d0c39d45178d461b3a288c37906f6144428b84c28a27) (ReplayFast.packedGroup 6 0xd9c40e801b04d630ac1348c9e834306940d383530651060e0098831051e2072009c0131062060c12540138026092a010c35d0651004e0108363002500860d281a104b602ec383832b0042208c7138ad88e0f06940d0825b0176068c53e883d0322061c19b835506ba2134404882910b6139c42187a70e0e1eca421c84311251e063c08782846f13445c54183869e2b2a00dc01b0042060c07140bd899e03f418281c88027004c01080bd046e2b1405f40bd834a068405e825b046d02f60d281a104b602f2573c32f09a205ba56cc1a703420b1a567c35f0cce04fc6ce88b596ce276244fcf850a3d215626781c890871dd468c87ef1005205627487e0901f04bc5c448038f06350c7bd46c98fb61dd2340c4f10a3d151627386c886a3138c0ba42858c4e1482125c0bd046f20c414a8814817b069c0d08237058e092c05e834f050a203a125c15b1f7508de05e8351101202f41a78353046e22d444f4237817a13bc0b0834d06a614ec2a281a1046e1a04411882910aa092c40a4237900602f41a6818f104620a405e8337102a406c11b8842900702f41a7881c84d709b41358c1a846f0a740b083310d5e08dc3b687331b8a200a45ac2891169092e328833105f63ddc1258c66817b06940d383290026006c0108163017a01fa565c1a5034e3f747e98328958b17647ee447f828a11fa561c6391a392afe37384d71c8d29f60b18d3694c71bbc35f4a4b8cf638b2368c2f91ddd12ee33b86d0864b0be476e42c58c8e3a9210dc1df1ae908664e089c30ca22622021c21919560d3c56b823d064a18ac105804305960b1c0d08bad04350b0625d84bf0931086e31a814c84330d3c11e8d371a46086410d834f06d2010c10c82590d660b3a10ec27f0e2e09e210dc25d0386011400242199a4a0d3c691823d1a5a096c0e082190f9603646214219847a096c1a78d350ad2290469b814d1aa601bc00a4043847a0d3c0218ac519560ca2021c34f047a010c12e82c106520b1459440438b8a0004692834f02e608f4021852b0bae37ec13c8219149207d210cc0430aba056c43e420d841a087410d8219178508761068c65043a2efa106c20d1b75010e1a785c50002348c69b80430009292600b800d017d15c62b8817a93c301546b48b249173176445c48f3848a403a476c4e3020605d2234c37f099a11a2475c6250da923a627287e091c719dc338854691b3027c696440b89be40340b284ff00f611441e884371bda102c14f846b0d81046e271811b1f61102e1e884371bda0a7c20548d787a2176469880bb0e121d82456c5d91159231e333862d0bce1b42458c44d0a0e396c233488f847a02bc06c8f7883930cbc0e4852091170e9c1f446d189f21b4210fc4e31f421f3c3ff821e849f093c0b748518dba1af2424c4f509ae1b5431286d684a3133c07e82508bcf17b42f385469073095c19448198b0e18542a348018d7a12bc25a86d51a6e033a25cc4af09711ffe76a8ef50d7e173c2a346258b1a1afc2dd86248ff719a438747f18b0a386a14fc5bb0b1e151a073c0e705a60a7c39681328fc3131c28447db89de1f661a58d190fde1e0c36480c90bba1c323ebc4fd07ae179c21b46858d0a360433f47d5808e27841cd85758ad61b02002c0050ae90e8e00283a2840b001410247cd800a2dba3e5c00515ed1f1e0028f648f83001453e47bb800a3c1a084c00502111ec60028e168f5b0014787462f800a18ba3cfc0051d8d051e00281468f3b0014573477d800a3b023b8c0051d991d9e0028d908ebb0014445414d800a05323abc00511b11d3e0028b7a8e9b00145d840e9800a03a23a5c00516b51d260028b8c8e8f00145be4743800a2b6239dc0050f8d1ce60028abe8e3b0014524471b800a235a38cc0051495082e002820a819f00140674717800a2eca37ec0050f6119b6002866c8def00143d64149800a0522379c0051aad1b960028fb88217001408546d3800a3d0a362c0051ba518a60028d9487e300141f84625800a1bda2a3c0050a8d009600280248c4713e433386d0894301040358db90942019c1cb404f807e013a112c58b044a2d0a2dbc5870cfd16d6002825f04ba024c6b04583800a0d5411e82a11a4a2b5c0b48cab0c5600947ae8dee8b030ea47d3457f86460b1a2acd0390b5d0f9680885aa80a30014028807e87c700147cc88d887c30f8c1f28c0507c230021f2c3e507ce33021f1cce718160f8c6644557821e3d622aac33d1f0d0fe619582f907f1154e31d8f9e807306642ac80390df915463828543865e0c3229cc64f1ec114c61508afe8a4f192c41645258dde367a291c4f50da114861978b108a2f1ba40d74513869a3aea288c4e710bd0ebe1a483ae89070d4c5bf44718dbe364a108c6e904ed07ee5f8820d042207ec643445f86921dc2216c3530da5083e1078c728847139c3624421887a17747f4441f86963d02200c0f3013e05b21ffc44320290f4e1dd8bd0879f141c1d3c79d0f710e86372836486f73ecc3da437986be0a021bbc63b0dd21f3a1bac4cf06d7188469442519b8a093e39c8466849b044453241db867e076a103c63b0595076e1958e371c95076614e82fb0ca60b7a0e4cd2f02dd06ce150834d05d906c60db82ce810f1e446a0850c80bb0d247a0405b867e080a02ac641111d013e11381c88067135c27a86dd0a3d)) (q (ReplayFast.packedGroup 6 0x1dd2434c6af02c621a45bd84c9108a047445d830510d521a64398875023a0c14434431789ce1abc2638317101503fe433889b01fe215a435c06711c903fe07f84c7108a03fc264883f171a394c40243f787ee1c9e088835081ff20140c780ff10650476271844f0c8e047423c40ff971a201443d885d01fe0c4c274889481ff0bfc1578805030e043c43583cf0012001c001837306e20584274833d1f0e3a1c099872d0e4e03fc58f487b971a0f3c43d831309d2202c0c3880490f70bfc1848305116e21ec460867b028a2aac14788a0971b0f3c42348bd89c60e6a438c06710e122ee45e80671175226e40283cf11352dee1b9837102c213a4743489b91361b6c42e489b90ba1f3c7d08565118e211a427c50d0f2a1eda40bc35f1b390f3e4028031109e205c272836d06e220fc264844311360f3c1a8489b89920db41b980f30222383c4224895830e202a40bc18f102e219e018884e902f20cc433824d102d219e43388950d1e235c5b3468f89ca0db41b984c70fc222cc18987b50d1e3efa44ac4e506da0dcc42e8857108a1b6c26387e10f9e1ed430d8fbe902f0a5440b486796f6226c46b86af09ca0a5444a8187098e0c5c433489b849a068c14a889a862f0dcc1b881611d0d0c4e1b983710a120c5c3d98315062612b25bacb7500f50c5e1b9837103060c5c18c8e8696eb114c39d4b67852a2252581c4db05011f5627e8268873713f4140408389c61f541a8804b01060e6c2b38fea879f027c1e783ea91670dcc1b78e151a8a23a240fc59b0d2900c60ca88330062207a452c4f11bfd1e6e1508b028eb30f4474f844f02d2059c3ac814307563cc23acc6f3004a0e3c23b403196ce1e6c018844709aa0cf43ac8845006621743ed8b750eea211c73e82c5104900c6223832f067a1d64267803310ba2dd4018884691432294459882111412e263238d30970b011c68f4b1187a213540b284f3058603843868b110be23fd424984c296ff1b9c0d74759831a215c3ac86e709511d663ac879b10e12dbe1cb883091570a1c45548f187263eac35cc56b0d7123be47888bf106a23ba3acc759103f0634405479b907e1d665b3879b10ba1abc27787588f371b7440f43218642006a3acc4d102c20dcc1b88759095a1fdc3cd8b6f1ef621725bec35d00352dee19f8b7484a318841284b7586e60dbc275864f18763cf2435c82110d52dbe1b683710bf617fc1f448978f22225a40fcd4f051e207a5b4c67b093d125e3298343025e125a5b3c19110092d6e1ac801a8fb313ec79844a18b2612823c0c2a1175a19b475d41858e72061212ac25501810b366c58647059915ee1aa81df04f60c8c58144319a321fbc3c0411b87a220a408d816309b6130c46a814d11e6114c2a387431a922d641d68024802729f427b84dd02c6113c24c83ab1d3e0f5c1ec8012806313c427784d7088e0f443ec873302e2027c0f8857b0b8a173400084c308aa151c1d48dc1086203242ee80308fd7111c3f54b398b9a151a59bc4d70d812ca61aa8f90964b0d343908aab03be0c8c3258e7f04f509a61a984df04d12c462238dec85b7326c16d8c5495ef0c7469c4af38dc2148a56dc4f3088e397256cc5870d46169a565c565021716f42a340138026042a529c01314a509a600982688503004c14043a180260e8229dc0130a75102e009840a853f004c14f45e78026179a471c01311c5189600986248fff004c3ff421f8026087a463c013118d006e009801a8b07004c2c145b5802616d21f1c01307c5001600980048747004c1d14205802608123e3c0130f8d1eee00987ba8213004c08447b180261ec23d6c0130f591e7e009879e828f004c0a3479d80261e723a3c0130e8d1dc600987708ecf004c3b3481d802620723aec0130eb90536009814c8eaf004c3ab474f80261d3a3a6c0130e9903a600980e88e97004c3a5474980261d22371c0130dc51d0e00987428e77004c39d473980261ce238dc0130e35033e00980ce8dfb004c37e466d802619b237bc0130ded237600988dc8293004c0a446f380261bca372c0130dc91b4e00986d28c53004c31443f180260fc22a3c0130a8d009600980248e53387c35e4035806a1ca2367c4c90d9d2b160fe8c9c83ff32e464481ff18d12b0e0918baa8c5f06ec437410b8c5e042a53ec44f09ee1d461d48750821713740858d1c94a71ba43b342e789be1b02170c2e705c20ca2378c0e500b21bc22d0c059011e1682109c2a701e101f656d821300f928fe03387c48e53039439448eb8cc60aa417848d588a201ea1fbc16309f2113c1fb87fc90b70c140c1484d81fa07222a0c4c9126e131c49c84a5049a1502407c343101d14e6273853886eb03f41ba484982ca2ce240cc3bd16d11a062698680834f069c40c484389b62b0a41ec34d1ae920c62698f189053137c80647fb8dc21fea027c563009d208e2e888d483a3066c0e84749816a1d2240ec59514a5202627b8e788ebb0d543ae474d89ee1d323becfab147d1d1e1ac877c8e0f15745cd46e386b21d1a2a0c295125514ee27c8d8711e6238a1d0c4f905030d4c134426b85521862134c6df11d611c2125c6db006d06962868d892015068e31c81111b2e11ec203835083430d4c371828083070e84284401b8dba2122009c24b0a8214ec0d181a5034e004c0c18fdd0b8a00040d083290bea) (ReplayFast.packedGroup 6 0x3bc36f89950012248c080828192a22a341b74101821603bc36f810081df26fc25289090012248c07789ab02621e9c221828112a103be004892309fe042c281816509be0f4418a89511a6203fc4ca8e6b01de0b0c1b7431581fe0402085c9090012248c0b2810b035e26ac18a89bf06be031c58982bb09b626cc3d387b50e6a37144bb8b790e9e179c35d861510720b2218ac10b035e26ac252800912461e9c22182818f661fbc42f8965047a0d6c070818b132a358c7f442678a22064e3f783188217064c07fc0090316248a004c2811376042c004831504ce1b7c4ca80ff12ca22b44d584c9088637a4794428183220c5207fc3150012138c27e828101fd0c5618a899500120cc45be836f851e25921b6c1f30ffd0cc66f3831589060022133c00904ce0c5400443198f661f7a18ac28f1e062652085c10b0325099e6a789648217042c45e80088217042c0c9c3191329042e484895100120fc44dd84e902621f544d54101852a2652048c4e30bb234c41e888d7017629942398412801300244b281010012259404880ff851e2652048c0ff12ee00244b289bf08621ecc39984ef069605847bf85e50fe61fdc580874102461e0c1338091137e1abc6e2833313660c6c80d829b053a261c1a68e8905e20bb437585950cfe26ec30687a71a6226aa07fc00912ca03fc080c28912a103fe0048965137e10c43d984ef051e26540ca89bb0f4e1f840854091831e2422004c9bf012225dc004895106620a541498995062a24ea004c09112ee040407f836d00110246080809103262542048c1010086265414b80911275064e14a818f132904060c98995063204044bb819301ff265407f829705f224ec75789868203064c4ca810106330a544a84101832626544848101052e24ea0c9c909032625dc199831512761cdc37589bb06320a4c4a84315869e382c72b831483270d3c021895106d21bac37489bb137a0a4c0c9893a86db0d3c277823d11722bd44d587b30f4d0c662658405088a268218ac9bd1c46261a0c9c9090996382c7db898682630dec3d3410b93562e244d94101847a3abc0db8d2d130e21bc04f85d9135604040218994820313441a582371b563f7a07fc265067a0a5c14a893b12a23abc11e8987006225dc0db8d2d013e03fc4378909046e17644d540ff852a254414b893b04ca3abc4c3803112ee02460db886f047a2cd4696810f059e0b1c18e82a3054a159459e8717041500c627786af067a0584195829d1a0e224c2b885df0eea04ac68c876d0f06024445a4009832626ea003c73d0fe61dac6c6864b0246144a001c10b10ae002441f8007000622dc4058d551a620a3c14a88828013002407f886709960db41b884430a1a1ed43cc83e90b8a21140018d6e8013213c003800310ce03fc439868f001220fc221850d0f7e1c142a18378801334c440588b71aaa22ac4464007918220ca001c61b01fe219c265837306da123c28487b50f42118c1b8815f1d0e0c5439a816f0f7e1c143d987a5063200c4004800700060dbc3d185431c920404392872b0262122c3a247a391821e8a247c8c1091e1e8e42788ca891f219c272848f0e8b211440588b706be0594423813f10123672247c0ff10ce186c265836d06e621cc23187a30e0a150c43384e506f3211c40588b706be04fc4158b911049042e44a885d10162b3c12588c110ce222c463864b06f2042c46888b311a50de643388c511662322085c24b10ce231c32580ff065e0de46e182f9021622cc5b38867118e192c08588b304961b6c24781af11bd123e43384430e89042e247868b112a219c45f86db11de09dc26f85c502162382247c48f10cd231e40586db0575222e59d880a891f139442343798eee1cd43ba87a5101603fc43384cb02be0dcc1b7837104961b6c06382bb0c960de4272848f095a048c5c9842f01890de640586db06f2031c1af868b1182225443380ff11ce234c6e28d0f117e23bc079863b04ee137c16785bb1002070c44548c18316202e018880a909f219c1b6836f0b36111442783c49177136c35f48b7912a2172018c0ff116e05dc0b58031032e225436f885c916f219c07f84cb174e2dea45ac23b188922862b58392913718ec7a9489789fa2c0a44ac0ff10ce132c0af837306e21abc2738e868e8b219c2728744911703fc44b88e08e8b03fc43384cb06e60dbc3a28e1490f719ac330854690eb113c76d487381fe0dcc1284871865e04bc276857090db115455e42bf853a0bec15f486b8baa1b02434c38d071e179c5ba874b1aa227623acc4d90eb1210e0458dfd01120092402c6670c4722d4062421f8db6188c7d0858f0db6188c3b385bb043d1c261a888ed021a009226ec14301620f3e0ab8350862f058c27183d10986115c22a83a907561bf438480b106a21d8408785650c9102c605880b700490c4e366862481d7157c2ae8fea81830eac7fb401f89fa138c0b186db0f621f3c7d081f30ffe18b431b8acb118e130c22d801f002203ac060835082170db41b884c90886222c3d340139b2e13740b1844f002629f474f85c10cc2042a07fc31301fe219c40283cf0d5e058c0c7818711a621b45bd84c9098e233c03388d08627219c07f8805079e061c18b8847062604444224313908a139c0b1811d108621a418984c910e2139c18984c9089e22ec19588931db6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59c586414982ea127c42e84f702ea127422a85d1097e22d440883d1075605240788743083a22543438410829305240cb41758d3e34c20a4c0b907a213dc0b285d91a621d842378e00821b18dc43541038c6e151a078c88301660092011c845004502ee1478914815f324416a8ca48107090412f4021847a0082038c33d201100c601286f1021a05d2011c03109f2140c1e7802315da112403886710cee138c0a48529106608141d58d0c80e3140c018818715da112408784f91c5a138c0a48351106601c41d58e5e8047140c01188d70891008e42383cf006213e405d802305161f9a011c0311c5a211c0c384f91fa20ffc27180830516199405780b50e9203c401283ab094612f46e090130192008c03280eb07a63f52078c4f902c6115c0818b0d094603c42128f46908f007c01840bb8176299241fc443132120ae22483ff19dd034627480d0836b0f0467240bb82c6138405d83d103691f9e04884e30a0619c433b831311c614a4075844907fe37823a4c45509460eac0128103055603c2332c3cf09f20d44476810d0e92127424f845507520eac29485470d8a19947f547498ce219dc47185291fd615b43a443cf828604e437883ce8e9319c433b82f78a52098a145c5cf1da63faa0a4c4e30e9e17b47f58529062621b208eca7705ed00c614580130062266c1458785012226c428187df138a04744be8305065613240a48ff912520cf40c14149823a25f4182861b089e138c0b184fb09860f5c1ec862902920ea416184a312d6192c19d86990fce4022145c031012226c4264899b05160fe4221850d0f7e1c140c38929067a3e1c091868f12fa0cac14b8893051e250417c896b15562632145c031137202444d884c91336140c4e281871ff224a43f0833d168a3e1c3df80c902461c14804897d1d461d244238941051625aa018c031002600c43c2844f09c6058c28187df1d3e0f5c1ec862907521f0c7fb43f989c619ac44687fe80630fe404880831fa222e4281824900b6192c46084f7030e204401881451c82217424e83ab08aa11241ff86f10a5220fc1f0891e80630cfc7a084e70bca00c4221883f122e246419582f9030500c64b989830062247a218c2ad0a6e07d2018c2f900610fe60488fd11172140c2d687b30f7e1c140c388c107f222f441588ab118a10c449348c59fa216b43df87050f6639f4218891687f3016c2d682d10ca20fe44bd832b116d230645c80911fa2016c32584e31e4e20ca45fc3ab093d22f64c58e7d12d922e604889910992139c281818712360d2c3d38443204a1ecc431864b1a3217743c18d8d0192048c77348b7867e1ecc57487be9067043c7518832916b12c475542f785420bda459c05b0baf3c744ae45d18bae17442a3488391060092455c9591cfa25a2206c63b1a6106d620681b50821206604e8faf07b621ea1e9cbdd10320f4c65d48958e76115c2138ff6911b198434f8866830b0d6c0c2488b88aa1272439cdcb10e6365a441c6c507a921ce2ea85cf10f510867fb843b08423702434c03d06a1219e2948fea90bb19ac77147c188aa18623a4c557063a043c0db857f171e0d4405780b50dde1f047d080890b9e1d24372858b1ea9215e21d8ff6908f223c27b8ea3021e1f7c1a886350c8a02d40a680251f2e0eac25e849a901308f46968847166a2022427c1451d59211e0db80891f3521163fe824d0f0a3d1456e484386563ada1fcca3107f228ca3e1c1430f8520fe27b84e70a063fa4794850b0f66177406487ab097a21e2419c1750de302bc378482b82c608f41aa8d790dde1f3c7d088258baa1922384c811111e1bc4384480b854e0ca2404c0af00491f7e37787ce839f0c040e747c38272009210fc667043e127a313c0e5026603e431347a38afe3cd41674781836e34b413186b31581021627180848e8b077c758473d9732369a395c66d0d4d1a76310869c8e4b07b438e46ff9dea033a283c4c906fe141c1d3c3a707d91bd6067901888a70a844248e67027a0d5c741829881df13f41af816501de01ec05c80b308a61e743a546f1816a0092375c74304fd1a3e271810f0c76201c7f183508ccb15b413040858d0a0d740b18c410db619943e78fa10c5a18dc57c87570e3a35fc04282ad178e0d42332c6db0f9e38643b3862d0cc91a1636d8ef50ffe3b54332c7570cca4062303c60716b1197e09986278e5e002a1b6c6db06d916862f380708a5317542e78546891f189c2a1448b956a2acc552447385d218546884463866605c21c7c38f08f5116e4218fbc887304f421c86691555104e209847a83a3074416e44138a0201ec22988d506be21a2202c1570e950fc60b282a1027a0d5c7338aeb0f8e1e02001c0030de10fa600185a08073000c01c41d78006075a1c5c0031c190dee0018df083a3000c0e8400b8006002a1bcc0030dfd0dce00187c286e3000c294436f80061bd2198c59b0d350c660f88d651f823d3a18acce71f563302154c51d19a10a063708d4e82f3290434240ff83be03fa085c2a9107103fe1c580c902f103a636d8ef501d103be26f8d3107a21764261860f15fa35f42b58d710022116a004c009124603bc07f810b132903a636a865f01d1042e14a828081df03bc0048923137e139c0c689ba81df03bc4dd8009031a248a080c1af1cd634c2077c0ef0012061c49140ef8216) (ReplayFast.packedGroup 6 0x1b60368023029e15fc6de80650d0e34b436680e301362d5402884f70c260324281844907b60aac6f585372026177415688d110723f4419b8f41168a24a21edc0e301361b341d484f716aa014429486b51db10aae5aa88831bd501b62bf814f0046140c22486e900d9053e0a782ab00d205641ed44359ad21e3412e442781d6169a155c50308921634011836709ee140c224814f07560ea40c7815902b6022c21386e90f460aac3f3849c8557381c7108e6905561b02213c08b09ee06843eb8427044e169c3838dda884f08ac56f81bb0576238c24e414f8046140c22484f706ce22d46a68e610fca370421a814f1702280421348b58dd220fc45a48c1888626c2411cfa109c6208a45ac449115610d2411c7290a511b366d0868704b5185e1208ac68b630d346bc4429802a208c11e8eb5047a16c475f81e30c2e1d0a1e9c4f708520f4a311c01d008608f427b83d10eb2098426f8eb502ea078407844318a520ba46df88b50d81109e27c86cd09450b860c78043047a0d3c17084f7084e130c2148015086237640088ef3093110c606f80d909ee010c1a7823d04b610c43a186230f863a640f18fe0908307b44604431802206e4218477d847a1df225fc5c510810b8e27b849f0936215c1718595097e2dda468c4db1d3d233e29f81ef028a2da2465c4c9098e2ae2464c52904bd231e0c58b5088ef0b8423b48c58a52230633e82f2902f174440b48bf8bb22d523a4c613111a1a1c6d085371a5a3bea036c4f7115622fc037806d0e9220fc52e882a917f22ac4468deb0b2220fa23bc4f7093a03047798b60807b010401e8476917b13dc3ac48b9801a06e444682330b1608a239dc14501161cea090c3d109ee05140ae84df0bb205d472a80f1024206dc40648b38646090417886750a8d09ae22a826a8f4706dc3d148ab9a9a16ca44ac2f305e2088c78d473b81121cea109c6f102e6052e0a58212911b356c41545b38b6620aa39dc15b042603c22c6c4f7086a10cc71e83d70b1909ae33a826a8983063c72742ab89ee10dc1ec84c10e0e169c3a6822b0e7620e41558024910716ec36f85f4905708c44158228907f08c411485631d35205e36285b48b1b16346e847e7897e1f6622b86c505c11df669a87e704b90f9633583e48ea30ea42c28b52857712fc15d41ff83fe1d44104821518bd1d465628c828e9301bc03282308e7706e41154623847a3cec69a46179d32151a2bfc18b004512ee753849e87b735346ef849e813b090401283db0139108603688be8823097c2b4825a85c3185c194409d804a1bc404e42bb88aa185c57585468293052c36282e081af17b425d40238842104406b895d035e035c01184a508220524281899108860ebc4cd8b79032e031c15d86710bcd128622183ae88df3d9c06e84b1095e1d42210c0230841061627d813f0309104601184110843140c58342c589b60b12208c41101ae257401184a50292140c3ec899b075e103441f44118a06008c0a486ef032e205c7d287c708410f4e0ba874282a7054c0a580f087230ce419d895a81bb14a413b40d78046140c0cb8af101ba035c28183910dde06ba1c8c0d70a06008c0a4819701ba128409f8ea309f612945b8866b0822126c1e9873b072110461d5841108dd12862818023032e04fc0a48ea31be6127c22a83ab07520f4c23740d78a06008c0cb814901ae037606e81490a06008c0cb84a10a4a008c281874881bb140c22480dc884304fc751874b03822b542bf86450e9e1acc53f88e313b1037606e85030046065c09f83ff19de1bbc31186cd0ce219dc67485290bf6339a06ec5030046065c5788503089203721c8c421036b0a3c4b540dd8a06008c0a487d9032e1294212813f10ba2dc431d80dd0a520ffc3be839102b6201c45a8bdb19821a8c0da47d9959e065a250c165089e045c02a813f1be62b843ec84a102b912ae25587e081af035c40b48738b12127a06ec63b1d4604fc56a8207063a1d2a06bc0d701ba3a8c3e38025038202e42ec888090d7137c10248478eae14ea422c4cb098e27ea419c4b108aa1af441286be9057158c2d347e7808a376231bc9b71b8a24320a4c023029218dc3f384f70eb21092402c0411b8d1f9e28186ef0e931d240cb476189b60f5c1ec86290de611e23a4c4db089e13dc0b2881709860f5c21489d90ce219dc29486290d8118de0a480231af604fc439454d888a14320a4c14906491096281882a8293140c01181970292140c3778023027e188c32586cd0cf619c42a6850d087a0ffc58b8411084915363da87b70f7e1cd438087050a9a18dc332c9011b8a25ba31bc6371b8a25ec2a1896c8c6f23f4797890c8a9b264c48389b70a8626120a4c149064b140c0d7882a8293140c0118197027e2174281802302922bc4252880507fe1124192864b0cde1a7c33085290d8212c47fb8d4d1166313c057898c885f26e41d789628723257c1d789a6864b04fc42e8023094a13dc7d7849f116a127408684550a8e14a412085c30d821774217861b0a9a367419b8863121e25f44dc899b064a2632130c0b907a2176469884df0ec22c6c1c882610c920c9c6d2442587a213dc7d284df02ea1d2a208c0b907521744208842487a712c42e880b9084a2bf476883d288df1cec07844259d2e3672208c5d101721074217840f07a7208c1c8854682eb)) (q (ReplayFast.packedGroup 6 0x173c16086a6875f0d7434284af1f121b542f482c086db113c23a41f396e211ba074cef503e603a41b6831d0b8e363c1d786ba8b8f12c42e785290d6e0b0430c454986de1c2c2a445b9859e1acc4404239879617842e382390b711b3617f82e2828f051c15082411e6d1b2e2268250833f06740cf876c8d6b402c32787f50e02207a33dc4d308f1082e10588a68c5b2d24316465d8cb21b42321ceb31cf910063c084010f45007e01b801e8c5b36343c1876b01ca0334328865e8c47105c24a448f8ca2123a30bc6c11b1636fa309c5d50abe1b02304c5d50c5d181e20e827c8beb08f41aa880a8bd7229c00445d182c600822e0c6e11f2916ee3338af28b6718cc32187468b23090c012420b8e821fdc3654045808a082a2c6c2a115d6051a2bfc00f001a02d40844571873a1222114c6db0c7609dc77a85cf045107060db8910828f0a841ac8570823b06dc454823f06b20a840b28aeb0386070438d814713b2047406245719e661b9433c81e71ae914fe2ea86b30b9e1e7c74087468a6f090c21343e586460b2a1efc09f07be0f9226ec9490f222402260cab30c9e2a9a25fc713144a2d2451944a38e26272a250c4c7030511de3748f6688eb136c2e088ba88630cb41958944885f17cc43c44298be6361c6fa827c884f0d546e443e59ed60d421edcdb71e210f4e31d86a6875f18b42a3438f8b3609b430443898fde346427b8fa91b1a1dac25e8ac286cf1b9455e4325921e02a44ab42eb889e20ca174c4b70c0d0b8e1a188708443139411040239c0a008a170c3e50b5d0b0636d86fe855b0d543a242ab822a0e3a074c4fd01d104e609c84dc853f0d346e4407d805601f2139c01d0011098611e838884370d5410d4233844e3aa2118c4f71ead08a636d88008443131c45841ef867a15c20f4c33b067e25aa0e5c01d129906ee265832f030505fe37286bc82a7132c26489ee829f166c1bf83c6821304241a84049839601240228350824300ec43440ed89ee234478f404f96ae109a011cca9053d0076011804f069e00741b440758ca223fa00ec023009e03b400e8043047a13dc3ac80750c46137c75a826107a63a8200ec0ed0046013c1a7823d029235e40a28841031e14a43be804f047a0e24011801d028a2104021834f1af210c2071c0e3124103b60768023009e010c11e84f707a201d42ec862309be3ad406f81750b6903b6011818f01da013c021818b00ea054c6a985f10bd6048422784db0c5211d423c8f0b0d810486252814f0241054e0c7834f047a1df42e286b500020b84194414f809e008c6a985dd083e03c2076c0230342013c02180ed0c460d3c2f9842881db008c027818f008608f46f285f31c5a291c3be80150ce217140008021055a3bc40768e951d1a096a0a4c001097e32aa090c9c5137225f448782bf1319042e2c4849881e3249c7db891881371be467b4083831e1292027c325009e008c0c5818f094a020c0f7810b01e205141b381ef0a7e026c46382e28217013c4678083809e008c0c5818f094a01d40a480f11ff216bc10081fb0a12231c0ac8f930f66215c24f87ef0bba020c325842281e324b44a089110bca107a04ec4c90941026e0f78c492006221403982e280bb179402e4083851a25aa037c445075d013e037804f035d01be027842480db406c7e8404f80da013c011809b031601bc03288be80df062c04e808300de22fa041c5b3010502761a6809d08fe01bc0f38b550d0e1b342e88cab02150276337817f16660bcc4758323054e01bc0f38ebf102d026e036809b00ca008c1b381590316184c6d08687195634b423b409b80da013c011836700ea22ac45c808300de07a44468b1d0b161d2443e84fb02fe1f642514083845208c441581b70b0e34c41608e1c80eb1ba4011406d809e008c036873b117a063c090406d80da013c6a68075167e2fda03ac06d009e01d42c5808280eb01b4027823310fa06ec01183671a9a13dc5ac85911ab60aec039849a80db013c036873b045208c40dd81b915b2054c179406d8046013c1b3806d00ea00fc1e884f7011203c402884df161901d627b822b00ea020e7648d3080db13dc118806d00eb0ea42c28b5880db08c411481bb15b206dc0dc84f70576127424c8075102203c2027c57f009e008c036834d0106079c037827316aa1b340288d790a51020e027802300da0d342bf809b00ca36f432e8687082219f4041404f813a008c036834d0a06013c0f382210292053c174887907b2130415542e98c2e2e020a7cca910f20f6426085d504c5052636f8022809f140c224802300da0d340a481bb029e1d34027858f0b19053e33a8eb0809f01b40118503029206ec0a781b7013a013c1ff84490bea16ec673860319c9053e27b8b2b1f32179a0a4c4f7089208ac0a4865d0cfa2b64764814e82930d345ab81488557096c131832311661acc29482eb0f810276281844900da026c0f38023013a3b240a48fc5029f15746548e690d8105261a681a10cf6169c2ae8145112902761ff8503089201b404d81e503ce008c1a6857f046621f40dd81b900a2052445985b106520ba42a3874d0ee20a9c2ee8ff9013a12942858dcd0f661ed421787ef0e6a038c7bd897d1b8a243a071c9171b8a23d204dc06d045208c40dd809a8107038c33a85470a52020a071ceb11ce2232204dcad90cb9) (ReplayFast.packedGroup 6 0x19f626f86bd0cfa0b0a383c335099605ba33ec3d1030305940c0410982121f2c6d642cb86b6059470986e50595197e6ae89d88c8307b4722458d8eae2762117c1e3045d155627e8e4c8a631b7c6cf45078b3a2f5a260c1cb001112864ee8fb713d112361a3890d1f0e3c747db81230c96144c47f41cb839e072c250801d013a1232250c4830f1909a614489c68397073c1348289039509a63c681cf031e09a4252801d00ba1236144895688a70174494443f87a60172134c4f904d1104e6a087e087a7132c26389ce86ef0a3c0e7416d814e03ec0b6430f851e0a2450c42c789d209643f041cf92b2051e0a3811d039e0c3c20982c7099625ac1bb834b0406192c37483d286ef139c374821103863bd40f985cf144e1e9c51586850f662d7c51242c7882610fc22982c706ee09ca163c18f058d0dde263834b169a3e1c10181230c96144c1bb89ec88a70ddc4e4443f86ee27ca211c44312c1104e209842309d2250c0e1813112c1108e0c789f3058e1ba40e184c713de110c812864b07a5104e5098a2f06ee070c27389c90262289a187c1cf1d72051a163d01b13e1044e089815c84b3132c19e84e90f661ed468c87350a1e05f468787071fbd07de21f8506839f04746bd8e3f0d1e051a02ac8db00aa101c6c54153823a35ea0a3c11d028e09642418153031e23ec27484cb0a121ecc68c896b039e3f1a0a9c18f058a07dc27485090f6634642418153152e0d2c1018d8d0c96048c1c485131a9a2a446b58bca82a7063c16281f709d214243da87350f663464240801d12d60d2c7db82030f06363432580590246144c4f68a8f1146054c52f425984b228ac272818f1392132c51690070f661ed43f787a50e6a120c5178767097e0cdc187899f02de28a40798f8b1ea6048c31a85130dda2d9212cc2c51452131c0c789c9145a120c51784e71f6e1f8451287b30f6a1edc0a287ef0e6a1c04289864b0d8e108c187816f01e63d4c30d85fd0d2907de26584c713e1054e19a8fff014205bc017865e828f04740fb8915001225740a389690012096471f81530aaa04bc14b82c7080a267c52842c7852e0b1c150896312c224b4221874484b30024281810f09c638fc12c84130c8e11e44ad844b092d104e54a841284b3043c1a884e31d0a095412c86c0882700242aa812f12b5051e4b48503082638fc3e081af17120b1c14b814712590b1e16386cd12b50b1e4f8880f13d909561508163021e0d446c082c70c56025412a441395da38fa1f8c14504cf19f41798597093d08a619684a083ef007471f41cf869a14c208ec11d07e2062c4ae41c389be11da08ec11d07e2062c4b7411d831613041f882670fb200240e18117030e04744bf8901045226643298647080a073c0fb44059b3e045c3d14229822e0594320841313c1070e3ec835f02ca061c48081f708a6070a0fbc54f0011070e11487d9001225fc32981f713261134272835f0f661edc3d28701038612343e381230809073e0e78932880b1014146893288a716342294405836e3d7c202874b0c36022c7c6822e845308a44cc41c386be0314091813502ae20b432589d90e9e101416581c3054a179a14dc7b511d1073e3d98763039e0a6c16547d9803a13060c58e3e8917130424547d79cb21a6a3c6c2731c7d099e0c583f11336139c133878c815f02bc627478d8316061c480477b88863c923a4c4430ef6150a08ec11d1d090f6e17f83da8d23342c65b869119f50fc61478959051e0fc40b289690f1a0d7c0c384a511f61d2413990070f7e1c142a1829712b61634496478d92d225ac0c384a50fae1e3400447d7830e12944b5813f00b63edc325887f12b51f0626f85d90d811e36327805a8efb0a544ab47678c9e080a202cad5080a0b3a3acc4cb099228121f8c74904e60a3c4ac868f081a0fc411484a512c20e444ad896b088619641d2474986c638fa3a3c9b90e262612114c35f04511d160db82c71e6603cc30d82208e7704dc74e4011802200340aa4617a0022f6a164c6471b160b242e2800110710a9e26d8616820f0a9c0838f3e8b53133c426458785422f3c2d48e250b0e20f2395c16109de3dda127c4cf05423a1416480f30c36093a30cc3010c311b064038a628bdb137c15085ed0d8236d4368821a8bdb0d7432285ec8e0f039437fc0fb07d114ee29d85cd0ba6211c47186f58c6a21b229dc4df0d8222bc43586450bde14ea32fc0f70cbd17b631a86d90eae35d447981ed0dc90c4e41484fd09be38cc3eb85ed0626179c3148dd511a91b6626f831311e61c6a35cc6b91b4d14d636d8e190ece14d42f786f48da317342e9871a8d771af435f85650dc519361ae84f90c9a1b642f785e910d61b942e9886d108d193627186710cee0c4c42388f30b8f174c435404989c63db4024423f901a08fc08240e78d5e05843f7876d0ed61934073452182c214822d9c6ef0b8d0b766c18fec84df09bc16e4521865e0cfc35785210eee2d3c2d946858c761caa2d9c4ef065e134419f8521171607bc0e48775014e039468c83e902f90ebe36d83ae81d31b6c074424189b61b042d9824116290af617c82bc8c33167434d4057878a015c2cc45e188822c122ccc36f0b31041608281130049171e7d08eeb0f9d007e36d801e88eb0a6c16f446f89b60ccc802817101e6027c23c86b31a690b0636d82770c76))) (q (q (ReplayFast.packedGroup 6 0x23d414a8086818f2dc431d810905ce17342a3887b0d5216142d1858b0d3e031c5ce408783c203dc06281e3010e247a0f1c1c31235078614a80c501ee0f4c0f0820503c6139c28487b30f4a24841aa801101aa0364004420581ee03141e981e101e2078e062892883c30314584891a810f110c04341a785420d547a98ead0c820bb2090c135113503de14a80f7120e03dc090890102ff1ba439b412181ee04840bf41058fde346457a8803048609140f181e10dca04141f2417f898e243c008890d0f362f1207bc12101ee05fc27481311326070c4d4417f899626e400889b71f6e1e6c4c240f7824205fc26584e90a121ed439a8fff1fde1e4405280f709d214243d98d1904ca069c0e1899b105e08520d3c9b1107608520bfc4cb09d214243da87351fde03dc7ff80a50f663464090826502fe2714429821482ff048427484cb0a121ecc3d287ef002205fc004880f201603544c6417f899613a428487b50e6a3ffc05287911fde1ecc68c826502fe08941aa80d882ff132c27485090f6a1cd47f780f71ffe02943d987ef06863c445a28f8710b20fa2090c295161205fc4fd84c7038e13a428487b50e6a04820bfc29502fe069a0e3c35d0db618ec41a853504ee12bc36b8e430d5906f60c08aa2834f2c244c9417f89d2104c265835d1fde1e4407981210db618ec41a853504ee2a8416784af132215a437b4121961213744cc853b0bda0024407897e81b70a544e640d983be32d206ac2a1043612dc39040118022035408b8d8b0c8e3f2416740d5802203540e380d881ab00440e380c504ca129406d817f09d214243d987b51a321fbc39a81a7001203544db890d10a625544c587071ffe0d0c07b80fb0409035625281c701aa23dc47f83011f6e048448740d5838e13a428487b70e0203543da87350f661fbc68c87910e0e3ffc07980a5044a3edc0de8301024226c40848ec51e022b920dec1bd0a7624da112c265130a209c4c180f70a76263410acd8d07d21e0a06ac92b128e0c047db859d0d36255c32580d4834f229c47f8931128e262c3c8900b1306263408486df1e0208520bfc911124e246407883011252048636f8cb681b7129400881c7018a09940d380db024205fc1128999052224fa0bfc17f1201089627485090f7e1c143da873504ca1e441128fb70a86266c29d8990844b25fc4c28827058d04864a488f9129e204c16340db894a13a428487b31a32002406d88a712fe0a4449840d9821e0d445d7831d06462d1c09080d881b7002406d82290f66089468c88a714d508a62a788e913c908963d987bf1a321c14453852d061225fa102cf8707d22d120e9c8bd0011071e15081351ab105fe14888f681b7139406d8fc302fe21140aac5090f6634647ad40db89ca036c0aa41a7818a3f0a0c2caa31552131c24583f483030d0c0978497094e3e1a0bfc17f067a13940978f8703de131c196894e82ff0a444a340db81b6295452d880f14b1036e2728541067a3e1c0c1812f01b505565068a0f1412282c19c8228822704bc0f740db865a290a008c0110b5e3122039c34f05422e1c7a98e850b0e2eb431a820100a21c92008c0c50226004408b813501b50046089815d018a01cc00882c501b50046062801080e7140c1aa82a11ea63a145d68baf0c6a1f4c1a881970b0e055403986e50e3a2c643598ba480e707b42c9883c802300440e3831d054601ca0aacfd9126904d61508b87019e0412089c0c50a0604d4584835d032e043c1a884e31b5a0c8c152811280e700440aa81c71e5a01cc71c413585422e1c0678105175a04d474241798eae0d74028872504f904d671680510e31044e58785ef0bd21d5c3728f630409036e508893905061f8206ac6df069e10b436a85ef0bd212bc0bf40cf82d214da063c31d04f5031606a818101c2031c21c835b018a04ec0ab82cf07ca310c590827f04f217a411180cf0d51031e31880c681ab061c0c080d50316140c0708afa81ab06040c2811301aa031409a813b02ae036c0bc89d90bde17a437282cb059e0a943a54179818a055c2978d1b034e05e40e9822f0dc905e609d813506b605943ce881d048605e20d3c50106b62d5c0d382ca81b703141ad85910c8a18d43ab865e81ab035406d81051ee50616150813d170e03147b980d5020906060c38180822704fc0898184842b32dc63f821503fa33ec1128c9a830b3a8c0c2418183020a8409e8b871152378c12181ed020a0b2a0c0c1810c76171c0e982c3164e1e741038b21000a32ca2e3c1810c760d6c07082c3026a04ec2c845398e2614e44c544dd89ba2642296ca45148627542a18a4c85071ecc3f7893f037b250478889308303062c1ad85030dde367c578852d0b8e030c07082c319661e740e981bd0c8a18d4191814d0506078c3e68acb0d6e06022e3cd9f0cf914b61ad850301c20b0c27f8b2718ae04d409d83230b222eb431a814d04fa349c6a38b590891149e14a8293126512de09185268747111428543679a8e2d0c2ca849e84eb0a841aa8e13084e07b413a871d074612dc1b341098a5614b42e340d981b2037c084458d8e7e1ed2063c63f018d09de36d8276818f16343ab80c68f470ee466c478d89623d323aece130eb91a7e1918bcf1575163631f86310d3e16323a5c1bf0ead16466218591064636c22c8c59118851d16627848719a9) (ReplayFast.packedGroup 6 0xa7c3444011818e0abc002811d01aa004426580c7055e001408e8269028d03560c78f2a80230abc0638005023a051c18782af000a04740638011133e130427285090f661fbc25f85311251031e00880c7055e0014260814701aa0a1c07b8181133103de4cf897e81ab00441578005098203540c0895481ab267c4a340c7855e0044298818f133e00140a384c1094a0d1c7c3812f00ba2632008c011018e0abc002811d1e5500461578005023a031c0088147031e09a2063c0f7055e00140a380c7098e0354084c2871325035606384c7129d031e1578005028e130407b80c705420d1c00884e51f0e2d14284812301921ecc3d280d5050e24044cc8993021e3ce43b3844d175a18d44cd87710bce095427e864b0ae22d6206ac2af0542004400284c1028e23e406a8163021e0d442718f3904aa3f2c1ac8dad0e9e155475d81e505d1031e06284c7018e2612062c3471f0e0314097828712fd03de0c784a5055e00140a38011031e1234241890e81cf1e94272844d0912132c221816d06de1c2c3b4878b051a3be4185814f0fad03561a389550ece255a008c16b055e0014260811d028e004421f854f0f6a1cd449480e7050e03da008c16b055e001408e8503032e035400882af000a051c1a384cb098212048038f870f6a048c39a81b30a26120c7f7859501e639147a940d5855e00140a38347099613044aa876712ae120c71f401182d60abc00284c1023a051c06a843f0a9e1ed439a8929002203de48d87d51f9d039e1578005023a244a06ac4cb068e031406a898b0ece039c4c684df050e0e6c4bf40e78996401c3da8fb31305035626580d4818b0d1c073407380aa01ca008c9270996401c3df85511231001600280c500aa0042062c005018a140c0088073a036065a008c0050c8e045c008811f0eb62c8c1f2831d054a0a8c0df814d0dd50016062800500e60a544894073818a001407b8072819f0a846fe80cf170e046401240f7831e246a06cc34301ab04bc7c34087821e058c15083550eba3d4a002c073010e043c27183510c76154c1038807188e15a40024087810e0a5406c40c7830226da043c0d9018e021c03980d5001203dc2638a85030229a207bc33d01cf3e1c097894681b3031c0438073031e002406a80d9098e06f455840d989d2055206ac5ed04a9031e0638295018e021c039864d01aa131c2648a8081ab20844a384e90a121efc38287b30ec63c5c064833d09f203dc4aa40c7818e021c4108073021e0d440c7864d013e25fc5578343168a032427485090f6a1e6428189910886172c1f783c9085d031e039818f1291021e04380c700e6063c00882950012266c3cd8b4d0309021e06380870022002419e89570f362d3453484c70211031e06a8073052a140c0c786ef0f9e18d427186c10aca266c06384c71325031e1a5850309d214247a080c716890356039850309c6063c36080110dde1f3c30d85650c6a021c4ab879b01aa131c54283db14d1035619e84e90a06142478b8f41018f1ecc06485dd09ee0e243a683170891021e0398011031e29ec539879b098e039a039c073018a021c0638a23138e28741e981c714422c2450c80d9143e401c3d987bf0f4a1c142a18297142e035450440d9818a208429d8a170e92286a063c0c5010e01cc1e980d9018a048450b834509ce142410187b50cb21cd450f80c71f9d036627380c5010e01cc50e83d314421f847db87b30f6e285c3d28701026a3d4c30d80d903c2287a06cc35501b2213c2838a08821329b43b38a6a820b0d2c3b340e79ff629e2039c4e9010e01cc4f284c70fc21ecc68c87ef01ce18ec0e3812113d627741a582031e8236343c187131ad6192c2ee81230192279c1c4858107562f2c35481f504463fb408240e789d2021c03989e50fc21efc38287b30f4a1d8c26389e901ce27ac58489df052e275408489e7030203544ee41099e2e032419e882109f2277407bc30d05fe0c4421440e7810e27a44f284c70696080c3b384a10c96213c4f3407380e6048427484cb0a121ecc04380e7128e34642f540e780e6071c27484cb0a121ecc04380c51af611dc37481c3018612c42578c110f560c94541407389d2132c28487b50e6a021c0398f171a1e032407980e701ee0a845c38f531d0a2eb431a817881ef021c13280f7110e0b1c53440f78f7e1c142a18a8511320962073c32f09d2132c28487bf0e0a224c3da87351a1e3f7c0178f17011e1ecc68c850f01ca03cc0918059067a0994157810901ce12040d380f681cf04cc396836f033a2274073889882130cbc3df87050a8622dc54540f794da221c10a407389d2132c28487b30f4a021c07b807302120a841aa8aff150e2a240f0c0d50021042608481e11fe229ea0f0c34f00220024082818114d901ce04384e9099614243d980f7021201cc7fd808701ee13a426585090f660d3c008810512ad01ce1508355026a036457f8d59149e01cc53d410994f22a2c1a78105002103de27484cb0a121edc38087b30f4a021c1ae8b0914e629e407b8a75101e299c15081351ea603545d6861b148a167434a86050c9609d417740f78a76021c53884430996208453383431f0e13a428487b31a3205f43da873514e61edc38087b90f2e1e64716864b024a01640b6888914de166c0a7837f0d360c042a483cd01460faa043c0f7018a)) (q (ReplayFast.packedGroup 6 0x55c221834b204a03447748862807313940aa81030072044431c8d9706a211ec2e2809f06fa01f622183a70f4d00e60aa80f7003e264c09c88e90f6634643da879902aa03dc081816102f2001402484c90b96110c1f683ef07960f3403e846113360d2c1d2841f0bc6363432a8127025a00e463f8c770d6631ea03ec8e90f6a1e642f087a1089a1324233807d11d21ed43d0844d099211941c1838108ce1ecc68c879908860fbc1e583cd02e630b40cc817d153a0adc617417d86960e9420f85e31b1a19541b88127025a0de203ec35117f2056c0ab8bb517e601f45ff417989ca132404f8351132603cc474844d088608843d987b50c361e843e783df0db612b4357899a827303dc0bc410381ee00444c840f7820603dc14a817d065604e20bec295023504e619e84e90f4e1ecc3df8d190e0a143c0be88431126048c0648947060638fc569892a823700144a24103852a00444a640f7852a01cc48940d989ce067205bc4e510b502c607b897280cf1324803401181b202c4008806702aa01cc1fb891b102a264a058c01100120364033815500e623a44c981110a1a10f408d401181b2040c27c87b50f42019c0aa84e102c600144b783f70f62264c4cc84c70c420f442aa81750896119c0798351016e02c40088e3e820700243d98d1901b2019c0aa8073000a246c4b788a712fe012408181111052041c1a880b11c7e1b6476741038f6634643da87b113320024453897f06b21edc38087a11326131c1b584fd131e166c027869d056a31d206cc07300ce28dc0aa84e102c60014281891b133603644cc86ef1f421f3c2e9861b02061fdc3b987e11326061400486b5131d040e4cc900b033d036603380d90f6615344c740d980ce01cc48d899b02aa068c4c984c706961fbc2a28f7f0bba25744798dd712fe0364081800880cf04e414a8073000a244c4a284e9067a019c4ab81a7037a255480487751a3205f428680c9087a0c4a0dec29500ce255c1258138834f0a54033895700e6244c19e8005128a10c43d987bf1a321c14287884320120d94091894712aa0c0c33482f31256077c71f4067852a00144a281550272058c0d1895503b6019a0cfc00901db0f440764139852a01cc489894f09d20cf409c89570fc200144a287bf0e0a40244aa85351c7d04e64a784c70b5a0cf4274800508621ecc45b8d190fde251c0be854504da375c4a1411b82c613f446a83d106a2046c41485a082070f44270816309ee04e442e84c30dfa1154081419d867e060a0c2c1110ffa10241a8417980e6246a09bc34b068e2a4a083c137020d05ae7bd85dd0af505560398d7a82a70e3c2cd83e7078a121c1cf838b0d29029627484cb0a12017405241439cea008c6e0413f874602963d98d191b1a1ed439a84cb066a1c1c7ff80a501ca34640b086af0696067c10a41218286030208cc289039d01e617c811280e7062c03980791c7e38b42f98d4f01c20b0c3c38f7080f3062c0398d551c7d01ce03980790012059422784fb027e126c6ff85930182113c3b088d080cf019c00441179086263207bc1db135d01e60c3807909ca062c80f80c509ca001407b87a7026202744a28943022e2b444a340f792e6264402a828f13062b444b040c5936204c44ab4079830e03140c5807901ee132c08c8121133225fc3278ad10bad0486265833f051e1d9c4b48ad1131504663be899a80f3062c039800500f2042648788fd1202076c48640c58212062c06284cb022e401a062c18b000a03144b741178f661efc3f787050e26210c4cd410981ee0b442408683000a140c0c588fd0dde04243298d0a8213281c02a89fc81ef01cc0c580f71c7d01e60b284ff11aa18e403d82ab16ea045c71a831f1052365c20581090b9a100c23d854707aa056c37983ad08761c5c03c411789fe059431c82ab16ea055c23d81099b2e0fec20540f7964e0b0c07083d109fe13640b28639055611ec3ce838d19660ff43d64073830e01cc07b807301ab0a544a7407380e603540c58119022e042408f8acf1331045e08c80d500e6045c08e8acf1b8a1cd43bb811f024225a208fcdc50e6a1ed408f412186760a1c8048954823f12ac1284119831624047c1811795e20356002800911d21ed439a80d50316199206ac00911d21ed439a8005203a3714062c295128901ce062818b00e603544b140c595e2031403980f78316264a062c009018a01cc4b18287129d03160398005137225d402a8ad1130901ce03980c501b6139c07b84131b890426578811c81ef062c002896e81b7062c4cd40c586c638fc0398ad1018a001447487b30f6a1fbc39a8dc501b61c4c4b640db9b8a25f2039c07303162402039cf8300e60316578800880e7062c00288e90f661efc3f7870515a2031403980c793fe1c4c4fc40c593ee1c4c4fa4073908623fa02ac7131a26210a00cc9db0356275a008c0190be61d0c1e88f96800b031426384cb098a01cc00882af000a04740a3847701ee036c02a80c681ef271c02a8a1c818f0a1c51a40c5855e00140638073023a0312063c0111d720abc0028073023a114c0a340c5861e051a039c011055e0014260811d028e140c063810f031e226c03980c5098e0356084894e818f0abc0028153055e004400284c1090211dc25a84af03861ba4108863b0d4e1ab48088e4308e22be42ed853d0b7e) (ReplayFast.packedGroup 6 0x58c0108e2d0be602d40ce8a330192230a05ace2d0ce619e42f981630516008408d879f10ce1c6c0ce87430ada02d413140a18906266201cc01102f206fc00480a10656060c01c84a5016e05545468390814305e401c80a10022028e00e80ee8143120c0df8009030605e401c84a5200e00443d987b50f6e1cd4380815512fe194c17d86990c3e120c4c88901094a118c051900501ea03e40df800901422a344ae40a18ec6120c11c81ab053a194c050861d0d3105e60cf818302f2153c0d6c8e9120d05e63df8705035a060c0089009067600e45468178835b060c0cf8483108a0abc80387b50e6a06f20c1c1870073071c0e58011035a06fc00484e500720c1419581d3123e13240c1833902aa24620e9c1bf00120cac19e8181016e13240aa8982835b00440df80090072071c0a0c4e5060a0cac7e8900703061edc19b833d06721c0448f892112320a5c22186211e5e0884488864b01e605041a8403983a600e20d1c6090345004e0b18021047a0d7471685f3002609ea0a0c73b0de205047d14039890606fc00489910992401c3da87a1035a264c01c898e83a7072c0e341d1849a00420e5c0910021071e2418d7a83870cf426480b6837f007400841bd8cca264a0d6c483123600440c081ab82aa25fa0d3c28f12d1068e75081df07c5067e1398010833b004c57b41998b160bca0c2c4db046105f64e281d91319007e281801f032d05e64b489630d9623ea0b9c0111b2e18e4197815f0f661ed43df87350e0a343c1b280f3056a0ac415c8173046a095c5a5876c82e718e421a847a82db1204099404989ce132c02440598d5e01640b08485024e195437d83cd01a61c7c11d837306de0c6c1c281ad0566156a0aac4db0d7614fc120414f86aa3e3a0a3c32b057904fe266816c826f13ac7c54131867a04da08fc4810395046e0b385f48033092400c40c5855e1302052c2af028d01ee0208d1f08d601ac46e856b00f60e5a050c34103a101ce220814e80df058c4114057863e22ca009c32308e5004602b83ff0032004400984db0736015c0c78073122613a44ab901b0142142c3d9887500120284274850b0f661fbc03740a1899613244f1405780ae00644a5406f92ae402c4aa405780ae074c00940578026004426c839b00ae153c3db87010f6a1cd43d987ef023e132c0398019000a01bc050900b12ad028600c895480df28545118a21200a193c2cd881f05721a6a02bc0190022063c47c40198032004c008817300ae047c4d284cb09d204c44ce806f134e13641cd406f86961d9c0e94057823e004c00884db0736004400c8173014a015c39b817880af05cc00c84cb09d201bc28487b50e6a3ffc050809f0f721e5c00280110026046c0aa833501ee03d407c80f303f211142cd80a5018a216402b837d027d05e6144896a80af015c1e3413f8026136c66b86b308f501be26589c500de04fa0aac18f02a9046e00984db002200640c780051ede05541cd85af0032046c0b9413f89d2132c09f89c4823705e408d80a5128105e6149893e82ab225c0aa41738022063c48180110032004c08f81730906111428687b3031e243c0d28875001105ce0c7890c823f004480d8012823706ac2cf830718c9006600c8011112e004a00cc01100e6004c48e811b088a406c493850d0f661fbc08f89291e22217c48c8019122a077c5ae8b24803301cc0088013123a111480d89270a1a047c3d987ef12523c4448c811b000a1ef400c81df164a055c0ac814508f63ef441f87c91651047e2738928803301cc494801900ba245208dc0730526244200cc0830021004e009894f0032004c08f811b11f204661998118823f01cc48980138022063c0094019831e0042009c011002601cc490890709d204c44d484df014a0e6c4dc40138022063c009800500e6131c481891d12e20cd400c4119898e006607e80f68027004400c84c700e600142818119023e0d4c36f83a109f2137c36a844907fe030c3258c070a663dd427485050f6e1c040098621103d004e00988fc823f131c7fc811f0a121ed43db87350e0205546e2890f121a3edc02e859b11fe23ec34e8e0b060e23da0aac97d014a23f208fc917124e047c47a41198012046436f87d50849046608c84c711d21ecc3da87ef0e6a04e46e2890f020a243209cc97b201625f208cc4e5122e249c47a8375088a1e843da8d98803300440c7801881ff274c25189d08027245c0098972803303fc00880050dd232dc2128a53003219ac35582e51e0a162463f849f056a055c61c401980221ba421284df0d7a294c2638073000a120c1b48a3b069e14243d987b50fde1cd46e2801905ca168c2ca8df680330014770890f18fe144400c41039916331c6308c4a81ff00443748369069e046207bc4e90b1a1422024caf51d15004e2748130802303dc4a4801302060554008811101ee01cc48d8351013e132427485090f6634642e5844305260a2403e893312ba0df43fe8009030206944bf899b06aa03fc6a74013802603dc4cc4011800a0554024810301ee004400980731332246c55784e90a121edc38087b50f42140c1ff844918e625bc4c9898f0c42166c23482b50d3900e63108ed6802703dc4a481550072002400980f7132601cc07b81550022007c51b81030072002409c85cb03ee263a09cc4c90a06027c1a8891b1336)))) (q (q (q (ReplayFast.packedGroup 6 0x7600f80830996153c3da873508c6027c00e80108107028404187b2814300640d64083803e004411e84810032004c3f780c7069e2bd40c580fe80df067c00f807d0902020c037409d803235ea048c013121d020e0098011047a145c69885d91f6a36fc3178e45055a192203ec019140601b427385090f661fbc03e833f00b63d0432585dd033e1c4c00c801301061d1c05888fe8107007c022c14f03da0d54008873b047a05246bc852904be011412e407d8032280c03684e70a121ed439a807d037a007c1a78e57003e004411e80191406139c28487b3069e2bd40c580f080fb01bc00c8a0300da139c28487b50e6a1ecc00f818b1bae038a037c019003e140c577406d803202dc0cf405d87a238aa00ec5d91a69006600c801c80b32d344bf4019803e004400c8187033e004c271810d0d1e25f448b8b4d00ce25b200cc01f0022061c0cf84e3031e0434456802100ba006431c81110f0a365c6e3847a803300440cf801f030e22b401080550032019c48c4019833e004400f8187115a00847e88055067e0cac033898301b23e1c19f832b0d5e067c04e8161169e139400c801f04ca110c3d383a51fd23ca43dc85790bf617f42ef805880cf223c271823d02c60d5408d8d79065200c40a681eb01be2bda02ec011003e063c45684e3030e067c4c8891b09922d34221902512fe192c08d888f1d9e00c2010c4e5003e004c4cd8929118226c419584c900f23ca44c68297019209844a0401d8042063c0b1801f0026140c008819f047a061c456805d003a1ecc036852500ce25ca036cfd10b59007600f80131a321fbc00e8d250272245a02ec01f002625f44e28929084e06044c64021831e072c01081bf0012139400f818700ba249c4d78b4d0f4e262c6eb87b280bb076c48d899108860692010c05d037e00241578013138a266c0c381d1065600840e1892880bb063c02e82af09c6058c00985030dde1f3c7d0856500da09cc00480ed0b6501b63e78fa10aca0abc32486111f6a004c03688e90f6634643f78011003e212411e806f06aa007629c801c80bb004c4e28011030e067c04881410105007e05280a101ba139c02e801f023a004c0cf80e711f601f44ae801103d2028c4b081730f4d039e02e801f023a23ec058896281bb004c02e896a81b739b408440d1827a0bca051c0130a06040202ec0a10146129402e40c58026266a051c28f014502de00989b9121e02c60bc8dc4814b062c00f40a38026036c00f40a1830e007a04ec4e91b5d01f64b5896903b62572036c975136e26e40ed8992803f067c00f80131ff22454494885f0fee1dcc4748921013a247c1a48013125200440e88e6d094a1d9c493401f80da02940628005003e01f45a6809d133e2e244c1407d803e03140028013133e2e244c689b1118204bc367401f855e047c06280a509d2007c5a6809d10be17943fb8b010ee6048c47489a900fa261200fc0a5068e0abc08f80c5002626e42638f87024604bc4c6807d003d020e0c7899a80fb00140098503081a34c43e0863503661bb4289401f802626c406284c7014a0d1c7c3812f131a049c0918b450196033447487b70e021ee43cb87b50e6a1ecc42c8005055e01f4487828f003e06cc289864b0b2a039c05086e90cc6037203ec2a1000a004c281810f09c6063c79c8b831d0901b6036807d033e020c26384a503a2258a041c01312d60d2c3b389690022073c736809112c6046447d407d80fa01b402e81cb094901f6036801312fa067c009801100fa131c252824d137101f60088019002621641a383dd0122243c1999007168a3e1c07b87b5019603e400187350e2a02b40b8406d837e00242748161002601b44b5881b12c2108c357834b0f4e132406883a510c61ecc3da86550cae177c68c87a11b1a04b409384851d0e0f34069871f06de0dcc2e4838500fa027c053802f11f61194393896280db020c050828f003e01b402e901b002625f44dc8119031e243a050c013138a02744d74083837e0024009808312d6108c0d240838142020c1a380a1037e002400990070ece2d147c387b30f6a1ee43db89b112fa216446080cd019608e439a87970e061c040c7890f066603dc0b8837b02a6269a050c68b037e00240098131003e008426487670369008605889b0803f004c4cd8991013a257200ecf5b1235004e009801f000a2a342418503032e004c002801f02c60d7456b85d1003a0b042bf87430145004e008801f0026176405b80a1004208f413988fd094a401c3da87351a2a3f7a05bc01f002622b400840138142007c0088013004200441d781bf001213944b9897b11fa1e9c3df8705052e150c49781a312d9004e00f8085037e004a051ce2d0be60672050c021090625ba00fc01f00420dda00fc0a100420474241801e8143008408e84830a063174050848312020084241801115da25ba050c4831202008408e8011090609cc050891b0042120c0c0896f04aa25fa01cc28f12c1008600880e9002200840c180a301de060c0088483007226643ac81bf0012401c3df8705108600e405b418381de004401c8273136e18dc0bcc735053503be0c38021804203bc01c80a081df00440df800909ca0cac01c892700f202de0aa898a8043120c6bd81cb038e06fc00484e50072232c15790070f661efc68c870501420a3c42189690022) (ReplayFast.packedGroup 6 0x53e11e81b70c1208744374147828e004c09d8ad10031051e0c5813a8283029409d818b052a004a09dc13b013602d40cb81410dd20a240528ef50bca036410881f30b9e0024342820b018d05060cb817f002904ee75c819682730a3c00941378352051c3af88428263004c04d800501ee04362758111001104267d68109021a2f62041c4d507a2020a097c0090c96372a025cb6f1062012c789412d87263eac2ba412789a63a7a08fc6bd0d7e1ca4412411d83ce14a42da411b836e0974116862b0d89046600980b70232028c07e807c8233007c04d80a310aa02da08bc5d31671044e0468ae3075610ca088c18d15e200760c5801c821f0a3c290410d876e2f7a084c3c30f45041626b861282033d3c1ca8d1f05cd03fe18480f681cf077c1aa8d8d01ce1e0a06fc0df1e7903e632780f7867e233206bc0d70a5103c626b885081df2dc42dd86670d561a9c2af85e681db063448940e78192048c55582ed0c4a2bda071c1351ea5037e3d4813681bb04d4742402387a2111c27987eb004610da067c44709aa1cf40f8407f9fe637e43f5402189aa369a000c07f00a20c9c00085c50f25007e04e8013003e0bfc063401f8042004c150809d0612028406e8557019e007a06ec013013a0c2405082a108fa065c1ab82991616079c00a8287014a3ccc57586e481b7113c26b84f1064222ec1b684c30b7a238c3dd85230b1e39ba002c005043103660028efc81a3001442540c7800a2622062c005135902de00289b4816b001449240b1800a2ab2052c00512a5028e002890a8143001449e409d800a270204dc0051385024600289a2810f135c373851e80b7135c02d4085836e34b411f8e84802300442ab82a3101101b66b48a3f0add019e6688fab1a01015e2ae8e9a8093001400881910091013e04d861b0efe1be467c40458c2e011467283bf198d01161e18fe480633ebc6d2401f800a007a010c00512f2265c18289c0803f265c4a9828712cd00460c780110012007c1fc801100120084210870903220072010c1870022002400f84e3079e0fe4086821f093e008402283ab111e2044018404589c604341fc836109ee217415d849c8043127c23f80770b2e204410980571ef200c200fc191000a004c4bc89c1060a001400e8187124a007c4e184ef0fbe186c4e086ef1f4217544d180670b361a5c4c4401f800a004400484f7003a22b44d6835d1c5a17cc33b86710a52268c224804f0882329a00ec00512ce0a3c4cb4011831e01b4008801d010e06440c38044803b01b40c8810f0022061c1a88013003a007c15080cf1b59007e0028191030e00744a9832d0041007603681910022058c692801d003d01b60c8806c810713cc261406d80da01f6002897880db063c0364079867e3cf2036c07d002601b40c38005124a19744c4406d802601bc00884e300f201b203ec06d0022001404289c280f30434033406d80da00144e081db132d01b60c38005132e270c036806f800a0a544a9406d800a265c195892509da01b403c898880db004424081550169016e37387fe8093254c14a8996808b0014620892513122d344e14021924a27044c484ed05fe044a00fc005021e24944e08989136a10141a882ff0ca611d4166401d800a24944e0880f13110066002828f12cd00460088191002b00144b34011851e0042009c005132d00460028191031e265a002c01d0026132c0108011000a007c11e80151152067c00c87130fe61cd47ef809f1a5a315a00cc021003a0cfc008819f0026132c3b38005003e08f400a835b1152262c31d8ad715aa1ce41618b27027606c42c84013803a00840088005003e08f400a88a9033e010c00c80130a06129447f87c10cb21dec482401d804200740088005003e08f400a88a9033e1394021897f03261c4a00ec011000a007c021801c80430084022833900da0cbc2658011033e1394002801f047a004c80387b503761cd417e817111b22502022c011000a007c11e80151152004c4c640218022001400f8043018900560088005003e010c04e4011802a008402284cb09ce14243d987ef033e1c4c4b68011003e2b4448b801f06aa08f402440458032005447e4021802a004c4be401d8032240200ac01d00420054022801f069e00440cf823d00b6153c02487b30fde1c4c0c5891880b7406c02d819e808b007401080150022067c2738019094a14243d987ef0e2623fc4bf833f0a7239b40b94015803e008400e8011033e08f402284cb0a9e1ed439a8463013e0054008801f0996067c2a787b50e6a028c80280f30f6608f41aa84db0a0601bc31c8d97021a11ec2e784790cda114435485290b16168c60b83ff089235a40688e2f041e2442037c011003e067c2a787b3047a0d5426d80130a061bbc35e86bf0c6614a40f68e2f00de076c568892680df007c568891a808b00740cf8021008a406c02dc18b00321294486810511e901160cf80110042007400c801f0026129448080db067e016c7a0864b0bba0112010c01d00da0084009819f0a9e1efc382806f203605f40c5892880df004c08b80c48043007c03684cb003a00440cf823d0a9e1ed439a8463013e008400acd35195610442e785b10a8e07b42f8801480430044051819f0022007c568802080db0064048401d80fa01b4037819f003a015404180b11309020e02a801911fd)) (q (ReplayFast.packedGroup 6 0x4d20aac5af01d63a6a0a9c29701bd03ae07580030abe15746af410592aa0a544cc40eb8abe15740758155000503ae001819501d6054c2ae85a50dde147467340eb800614742ae8561000600842b1815318e603ac08280c3198230141f38253129905b601587108197032c671406380c607120b0c1611981058e0d3899882c32f6c0658cd482ab1b746af41538abe054c3d7800282a7000c021843d0ac215740a9815509ae184c0afc295129905562b0855d0041054e010899082a3191c05640b9972a02e45cf414f8dba366a0a3c51d008905063278f3d1e2a1a5209fc32f065a23e209eccfb017233ba09dccd119de036c5f34139996638fa09ac0b70d3504c656487e2825f004428e8be719c6034467d412b8dba111c26a870f0da21ae437141258e8a33b204dc0650021020e3a1808301362b6a08cc03b15c5043630a867e8213062400140f9806e1dd2078cb97063102460488675022d03be2c78ff481cf010c05b8ce48037000c0738009089a006c5ad835f12fe125c48d40e780061b7405684d709ea039c29186bf0aca00cc20d84990c1e179a073c0030dba02b426b86bf0c1a19dc001852916fa2524144895c81c7010400340e180820e54269886481bf24cc146895c81bb13ac07c40158782005206dc3bf002903661de801481a30eec00a40cf87720052066c3b70029032e1da8014818f0ecc00a40c58762005205cc3c3002902de2cd8014816b1b7406d40b1867e037a024c363009102b60788002814b006c00140a38732000a050c0a10b8206840748e3e814304440d081970142068402440a180061b84077406d8cc2222a026c04d0fd201b204ec1910005026e22c814c81231bd408b407f802a12643e88fd8808b011400a407d802a16bc02240438882005200cc143029a39d2009c4d7000500460848014800b0dfc00a4003800a004c00c8003052a0a5c0528011014100560398015008602c2039c1950009005669e8015134e2df40484051888e033c731807f0e1900761e88d310bb200747314015852e005200ecda7017235f40804015926a005400e805080df3c4c1d4862880a3240c02880911a7a2c4448e405181221b2469e8091052a1f8c4a58b7f0bb23abc11e825d036e2a6200ec19101210056048801d002a24740c68090802b269400a89811a7a3abc0284015934a0244247801480a313bc19f83550f36077c03780510eea34643f78e2f02f61dac1918b3080df0c1414a8a6080ab342467d868d1a1501464498e7d065a298201bc4ef069634643f78d8d0d8e402c091864b114a002200ec191031a240c1cc86e70d1600dc02887331a320a5c69e891d003a24d2028c05515ce10640284055953e371455b405192e20e644d24043832a263a017c4b12041007e278889e803b363409186e709ae039c4c088a70012348442e805a802b0644481400b8ade39ea003c39708560e52002c18f0007028c02a801d000e002c00f80511e06367c05b80b5018e0d0c04e80d10136001427786c71e461fcc3fa87f70e6a1e5438087411b1a04940958003066a02940d78043018a005409f828d0196166403980908007133c0af80d102e205bc017808f0c32000c2cc87150e6e0054048859b00e61a6c05682d308bd014600380d90015007e0058e89000f001c005c01d032d001e00e8055003e031c003801500a201f400580091496028c02a801d003e031c003801500a201f40058009016a01f404d8e0b1bae1ccc6e280b7089e01bc11e82a708de176426880c480df01bc0504051800e005400f80c7003a02d402a82a1170e038c02180a5069a04d406e8bad00a2384c066871904360a4c05040cd80860a8404d879b0dca02842c38d5903da0802005c0b5013a1b7c04d8e0b2016193c05087f5060e1674380869a800f1b7c02a80a3013a007405a800700fa007c04d84ef10be17943f987f519022c0439a8701019a032c00580e10122193c35a82b90661038632784ef10be1fcc39a87f50e020ccc0af816f09a2031404886b50662186c1598d3108be0292005c0a31b8a02dc19980d10012189c0b784d1117a0312003c6df0146007405a801f018e038402a80d1013617940038c8116021cd406680cb0016267c05b400b869a0a8409182ed05e21654267816f01e603ec0728f5300163914397816c81c30a841a68335014a1b7c04d80070e6a0a3416480a1016e133c200401f803a02d402a809d01460b4400f86df013600142778b4d051a217c2f28f23001202843f987f516021cd43b280e100fa0b1405b84cf021a0cd420080a4821b133c42f87f50e021fcc39a828d0142057c0b8809f0f020244052859b08be0b4c34d40e186860ccc14e82fb04de1caa037c2930149007e0518055003a02d400a834f05a2027406886df013600145a68ee50ed63c8c004807d0fe61fdc16280430e6a1d0405b80a51b1a133c19a812502de1bfc0b8401d80de0074070806f0146062c009832f00aa007c04e809b021a03dc325864f0012054443f811881c303847144119823201be051818b00260cbc02a801f0262062c009806f00262a3400c4119827a026c086807d0146062c009832f00aa007c04e811903b604bc07b40558276062c0a380c7028204ec00980e9013604e403e811100aa002209cc013027200540b2835b047a290431d8ad715aa1ce40a782970141) (ReplayFast.packedGroup 6 0x63400c844f202e051403f80ab02b6028200cc0430ba61764019816f013a015c22a811700320ea40ae814d01e1042e06b81691a65010e0c585c5031a047401c804302421a4c08589b6824301fc04c84bd0ea1042e002831480ff049c04c80ad0215002e005805708aa05bc0a1818d031600c403f815d02aa37745b6801080ff0ea42488099009e249a02bc3d101ae049c09080010985002e0c6811d031601fc25e8fab00160564249804500ae2d4a03fc18d023a062c0938fab00160564022855d01320ea403f400b82de002c0c58187006628f40738a38823b04742278f0c831b049c3598013020d002e0b780731236062c005803901fb1764058400b82de049c00981070d66027447a818b124e13440058917060a072407980fd028a2482005c16f0316027447a8295012213440938013020e0cbc493833f0016246432882ff061a2e2c0e48779013e03cc38085b90c3207020c5c127010d06062278180831333ac67b80d91999061e04c80ad10e503362af90110d4d009e0138cc1197a03346634027804e33540638ce4804f031406c8cd88007009c001403d807a000a010c0210005038e07180028307408c00140e181c2000a0c0cc59000503c607880028107020c001412b8256000a037c06f000500de01b800280a30144001417f8cf6000a0becf49000500be0178002800f001c001404b8096000a00fc01f000505ee7a880028047008c0014087810e000a02dc05b000505e6154800282e70a0400141718642000a0b3cb110005057e5be800282bb2b6c001414f8fd6000a0a5c6810005051e3ed8002806700cc00141459e26000a0a1c4a9000504fe0f88002826b3d2c001412f8da6000a093c4f10005047e2798002823b134c00141158dba000a089c447000504263738002820f147c00141018a3a000a07fc519000503e628a800281af135400140b98172000a02cc0591335030620d86068173147405c40bd808600e205acd650005026e0978002813316bc07585a680fb35dc00687dc80933a3c1f7402788ae009a01ecf490d7e14a4306888a80630514001800b007e02d40ca8519088e1e1c01e80310092027406180bd1966116a024c3550292349411e811e8063000c0058519088e1e1c0a28267032a13dc71f81491e921afc294860d006100fe001800b088e1e1c0a28267032a19bc73286a70abe16ac555805b1c7d002e0018abf001605140018267032a0124045803f007603e405e826305ee1acc1354049828a02d4005814507e60112005c14500163c9c1d5866f162e2cb40aa809a8017000c060802f007a01f4150809908fe0e1c024800b02b6051c35282dc8133000c0178145016a02640ad804881330a84001802f007a002c0a3407d80060304017803d0dce0264046810100f902660a280030182115c0128455032a03fc049809901ae097c08e88c481ff000c01786dd0dce12f401e84f7028a2cb421b849115560bcc0a18b811da62cda06bce3f0e862b4a060c145018203e406b816901f7059c01240f9800613dc26b851e81af000c27b8145093a19bc01380c1007a146c02e8495072a0f64012814b02b602b40a3403d80060514083844f018200f4012816907b2049a01ec00309a605142278115007a057205ec527012102d62d780eb016902e65f382a9002a33ea05ac0ad0332169a056c5af01d61f42050c0b91599012615083f109e205147e68e85175a065428e846d05e6378c33a8547007e0f5c0898b631c7d00e601c8073132100e60b7891f01420274482804912e6028c4d7848f130602b418489370f3600e2056c0a1013a24140b7891f009225cc05189af091e260c277832f067a20ec00180f701ba224c098864b00121dd468c87ef006e26a426781c9171603ec047884f0c5a2582050c9b101420d6405240a193620274482804912e605bc48f8003130602844d782ff05c6002436e80ad1a9618d406b80b08143012405189728093000c02481911209012603989910092000c05089a9017a1b2c15f89b10012053c4c140a1800601240b7891f00e6264418280710eea1de401b870113621b7405a800903b2260c387864b026901260398991135e0abc0b7891f0006012448280f913621fec0508983001218f47a889a881f305bc1578991009224144d780030dce247c07c85a9050a26a43258e3081f305bc48f8991051e258418182f9126e260c757815e81630a54048c00312aa02c40048073129202440c888f9027e03e44a780ff0dba255a07fc16f1226123c05e8947128a03fc147894281ff05bc48984ef0f36213c495864b01fd03e64aa80b1001201cc4a4800301da255c16289451cfa1dd401b8111122503b605a8002812301cc058800912aa027447c80ed129e000c4a4809112ae2df471f40918006063448980bd091e25144a38d4b07e202444a6828f021e250c184879b125503b64a480031b3e25140c680b51226255c07c8e7c816302c40398948816303b44a2836312aa000c084894705422d6c4ab864f02de244c0c8899f11f2253c14280b10612048c49587211c7d05be0c68002821325540b7891302e2255c03c87f90e0a04242a188f8821305bc084891282e30d7c052416f92aa000c366819111f103b64aa8003060a05bc4a38653053a0b7c076416f92aa0c14001818d1226076c4ab86dd0e1e192c03887790e02))) (q (q (ReplayFast.packedGroup 6 0x40467d401780ea243a00ac1731c7d003e4b1828f1325003600f802701bd000600680290002003c0368073002e1f1417a80c10d561a440b1400f801a022c0148001001a005c0048021015a1a846848559044e07e40078c5502f2409c00a40219a160084671400f82b60032000c029008a00a40068001001e39ca000c02919de02f406b80010972041a014c00d0052056c017814301c100a6006802903f21054034802b03fe004460b402b802235a2014c113001a056c0208c551ad20e5c1ca856b08ba342400acc7f006a30e2006c00d009604ec00a813d17cd005600a81270296041c06b8d84802b050c03e400d98aa003400a8be719f600a40898d0b19f603446718ba506fa013c6b4811f0836107402a8d0918fe3414614854b0c16085c01587c51bfe17dc033402b8ae6326c16d86b104e21d4c0eb876f0bbe196a014cbe701a2338c5d2841d0b26044c02d8c291ad21f146dc841b18fe326c682802b0aee09c4029400d801a0e7401d8ecb18aa01845f38c11005200b400480211a1602b42ac86a1205607e4684803d18fe360c64d8ef7112100f60fc816d17cd00b60c1805e801b00b40068c55174a338c02b8d770226105c4688d8500ca3344350803f196e342c16c803c805b31545f38ce3083a30a40238cd1005a01343e28d771936044c20d8d0504e215f4029c19b00a602740048a491822023c06983e90e4604a40ee404d98aa015c0238cd1024e01943508cb71a1637fc16c804d00ad019602b8be700a634240328d0b05c240ac0fc80771936360c0b68c7e80ef2f9c668802d083a2184614406580ae192c353404d807e00f2023c1130fb900862438c54803f07e40a94011804207e400887ed003e01341004021809a07e404681fb03f2017400885891c3500460ae811301ae07e40108e63008e1fc4008404783f2008405a814f00ca1052010c113029e011c08c8020808f044c0a7804700ee2b8c008407782ba158473b404d83f2025402687ed03f20134089811f00ba15740438e24809b07e4026809500ee044c06b820d003e20dc3c4404d812a01340464095829e29dc0ae4093929e0a544c9408d80ba21dc05a408b800639ca044c01311e1020e35180ac810305bc48d407b861238ea036cce301e23342031c0630b6d01ae035830905fa262a035c999060225fa031c4510c1a05fa02fc56102260e4a02ec0d70226369a027c8a1023e105c6be404b99de2f9c0678ce2808b33ec66880d919dd00565f38cfb002a334201dccd101962f9a013c28f1259009608080190202009c07c80250212055401d80211e163eac3598ffc8077009c012855d15b2040405e800902b20492013c6b3004e040401d852b0ace0114035800f1b7100ee01380f9020200ec0228d691f563c2c6e38407009612cc0068db91bf22be421b816f1b42096a01dc0bd100a009c080869301f206240ad847b014230d42308cc0804f16240848098804b0404013880501350006010816f0076035c0a78da700ca1a1c2ae8001010500860b0802117a603145ec402182c2033c06d8cbc8007005c001801f0082056c0718ae3029d007e0208e92802f000c0ac8017001e0404027805d003e031c62a82d5004232b200fc159004a013c02e801f001e017c16a8b2f00b6313202fc159004a013c02e801f001e2dac02d8ca280bb003c08080251935016e07f8622809f003c00b815b030200c401ec985000a044c01c40218b5e0b8406684ba803f2f2c16a82d718a5003e00c80250006056404e8021003e00c400780bd1c9e32941f0804e803f0064012800302b2056c090847f007a0b8400f403d80421a8c352849f1d2608cc05e803b007a0b3c05783e11535013e6488ce5015e082452b402580060564012403d98e630d415a8ca4802f000c0ac8017004b00c41b3401782b2000c650802502b630c462580e502de1204645805f02661cc439787550f1e040c01e801704662d44635826503fa075201ec48100c632f2012cc4b05a20b541b38c8a802f000c00b803b02f23a4c0ac8b2c802f005c0bc8cc0802f10f400c840f07c200e2007c00f002e0232001c0070006044c01e4003800e044c04480070116056400c804f1fee000c3c680250126053a027c00701ae049c04488dd01020064045807300ba04fc03d845709220094354804f0166041201ec0190042001e044808b000e0254012803d020201b4355866b0d5a00c404e805b0146030c7ce8cb3168102560ac80ab000501b60ac8127007a01b400380ff0116022404e80eb0b46151c1eb8175004a091c04a841d083620642e185290185025624f86a1026900f605480070202022c0448159013a01cc01e8ff700060bac04a8024807b001c07f8101011602240ac809d00e6049c05583a9004a00f404a40ab81fe049c20b81748153022c044809d00e63a8c05580a881e3031c67d40a9804a02a404a40ab8112022c751802502d2001c07f8159013a01cc093818707b2130c22a8095036e14a41d4849f0b2a08aa04ac0c30271001e0c5815b0116001c01c80bd0032056c0c08095198a04843018cc280bb049c08580fb00b902a60db86c504b9028604389b6812b0274002890707ba0254061894f0152301204ac031130a027400c80a104c6025472740a1836e25d465282f900e6264a04ac0950032097202bc58901310066093818b0086) (ReplayFast.packedGroup 5 0x99400b868b002200e4247810f052a0c2418280910056160c00e40238d160d8c04e8021121e004401c82950122005c0128929001a08f442c8265052e052469a825b128206e40db897d00e20c143bb82370e6a2b9c6e280f5137232cc01184ed0012010c3e181848047004401c80a7065e07bc1f48130801b008c01080170d160d8c0088039052a024414780bb001a25ac247810f12b60c140428958804702747844021802e1a2c14a8091025e029408a815f063e05f430d8021051e096c4ad813712b1008634582950122029418f815f002e0d8c696800c803b24c469f895a802f004404e80c3013e00e400e8017006a008411b82ff004605bc2c180ba804705bc48c4021813a00c200bc09d003a008400b801101860a3c2c188fa802f0084008809d01860074003815f1e11001e04e88ff05fe0044487801709de2d343b580f700121fd418887651e420a5c0e688f7000e3d52010c33d00221a2c1b1809d0186007474a8a49013e00e419784d1046e3f7c14b828f05fe1ccc68c87ef004624c44ad811b02be17144c68d8d00f23dec09180090bfe0082011c011013a030c150862b017e025c08f80110292004c4cf85830986003c496844b036e093a00ec011013a030c04f8039004600fc19e801d09a208dc7ef828f05fe0c14399896d12b21fbc0b5812f12f9007601f802300220274061801d11fe04bc487828f1d5e23ea00ec11f0d16027404f803f11fa004c0bb801d0eee1e643ba8d190022030c01c88a70c86002448780ed022a00cc0b8890700520bac21e84cd0b8a012201fc09f013a004401c8035007a08dc018403d860a05bc48b4023813a027c011803586c60cdc052816f004900c60b788f480470a5c008803911ee24bc1828236803b23d4486807111f9004601180350022047c08983d101ae017401888d1003a35f47f5805080632e545d085f90c022e8c0aa8b9e802303f4008402b922e25b4757892e8047047c00882950226021c0488d310bb201745c2813e80333abc49c4011823e006403980350056050c4cd80310012266432780d7016e040401e891b004a2dcc0a0809d0192186c00883d11c6610cc698893302aa163c077805119f204343908022807b047c0a1810100e6035c0b2801d02ce38fa01ac109028500c60188018805704ac00cc07302260064019899a8033035c0398113006a0024088809d117a006448d8901132600ac02e8147099e027c5c287331ffe34c44a4403580e61b0c02c8080805f01fc04d402d802604b2015c1131cc500a600986be804f042477a4025804a0d2c19e899a804b246c19f8928804300040c380b7004a0404678401f99ca)) (q (ReplayFast.packedGroup 4 0x1403980090022002c4cc80070c9e00344c986c3000202f405b81571a16018c00f400d8022002c22e8012801701cc002817b1326001c04e816f1202246c051896f1b8a1ccc68c8d8d02460002003c073000e00144cd80051332006c0af899312ba05444b7816f01da246c004828903b22524097897e800f0014039899b01d201cc00a4005800e00141b1800b001a26e406a83af001d003604e80050016241c00380a312ea05bc4908363002200e40878093051e0be4181896300322612005c17b000f05bc0058007138a004401c8927013a243414a810f051e02444b4800d12f601ec17c893f1d5e262a006c007051e25a414a80910b060d8c0038927013a004401c800b121a0a5404889c5021e00144db806b080a24fa005c00706c6057c0b1400588ba004401c80050212022400540058162004422e800d00260404008845d007202f401680051981004e08f8013020e00b400081590076015c05c400d88ba004401c8109004e0e4c005c00519a1001e0b7868b0162027400588f50046003414b88f7000e3abc47e864311fd001e04e800b11ea00340108583000d002e011800d002e1a2c197801d004a0a5406e8091001232cc11e82971a6a096c488800b037204043e18000804b007400680170d160c2401e89111a7e02c200ec023001a) (ReplayFast.packedGroup 2 0xe0014008803900e600040808003001204244cc864f017a039c0418cec800701cc00280010202004401c810913320484073400180e6001c00280110072002c4cc800d13260004227809d120213440b78003123600dc3998d9f09ba25bc01490050b9e03cc037802e8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28280 : (runProg 6 (evenMask 217) (s28280,get4 s28280 0) p28280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h56 h64 h72 h76 h80 h92 h94 h100 h103 h108 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s28280 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3950,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z994 24),(R Z5148 u100 100),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1965,(R (R Z6994 u44 44) u108 108),Z1965,Z1965⟩,(R u56 Z2852 56)⟩,⟨⟨(R Z164 u8 8),Z4314,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1199 u88 88),Z5474,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2189,Z7553,Z2189,Z2189⟩,Z3047⟩,⟨⟨(R Z483 u12 12),(R (R Z4757 u8 8) u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1422,(R Z6126 u92 92),Z1422,Z1422⟩,⟨(R u109 Z2424 109),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3333⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4839 u8 8) u72 72) u100 100),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1729,(R Z6566 u64 64),Z1729,Z1729⟩,(R u49 Z2590 49),Z3632⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3996 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1018,Z5219,Z1018,Z1018⟩,⟨(R u103 Z2012 103),(R Z7136 u64 64),(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2962⟩,⟨⟨Z255,Z4371,Z255,Z255⟩,⟨(R u93 Z1281 93),(R Z5614 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2240 u108 108),(R (R (R Z7690 u44 44) u92 92) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3080⟩,⟨⟨Z510,(R (R Z4777 u8 8) u72 72),Z510,Z510⟩,⟨(R u93 Z1491 93),Z6210,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2490 49),Z3385⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4862 u8 8) u72 72) u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1774,(R (R Z6634 u44 44) u108 108),Z1774,Z1774⟩,Z2652,Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4016 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),Z5314,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u56 Z2042 56),Z7311,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z2988⟩,⟨⟨(R Z296 u72 72),Z4467,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1341,Z5978,Z1341,Z1341⟩,⟨(R u109 Z2326 109),(R (R Z7741 u44 44) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨(R u76 Z546 76),(R (R Z4798 u8 8) u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1564 29),(R (R Z6374 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2517 113),Z3465⟩,⟨⟨Z926,(R (R Z4895 u8 8) u72 72),Z926,Z926⟩,⟨Z1834,(R (R Z6799 u44 44) u108 108),Z1834,Z1834⟩,(R u113 Z2719 113),Z3765⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4134,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1146 u94 94),(R Z5433 u100 100),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2156,(R Z7513 u92 92),Z2156,Z2156⟩,Z3028⟩,⟨⟨(R u103 Z346 103),Z4599,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1400,Z6038,Z1400,Z1400⟩,⟨(R u109 Z2364 109),(R (R Z7780 u44 44) u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3296⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4817 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1604,Z6438,Z1604,Z1604⟩,(R u113 Z2551 113),Z3566⟩,⟨⟨Z968,(R Z5092 u100 100),Z968,Z968⟩,⟨Z1936,(R (R Z6865 u44 44) u108 108),Z1936,Z1936⟩,(R u56 Z2791 56),Z3857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3982 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z998,Z5193,Z998,Z998⟩,⟨Z1969,(R (R Z7016 u44 44) u108 108),Z1969,Z1969⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R u76 Z175 76),Z4325,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5498,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R Z2210 u44 44),(R (R Z7587 u64 64) u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3051⟩,⟨⟨Z491,(R (R Z4762 u8 8) u72 72),Z491,Z491⟩,⟨Z1431,(R (R Z6142 u44 44) u108 108),Z1431,Z1431⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z7831 u44 44) u64 64) u108 108),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3351⟩,⟨⟨(R u80 Z807 80),(R (R Z4844 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1735,Z6582,Z1735,Z1735⟩,(R u113 Z2604 113),Z3642⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4002 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5228,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u103 Z2019 103),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2970⟩,⟨⟨Z267,(R Z4382 u100 100),Z267,Z267⟩,⟨(R u93 Z1293 93),Z5662,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2299 45),(R Z7707 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z528,(R (R Z4783 u8 8) u72 72),Z528,Z528⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),Z6254,(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,(R u49 Z2505 49),Z3417⟩,⟨⟨Z883,(R (R Z4869 u8 8) u72 72),Z883,Z883⟩,⟨(R u103 Z1808 103),Z6654,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2676 u120 120),Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4028 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z5318,Z1095,Z1095⟩,⟨(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z7346 u44 44) u92 92) u108 108),(R (R (R Z2082 u72 72) u100 100) u120 120),(R (R (R Z2082 u72 72) u100 100) u120 120)⟩,Z2996⟩,⟨⟨Z300,Z4491,Z300,Z300⟩,⟨(R (R Z1355 u92 92) u94 94),Z5998,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u45 Z2331 45),(R (R Z7749 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z551,(R (R Z4802 u8 8) u72 72),Z551,Z551⟩,⟨(R u29 Z1568 29),Z6390,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2523 49),Z3493⟩,⟨⟨Z933,Z5059,Z933,Z933⟩,⟨Z1871,(R (R Z6811 u44 44) u108 108),Z1871,Z1871⟩,(R u56 Z2746 56),Z3780⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4203,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1154 24),Z5447,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2162 u44 44),(R (R Z7521 u64 64) u92 92),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3032⟩,⟨⟨(R u65 Z440 65),Z4652,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,Z6062,Z1404,Z1404⟩,⟨(R u45 Z2386 45),(R (R Z7799 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4823 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),(R Z6502 u92 92),(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,(R u113 Z2555 113),Z3582⟩,⟨⟨Z972,Z5099,Z972,Z972⟩,⟨Z1945,(R Z6877 u64 64),Z1945,Z1945⟩,Z2828,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3988 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1002 24),Z5207,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1974,(R (R (R Z7021 u44 44) u64 64) u108 108),Z1974,Z1974⟩,(R u113 Z2928 113)⟩,⟨⟨(R u1 Z206 1),Z4334,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1212 24),Z5529,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2229,(R (R Z7605 u44 44) u108 108),Z2229,Z2229⟩,Z3061⟩,⟨⟨(R u76 Z498 76),(R (R Z4768 u8 8) u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u29 Z1469 29),(R Z6166 u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2469,Z3357⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4850 u8 8) u72 72),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1757,(R Z6598 u64 64),Z1757,Z1757⟩,(R u113 Z2614 113),Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4006 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1040 u88 88) u92 92),Z5244,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u103 Z2024 103),(R (R Z7250 u44 44) u108 108),(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2976⟩,⟨⟨Z282,Z4388,Z282,Z282⟩,⟨Z1310,Z5735,Z1310,Z1310⟩,⟨(R u109 Z2314 109),(R (R (R Z7714 u44 44) u92 92) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R Z533 u12 12),(R (R Z4787 u8 8) u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1505 29),Z6270,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2509 113),Z3428⟩,⟨⟨Z905,(R (R Z4875 u8 8) u72 72),Z905,Z905⟩,⟨Z1819,(R Z6670 u64 64),Z1819,Z1819⟩,(R (R Z2680 u100 100) u120 120),Z3756⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4032 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1111 24),Z5328,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u109 Z2115 109),(R (R Z7377 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3006⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4527,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1360,Z6006,Z1360,Z1360⟩,⟨(R u45 Z2338 45),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3258 u125 125)⟩,⟨⟨Z557,(R (R Z4807 u8 8) u72 72),Z557,Z557⟩,⟨(R u93 Z1582 93),(R Z6406 u92 92),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2528 49),Z3501⟩,⟨⟨Z953,Z5067,Z953,Z953⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6840,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2770,Z3829⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4219,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,Z5455,Z1167,Z1167⟩,⟨Z2180,Z7533,Z2180,Z2180⟩,Z3037⟩,⟨⟨Z455,Z4691,Z455,Z455⟩,⟨(R Z1409 u92 92),Z6078,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2409 109),Z7803,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3317⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4828 u8 8) u72 72) u100 100),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6534,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2575,Z3596⟩,⟨⟨Z984,Z5108,Z984,Z984⟩,⟨Z1950,Z6918,Z1950,Z1950⟩,(R u103 Z2832 103),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3992 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1006 24),Z5211,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u103 Z2008 103),(R (R Z7088 u44 44) u108 108),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R Z2942 u125 125)⟩,⟨⟨(R u65 Z232 65),Z4357,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z5588 u100 100),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R Z2236 u108 108),(R (R Z7616 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨Z502,(R (R Z4772 u8 8) u72 72),Z502,Z502⟩,⟨(R u29 Z1476 29),Z6198,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u80 Z2476 80),Z3375⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4856 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1762 u100 100),Z6610,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2628,Z3668⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4012 u8 8) u72 72) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1057 29),Z5284,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2028 103),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u126 Z2984 126)⟩,⟨⟨Z292,(R Z4432 u100 100),Z292,Z292⟩,⟨Z1323,Z5799,Z1323,Z1323⟩,⟨(R u109 Z2319 109),(R (R Z7722 u64 64) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨(R u76 Z542 76),(R (R Z4792 u8 8) u72 72),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1554 29),Z6350,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2513 113),Z3458⟩,⟨⟨Z921,(R (R Z4888 u8 8) u72 72),Z921,Z921⟩,⟨Z1825,(R Z6747 u64 64),Z1825,Z1825⟩,Z2705,Z3761⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4045 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1140,Z5366,Z1140,Z1140⟩,⟨(R u109 Z2128 109),Z7492,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3018⟩,⟨⟨(R u103 Z342 103),(R Z4564 u100 100),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1370,Z6022,Z1370,Z1370⟩,⟨(R u109 Z2360 109),(R (R Z7776 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4813 u8 8) u72 72),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1592 93),(R (R Z6422 u44 44) u108 108),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2532 49),Z3519⟩,⟨⟨Z959,Z5079,Z959,Z959⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6849 u44 44) u108 108),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u126 Z2780 126),Z3847⟩⟩,⟨⟨⟨Z139,Z4256,Z139,Z139⟩,⟨(R Z1195 u88 88),Z5461,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2185 u108 108),(R (R Z7548 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3043⟩,⟨⟨Z476,(R (R Z4753 u8 8) u72 72),Z476,Z476⟩,⟨Z1414,(R Z6098 u64 64),Z1414,Z1414⟩,⟨(R u109 Z2420 109),(R (R Z7821 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3321⟩,⟨⟨(R Z746 u16 16),(R (R Z4833 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6550,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2586 49),Z3616⟩,⟨⟨Z989,Z5127,Z989,Z989⟩,⟨Z1961,(R (R Z6952 u44 44) u108 108),Z1961,Z1961⟩,(R u56 Z2843 56),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3978 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z995 24),Z5158,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1966,(R Z7008 u64 64),Z1966,Z1966⟩,(R u56 (R u24 Z2853 24) 56)⟩,⟨⟨(R Z165 u12 12),Z4315,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1200,Z5480,Z1200,Z1200⟩,⟨Z2203,(R Z7556 u64 64),Z2203,Z2203⟩,Z3048⟩,⟨⟨(R u76 Z486 76),(R (R (R Z4758 u8 8) u72 72) u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1424,Z6130,Z1424,Z1424⟩,⟨Z2435,(R (R Z7828 u44 44) u108 108),Z2435,Z2435⟩,Z3335⟩,⟨⟨(R u80 Z758 80),(R (R Z4840 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1730,Z6570,Z1730,Z1730⟩,(R u49 Z2591 49),Z3633⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3998 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1019,Z5221,Z1019,Z1019⟩,⟨(R u103 Z2013 103),(R (R Z7152 u44 44) u108 108),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R Z2967 u62 62)⟩,⟨⟨Z256,Z4373,Z256,Z256⟩,⟨(R u93 Z1286 93),Z5656,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2241,(R (R (R Z7698 u44 44) u92 92) u108 108),Z2241,Z2241⟩,Z3083⟩,⟨⟨Z512,(R (R Z4778 u8 8) u72 72),Z512,Z512⟩,⟨(R u93 Z1493 93),Z6218,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2492 49),Z3388⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4863 u8 8) u72 72) u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1788 u39 39),(R (R Z6638 u44 44) u108 108),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2663,Z3715⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4022 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),Z5315,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u56 Z2044 56),(R (R Z7313 u44 44) u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u126 Z2989 126)⟩,⟨⟨(R Z297 u72 72),(R Z4476 u100 100),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1343,(R Z5986 u92 92),Z1343,Z1343⟩,⟨(R (R u109 Z2328 109) u125 125),Z7742,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3211⟩,⟨⟨(R u76 Z547 76),(R (R Z4799 u8 8) u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1565 29),Z6378,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2518 113),Z3488⟩,⟨⟨Z927,(R (R Z4897 u8 8) u72 72),Z927,Z927⟩,⟨Z1837,Z6800,Z1837,Z1837⟩,(R Z2731 u125 125),Z3767⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4136,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5434,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R Z2157 u44 44),(R (R (R Z7515 u44 44) u92 92) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3029⟩,⟨⟨(R Z347 u72 72),Z4600,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1401,Z6046,Z1401,Z1401⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3297⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4819 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1606,(R Z6446 u64 64),Z1606,Z1606⟩,(R u113 Z2552 113),Z3572⟩,⟨⟨Z969,Z5093,Z969,Z969⟩,⟨Z1937,(R (R Z6866 u44 44) u108 108),Z1937,Z1937⟩,(R u56 Z2792 56),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3983 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,Z5196,Z999,Z999⟩,⟨Z1971,(R (R Z7017 u44 44) u108 108),Z1971,Z1971⟩,(R u49 Z2895 49)⟩,⟨⟨(R u76 Z181 76),(R Z4330 u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u24 Z1206 24),Z5507,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2211 u44 44),(R (R Z7590 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3052⟩,⟨⟨Z492,(R (R Z4763 u8 8) u72 72),Z492,Z492⟩,⟨(R Z1434 u12 12),Z6146,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7832 u44 44) u64 64) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3352⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4846 u8 8) u72 72),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1736,Z6586,Z1736,Z1736⟩,(R u113 Z2605 113),Z3644⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4003 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5229,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u103 Z2020 103),(R Z7169 u64 64),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R Z2972 u62 62)⟩,⟨⟨(R Z268 u8 8),(R Z4383 u100 100),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1299 93),(R Z5669 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2302 45),(R Z7708 u92 92),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨Z529,(R (R Z4784 u8 8) u72 72),Z529,Z529⟩,⟨(R u29 Z1501 29),Z6258,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2506 113),Z3422⟩,⟨⟨Z894,(R (R Z4870 u8 8) u72 72),Z894,Z894⟩,⟨(R u103 Z1809 103),Z6658,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R (R Z2677 u100 100) u120 120),Z3733⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4029 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1096 24),Z5320,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2083,(R (R Z7355 u44 44) u108 108),Z2083,Z2083⟩,Z2999⟩,⟨⟨Z314,(R Z4515 u100 100),Z314,Z314⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z6001 u44 44) u108 108),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u45 Z2333 45),(R (R Z7750 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3237⟩,⟨⟨Z554,(R (R (R Z4803 u8 8) u72 72) u100 100),Z554,Z554⟩,⟨(R u29 Z1569 29),Z6391,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2524 49),Z3495⟩,⟨⟨Z934,Z5061,Z934,Z934⟩,⟨(R u45 Z1879 45),Z6812,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u56 Z2750 56),Z3793⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4207,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1155 24),Z5451,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2170,(R (R Z7524 u44 44) u108 108),Z2170,Z2170⟩,Z3033⟩,⟨⟨(R u65 Z441 65),Z4672,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1406,Z6066,Z1406,Z1406⟩,⟨(R u45 Z2394 45),(R (R Z7800 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u126 Z3306 126)⟩,⟨⟨Z671,(R (R Z4825 u8 8) u72 72),Z671,Z671⟩,⟨Z1659,(R (R (R Z6506 u44 44) u92 92) u108 108),Z1659,Z1659⟩,(R u113 Z2556 113),Z3585⟩,⟨⟨Z979,Z5101,Z979,Z979⟩,⟨Z1946,(R Z6880 u64 64),Z1946,Z1946⟩,(R u103 Z2829 103),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3989 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,Z5208,Z1003,Z1003⟩,⟨Z1975,(R Z7030 u64 64),Z1975,Z1975⟩,(R u113 Z2933 113)⟩,⟨⟨(R u65 Z221 65),Z4336,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5541,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2230,(R (R Z7612 u44 44) u108 108),Z2230,Z2230⟩,Z3067⟩,⟨⟨(R u76 Z499 76),(R (R Z4769 u8 8) u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1471 29),Z6170,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u80 Z2470 80),Z3359⟩,⟨⟨(R u80 Z819 80),(R (R Z4852 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1759 u100 100),(R Z6599 u64 64),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u113 Z2615 113),Z3651⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4007 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5255,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u103 Z2025 103),(R (R Z7258 u44 44) u108 108),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u126 Z2978 126)⟩,⟨⟨Z283,Z4399,Z283,Z283⟩,⟨Z1311,Z5740,Z1311,Z1311⟩,⟨(R u109 Z2315 109),(R (R (R Z7715 u44 44) u92 92) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u126 Z3195 126)⟩,⟨⟨(R Z536 u12 12),(R (R Z4788 u8 8) u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1506 29),Z6278,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2510 113),Z3451⟩,⟨⟨Z906,(R (R Z4883 u8 8) u72 72),Z906,Z906⟩,⟨Z1821,Z6674,Z1821,Z1821⟩,(R u49 Z2682 49),Z3758⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4037 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1114,(R Z5330 u100 100),Z1114,Z1114⟩,⟨(R u109 Z2116 109),(R (R Z7381 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3009⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4531,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1363,Z6010,Z1363,Z1363⟩,⟨(R u109 Z2356 109),(R Z7767 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3259 u125 125)⟩,⟨⟨Z558,(R (R Z4808 u8 8) u72 72),Z558,Z558⟩,⟨(R u93 Z1583 93),Z6410,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2529 49),Z3503⟩,⟨⟨Z954,Z5072,Z954,Z954⟩,⟨(R u109 Z1905 109),(R (R Z6841 u44 44) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u126 Z2777 126),Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4227,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1186,Z5457,Z1186,Z1186⟩,⟨Z2182,(R (R Z7539 u44 44) u108 108),Z2182,Z2182⟩,Z3038⟩,⟨⟨Z459,Z4692,Z459,Z459⟩,⟨(R Z1410 u92 92),Z6082,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7818 u44 44) u108 108),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3318⟩,⟨⟨(R u80 Z708 80),(R (R Z4829 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6538,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2577 49),Z3613⟩,⟨⟨Z985,Z5114,Z985,Z985⟩,⟨Z1951,(R (R Z6925 u44 44) u108 108),Z1951,Z1951⟩,(R u103 Z2833 103),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3993 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1007 24),Z5213,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u103 Z2009 103),(R Z7106 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2946⟩,⟨⟨(R u65 Z233 65),Z4359,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1254,Z5589,Z1254,Z1254⟩,⟨(R Z2237 u108 108),(R (R (R Z7617 u44 44) u64 64) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨Z503,(R (R Z4773 u8 8) u72 72),Z503,Z503⟩,⟨(R u29 Z1483 29),Z6202,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u80 Z2477 80),Z3378⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4858 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1763,Z6614,Z1763,Z1763⟩,(R u56 Z2645 56),Z3671⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4013 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1065,Z5302,Z1065,Z1065⟩,⟨(R u103 Z2029 103),Z7307,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u126 Z2985 126)⟩,⟨⟨Z293,Z4435,Z293,Z293⟩,⟨Z1327,Z5954,Z1327,Z1327⟩,⟨(R u109 Z2321 109),Z7733,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨⟨(R u76 Z543 76),(R (R Z4793 u8 8) u72 72),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1555 29),(R Z6358 u92 92),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2514 113),Z3460⟩,⟨⟨Z922,(R (R Z4889 u8 8) u72 72),Z922,Z922⟩,⟨Z1828,(R (R Z6757 u44 44) u108 108),Z1828,Z1828⟩,(R u113 Z2708 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4046 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5370,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2133,(R (R Z7494 u44 44) u108 108),Z2133,Z2133⟩,Z3021⟩,⟨⟨Z343,(R Z4566 u100 100),Z343,Z343⟩,⟨Z1380,(R Z6026 u64 64),Z1380,Z1380⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z7777 u44 44) u108 108),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4814 u8 8) u72 72),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1593 93),Z6426,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2548,Z3547⟩,⟨⟨Z960,Z5088,Z960,Z960⟩,⟨(R u109 Z1917 109),(R (R Z6856 u44 44) u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z2783 u120 120),Z3852⟩⟩,⟨⟨⟨Z141,Z4263,Z141,Z141⟩,⟨(R Z1196 u88 88),Z5463,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2186 u108 108),(R (R Z7549 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3044⟩,⟨⟨Z477,(R (R Z4754 u8 8) u72 72),Z477,Z477⟩,⟨Z1417,Z6106,Z1417,Z1417⟩,⟨(R u109 Z2421 109),(R (R (R Z7822 u44 44) u64 64) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3323⟩,⟨⟨(R Z747 u16 16),(R (R Z4835 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6554,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2587 49),Z3618⟩,⟨⟨(R u24 Z990 24),Z5141,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1962,(R Z6958 u64 64),Z1962,Z1962⟩,(R u56 (R u24 Z2844 24) 56),(R (R Z3894 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3979 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z996 24),Z5162,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1967,(R (R Z7009 u44 44) u108 108),Z1967,Z1967⟩,(R u56 (R u24 Z2856 24) 56)⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z4316,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u24 Z1202 24),Z5491,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2205,(R (R (R Z7581 u44 44) u92 92) u108 108),Z2205,Z2205⟩,Z3049⟩,⟨⟨(R u76 Z488 76),(R (R Z4759 u8 8) u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1426,Z6134,Z1426,Z1426⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R (R Z7829 u44 44) u64 64) u108 108),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3339⟩,⟨⟨Z776,(R (R Z4842 u8 8) u72 72),Z776,Z776⟩,⟨Z1731,(R (R Z6574 u44 44) u108 108),Z1731,Z1731⟩,(R u113 Z2602 113),Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3999 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,Z5223,Z1025,Z1025⟩,⟨(R u103 Z2015 103),(R (R Z7154 u44 44) u108 108),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R Z2968 u62 62)⟩,⟨⟨Z264,Z4375,Z264,Z264⟩,⟨(R u93 Z1287 93),Z5657,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2297 45),(R (R (R Z7705 u44 44) u92 92) u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3089⟩,⟨⟨Z524,(R (R Z4779 u8 8) u72 72),Z524,Z524⟩,⟨(R u93 Z1494 93),Z6238,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2494 49),Z3412⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4865 u8 8) u72 72) u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,(R (R (R Z6650 u44 44) u64 64) u108 108),Z1789,Z1789⟩,Z2669,Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4023 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),Z5316,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u56 Z2047 56),Z7314,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u126 Z2990 126)⟩,⟨⟨Z298,Z4487,Z298,Z298⟩,⟨Z1353,Z5990,Z1353,Z1353⟩,⟨Z2329,Z7743,Z2329,Z2329⟩,(R Z3232 u64 64)⟩,⟨⟨(R u76 Z548 76),(R (R Z4800 u8 8) u72 72),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1566 29),Z6382,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2519 113),Z3489⟩,⟨⟨Z931,(R (R Z4902 u8 8) u72 72),Z931,Z931⟩,⟨(R Z1839 u44 44),(R Z6807 u92 92),(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z2734,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4152 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,Z5436,Z1148,Z1148⟩,⟨(R Z2158 u44 44),(R Z7516 u92 92),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3030⟩,⟨⟨(R u1 Z408 1),Z4611,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1402,Z6050,Z1402,Z1402⟩,⟨(R u45 Z2383 45),(R (R Z7797 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3300⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4820 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6494 u92 92),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2553 113),Z3575⟩,⟨⟨Z970,Z5095,Z970,Z970⟩,⟨Z1940,(R (R Z6867 u44 44) u108 108),Z1940,Z1940⟩,(R u56 Z2796 56),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3984 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1000 24),Z5197,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1972,(R (R Z7018 u44 44) u108 108),Z1972,Z1972⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R Z4331 u100 100),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5522 u100 100),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R Z2212 u44 44),(R Z7596 u64 64),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3054⟩,⟨⟨(R u76 Z496 76),(R (R Z4765 u8 8) u72 72),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1437 u12 12),Z6150,(R Z1437 u12 12),(R Z1437 u12 12)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3353⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4848 u8 8) u72 72),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1755,Z6590,Z1755,Z1755⟩,(R u113 Z2612 113),Z3645⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4004 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1038 u88 88),Z5232,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z2021 103),(R (R Z7208 u44 44) u108 108),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u126 Z2973 126)⟩,⟨⟨(R Z270 u8 8),(R Z4384 u100 100),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1304,(R Z5712 u100 100),Z1304,Z1304⟩,⟨(R u45 Z2312 45),(R (R (R Z7712 u44 44) u92 92) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨Z530,(R (R Z4785 u8 8) u72 72),Z530,Z530⟩,⟨(R u29 Z1502 29),Z6262,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2507 113),Z3424⟩,⟨⟨Z903,(R (R Z4871 u8 8) u72 72),Z903,Z903⟩,⟨(R u103 Z1810 103),Z6662,(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R Z2678 u100 100),Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4030 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1107 24),Z5324,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u45 Z2084 45),(R (R Z7363 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3000⟩,⟨⟨Z317,(R Z4516 u100 100),Z317,Z317⟩,⟨(R Z1358 u94 94),(R (R Z6002 u44 44) u108 108),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2334 45),(R (R Z7751 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3242⟩,⟨⟨Z555,(R (R Z4804 u8 8) u72 72),Z555,Z555⟩,⟨(R u93 Z1580 93),Z6394,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2525 49),Z3498⟩,⟨⟨Z936,Z5062,Z936,Z936⟩,⟨(R u45 Z1880 45),(R (R (R Z6832 u44 44) u92 92) u108 108),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u126 Z2768 126),Z3801⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4211,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1158 24),Z5453,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2171,(R Z7530 u64 64),Z2171,Z2171⟩,Z3034⟩,⟨⟨(R u65 Z446 65),Z4676,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1407 u92 92),Z6070,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2395 45),(R (R Z7801 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3309⟩,⟨⟨(R Z693 u16 16),(R (R Z4826 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6510 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2557 113),Z3589⟩,⟨⟨Z980,Z5103,Z980,Z980⟩,⟨Z1947,(R Z6900 u64 64),Z1947,Z1947⟩,(R u103 Z2830 103),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3990 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,Z5209,Z1004,Z1004⟩,⟨Z1976,(R Z7035 u64 64),Z1976,Z1976⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z226 65),Z4343,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5552,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2232,(R (R Z7613 u44 44) u108 108),Z2232,Z2232⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R u76 Z500 76),(R (R Z4770 u8 8) u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1472 29),Z6178,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u80 Z2471 80),Z3372⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4853 u8 8) u72 72),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1760 u100 100),(R (R Z6602 u44 44) u108 108),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u113 Z2616 113),Z3654⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4009 u8 8) u72 72) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,Z5261,Z1042,Z1042⟩,⟨(R u103 Z2026 103),(R (R Z7265 u44 44) u108 108),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u126 Z2979 126)⟩,⟨⟨Z290,Z4418,Z290,Z290⟩,⟨Z1321,Z5742,Z1321,Z1321⟩,⟨(R u109 Z2317 109),(R (R (R Z7716 u44 44) u92 92) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u76 Z539 76),(R (R (R Z4789 u8 8) u72 72) u100 100),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1508 29),Z6286,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2511 113),Z3452⟩,⟨⟨Z907,(R (R Z4884 u8 8) u72 72),Z907,Z907⟩,⟨Z1822,(R (R Z6724 u44 44) u108 108),Z1822,Z1822⟩,(R u49 Z2687 49),Z3759⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4038 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1127,Z5352,Z1127,Z1127⟩,⟨(R u109 Z2121 109),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3011⟩,⟨⟨Z340,(R Z4553 u100 100),Z340,Z340⟩,⟨Z1368,Z6014,Z1368,Z1368⟩,⟨(R u109 Z2357 109),(R (R Z7769 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3260 u125 125)⟩,⟨⟨Z564,(R (R Z4810 u8 8) u72 72),Z564,Z564⟩,⟨(R u93 Z1590 93),Z6414,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2530 49),Z3505⟩,⟨⟨Z957,Z5073,Z957,Z957⟩,⟨(R u109 Z1906 109),(R Z6847 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u126 Z2778 126),Z3842⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4243,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1187,Z5458,Z1187,Z1187⟩,⟨(R Z2183 u108 108),(R (R Z7546 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3041⟩,⟨⟨Z465,(R (R Z4751 u8 8) u72 72),Z465,Z465⟩,⟨(R Z1411 u92 92),Z6086,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2411 109),(R (R Z7819 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3319⟩,⟨⟨(R Z722 u94 94),(R (R Z4831 u8 8) u72 72),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6542 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2578 49),Z3614⟩,⟨⟨Z986,Z5115,Z986,Z986⟩,⟨Z1956,(R Z6931 u64 64),Z1956,Z1956⟩,(R Z2835 u120 120),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3994 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1008 24),Z5215,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 Z2010 103),(R (R (R Z7121 u44 44) u92 92) u108 108),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2950⟩,⟨⟨Z244,Z4365,Z244,Z244⟩,⟨(R u29 Z1255 29),Z5607,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2238 u108 108),(R Z7622 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨Z504,(R (R (R Z4774 u8 8) u72 72) u100 100),Z504,Z504⟩,⟨(R u93 Z1489 93),(R (R Z6206 u44 44) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u80 Z2481 80),Z3382⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4859 u8 8) u72 72) u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1765,Z6618,Z1765,Z1765⟩,(R u56 Z2646 56),Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4014 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z5311,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2030,(R Z7309 u92 92),Z2030,Z2030⟩,Z2986⟩,⟨⟨(R Z294 u72 72),Z4443,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1329,Z5958,Z1329,Z1329⟩,⟨(R u109 Z2322 109),(R (R Z7734 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u126 (R (R Z3207 u94 94) u125 125) 126)⟩,⟨⟨(R u76 Z544 76),(R (R Z4794 u8 8) u72 72),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1556 29),Z6362,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2515 113),Z3462⟩,⟨⟨Z923,(R (R Z4891 u8 8) u72 72),Z923,Z923⟩,⟨Z1830,(R (R Z6772 u44 44) u108 108),Z1830,Z1830⟩,(R u113 Z2713 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4047 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5373 u100 100),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2136,Z7495,Z2136,Z2136⟩,Z3023⟩,⟨⟨(R u103 Z344 103),(R Z4568 u100 100),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1382,Z6030,Z1382,Z1382⟩,⟨(R u109 Z2362 109),(R (R Z7778 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u126 Z3293 126)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4815 u8 8) u72 72),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1594 93),Z6430,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2549 113),Z3555⟩,⟨⟨Z962,Z5090,Z962,Z962⟩,⟨Z1924,Z6857,Z1924,Z1924⟩,Z2787,Z3854⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4265,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1197 u88 88),(R Z5464 u100 100),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2187,(R (R Z7550 u44 44) u108 108),Z2187,Z2187⟩,Z3045⟩,⟨⟨Z478,(R (R Z4755 u8 8) u72 72),Z478,Z478⟩,⟨Z1418,Z6114,Z1418,Z1418⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7824 u44 44) u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3325⟩,⟨⟨(R Z748 u16 16),(R (R Z4837 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1712,Z6558,Z1712,Z1712⟩,(R u49 Z2588 49),Z3619⟩,⟨⟨Z991,Z5145,Z991,Z991⟩,⟨Z1963,(R Z6970 u64 64),Z1963,Z1963⟩,(R u56 (R u24 Z2847 24) 56),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3980 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z997,Z5191,Z997,Z997⟩,⟨Z1968,(R Z7015 u64 64),Z1968,Z1968⟩,(R u56 (R u24 Z2859 24) 56)⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z4321,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u24 Z1203 24),Z5493,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2209,(R Z7582 u92 92),Z2209,Z2209⟩,Z3050⟩,⟨⟨(R u76 Z489 76),(R (R Z4761 u8 8) u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1428,Z6138,Z1428,Z1428⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7830 u44 44) u108 108),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3341⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z4843 u8 8) u72 72),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1734,Z6578,Z1734,Z1734⟩,(R u113 Z2603 113),Z3639⟩⟩,⟨⟨⟨Z35,(R (R Z4001 u8 8) u72 72),Z35,Z35⟩,⟨Z1031,Z5226,Z1031,Z1031⟩,⟨(R u103 Z2016 103),(R (R Z7156 u44 44) u108 108),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z2969 u62 62)⟩,⟨⟨Z265,(R Z4381 u100 100),Z265,Z265⟩,⟨(R u93 Z1292 93),Z5660,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2298 45),(R Z7706 u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨Z525,(R (R Z4781 u8 8) u72 72),Z525,Z525⟩,⟨(R u93 Z1496 93),Z6242,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2496 49),Z3413⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4867 u8 8) u72 72) u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1791 u39 39),(R (R (R Z6651 u44 44) u64 64) u108 108),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R (R Z2675 u100 100) u120 120),Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4027 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1088 93),(R Z5317 u100 100),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2058 103),Z7318,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u126 Z2991 126)⟩,⟨⟨(R Z299 u72 72),Z4488,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5994,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u45 Z2330 45),(R (R Z7748 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z550,(R (R Z4801 u8 8) u72 72),Z550,Z550⟩,⟨(R u29 Z1567 29),Z6386,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2521 113),Z3491⟩,⟨⟨Z932,Z5058,Z932,Z932⟩,⟨(R Z1844 u44 44),Z6810,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u56 Z2737 56),Z3774⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4195,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1151 24),Z5443,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z2159 u44 44),(R Z7520 u92 92),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3031⟩,⟨⟨(R u1 Z420 1),Z4651,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1403,(R Z6058 u92 92),Z1403,Z1403⟩,⟨(R u45 Z2385 45),(R (R Z7798 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4821 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1642 80),(R Z6498 u92 92),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u113 Z2554 113),Z3581⟩,⟨⟨Z971,Z5096,Z971,Z971⟩,⟨Z1943,(R (R (R Z6868 u44 44) u64 64) u108 108),Z1943,Z1943⟩,(R u103 Z2827 103),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3986 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1001 24),Z5201,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1973,(R (R Z7020 u44 44) u108 108),Z1973,Z1973⟩,(R u113 Z2927 113)⟩,⟨⟨(R u1 Z195 1),(R Z4332 u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5525,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2215,(R (R Z7598 u44 44) u108 108),Z2215,Z2215⟩,Z3056⟩,⟨⟨(R u76 Z497 76),(R (R Z4767 u8 8) u72 72),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u29 Z1468 29),Z6154,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3355⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R (R (R Z4849 u8 8) u72 72) u100 100),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1756,Z6594,Z1756,Z1756⟩,(R u113 Z2613 113),Z3647⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4005 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1039 u92 92),Z5234,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u103 Z2022 103),(R (R (R Z7241 u44 44) u92 92) u108 108),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2975⟩,⟨⟨Z281,Z4386,Z281,Z281⟩,⟨Z1307,Z5718,Z1307,Z1307⟩,⟨(R u109 Z2313 109),(R (R (R Z7713 u44 44) u92 92) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z531,(R (R Z4786 u8 8) u72 72),Z531,Z531⟩,⟨(R u29 Z1503 29),(R (R Z6266 u44 44) u108 108),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2508 113),Z3427⟩,⟨⟨Z904,(R (R Z4873 u8 8) u72 72),Z904,Z904⟩,⟨(R Z1815 u100 100),Z6666,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z2679 u100 100) u120 120),Z3739⟩⟩,⟨⟨⟨Z88,(R (R Z4031 u8 8) u72 72),Z88,Z88⟩,⟨(R u24 Z1108 24),Z5326,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z2110 109),(R (R Z7370 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3005⟩,⟨⟨(R Z321 u8 8),Z4519,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z6003 u44 44) u108 108),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 Z2336 45),(R (R Z7752 u44 44) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3243⟩,⟨⟨Z556,(R (R Z4806 u8 8) u72 72),Z556,Z556⟩,⟨(R u93 Z1581 93),(R Z6398 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2526 49),Z3500⟩,⟨⟨Z941,Z5066,Z941,Z941⟩,⟨(R Z1894 u39 39),(R Z6833 u92 92),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u126 Z2769 126),Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4216 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1160,(R Z5454 u100 100),Z1160,Z1160⟩,⟨Z2179,(R (R Z7532 u44 44) u108 108),Z2179,Z2179⟩,Z3035⟩,⟨⟨(R u65 Z447 65),Z4683,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1408 u92 92),(R (R Z6074 u44 44) u108 108),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2398 45),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3315 u120 120)⟩,⟨⟨(R Z694 u16 16),(R (R Z4827 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6526 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2558 113),Z3591⟩,⟨⟨Z983,Z5106,Z983,Z983⟩,⟨Z1948,(R Z6916 u64 64),Z1948,Z1948⟩,Z2831,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3991 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,Z5210,Z1005,Z1005⟩,⟨(R u103 Z2004 103),Z7082,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u65 Z227 65),Z4347,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5585,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2235,(R (R Z7615 u44 44) u108 108),Z2235,Z2235⟩,(R Z3074 u64 64)⟩,⟨⟨(R u76 Z501 76),(R (R Z4771 u8 8) u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1475 29),Z6194,(R u29 Z1475 29),(R u29 Z1475 29)⟩,Z2475,Z3373⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4854 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R Z1761 u100 100),Z6606,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u113 Z2617 113),Z3656⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4010 u8 8) u72 72) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),Z5267,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2027 103),(R (R Z7272 u44 44) u108 108),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u126 Z2983 126)⟩,⟨⟨Z291,Z4423,Z291,Z291⟩,⟨Z1322,(R Z5754 u100 100),Z1322,Z1322⟩,⟨(R u109 Z2318 109),(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u76 Z541 76),(R (R Z4790 u8 8) u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1553,(R Z6290 u64 64),Z1553,Z1553⟩,(R u113 Z2512 113),Z3454⟩,⟨⟨Z920,(R (R Z4886 u8 8) u72 72),Z920,Z920⟩,⟨Z1824,(R Z6730 u64 64),Z1824,Z1824⟩,(R u49 Z2693 49),Z3760⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4039 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1128,Z5354,Z1128,Z1128⟩,⟨(R u109 Z2122 109),(R Z7490 u92 92),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3016⟩,⟨⟨(R u103 Z341 103),(R Z4556 u100 100),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1369,Z6018,Z1369,Z1369⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7770,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4812 u8 8) u72 72),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1591 93),Z6418,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2531 49),Z3506⟩,⟨⟨Z958,Z5074,Z958,Z958⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6848,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2779,Z3843⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4254,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1193,Z5459,Z1193,Z1193⟩,⟨(R Z2184 u108 108),(R (R Z7547 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3042⟩,⟨⟨Z466,(R (R Z4752 u8 8) u72 72),Z466,Z466⟩,⟨Z1412,Z6090,Z1412,Z1412⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7820 u44 44) u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3320⟩,⟨⟨Z724,(R (R Z4832 u8 8) u72 72),Z724,Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6546,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2579 49),Z3615⟩,⟨⟨Z988,Z5126,Z988,Z988⟩,⟨Z1957,Z6951,Z1957,Z1957⟩,(R u56 Z2841 56),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3995 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1009,Z5216,Z1009,Z1009⟩,⟨(R u103 Z2011 103),(R (R Z7130 u44 44) u108 108),(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z2961⟩,⟨⟨Z247,Z4366,Z247,Z247⟩,⟨Z1278,(R Z5608 u100 100),Z1278,Z1278⟩,⟨(R Z2239 u108 108),(R Z7629 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3079⟩,⟨⟨Z505,(R (R Z4775 u8 8) u72 72),Z505,Z505⟩,⟨(R u93 Z1490 93),(R (R Z6207 u44 44) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2482 u108 108),Z3384⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4861 u8 8) u72 72) u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1773,(R (R Z6630 u44 44) u108 108),Z1773,Z1773⟩,Z2648,Z3675⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4015 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z5313,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2041,Z7310,Z2041,Z2041⟩,Z2987⟩,⟨⟨(R Z295 u72 72),Z4447,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1330,Z5974,Z1330,Z1330⟩,⟨(R u109 Z2324 109),(R Z7740 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩,⟨⟨(R u76 Z545 76),(R (R Z4796 u8 8) u72 72),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1557 29),Z6366,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2516 113),Z3463⟩,⟨⟨Z924,(R (R Z4893 u8 8) u72 72),Z924,Z924⟩,⟨Z1831,(R Z6795 u92 92),Z1831,Z1831⟩,(R u113 Z2714 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4048 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5419,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2144,(R Z7500 u64 64),Z2144,Z2144⟩,Z3026⟩,⟨⟨(R u103 Z345 103),Z4595,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1383,Z6034,Z1383,Z1383⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7779 u44 44) u108 108),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4816 u8 8) u72 72) u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1595 93),Z6434,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2550 113),Z3564⟩,⟨⟨Z967,Z5091,Z967,Z967⟩,⟨Z1931,(R (R Z6863 u44 44) u108 108),Z1931,Z1931⟩,(R u56 Z2789 56),Z3855⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4276 u100 100),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1198 u88 88),(R Z5466 u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2188 u108 108),(R (R (R Z7551 u44 44) u64 64) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3046⟩,⟨⟨(R Z480 u12 12),(R (R Z4756 u8 8) u72 72),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1420,Z6118,Z1420,Z1420⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7825 u44 44) u108 108),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3327⟩,⟨⟨(R u80 Z755 80),(R (R Z4838 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1723,Z6562,Z1723,Z1723⟩,(R u49 Z2589 49),Z3620⟩,⟨⟨Z993,Z5147,Z993,Z993⟩,⟨Z1964,(R (R (R Z6985 u44 44) u92 92) u108 108),Z1964,Z1964⟩,(R u56 (R u24 Z2850 24) 56),Z3946⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28280 ok28280)
