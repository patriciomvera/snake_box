import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s29019 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (node (lf 11611234443) (lf 792724804284579878) (lf 11611234443) (lf 11611234443)) (lf 7969930299079227113608) (lf 1925227)) (node (node (lf 13624254603) (lf 112163608428616) (lf 13624254603) (lf 13624254603)) (node (lf 3691421747) (lf 1062957274601717828) (lf 3691421747) (lf 3691421747)) (lf 16309199059) (lf 1135041812513980628)) (node (node (lf 954862087519248530) (lf 698136016694919176) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564861) (lf 936849886690279432) (lf 1564861) (lf 1564861)) (lf 778333) (lf 16913268928)) (node (node (lf 123158188507292) (lf 138001058480142) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953526449) (lf 8560181053094384680996) (lf 12953526449) (lf 12953526449)) (lf 15101272273) (lf 3375425))) (node (node (node (lf 2483134469) (lf 138548935098396) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125901) (lf 1098969578946330662) (lf 130303739125901) (lf 130303739125901)) (lf 59928551661581) (lf 139104127590605)) (node (node (lf 112710479093893) (lf 6420241642551826022428) (lf 112710479093893) (lf 112710479093893)) (node (lf 134702322573461) (lf 1071965573368102982) (lf 134702322573461) (lf 134702322573461)) (lf 117112149942421) (lf 135805995245751)) (node (node (lf 118208171532435) (lf 1130517864806744072) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575925) (lf 972859992413749262) (lf 4362575925) (lf 4362575925)) (lf 1728667) (lf 3293449)) (node (node (lf 15369412773) (lf 698140415546802196) (lf 15369412773) (lf 15369412773)) (node (lf 1026932878649892996) (lf 882806693846089776) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7852597349) (lf 3391821))) (node (node (node (lf 1105927) (lf 109962706092076) (lf 1105927) (lf 1105927)) (node (lf 34637770711055) (lf 1062946279485440048) (lf 34637770711055) (lf 34637770711055)) (lf 8707854109071898132676) (lf 140203773452463)) (node (node (lf 96217938911367) (lf 7379481350381815316524) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633159703) (lf 127557845606504) (lf 65424633159703) (lf 65424633159703)) (lf 47834326425623) (lf 1024123)) (node (node (lf 18790645768) (lf 1130484879725854732) (lf 18790645768) (lf 18790645768)) (node (lf 12684992669) (lf 1062968268845580302) (lf 12684992669) (lf 12684992669)) (lf 15101305037) (lf 3359007)) (node (node (lf 15503515783) (lf 1098963531162615828) (lf 15503515783) (lf 15503515783)) (node (lf 44535120453701) (lf 127557845844072) (lf 44535120453701) (lf 44535120453701)) (lf 16443547845) (lf 3408225))) (node (node (node (lf 11208351879) (lf 109963242962996) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959783715651726) (lf 138004280049768) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1712209) (lf 9224480056519836713138)) (node (node (lf 1946329107) (lf 9371900848231422787630) (lf 1946329107) (lf 1946329107)) (node (lf 9076653869361651925142) (lf 1130534364192292972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 135804116066455) (lf 14093884496544902529118)) (node (node (lf 121506572181645) (lf 1062934733606715404) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114341567) (lf 9076861016248450646038) (lf 17114341567) (lf 17114341567)) (lf 778271) (lf 3375405)) (node (node (lf 12416491657) (lf 1130537656955863062) (lf 12416491657) (lf 12416491657)) (node (lf 119311039013063) (lf 1071975472529522768) (lf 119311039013063) (lf 119311039013063)) (lf 16577798375) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 1053937981860438154) (lf 891803996086911014) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 8560262142083443753096) (lf 15906726059)) (node (node (lf 1155085) (lf 116561923440716) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 1098986071620747332) (lf 16308936883) (lf 16308936883)) (lf 16309182611) (lf 9298262528114529304756)) (node (node (lf 2080563219) (lf 738675560167014408) (lf 2080563219) (lf 2080563219)) (node (lf 2056381) (lf 972891877848776712) (lf 2056381) (lf 2056381)) (lf 104576584825608356753915930) (lf 3219847)) (node (node (lf 1351717) (lf 936833944174329870) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 8707800041680603316260) (lf 1613893) (lf 1613893)) (lf 843877) (lf 3522881))) (node (node (node (lf 4630814725) (lf 98966650126366) (lf 4630814725) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 101166882185264) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 114912724082885) (lf 1135037413930598604)) (node (node (lf 918820095354028164) (lf 7379508363183486566428) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702591025301) (lf 1107994370387132486) (lf 134702591025301) (lf 134702591025301)) (lf 119311307415701) (lf 135805189939383)) (node (node (lf 118209782210711) (lf 138003205914632) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 7231862345302922264590) (lf 4094074925) (lf 4094074925)) (lf 1810525) (lf 3178765)) (node (node (lf 125906229436549) (lf 792718756500865044) (lf 125906229436549) (lf 125906229436549)) (node (lf 5839069255) (lf 972886382974910512) (lf 5839069255) (lf 5839069255)) (lf 7315693637) (lf 3391829))) (node (node (node (lf 4764803079) (lf 139649520484396) (lf 4764803079) (lf 4764803079)) (node (lf 97318524510351) (lf 1130537658700693552) (lf 97318524510351) (lf 97318524510351)) (lf 8707854107422429315212) (lf 139654017663150)) (node (node (lf 95668115988618) (lf 109962706092076) (lf 95668115988618) (lf 95668115988618)) (node (lf 135802505339063) (lf 130856380489838) (lf 135802505339063) (lf 135802505339063)) (lf 12618104422856248573974) (lf 2072827)) (node (node (lf 1286299) (lf 1130494775330652172) (lf 1286299) (lf 1286299)) (node (lf 4362592303) (lf 7674584206371291693076) (lf 4362592303) (lf 4362592303)) (lf 16980353229) (lf 3178789)) (node (node (lf 11879637157) (lf 1130494776001740822) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453641) (lf 7674737355146901635140) (lf 44535120453641) (lf 44535120453641)) (lf 1892455) (lf 3514795))) (node (node (node (lf 13356032135) (lf 138550545711156) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622125) (lf 138004682702958) (lf 35737416622125) (lf 35737416622125)) (lf 53331750395977) (lf 8389566565)) (node (node (lf 5704491029) (lf 9371864822732938641460) (lf 5704491029) (lf 5704491029)) (node (lf 106115288719541) (lf 1108015261108060268) (lf 106115288719541) (lf 106115288719541)) (lf 9076770979996205891734) (lf 17114783967)) (node (node (lf 10551960982613777399830) (lf 1130537656284774412) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 7305703376888051138596) (lf 12819226783) (lf 12819226783)) (lf 14967038111) (lf 3211569)) (node (node (lf 15637881009) (lf 101166076878884) (lf 15637881009) (lf 15637881009)) (node (lf 119310502125705) (lf 1108015265201700972) (lf 119310502125705) (lf 119310502125705)) (lf 16040911047) (lf 3424633)))) (node (node (node (node (lf 1204363) (lf 95667980976156) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 118758397141030) (lf 26941055082509) (lf 26941055082509)) (lf 13758980235) (lf 1941613)) (node (node (lf 9887652997285959254020) (lf 138552693194836) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1089971177462849682) (lf 936857584546742342) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 51132995510293) (lf 8523800679)) (node (node (lf 5838725143) (lf 1130500272620437512) (lf 5838725143) (lf 5838725143)) (node (lf 2056383) (lf 972859992279531532) (lf 2056383) (lf 2056383)) (lf 2056413) (lf 3449251)) (node (node (lf 1315106070263595045) (lf 1044920335231418382) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 11953940565911115702276) (lf 1044953871812460580) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1925349) (lf 3227973))) (node (node (node (lf 13221568645) (lf 112160789856286) (lf 13221568645) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 891809493645049904) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 112713566560397) (lf 9298226494919463764140)) (node (node (lf 918828892453707908) (lf 9298077833243826683932) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002857885867424759972) (lf 1130531063778312272) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 134704470204565) (lf 1112522164304265398)) (node (node (lf 963870386419851410) (lf 1071941932593037320) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107757) (lf 8560027918612425900046) (lf 8389107757) (lf 8389107757)) (lf 6510321693) (lf 3244303)) (node (node (lf 1324114369164197927) (lf 891797948303196180) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 127007083520135) (lf 9076861030542101807152) (lf 127007083520135) (lf 127007083520135)) (lf 6778560549) (lf 3490135))) (node (node (node (lf 2617434119) (lf 109962840309806) (lf 2617434119) (lf 2617434119)) (node (lf 131403519221903) (lf 138001864130628) (lf 131403519221903) (lf 131403519221903)) (lf 7449747471) (lf 7986913395)) (node (node (lf 3422724115) (lf 9298077842039919706156) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 1062977065811017832) (lf 100617327796375) (lf 100617327796375)) (lf 122610110881991) (lf 2072701)) (node (node (lf 1286173) (lf 891797947766325260) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 9076861015148939018260) (lf 4228309023) (lf 4228309023)) (lf 6510338135) (lf 3326245)) (node (node (lf 12416589991) (lf 891797948437413910) (lf 12416589991) (lf 12416589991)) (node (lf 57729259970569) (lf 8781587035567761784900) (lf 57729259970569) (lf 57729259970569)) (lf 7047274535) (lf 3309923))) (node (node (node (lf 13490004103) (lf 112162400469046) (lf 13490004103) (lf 13490004103)) (node (lf 167130062790702) (lf 891820488761327684) (lf 167130062790702) (lf 167130062790702)) (lf 14027423944) (lf 68727329169461)) (node (node (lf 117108525670547) (lf 138552693194836) (lf 117108525670547) (lf 117108525670547)) (node (lf 105565532897460) (lf 1130537662861443182) (lf 105565532897460) (lf 105565532897460)) (lf 119311441764553) (lf 17114833121)) (node (node (lf 122606218043535) (lf 698140415144149006) (lf 122606218043535) (lf 122606218043535)) (node (lf 175926223028284) (lf 936849888569327652) (lf 175926223028284) (lf 175926223028284)) (lf 1585320401457348688) (lf 3424565)) (node (node (lf 1044936280432230564) (lf 936838892849070116) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 114912455598217) (lf 15503777959) (lf 3187075)))) (node (node (node (node (lf 1409359877) (lf 109961632350236) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307651596) (lf 1062940781927301158) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 42336231399437) (lf 13429720636300764741676)) (node (node (lf 95118293049483) (lf 138553498501216) (lf 95118293049483) (lf 95118293049483)) (node (lf 11363716799950764670996) (lf 1044943975603830854) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 12544308438262509764628) (lf 69826975031351)) (node (node (lf 47832446984211) (lf 1130511267736879112) (lf 47832446984211) (lf 47832446984211)) (node (lf 1400987) (lf 9076861010750892507148) (lf 1400987) (lf 1400987)) (lf 2056415) (lf 3383707)) (node (node (lf 12148121765) (lf 1130534357884059662) (lf 12148121765) (lf 12148121765)) (node (lf 125908377247941) (lf 972891879862042662) (lf 125908377247941) (lf 125908377247941)) (lf 1990891) (lf 3211591))) (node (node (node (lf 11074183301) (lf 139648580960286) (lf 11074183301) (lf 11074183301)) (node (lf 26941189316623) (lf 118759068229680) (lf 26941189316623) (lf 26941189316623)) (lf 121510062301325) (lf 7449960495)) (node (node (lf 3154239499) (lf 6420241643651337650206) (lf 3154239499) (lf 3154239499)) (node (lf 9002857885867424645268) (lf 1130534362313244752) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 9002984002601856041108) (lf 206716105818216)) (node (node (lf 1543675913) (lf 1107970729612066824) (lf 1543675913) (lf 1543675913)) (node (lf 12953559197) (lf 8781397854696597929998) (lf 12953559197) (lf 12953559197)) (lf 8389369933) (lf 3391773)) (node (node (lf 11745419399) (lf 1130531059751780372) (lf 11745419399) (lf 11745419399)) (node (lf 126457260597382) (lf 1044949475108126800) (lf 126457260597382) (lf 126457260597382)) (lf 15638241445) (lf 3440987))) (node (node (node (lf 10134560903) (lf 1425454) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 138002669437008) (lf 131403384938639) (lf 131403384938639)) (lf 6375923727) (lf 16443662515)) (node (node (lf 12013723795) (lf 109962840309806) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322663) (lf 1099005862830047336) (lf 135802505322663) (lf 135802505322663)) (lf 119311441649815) (lf 16980549869)) (node (node (lf 10537312397) (lf 118757658820620) (lf 10537312397) (lf 10537312397)) (node (lf 8523341855) (lf 972874286601994262) (lf 8523341855) (lf 8523341855)) (lf 778327) (lf 3260711)) (node (node (lf 15637733513) (lf 1130531059885998102) (lf 15637733513) (lf 15637733513)) (node (lf 114912455614661) (lf 1062968272603676742) (lf 114912455614661) (lf 114912455614661)) (lf 7986798663) (lf 3342697))) (node (node (node (lf 1006739467) (lf 109964048269376) (lf 1006739467) (lf 1006739467)) (node (lf 12953460911) (lf 118760410406980) (lf 12953460911) (lf 12953460911)) (lf 1728595) (lf 139104664461525)) (node (node (lf 117110136348821) (lf 129752774959212) (lf 117110136348821) (lf 117110136348821)) (node (lf 516147) (lf 972859992011096072) (lf 516147) (lf 516147)) (lf 123159866687700) (lf 17047716064)) (node (node (lf 15101075615) (lf 747682759824424974) (lf 15101075615) (lf 15101075615)) (node (lf 12953575601) (lf 972885282657959972) (lf 12953575601) (lf 12953575601)) (lf 193520556802128) (lf 3359035)) (node (node (lf 1044936280432214152) (lf 1062939682415673380) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 119311039013001) (lf 1621353597059760200) (lf 3416479))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 15772000427) (lf 138001058676774) (lf 15772000427) (lf 15772000427)) (lf 8560226109437932765320) (lf 7449976939)) (node (node (lf 11476787339) (lf 117661166649416) (lf 11476787339) (lf 11476787339)) (node (lf 7717969971) (lf 1130533261996294212) (lf 7717969971) (lf 7717969971)) (lf 14295916691) (lf 1135041812513980596)) (node (node (lf 954862087049461892) (lf 698139315229851656) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548467) (lf 118759604944904) (lf 1548467) (lf 1548467)) (lf 761939) (lf 3162371)) (node (node (lf 123158188507292) (lf 882790748645785614) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953526449) (lf 9002902910864219226148) (lf 12953526449) (lf 12953526449)) (lf 15101272273) (lf 3408193))) (node (node (node (lf 4630618117) (lf 139648446742556) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 1130537658029604902) (lf 97318390243469) (lf 97318390243469)) (lf 100344827939109294114947140) (lf 139104127590573)) (node (node (lf 112711552835717) (lf 6641602571436743295004) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702859493557) (lf 1130534361642156102) (lf 134702859493557) (lf 134702859493557)) (lf 121510599237829) (lf 140204310323415)) (node (node (lf 118209782145171) (lf 118756382826504) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575917) (lf 6125057700878335901710) (lf 4362575917) (lf 4362575917)) (lf 2056395) (lf 3326217)) (node (node (lf 15369281669) (lf 738675560972320788) (lf 15369281669) (lf 15369281669)) (node (lf 1026937276696404100) (lf 7674728336952530599984) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7047258181) (lf 3457357))) (node (node (node (lf 1006706695) (lf 112161729380396) (lf 1006706695) (lf 1006706695)) (node (lf 61026049777679) (lf 1071953478740197424) (lf 61026049777679) (lf 61026049777679)) (lf 8117504253868195217548) (lf 139654017663206)) (node (node (lf 783713206178758790) (lf 7527055302971760164908) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11437512784544503578646) (lf 138004280311912) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 65426780905495) (lf 1040507)) (node (node (lf 1269787) (lf 698140415009931276) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 9076861011850404134926) (lf 16980091053) (lf 16980091053)) (lf 14832804045) (lf 3408159)) (node (node (lf 100617059360903) (lf 1107970730417373204) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 134154915610740) (lf 57729259987013) (lf 57729259987013)) (lf 16443547813) (lf 3440993))) (node (node (node (lf 13355835527) (lf 112162266251316) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959783715618958) (lf 129754721378412) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 5436448841) (lf 2007157)) (node (node (lf 46731190509587) (lf 7896026217641687826484) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076626847213796245654) (lf 1099008061853302892) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 9076798002144061571270) (lf 14093884496544902398014)) (node (node (lf 8117414155484147122316) (lf 1071941932861472780) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 7305658340891777351716) (lf 12819292335) (lf 12819292335)) (lf 8523603999) (lf 3391789)) (node (node (lf 15637880997) (lf 1107970730551590934) (lf 15637880997) (lf 15637880997)) (node (lf 128107132035271) (lf 1098997070293794896) (lf 128107132035271) (lf 128107132035271)) (lf 15638257863) (lf 3424627)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 1130512369261789222) (lf 1417261) (lf 1417261)) (lf 630859) (lf 16040943819)) (node (node (lf 24740957888523) (lf 1671244) (lf 24740957888523) (lf 24740957888523)) (node (lf 12282388627) (lf 1130537660042870852) (lf 12282388627) (lf 12282388627)) (lf 1089988771796639890) (lf 1135041811574325428)) (node (node (lf 5838659603) (lf 747682759421771784) (lf 5838659603) (lf 5838659603)) (node (lf 1564851) (lf 8560226073697495678984) (lf 1564851) (lf 1564851)) (lf 1827037) (lf 3293443)) (node (node (lf 29140078338053) (lf 1130517865209397262) (lf 29140078338053) (lf 29140078338053)) (node (lf 11953868503918762827780) (lf 8781587017975575740452) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 876647) (lf 3547567))) (node (node (node (lf 9463472261) (lf 100066161770526) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486564) (lf 138001058758704) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 130306155323595) (lf 1135037413930598572)) (node (node (lf 918828891447050372) (lf 7896026204447548293148) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915996881045) (lf 118761215713360) (lf 103915996881045) (lf 103915996881045)) (lf 134704738771093) (lf 1144050111280365782)) (node (node (lf 118209782145159) (lf 1044920334828765192) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094074909) (lf 7305649321597894688782) (lf 4094074909) (lf 4094074909)) (lf 6510321749) (lf 3195149)) (node (node (lf 1026919682631049348) (lf 101165472841748) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12027736550504451858438) (lf 972891880533131312) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7315693605) (lf 3490133))) (node (node (node (lf 1543626759) (lf 98967723868206) (lf 1543626759) (lf 1543626759)) (node (lf 131403519221931) (lf 1107982275759226928) (lf 131403519221931) (lf 131403519221931)) (lf 8707854109071898083468) (lf 139654017630382)) (node (node (lf 95668115988614) (lf 7822338316140471222316) (lf 95668115988614) (lf 95668115988614)) (node (lf 101717107859607) (lf 138004682965102) (lf 101717107859607) (lf 101717107859607)) (lf 119311441748167) (lf 2089211)) (node (node (lf 1302683) (lf 792718755963994124) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 936849887495585812) (lf 4362592287) (lf 4362592287)) (lf 14832738461) (lf 3195173)) (node (node (lf 12416508069) (lf 792718756635082774) (lf 12416508069) (lf 12416508069)) (node (lf 57729259986953) (lf 972886384317087812) (lf 57729259986953) (lf 57729259986953)) (lf 7449944167) (lf 3539297))) (node (node (node (lf 7305658333200028598407) (lf 139650057355316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1369129474381430828) (lf 138005085356148) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 123709085556937) (lf 8389566549)) (node (node (lf 5704687637) (lf 9298113876334496874550) (lf 5704687637) (lf 5704687637)) (node (lf 12416639157) (lf 1108015258960576620) (lf 12416639157) (lf 12416639157)) (lf 9076798002144061472918) (lf 17114718431)) (node (node (lf 10551960982613777399822) (lf 1107970729880502284) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325167) (lf 7674638258362913259556) (lf 17114325167) (lf 17114325167)) (lf 17114587295) (lf 3244337)) (node (node (lf 15637815433) (lf 882795697320525860) (lf 15637815433) (lf 15637815433)) (node (lf 128106595147913) (lf 9076861061328427384936) (lf 128106595147913) (lf 128106595147913)) (lf 16040911015) (lf 3449251)))) (node (node (node (node (lf 80273610948740) (lf 98966515908636) (lf 80273610948740) (lf 80273610948740)) (node (lf 59926672416805) (lf 138003206160422) (lf 59926672416805) (lf 59926672416805)) (lf 15772246155) (lf 68726792478765)) (node (node (lf 9887797112474035109892) (lf 139652204838996) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1482805) (lf 1130517868967493702) (lf 1482805) (lf 1482805)) (lf 64327135043605) (lf 8523800663)) (node (node (lf 5838659591) (lf 101165472743432) (lf 5838659591) (lf 5838659591)) (node (lf 1466539) (lf 7305649320498383061004) (lf 1466539) (lf 1466539)) (lf 1810587) (lf 3482023)) (node (node (lf 1315106069726666756) (lf 1130531059349127182) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 117111747322053) (lf 9076861023945032040484) (lf 117111747322053) (lf 117111747322053)) (lf 1990885) (lf 3293509))) (node (node (node (lf 10000375941) (lf 116558836432926) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488437388) (lf 1130512369932877872) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 121510062301381) (lf 1135037413527748780)) (node (node (lf 1171471) (lf 9298113862040845713436) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 1062963871671484496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 9003002018649834406084) (lf 1144050110474928310)) (node (node (lf 963870385950048390) (lf 1130534357481406472) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8389107741) (lf 8781388847497343172622) (lf 8389107741) (lf 8389107741)) (lf 6241820749) (lf 3277079)) (node (node (lf 1324114368627269638) (lf 936833944576983060) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 127008023044231) (lf 936856486981271620) (lf 127008023044231) (lf 127008023044231)) (lf 15906709733) (lf 3539287))) (node (node (node (lf 4764917767) (lf 112161863598126) (lf 4764917767) (lf 4764917767)) (node (lf 96218744414351) (lf 108864000450630) (lf 96218744414351) (lf 96218744414351)) (lf 7449698375) (lf 111830139851395719213236274)) (node (node (lf 5570207763) (lf 98967723868206) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418983) (lf 1130533264412213352) (lf 135801968418983) (lf 135801968418983)) (lf 135804653084887) (lf 14020088513050675216444)) (node (node (lf 10478164980977407000588) (lf 1130512367516958732) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523341879) (lf 7674584207470803320854) (lf 8523341879) (lf 8523341879)) (lf 794719) (lf 3162407)) (node (node (lf 15637815463) (lf 936833944711200790) (lf 15637815463) (lf 15637815463)) (node (lf 57729796874249) (lf 9076861041537218084932) (lf 57729796874249) (lf 57729796874249)) (lf 7986864231) (lf 3178857))) (node (node (node (lf 13490004101) (lf 1490998) (lf 13490004101) (lf 13490004101)) (node (lf 167130062790700) (lf 1130512371275055172) (lf 167130062790700) (lf 167130062790700)) (lf 15034097868) (lf 139104664576213)) (node (node (lf 117110136283283) (lf 139652204838996) (lf 117110136283283) (lf 117110136283283)) (node (lf 516157) (lf 1108016360619688046) (lf 516157) (lf 516157)) (lf 123709622509769) (lf 17114833089)) (node (node (lf 8191210140077751713934) (lf 738668406630473742) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702576) (lf 118759605174308) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 193520556818524) (lf 3359031)) (node (node (lf 1044931881714614408) (lf 1130517866685792292) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 128107668906181) (lf 9076870068535266164902) (lf 3219847)))) (node (node (node (node (lf 2483101701) (lf 116558702215196) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 1130533259983028262) (lf 97318390292621) (lf 97318390292621)) (lf 59928820162629) (lf 139104127639757)) (node (node (lf 112710479093899) (lf 2064508) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702591025331) (lf 1130531063107223622) (lf 134702591025331) (lf 134702591025331)) (lf 119311307530437) (lf 113039213249465437307715638)) (node (node (lf 47832447049751) (lf 891797947497889800) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056363) (lf 6051198666989325418510) (lf 2056363) (lf 2056363)) (lf 1826971) (lf 3178761)) (node (node (lf 11611185285) (lf 1098963530759962638) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 8781587019075087368230) (lf 117111747289221) (lf 117111747289221)) (lf 133056612319460) (lf 3293511))) (node (node (node (lf 13221666949) (lf 95669054717996) (lf 13221666949) (lf 13221666949)) (node (lf 61026184060967) (lf 138003206242352) (lf 61026184060967) (lf 61026184060967)) (lf 130306155323533) (lf 8523735143)) (node (node (lf 3154370575) (lf 7527046288075924013086) (lf 3154370575) (lf 3154370575)) (node (lf 1499191) (lf 1098992668690514000) (lf 1499191) (lf 1499191)) (lf 9003002017000365523092) (lf 25233899636)) (node (node (lf 153933104447496) (lf 1130538755527983112) (lf 153933104447496) (lf 153933104447496)) (node (lf 12685058221) (lf 7674728318260832927758) (lf 12685058221) (lf 12685058221)) (lf 6241755165) (lf 3440925)) (node (node (lf 15503581351) (lf 1062934734143586324) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575462789254) (lf 1071971072872398928) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16443613413) (lf 3473755))) (node (node (node (lf 11208302727) (lf 138550143057966) (lf 11208302727) (lf 11208302727)) (node (lf 7010555477762724118670) (lf 14497022107) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 7449665551) (lf 16577880275)) (node (node (lf 14161207443) (lf 112161863598126) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 1108013062084804712) (lf 135801968320663) (lf 135801968320663)) (lf 135804250415255) (lf 16980484317)) (node (node (lf 14832345237) (lf 138003205947404) (lf 14832345237) (lf 14832345237)) (node (lf 12953575607) (lf 936849887629803542) (lf 12953575607) (lf 12953575607)) (lf 8523604055) (lf 3309863)) (node (node (lf 12416589989) (lf 1062934734277804054) (lf 12416589989) (lf 12416589989)) (node (lf 119310502125765) (lf 9076861042636729712710) (lf 119310502125765) (lf 119310502125765)) (lf 7986798631) (lf 3244397))) (node (node (node (lf 80396297311661228071944203) (lf 112163071557696) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 12953460909) (lf 138003206406212) (lf 12953460909) (lf 12953460909)) (lf 5839167571) (lf 139104664461493)) (node (node (lf 117110136283269) (lf 130852286586990) (lf 117110136283269) (lf 117110136283269)) (node (lf 516123) (lf 7674584199774221926408) (lf 516123) (lf 516123)) (lf 119311374647496) (lf 17047716032)) (node (node (lf 15101075613) (lf 1130494775464869902) (lf 15101075613) (lf 15101075613)) (node (lf 1581247) (lf 8560172045895129923620) (lf 1581247) (lf 1581247)) (lf 15101321433) (lf 3391803)) (node (node (lf 3154485291) (lf 1071946881670430756) (lf 3154485291) (lf 3154485291)) (lf 128107132035209) (lf 15638257865) (lf 3441021))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3408255) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11745452171) (lf 882796796832153638) (lf 11745452171) (lf 11745452171)) (lf 8560262138234951729288) (lf 16040960235)) (node (node (lf 13624270987) (lf 1638472) (lf 13624270987) (lf 13624270987)) (node (lf 12282405043) (lf 1071964473856475204) (lf 12282405043) (lf 12282405043)) (lf 16309215443) (lf 1135041812513849524)) (node (node (lf 954862087519248516) (lf 698140414741495816) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1548459) (lf 7674728314962298044424) (lf 1548459) (lf 1548459)) (lf 1007709) (lf 3187075)) (node (node (lf 15033958558) (lf 891797947900542990) (lf 15033958558) (lf 15033958558)) (node (lf 1581241) (lf 972891879727824932) (lf 1581241) (lf 1581241)) (lf 1843417) (lf 3440961))) (node (node (node (lf 2483200005) (lf 94568603549726) (lf 2483200005) (lf 2483200005)) (node (lf 130304812884133) (lf 1107976778201088038) (lf 130304812884133) (lf 130304812884133)) (lf 100344237589254090412032012) (lf 130307497500845)) (node (node (lf 112711552966797) (lf 7527046286976412385308) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716973625493) (lf 1098987171132375110) (lf 101716973625493) (lf 101716973625493)) (lf 121510599237781) (lf 140204310323383)) (node (node (lf 100615985488007) (lf 118757658787848) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575901) (lf 6493992582353198022670) (lf 4362575901) (lf 4362575901)) (lf 1663131) (lf 3440907)) (node (node (lf 99517413499013) (lf 747682760227078164) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276964839556) (lf 972885283463266352) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7047258149) (lf 3359055))) (node (node (node (lf 1543577607) (lf 1409068) (lf 1543577607) (lf 1543577607)) (node (lf 91277957943850287122169870) (lf 1130534360165761072) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 8707800064226900869260) (lf 1144045712696983726)) (node (node (lf 86871016292486) (lf 7527082324569524437036) (lf 86871016292486) (lf 86871016292486)) (node (lf 11437512780695877238806) (lf 129756868862060) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 12617996332616565440534) (lf 1007731)) (node (node (lf 237595) (lf 738675560435449868) (lf 237595) (lf 237595)) (node (lf 16980091037) (lf 7231862348601457147924) (lf 16980091037) (lf 16980091037)) (lf 16980353237) (lf 3440927)) (node (node (lf 127005875364007) (lf 738675561106538518) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 135254427238518) (lf 40136939708425) (lf 40136939708425)) (lf 15369543845) (lf 3473761))) (node (node (node (lf 11208417415) (lf 116560312827956) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 138004548485228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6510223437) (lf 8389566579)) (node (node (lf 1946329093) (lf 7527172400960118521908) (lf 1946329093) (lf 1946329093)) (node (lf 9076653869361651826838) (lf 1130537662727225452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8191327264458147414166) (lf 14093884496544365527102)) (node (node (lf 1302559) (lf 1130534357749841932) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 7674593222366639472676) (lf 12819292319) (lf 12819292319)) (lf 15101321431) (lf 3457327)) (node (node (lf 15637717129) (lf 747687708499165220) (lf 15637717129) (lf 15637717129)) (node (lf 114912455614601) (lf 1108004269548552272) (lf 114912455614601) (lf 114912455614601)) (lf 15638257831) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 86871887822876) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 936839992360697894) (lf 26941055131685) (lf 26941055131685)) (lf 614411) (lf 16040943787)) (node (node (lf 42333143932939) (lf 138552156323916) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308953267) (lf 1107993270875504708) (lf 16308953267) (lf 16308953267)) (lf 1744981) (lf 2023543)) (node (node (lf 2080563207) (lf 1130494775062216712) (lf 2080563207) (lf 2080563207)) (node (lf 1564843) (lf 9076861008551869251592) (lf 1564843) (lf 1564843)) (lf 1810643) (lf 3350935)) (node (node (lf 55528894341157) (lf 118757658837006) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940561512800755716) (lf 9002947946860493013028) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1594336947366314084) (lf 3178821))) (node (node (node (lf 10000343173) (lf 105563719991326) (lf 10000343173) (lf 10000343173)) (node (lf 8707655931444491223180) (lf 882802294390292528) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 114912724082829) (lf 1067481769849749676)) (node (node (lf 918828892453707914) (lf 9371765730346996776988) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702322458773) (lf 138003206504528) (lf 134702322458773) (lf 134702322458773)) (lf 134705007206597) (lf 1144050111280365750)) (node (node (lf 819742003734659206) (lf 1130531058946473992) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389107765) (lf 7674584203072756809742) (lf 8389107765) (lf 8389107765)) (lf 6510321741) (lf 3244301)) (node (node (lf 1368103) (lf 138001058529300) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 1071975470382039088) (lf 127008023060679) (lf 127008023060679)) (lf 7852564549) (lf 3359063))) (node (node (node (lf 2617368583) (lf 100067235512366) (lf 2617368583) (lf 2617368583)) (node (lf 105015240155303) (lf 1130538758212337712) (lf 105015240155303) (lf 105015240155303)) (lf 7449747527) (lf 1144045712696983726)) (node (node (lf 783713206178758790) (lf 8265060173910305767468) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802102669479) (lf 138005085618292) (lf 135802102669479) (lf 135802102669479)) (lf 135804250415315) (lf 2056435)) (node (node (lf 1269907) (lf 101165472776204) (lf 1269907) (lf 1269907)) (node (lf 8523358271) (lf 118759605043220) (lf 8523358271) (lf 8523358271)) (lf 16980353181) (lf 3227941)) (node (node (lf 11208532105) (lf 138001058545686) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874309) (lf 972891881875308612) (lf 57729796874309) (lf 57729796874309)) (lf 7986815079) (lf 3162467))) (node (node (node (lf 1122313) (lf 105565330604086) (lf 1122313) (lf 1122313)) (node (lf 1369129474381430828) (lf 135252279517302) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 123159329734856) (lf 8389566517)) (node (node (lf 46732801187861) (lf 9371900852629469298742) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526455) (lf 1130538762238869612) (lf 12953526455) (lf 12953526455)) (lf 9076798001593970114710) (lf 17114718399)) (node (node (lf 10671546511) (lf 1130538755796418572) (lf 10671546511) (lf 10671546511)) (node (lf 17114325151) (lf 972874287541518372) (lf 17114325151) (lf 17114325151)) (lf 1843297) (lf 3309873)) (node (node (lf 15637880969) (lf 891802896575283236) (lf 15637880969) (lf 15637880969)) (node (lf 119311039013061) (lf 9076870070726705397868) (lf 119311039013061) (lf 119311039013061)) (lf 16577781959) (lf 3506553)))) (node (node (node (node (lf 1089541) (lf 100066027552796) (lf 1089541) (lf 1089541)) (node (lf 59926672416781) (lf 1044926383417786406) (lf 59926672416781) (lf 59926672416781)) (lf 128656552321162) (lf 68726792233005)) (node (node (lf 9887797121270128132100) (lf 1753174) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64324987297813) (lf 118760544624710) (lf 64324987297813) (lf 64324987297813)) (lf 12544200348022960848916) (lf 8523800631)) (node (node (lf 5838921751) (lf 138001058430984) (lf 5838921751) (lf 5838921751)) (node (lf 1466523) (lf 7674584201973245181964) (lf 1466523) (lf 1466523)) (lf 1827027) (lf 3514795)) (node (node (lf 1315106070263537668) (lf 1062934733740933134) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 125907840344261) (lf 972874287675736102) (lf 125907840344261) (lf 125907840344261)) (lf 1925351) (lf 3342661))) (node (node (node (lf 11074117765) (lf 1294366) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 936845489918836784) (lf 1433647) (lf 1433647)) (lf 130306155323589) (lf 1957999)) (node (node (lf 25840603750411) (lf 117658213859356) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002839869819446395028) (lf 1130533262801600592) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 8117540287063797563540) (lf 9372058511608756486326)) (node (node (lf 963870386419851398) (lf 1098963530357309448) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953559221) (lf 9076536752677232869390) (lf 12953559221) (lf 12953559221)) (lf 8389369941) (lf 3424537)) (node (node (lf 1324114369164140550) (lf 118757658886164) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 126458200129735) (lf 936857586492899398) (lf 126458200129735) (lf 126458200129735)) (lf 16443580645) (lf 3359067))) (node (node (node (lf 4765048839) (lf 116559910174766) (lf 4765048839) (lf 4765048839)) (node (lf 131403384971431) (lf 138001998348358) (lf 131403384971431) (lf 131403384971431)) (lf 5033746447) (lf 16577896691)) (node (node (lf 10134659219) (lf 7822239238048180518958) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418967) (lf 1071984265065775208) (lf 135801968418967) (lf 135801968418967)) (lf 122610110881943) (lf 14020088513050138345532)) (node (node (lf 10478164998020038606868) (lf 936833944040112140) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228243487) (lf 7674593214670058078230) (lf 4228243487) (lf 4228243487)) (lf 8523620447) (lf 3211559)) (node (node (lf 12416508041) (lf 118757658902550) (lf 12416508041) (lf 12416508041)) (node (lf 12101532530700077023240) (lf 972891882009526342) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 7449927751) (lf 3211625))) (node (node (node (lf 109960357789828) (lf 138550679928886) (lf 109960357789828) (lf 109960357789828)) (node (lf 11879702701) (lf 936856485035114564) (lf 11879702701) (lf 11879702701)) (lf 15034097864) (lf 139104664576181)) (node (node (lf 99516339626117) (lf 85221278965768) (lf 99516339626117) (lf 99516339626117)) (node (lf 499763) (lf 1130538762373087342) (lf 499763) (lf 499763)) (lf 123709622493385) (lf 17114603713)) (node (node (lf 12953313437) (lf 738675560569667598) (lf 12953313437) (lf 12953313437)) (node (lf 175926223028272) (lf 7305793448880598712356) (lf 175926223028272) (lf 175926223028272)) (lf 1585320401457348688) (lf 3424567)) (node (node (lf 1044936279761125512) (lf 118758262923300) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 119310502109321) (lf 1908841) (lf 3375485)))) (node (node (node (node (lf 4630585349) (lf 123155772080156) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 1071947981182058534) (lf 95119232770189) (lf 95119232770189)) (lf 44535388872717) (lf 139104127639725)) (node (node (lf 112711552835723) (lf 2080894) (lf 112711552835723) (lf 112711552835723)) (node (lf 99517816152213) (lf 1062958374113345606) (lf 99517816152213) (lf 99517816152213)) (lf 119311307530389) (lf 140204310421719)) (node (node (lf 84023517546408279781031942) (lf 1130512367248523272) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2056347) (lf 6051207674188580175886) (lf 2056347) (lf 2056347)) (lf 1728715) (lf 3211529)) (node (node (lf 15369347237) (lf 1130537656418992142) (lf 15369347237) (lf 15369347237)) (node (lf 1026937276964864197) (lf 1071975469710950438) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1876069) (lf 3342663))) (node (node (node (lf 13221798021) (lf 98967589650476) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060943) (lf 1044931880975925296) (lf 61026184060943) (lf 61026184060943)) (lf 130306960629957) (lf 8523735087)) (node (node (lf 9961448981879698046982) (lf 116558836432926) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 30239992635415) (lf 1130537660848177232) (lf 30239992635415) (lf 30239992635415)) (lf 9003002018649834291348) (lf 25233899624)) (node (node (lf 18790662164) (lf 698136016963354636) (lf 18790662164) (lf 18790662164)) (node (lf 12685058205) (lf 972885281181564942) (lf 12685058205) (lf 12685058205)) (lf 8389369885) (lf 3490077)) (node (node (lf 12282290311) (lf 1071941933398343700) (lf 12282290311) (lf 12282290311)) (node (lf 126458200121478) (lf 1098992670636671056) (lf 126458200121478) (lf 126458200121478)) (lf 15906676933) (lf 3318163))) (node (node (node (lf 13355786375) (lf 139649654702126) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959783715651750) (lf 16846094520) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12322920488879407054918) (lf 16577880243)) (node (node (lf 7748434236364146507923) (lf 116559910174766) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1130538761970434152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 118211661586583) (lf 9335178535360133824700)) (node (node (lf 12684861581) (lf 1044920335097200652) (lf 12684861581) (lf 12684861581)) (node (lf 12953575599) (lf 118759605059606) (lf 12953575599) (lf 12953575599)) (lf 6376054815) (lf 3326247)) (node (node (lf 11879620745) (lf 1071941933532561430) (lf 11879620745) (lf 11879620745)) (node (lf 128106595147973) (lf 1044953874765250640) (lf 128106595147973) (lf 128106595147973)) (lf 6912794663) (lf 3309933))) (node (node (node (lf 9597722763) (lf 116561118134336) (lf 9597722763) (lf 9597722763)) (node (lf 105564995961004) (lf 1044942876092203076) (lf 105564995961004) (lf 105564995961004)) (lf 5704933395) (lf 139104664330421)) (node (node (lf 810733704834072708) (lf 135250333098102) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1007679) (lf 7674638242969750470664) (lf 1007679) (lf 1007679)) (lf 123159866687688) (lf 139654889996480)) (node (node (lf 12886196380) (lf 792718756098211854) (lf 12886196380) (lf 12886196380)) (node (lf 12953559225) (lf 7674737337554715590692) (lf 12953559225) (lf 12953559225)) (lf 15101305049) (lf 3473723)) (node (node (lf 10994736874783114616842) (lf 1098968479434702884) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 128107668906121) (lf 15638241481) (lf 3506557))))) (node (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 1130511269750145062) (lf 15772016811) (lf 15772016811)) (lf 8560262142083443769480) (lf 15906726091)) (node (node (lf 7453250302387237781643) (lf 138551887888456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 1130534361507938372) (lf 12148170899) (lf 12148170899)) (lf 14430134419) (lf 1103514964915290292)) (node (node (lf 1237015) (lf 1130485978969063432) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 7674737322161552801800) (lf 1548443) (lf 1548443)) (lf 761883) (lf 3195139)) (node (node (lf 15033958556) (lf 1130512367651176462) (lf 15033958556) (lf 15033958556)) (node (lf 1581233) (lf 8560226089090658467876) (lf 1581233) (lf 1581233)) (lf 1843409) (lf 3506497))) (node (node (node (lf 4630683653) (lf 95668115193886) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 1130538757541249062) (lf 130303739076749) (lf 130303739076749)) (lf 100344827939109294114947084) (lf 139104127393965)) (node (node (lf 774704907278172292) (lf 95667980976156) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702591025317) (lf 1130537660177088582) (lf 134702591025317) (lf 134702591025317)) (lf 134704738771141) (lf 140204310192311)) (node (node (lf 118208171532423) (lf 118756383612936) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389140541) (lf 828752500919402510) (lf 8389140541) (lf 8389140541)) (lf 9224371956932425629850) (lf 3457291)) (node (node (lf 125906229502117) (lf 1130494775867523092) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 7674737344151785357360) (lf 1630279) (lf 1630279)) (lf 7852630117) (lf 3457359))) (node (node (node (lf 2617319431) (lf 138550008840236) (lf 2617319431) (lf 2617319431)) (node (lf 97318524510375) (lf 1098975076504469552) (lf 97318524510375) (lf 97318524510375)) (lf 8707854109071898132620) (lf 131407344877742)) (node (node (lf 95667109314694) (lf 98967589650476) (lf 95667109314694) (lf 95667109314694)) (node (lf 11437512784544503480342) (lf 138004548747372) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 12618104422856248672278) (lf 1007723)) (node (node (lf 253979) (lf 747682759690207244) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 7305649324896429572116) (lf 4362592311) (lf 4362592311)) (lf 14832803997) (lf 3490079)) (node (node (lf 1035927981531652230) (lf 747682760361295894) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874311) (lf 1108015263054217324) (lf 57729796874311) (lf 57729796874311)) (lf 9003074085041038983332) (lf 3490145))) (node (node (node (lf 13355901063) (lf 1474612) (lf 13355901063) (lf 13355901063)) (node (lf 1450033) (lf 130854233006190) (lf 1450033) (lf 1450033)) (lf 6510223433) (lf 64329148440629)) (node (node (lf 3557007381) (lf 7822338320538517733428) (lf 3557007381) (lf 3557007381)) (node (lf 9076653868811560468630) (lf 1108015258624950299) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9076798002144061571222) (lf 17114783983)) (node (node (lf 10551960965571011592206) (lf 1098963530625744908) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325175) (lf 972868789983297572) (lf 17114325175) (lf 17114325175)) (lf 17114587351) (lf 3178801)) (node (node (lf 12416589961) (lf 792723704772952100) (lf 12416589961) (lf 12416589961)) (node (lf 128107668906183) (lf 9076861048134287851600) (lf 128107668906183) (lf 128107668906183)) (lf 16577847527) (lf 3342711)))) (node (node (node (node (lf 1204359) (lf 94568469331996) (lf 1204359) (lf 1204359)) (node (lf 33538393350181) (lf 1130517866820010022) (lf 33538393350181) (lf 33538393350181)) (lf 15772262603) (lf 9224444023324234301610)) (node (node (lf 42334217805837) (lf 1736788) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308920467) (lf 1130538759554515012) (lf 16308920467) (lf 16308920467)) (lf 46734814781461) (lf 8523800691)) (node (node (lf 3691241495) (lf 792718755695558664) (lf 3691241495) (lf 3691241495)) (node (lf 1564827) (lf 6051171644292049518604) (lf 1564827) (lf 1564827)) (lf 1810635) (lf 3416479)) (node (node (lf 1315079681447600132) (lf 138003205963790) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 11953940565910847266820) (lf 9076734923155465437220) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1892581) (lf 3195205))) (node (node (node (lf 11074084997) (lf 109961766567966) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486540) (lf 1130511270421233712) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 130305886871749) (lf 1135037413930401964)) (node (node (lf 7527046286980775231620) (lf 7527172387765978988572) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6936804533563976614036) (lf 1044949473161969744) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 121510330671253) (lf 1144050111280234678)) (node (node (lf 963857191810515078) (lf 1062934733338279944) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094009373) (lf 972867688995258382) (lf 4094009373) (lf 4094009373)) (lf 8389402717) (lf 3162383)) (node (node (lf 1324087980348203014) (lf 882790749048438804) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 118210990497927) (lf 1108004267401068592) (lf 118210990497927) (lf 118210990497927)) (lf 7852564517) (lf 3424599))) (node (node (node (lf 4764852231) (lf 105564793733166) (lf 4764852231) (lf 4764852231)) (node (lf 97318524477583) (lf 107764488822852) (lf 97318524477583) (lf 97318524477583)) (lf 5436399631) (lf 1990771)) (node (node (lf 1543675923) (lf 112161729380396) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 135254427000950) (lf 135802102669463) (lf 135802102669463)) (lf 119311441748119) (lf 2056427)) (node (node (lf 1269899) (lf 882790748511567884) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 972891878654083092) (lf 4228309039) (lf 4228309039)) (lf 9298167940976408625308) (lf 3309861)) (node (node (lf 15637733541) (lf 882790749182656534) (lf 15637733541) (lf 15637733541)) (node (lf 44535120437257) (lf 8560226106682844512324) (lf 44535120437257) (lf 44535120437257)) (lf 7047274567) (lf 3195235))) (node (node (node (lf 1188989884648439812) (lf 109963377180726) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 167129056133164) (lf 138005219573878) (lf 167129056133164) (lf 167129056133164)) (lf 123159329734856) (lf 7852433461)) (node (node (lf 99516339626131) (lf 112163608428616) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526453) (lf 1099009161364930670) (lf 12953526453) (lf 12953526453)) (lf 123709622509781) (lf 9408965512754617893054)) (node (node (lf 12819095703) (lf 698139315632504846) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 891813892295540772) (lf 1581121) (lf 1581121)) (lf 1585320401457348688) (lf 3391797)) (node (node (lf 828759099600830600) (lf 1130512369127571492) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128107132035269) (lf 9076897092324469669996) (lf 128107132035269) (lf 128107132035269)) (lf 16577781927) (lf 3539321)))) (node (node (node (node (lf 872488965) (lf 105563585773596) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 1130531060959739942) (lf 59926403915789) (lf 59926403915789)) (lf 1679437) (lf 13429788191944845590604)) (node (node (lf 9887797121271134789636) (lf 1835104) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11363716799950764785684) (lf 138003206422598) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 12544308434414017740820) (lf 7986667575)) (node (node (lf 30238650327059) (lf 882790748243132424) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056371) (lf 972891878117212172) (lf 2056371) (lf 2056371)) (lf 1827019) (lf 3547567)) (node (node (lf 10773348927599370608644) (lf 1071941932995690510) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 112713432342661) (lf 8560181054193896308774) (lf 112713432342661) (lf 112713432342661)) (lf 1990887) (lf 3162439))) (node (node (node (lf 13221601413) (lf 138549069316126) (lf 13221601413) (lf 13221601413)) (node (lf 26941189349415) (lf 1130517867491098672) (lf 26941189349415) (lf 26941189349415)) (lf 114912724033677) (lf 8523735147)) (node (node (lf 2080497675) (lf 138548935098396) (lf 2080497675) (lf 2080497675)) (node (lf 9002857884217955877012) (lf 1071971070926241872) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 9003002018649834406036) (lf 7986913385)) (node (node (lf 7896026205551422750854) (lf 1130537656016338952) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559213) (lf 7674593210272011567118) (lf 12953559213) (lf 12953559213)) (lf 6241820701) (lf 3375389)) (node (node (lf 12282355879) (lf 1044920335634071572) (lf 12282355879) (lf 12282355879)) (node (lf 117661167575174) (lf 118761215950928) (lf 117661167575174) (lf 117661167575174)) (lf 15638241477) (lf 3391835))) (node (node (node (lf 9597689991) (lf 117659421818926) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971407) (lf 114361558589520) (lf 131403384971407) (lf 131403384971407)) (lf 7449862215) (lf 16443662547)) (node (node (lf 12013707411) (lf 100067235512366) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 1130534363923857512) (lf 105015642742935) (lf 105015642742935)) (lf 135804250415303) (lf 114852565098911132447113276)) (node (node (lf 10478164998020038606860) (lf 1130517865075179532) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341871) (lf 7674638250666331865110) (lf 8523341871) (lf 8523341871)) (lf 6510338079) (lf 3227943)) (node (node (lf 15637880999) (lf 1044920335768289302) (lf 15637880999) (lf 15637880999)) (node (lf 12101532530700077006856) (lf 8560226107782356140102) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 7449927719) (lf 3309929))) (node (node (node (lf 1138699) (lf 139650191573046) (lf 1138699) (lf 1138699)) (node (lf 106114751783085) (lf 1130517868833275972) (lf 106114751783085) (lf 106114751783085)) (lf 123159329734856) (lf 134706483601589)) (node (node (lf 117108525670533) (lf 85221547401228) (lf 117108525670533) (lf 117108525670533)) (node (lf 1007677) (lf 1108019659154571380) (lf 1007677) (lf 1007677)) (lf 1008925627905638600) (lf 16980385985)) (node (node (lf 15100797085) (lf 738668412469018638) (lf 15100797085) (lf 15100797085)) (node (lf 175926223011888) (lf 7674728330355460833316) (lf 175926223011888) (lf 175926223011888)) (lf 193520556818512) (lf 3506487)) (node (node (lf 1044936280432230536) (lf 1044925283906158628) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 128107668971721) (lf 7047274569) (lf 3391869)))) (node (node (node (node (lf 1409392645) (lf 1277980) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125925) (lf 1130534359494672422) (lf 130303739125925) (lf 130303739125925)) (lf 59928820162573) (lf 130307900154029)) (node (node (lf 95118293049477) (lf 139654889193596) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322573477) (lf 1130533262130511942) (lf 134702322573477) (lf 134702322573477)) (lf 134704470319301) (lf 140204310421687)) (node (node (lf 100615985488019) (lf 936833943771676680) (lf 100615985488019) (lf 100615985488019)) (node (lf 9224227824150015983770) (lf 7674521152677973508110) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 2056403) (lf 3227913)) (node (node (lf 12148056197) (lf 1107970730014720014) (lf 12148056197) (lf 12148056197)) (node (lf 954875284611965060) (lf 9076861025044543668262) (lf 954875284611965060) (lf 954875284611965060)) (lf 7315726437) (lf 3457353))) (node (node (node (lf 7231862348606289805445) (lf 100067101294636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 25841409253391) (lf 1130531061630828592) (lf 25841409253391) (lf 25841409253391)) (lf 130305886822541) (lf 140203773485231)) (node (node (lf 96217938911371) (lf 139648580960286) (lf 96217938911371) (lf 96217938911371)) (node (lf 34638307581975) (lf 1130538760359821392) (lf 34638307581975) (lf 34638307581975)) (lf 1761367) (lf 25233883240)) (node (node (lf 18790662152) (lf 698139315498287116) (lf 18790662152) (lf 18790662152)) (node (lf 16980091061) (lf 972891878251429902) (lf 16980091061) (lf 16980091061)) (lf 15101305045) (lf 3522845)) (node (node (lf 15503646887) (lf 1130534358286712852) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 1107999869891428432) (lf 1646665) (lf 1646665)) (lf 15906676901) (lf 3375457))) (node (node (node (lf 10134610055) (lf 105565196386356) (lf 10134610055) (lf 10134610055)) (node (lf 8781442908838841073806) (lf 127555698122856) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12322920488879407054862) (lf 16309182643)) (node (node (lf 1220629) (lf 9298113871936450363438) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1071986464089030764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 135804116164759) (lf 2089087)) (node (node (lf 14832345229) (lf 1130531059214909452) (lf 14832345229) (lf 14832345229)) (node (lf 12953575583) (lf 972891878788300822) (lf 12953575583) (lf 12953575583)) (lf 1040479) (lf 3162411)) (node (node (lf 15637815461) (lf 1130534358420930582) (lf 15637815461) (lf 15637815461)) (node (lf 110514274869385) (lf 1062968273274765392) (lf 110514274869385) (lf 110514274869385)) (lf 16040927463) (lf 3285391))) (node (node (node (lf 11476770955) (lf 1572928) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 1130531062973005892) (lf 1466419) (lf 1466419)) (lf 14430150867) (lf 134705544077493)) (node (node (lf 954848892909928580) (lf 698134917183275016) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558540946620442) (lf 972874285662470152) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 123159866671304) (lf 17047486656)) (node (node (lf 15033680028) (lf 101165472792590) (lf 15033680028) (lf 15033680028)) (node (lf 12953559225) (lf 972886382169604132) (lf 12953559225) (lf 12953559225)) (lf 1843421) (lf 3350935)) (node (node (lf 11745468587) (lf 1107975678689460260) (lf 11745468587) (lf 11745468587)) (lf 8560262142083443769540) (lf 128108541542600) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p29019 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x191c5c54d83809236063a987f10e3601bc6bfcd69170913ae27586289afb35dc5c24d7b840e0c7a668ccd10f1d35e62ed82c1036935de2f183e70771359e01d8d669aeb17740da4d738dce2e2a6b8c1d716e135be24684a9071e2dda6b4c015003a00646b44d6d8bbe191a6b5c06f0272005400e8d6996922ddc25485b71acf0fcc1d14d6582da2cb26b1c1e916d5358611c81b29abf17740da83ab057612fc3584d5d846a03326adc159006602c2686c3651a1935660ac8007001e355e25480fe9aab161427c4d5389b635462c284fc9a9f05640c34d4d800e003c25582a90205352e3de875a9a9306d469a81b305762e3c11a8cef8bce1b9c6778d478b3219126a2c4d5099e149a6a1c23b0365350631584eb8b321a02274c4e90a2a13aa69fc069189534f623f84e69a7719542e0859a9a7317042538cbe9a6f00cc0ac8cea9a6b0b0468f4d33870205f2698c01b002e2c52697c5d909860eaa696c7bd0e410b962f6805d07750b8e171830b05c933ee0158cfa9a571a0414486329a5308e40d980bd1a4f1d5c3f287309a4b13641dd4d238016001c0964d21800e04ba68fc5d100a206d268ec06307710ae60cf80fb056b0ae418182b49a37135c1da468b87de04d62db85fe826304d400781308d0b035407e46338d16164c342462f8c6616443174d198b8a06aa68bc2db059e07c2250c4a10a4d345603e80a69a2719543414d118caa17043414d0f823e0364686c2b705e1342e1b28369038d34261b182dc9a0f1dfc3ec4d058042085c0c94d038caa33ba680c0d5020533fe07c82b299fb01f40614cfb80fa02aa67cc0d500fa004a67bc6cb0d921bf2359c6550d0d1abe35785970d6533d62f781c6993b0d7464e4cf3818e080403e823099e30b0c40387758fd61dd2677c5e70dce1ab2676c22b046608040544ceb80fa02a2674c14f029202a2673c4810cc1339603e80c499c708040094ce1846a191a66fc05507553376142831e99b70c1c18c822899b317ac2cd4b97808e01245cb4cd78c921c6a66ac3c9198d334e66988690cd62192669c66d0cde22423a5c06f0e9633463f9871c8ed71f943b54ccf8bf206cc666c6490fa5332e3f88766998f1fec663806e999301bc3cb8cc78fe21c6a646c00f1919331635b8abe99870f4c1e3891c998307fc12d4cbf87ea00c41d14cbd8b361b3432d85268ff71d4c3cb81b50d2e0eaa3fbc3f30bfd1c3e3fb870f0f8215ca3f4c7fb0d761c4638887e899771fc43cb4cb98a261494221470d8e1a1e5265bc05900e932d612d86469967177c2ff4cad8d9a32b2658c5a3079a0e32657c64703fe0c7a656c6570a4d32ae0ff8083018502c606a80fe815b02b400480b09953150c1c98442994f051c1a8810f02d132960a38355017605aa651c6790ce6166a650c3310c2a1b5264fc7c70f921e1a64ec1ff04ee09823d8c4c70f621d12080c10100160412384c03b073d1c1e00287090e0d326e305841489bf137c2934c9580ce325264cc5750dca325e40087be8e6b1fac39a4c8b8b0613646454c9589c217b41de4c9386d61bba256c5a50325127e24f84ad0a4d324604182530185323e0b6812f191b00440624c8b87c213f2644c28d063d321e2a18446990b0a1416f4c7f82da31fc0614c838076040a640c4d9077931fe008812e98fb16140c24c7b81aa04ca377c6cb0ddd31e601e801298ef11fc2934c7587ba317a639c999132e149a638c5c5007a0e823c9c7bd0f2531be0b68c6d825a31ae00880c298d31fcc3a54c6782da0322632c6550d61318e14982f098c30f8c62fc5e30771317626c83e10775316e06b831e98a300e415681028ea305b4628424d8e1a1d42043c14f010d091e1268247063d3166617838e98af02140624c558be20972622c19b00251d06622874098a718d41304c51818a00440964c4f8c0a190a626c6cb038e17ac2f786ee989717c41dc4c4981b204b2623c0d50259311640187be988703dc07880129883150c25a4c3f986a15d261ec5f1077915062f881c688d715042358442987711fc25d4c398f221cb63f2872c8f4b200c3d247db8fca1f6a61bc7f30f1d1eb640187ac8f4f1c143e047138e261e9a3b1c7f90ec530d65fd87c08f631c443d747778f621f243bb4c338f261ef43a74c31866e306a617c78f0fe61f52616c14b029e0312615c66d065a1b4a3b8c7710fd61fea614c1ff04b9309e2f085fe984b07fc312819d0455308e2da86830b2e17fa610c5970b32190a3fec58f0b22190a1bbc3770ff9307e0448611183530762f386ac980b0cac6024c1b83fe08ba60cc6c90686189c36e4c038d82300a602c6c10a7a19b4369475f868e301239ccc0906e11c163fc873883fb1c143af81fc982f066419d82288edf1fe43b74c1588f6131a609c0df0cc612da608c0670771303e1428c0d83fe0cec18f4c0b828a14f40aa4c0997f61e0a603c0bb105d1c6638c87ad098d301614082c2980714f436947898b820e8a325c7490c931fc43a940cb8c92165432540c98192003406547178e2e1e223e6c7050f9a16323b2c7e10ec9300606a801297ff11fc25b4bfd833e07d25fdc7f90fed2fe63c08bf790061d025fac8090e8f1f243a34801900620025f9c089045d1cf619d822a8e2b2004401878086ef1c5439e437586ee0bcc1ba4579881e11022bbc5790a0215da5f8c34706e9) (q (ReplayFast.packedGroup 6 0xa8c14d8585030a05bc18f8d6f043609f26dec1d116c936ae5a98afb16fa01245b881350b9e15f425f83ab0f361ef43eb875b020a2dac6b28b65036a0aec09c8b4907020bc41548b8d0b4217e26b2c10503a22daa2bec57d171e04d42fa86b7171a161427e84f9094e100a2becb7d16e215f416786af0dce2dc46d08b8b08b635922bec57d16a5367e2f38d7e9b231b9c3554d6f9a6201ba6a9c06505b633d23dcc15901f91ebe3d787eb0f7134961ed83b89a0f17446b04cc98956355262cc5a30b9617e2082c10517091f9e35b8b8e8e5f19542e08d908afb2bec09a85f502722d246a88403095235521bec6050dce190a0aec6070a4d041613381350bea07cc0828b5300ca05742f88c8082bb099c09a85f503f204145a981f300ca2bec4f989f116fa173c1e580490afa100c0ae84bf09e20eac3cb87f10e3633245a480d5007602c4009806f1a6205840408d4482bb0124165806513e627c409981310022002c06a80d902ca2d24664871b02de05b43f88b2d0e5e116c5c585eb038e08d412a80bd063e01e41be8b1505e2057460680a68afb012409a83cb0b9e0b2c0328c59097e0eac3cb87f10e3633245a480d5009227cc4f8857d1a8a1f9c00a8d310102004a664c049026a0f2c64cc01900dd3166441886f0d2e2e1e6a98b8e820b099c09a85f503e62bec022810500d217c41dc83bf07b62ddc2d18b8709ae2e3c2e685f918230074390c7d70f7a1c840374b8780d230f227dc135091a12a427d8b770bf2007462c410595f604e45a4804504ce04d42fa81f916fa173c1e58b87080612a46aa84bf09e60eac3cb87f10e3600ec254806f1a62056408282ef030d2e1e09a8b7d0796173c6a884bf07561e6c3de87d7170e005400e8b7709520e8c2ce85f8970f04d45be85cf079612fc66483aa8fcf04d42e783cb1aa212fc1d587990fe61e3c6b78d628ca31c8c68385f885b3341c3914135970e04d42f182d9077e19446db8afa8ca32e1c09a85e305b20efc608865119320b046d58b8e8f9f1c8413787bd0ed91a6e0338d248ca30b645c38b7103d22dac6de85b3171216d45c6859d1932011c09a85e3077e367c0318b2d047206bc3aa875d0fe61dfc3e787e71b562e3c2ed86510b1a180c5c583b5097e1a6c36f87fc893b12742934dbf8bc636d2608cc1116a536f616c83bf170e04d46ddc5e30bfd36ae6d58b849b73019c27083ba9b572e1c09a85e31b560b6264ccb87026a178c16c83bf19322d926dbc05d077136d61df83b89b570efc68d4d9f826a0b641df8c5f170d326603483b898db155464c4135970e04d46d58afa8fcb05940a8849b86de05f209ac49b16fa0b645c383c5170a2ddc6b38b49026a177c5c5813916a6017c22d8b2c826b04d45be4731877e17fa24dcb7d16e22e14398849a8ea71fc4397473183d22e1a24dcb8703da126a31cc2150b5210846cf449b95f62e1c16c83c516ee359c5a487530bca2d945b5813916a6172402485df171608ec0d987570fca1cc42db83bf093600dc58a863902ca05b45968079017918e616c83bf16d62bec1e28b77170e16dc3a985e516ca359c5a4813916a6126c005859513e627c409784cf1ac60024251839b082a18e23a9cafb026b2e1c16c83bf078a04d45bb449b8bba01244f989f107420e8c2a1849b0c7210c42178b15171208543a98b2d047235843b3cccb04dd1d4e0b68c6d0ea61fc43b380851b5b033411a826e8c73351431c852698db17746ba81b3057608d46364d81969204e45a94d678b6e359a6b5c16d025d35a66d68b489acf12a46b34d638b0a13fa3bcc8030ef20bfa16ccb8705b235a45b88063165a017457d806716a601a45b28041170a358c1f385e31ad61c843de875b1ac2176c68d8b8e9afb178c6be4d69970e2dc40f68d689ae313ec65f8b769ad32e1c16c8b7d1ae22d942ee8afb16e235a46b1805f165a01046c08d609ad32bec5a98b851ad235c45be8b65008201bc2ee87230e421dfc3de879d0eb636ce1d581151ae936c62d98d869adf13ec6b74daf8b32191a6d6c02d00e912f636c8628897312e428684bc85b30b6457d8b871b5707b45b84da98a3a145c2714da7836609c4665cccb0ea5369601580749b0b00dc6c244fb895212ac27d8b769b470bbc0be4da189b60b3c0984d9f8c0618626cec1590151366e25f86ae9a4b178c692457d8afa129427f4d2587ce34926ccc16d0189365e1608d2f1aea352e6a5879a9b2b05b46724d898b6600dc1ee8d85887e0e826bec5b71b09331e11a80c68c7315ec27e45a782b200cc05442d9970e0b6431c44fb8b5a2e3216ccd7d09f50b4e16982d9063d13ee2c48b7d0092169c5be8b85009213ec6b4806f1ae22d946638b6b03d22dc2663c5890e421ef43ad81b3046a362227dcb890b522ddc63a84fb16f9169e2f285e116ca2e3c5c28d69198d13ee5c485a916ee169c5c68589170a01246b483f3094e01bc391877f0f3a0eac25f84fa9b271fcc3e7858c9b2312c415486869b1f01f40634d8d8066056403f821b014d362e1c381848c732e1c6be86389b1308ec6bf8b8a9b0f18143164d8587ba17fa6c1c01d071d35fe30286469abf0aec09946398c722e1a327c20b0c5918e65be8b7103ae2d946bf85dd0092360c0d9823500de1c74391871b0fe61dfc3f887cf0f3a1fec5c785e11abe1664327858d0c72) (ReplayFast.packedGroup 6 0x3cc06e42c980462daa0f5c1eb059207b459342c983d60b2408e43b78b5a0e3a164c44f03da1fcc5b741eb97062c8c60c81f103d62c7440183b716561eec59a8b1d110621bc08882c9165e20bc27e857b02e530ae08a83aa98332e0c60c4c2589520e8a60cc1e7164d2e0e1db8803023a30642278b8116c62da42e88b870c921f4c5be85f916ea16845c18d3916fd1f9e03c87e698330edc08e81e71807113c5b74bc18b461242437c883022a21ba401cd51023a2dcc1db81ed10052dc614380dc968f16241c6401f819e007c03c8706962712c43c443b780ba0eda3f9c05d0fe52c3e2b5817293df1044043486193da27bc29343c1883a0e320f5c059196e002c09982bb025e05941e087f3005604740f581d903da21842278b2690c32cac5898b6916c601e4026823916e10f0665b802b0062005402c811d07822f044308b3116562c3c59485cf171e2daa430cbc1023a016465b80310056002c09983c1005a113c00a8b8116262dd45a38079083a2dac3c8872d0126039c43082eb16dd2f0602c83b6971f30bc5be4b8d999a2df21e0c3b707822e041e68b74971702042188c9a97132fdc0b44b87809a341a5c2c5d103652df62d185f8877717a41dd4b7b9a962cb25bbc5b30bfd2dc605e8d27035d1e5e32a879696d7107465843c1878e0f045bd4b658b7a0e8258acc210f2d200e5bf83c717211fe615d81308fef17c41dd47f38bc60eea3f8c0d51a1d1fae2ed8cd48fcf013469447e380661f9a248c5d109211f8602f8c6e8fa3017c63f475180be1d423e4c06516291f1e0218d068f7b011c6b047bb80aa365a3dbc6b717811ed63608ca082d716dc3fb4155828a05520a3c14702d51b5e36086d682af05140ab4153828a054a0b4c14702d1059e0a381668dc71b0c37146e18d861b823d5c27518491e2e3608c2a8da71b0436946d58d821b52372c6c30dc91cfe3c5873e8f471f243e3477f8f921eaa391c77f0e451c2e3de870a8f371ef43cd47038fc21c0a3d0c7e10f451e7e3f0879e8ca71fac32947278ff21c9a392c7f90e491df63fc87a08ef7200c3bd477390061dca395c7f30e5500163f880048ca71f8c329458d8fa21632284c7bb0a111dee3da85088e4f1edc28442ff8efa0bfa392c77b05fd01ee392807a8e071c9c03d40058e060012385c70b00092d4e36c85bb1a810ed62f483b4965b01546ba49f38d9a339a4f8c5ab1a0915862b08ca48ff7019c62e47df80c2324206ec14d01b91986366866082c705240b1460f8d9e183a0b9c14b02e51b7636486dc8f530ccc60147598bda36e22a0c0690a811cce2a48c18895f013c02a8b22860310dc1d0423386260c3416f411d84662df4180805516ca013c59684af023a01643998751025206dc0644733895e08cc5be8301009e2cb43d4811c846712bc08e8b8507d213ea08ec11d16e108b611683050465047625781d5023904d61ef83b8823b2d4c5b28b71170a12bc028830100ba04d41f482e5171e0b0468f87590fbe1ccc3fd8d69019e04740b2838518f91fee25783e900ba12fc1db47e782b203f400880a68f1f17a41dc42e587d2135c1724301895e04d45be83010f1e0efc1e18b8516ee34e45c686b7170d1e3e5c28b710f1e2dac0f384ae8f1f2e2c09a8b7d0b9e1e3c5c78ccf16ca1fec3f887d30bf11e3e5c58b71060204d45be85cf095e075426d82cf16ca1abc2488d72860304d45be84af13e227cc5b88b850f1e0efc1e18b77006234e45c686b7171e16141c284fd09a601d40c2805702e60c2c1808d0c8f1f2dc425787e716a62e145c58b710f1e323c5b249f393e62dac25781e716e127ce5be813513e60efc1e18b89170927ce5a98ccf16ca1e3c4f98b848f1f1e3c5be4ccf991e2dc2664c5bd1b09303e1b18c0e962b035458a4cad8526040a647c1d5095d2e2e25781350b42168c5c68d3916ed2e265bb84a91ac51e3e09a85cf09222e2c6a4878f0ebb1dfc3ae4b498dce1aba58ac2db02652bee0168cb693e712bc09a859d0b4635c23f3c1e716d51ebe00480c68f2f179c6c8478f826a173c3ec85f8892308ec667448f804e1f543e987f30fe21e3c3cb838d071e0eac248848f0ab2102c28487af098d1ea602c8c8e8e1b10241dc457d8106031a257cafb026a04141e88b77170a0f2c5be83bf095e12a401d83a30b1e17045c683b509ae1f9a257cafb026a04145c283cb16fa0efc25784fb89b23542257cd8115f512862f68d1a87071fe43d44105820a2e12151c5ef059a319206dccad0a4e036c245421b895e1282082c13515f60a8c10d84d7171e13645a98b71020a2dac35b8b8d03a22d9469a87550fe61e3c09c8b490b0a12ac15484ff0c6604041ed86d902b22ddc5c48b151a62168c210838c854704145b58afb16e20a8c0238dbc8547086c1518b5300ce2dc40828b6b15f604d41c18b8f0b9a1adc5c681d116ca33245a484fb003217a45c58585191e13f427c8b2d07b612341218b770366168c3ae870d071d13ee1518b530436019c1de438384360a8c5a9806716e204145b585ed1b420b3c6328c7b02660e0c1788d0f0b0a0cf40c342a385462d9457d8139169204d42e884fb1aa90a8e6b28b7084372bec5be804916e204d42e7857d097e0eac3cb87f10e361e6c3de875b020a2dac4f989f11b56136c5c786b7171a0e0c0e88b65036a06cc15d823505e2))) (q (q (ReplayFast.packedGroup 6 0x128e2d1842688df01f40128b0d17da11bc00e801917a62d446ce8437089a2f9a237c4a317a630f45f3846f17d130f62268bec88df0fb42c1843708dd128e5f680ab17d6172c2d184a3186e30f2251c07d01562fac2d1838d082e36745a880ab17d6168c0128b0d00922fb42e58ae715d6123e09c848f0bf1114e02f8d98815734ec0128b0d199a2f6c22983bf01560f141e48be917a62f9c6b38b51004a2c3409c8b6102da160c27f817f030a128c19c816288a72fb46668bdb0baa0094586804919ce2ec42298bd30b6e300c5cf823b089a06cc5f3875b07de34b418087a180de005c58c445780762c4a180c0370601114e5f68ccd17b617540128b0d0092339c5d88ae715d60074037845308ae113438e871b186e31a43248cbb1a860eac5cf81cf172616c463f8427871e0e34299847b084e1e842844ccd804a2c346668d0b808e3062666cccd1a7632845f38063004a2c3468a8d0b003a31d45e94d15804a2c341e78d549a17339c5d88bed1a7632845f38063004a2c34037871d0e361c7c61b86490ed6350c5cf8d15163201f40198d0b002603545b04d1598be0f745e98d07039e2e4a685c10717da339c5d88d43173e34ec03185e300fa00cc68a81c700260a2c0eb82e11a1603326a1c5d71a8534560198ce7176234ec11a826f0416056468a4d3b99ce2ec45f68025161a2d0c5e38d3b0c9234a40eb8b9e9a772f1c6a08025161a339c5d8804317da1c6c394874900de352458c80791a762d4463e845b17b534ee6a48b19077e00945868d5f17a60f3c5f38be90b0613fc2558bef0b5a31fc69d4d5f9a8216dc01d81e307422e4c20b8211012935266a080ab17b631f45a881e3172635246aacbd31aa3359c5f44d4981562f6c63e8b510b6206540c9829304161f8a6a0c025161a006c69dc1e3172534a62eb87bc9a4f16d42ff4d1b80ce317a687c4171a1b16c41c64ca18bc63282656c5d7002e32b2683c5b107813416207860e99f70a1417040ab804a2c3405583c5006e2f4a673c1e9178d33560b68b60999f05b402f8ce4999b31f45a84cc78bae011c656c243194b01bc66b81b280ef01dc5b04ca187c6347263ec025161a04e45b0869b17d12e3e012813916192dd609c8b6096df00945868139178e0a945a843b587ba0e82055c025161a0efc1e483c5171d01de09c8b50804b2fa403b802517b601741f48da4804b2f1c01285cf015500965e38025015707b45f5402580ee00ac5f48bc716de2ec463e83b5001a016c02b8b9f16862e1c3aa864918d21f4c5b18be707f207845c98b7507862f4c21b839f015612a41058b51004a12b25bacbe916de2ec463e83b500b62e7c02b8b43170e19243e98b6317ce0fe43ad879b00820eac25f8c8e876b01dc015807518fa01dc5f483f907ea2f9c5e98b6316ea1f4c5cf864900aa113c0d98b43046a363a03bcbc717d22dbc5d88b19076a2d840f081ed03aa2e4c5f58b9f042200842e88051095a1d243248d611686015c65083bf07d201dc5ed4ca1978e07545cf8b6f17620ed45b0805103da2fac2e881e117262c640108211095a1d243248d611686015c0d9823519231ebc03a4b63878e17e21dacb19178e2fa45b78bb103c207b40ea8b9317d62e7c2d282110ba231fc3a4874d18d219243b587d5170e2d0c5b18be70bf209bc1df83c704762f6c5f684d907692d8e5f483f916c6322c5ed4c8f8b0613f25bac3cd094a2dd458c4c7f804208440c94b6380aa01645b78bb100ea002400a802f00562e4c58c821103262d8c3a44c7d97d2168c2d08bd31a722fba637c58108e92dd62e7844f16862dd40e68b9298bb31a461ec7d50bf130e63ca824d032930be02a85dd1a8530665cf8c0383ae2f1a5c8c43717cd2e3e5f38bd30b6e0c025c6c02f00e92e0e2d8819318660e3a441c109000920be4418111105d2e060ca8b9296f3160423b4b75805216942fc87d5186e31a41c68193082e082c67d4b7384a2363a5b7c1e7178d143e014838f032a1234656444b8ba22e0a222c4450a1e112a5b5c6e716292da63248b67165a00446af40778bba01543248cbb16ce2cb41d58077023200125b3c5dd00aa2d8e3248cc703652cd612c8b298bd6071a252cb8f05911276252849c90070a4c08041eb9652200c0f54b299652113c08e42218442182459247278ae61c9c3e04b2983d607545944b33851a27ca594cb2916dd2cc6103859a965712c41d24b2983d6016c61e4b278c1a2c9603f8208964715b40c24b1d8b5201e40118215012a30e41c64b1b8966040a4bbc41b196125ce1b3831e8fe715b40bf44af8bd20ef20f5c1eb095e0fac0f68b6b164d12be0f5811d095e2cc42278b8107d22e42257c7f303d60efc2578b6316462c9402885d112e62cac3dd8b35165e0fd459485a316fa12443e98b330c922dcc68f497387d22cba257c7f303d601c41df8b6716c625dc4b98b1d16462cac2e884af165e0fd459485a316fa1f4c3248cbb165a0eac15d869718f6123c58d4b63823a07ac3f98b6716d2113c5b14b69877e04742e8844f16d22dfc5c383f50c922dd43e98b7c96cf0efc1f483df16ce2cbc2e88b6d16f22e0e5c68b8696e70aec5a447f383ce1fcc5934b6b980604723f9c1e7023a1fcc601486f8c0a34ea3f9c1e703d60fa45b941eb83d61fcc401c1d5164d1fce08e81eb00b61fdc0ea8c028af7) (ReplayFast.packedGroup 6 0x6c0c4870904ce35cc0fc81f30e9e2cd469682cb00de01145b04709800217a405c80631b6a0094586801b17621c243a78d2d178e07445cf8713808e01ba384cbb11aca14ce5f58025161a006c256820b000202e45d88251031206b40fa838104f909162e88047170a06d4140834f048a1d9417f450980c61e3a21bc4d916e90ede24983b682c330dc023801d0b461c1c1c7838d081a14cc22f87130a11034e2e283ed060102e65e38437004a2c345a1804301a62f4c00e806f0e3619240b08b9f0e1235840da8bb105762c4c5f585a301720e0417840b9978e10dc0128b0d1686010c0698bd3003a01bc38e8c6901720a4c1528b80962705845cf8025161a2d0c021843701a62f4c00e806f0e3619243848d610ec3339c5d84709978e10dc0128b0d1686010c0698bd3003a01bc38e8c69186e02e40b08b9f0b1217441c78beb091a078c5c98195052604040f48bb118fe056458c4437804a2c340698bd317d20f3c5f383bf18dd090608b870681a702e40b08b9f004a2c345a1804315ce2bac0698b1917d2359c2548beb086e2e4c00d823f00de0efc1e98b910e1108fe2d2801b0ba2010c38e871b18d2192425681950f8e2e140da8281065208fc12087790ec2086221bc0b900762fa425480d316322d0c2e28d71184a10dc601439f83560e94052810081a72fa40698beb017200ec63e8b1317de16840b08b9f0ba200945868b4300f2010c00084a907460e7c2c785910b8a105c5c98d510eaa338667081b29aa3009458680170e5631a4049819502a2200a63ecb4317d20fb41ed8c0397ce113c5ed47778b2e36ba069cd5101732f1c5a88be9004a2c3409c80b881a317146aa40b99686300c5f58025161a00640218161173e31f4037871b0c922e142e881b5048202e45ed80010bd22d840338c8081730064021806f0e3632ec38e83ab08b202e438380cf01a603441618777098d31f60128b0d00020f4c1e58be717b617a43fd8b7498070094586801902c22e7c5a180430002177c63e8bdb0bba07a45d88d610eb634b403783c9078a2f9c3458bd282c305846018bea8a1f2f4c2d8850e999b0c7c647c6590521058600085eb191e2f6c034816107720f845f44161804a2c346668bd3003a00042f58c8f17b601a46da85a31686010c037871d186e0e3420b838f091a31a42fa8aed15d22f9c20e8b19077a0ee464d840900ee13645b081391ade05845a84d6f804a2c3409c8b51178e04040e582931701333600085eb191e2f6c0348ccc984b0f6c6124c8f804a2c345f48d8117a635bc0128b0d0796173c5a1804300de1c6c65d83ab097e113c5f383ed191d36065f485cf004a2c341e58b43008600742d1806f0e3a1c6c2278c3719762f9c1c783ab091a12fc6bac58109f135be00d8d6e9ae7169463f4d718b8a00f41d24d6f9a2a2e4a64dc081193535a6392878306e133563b5826e97db173c1e5801b0f43169421944298c1a0822055c5990b221a1a000cbed01562fac0008b1908521e845c98c5d176233546b2cb9f1ac707445e34c5d8b4a172c62e8c7e99ab00945868047004a2c345f680ab17d6000458c84290f4233545c94d5b802e3526021806e8f4335245b08025161a2fb468a8b9f008e10a40008b19195a2d0c3d0871b0c9202ac5f58b85046a319a3d0cd4916c2009458687a1008e010c5cf8d5b1685357e26c83db0fed356e5e382cb0ea11e862148025161a00043d04d498852009458680011632005c022806f178e35245c98025161a2fb4022871b0c92076c0e58bb11a862e7a6aac03d074535260128b0d008a10a40008b1917da02ac5f58cd58b4a134227bc01700dd134600b85cb086719440374429886610a45b0443381562fac0128b0d07a62f9c1e58cd517b510a61df80ab17d6009458683d317ce0f2c5ed8be907a22f4c5768ae902722d4425485830e1213dc214843300ef13442658526800302ac5f58025161a00041df83d307960f445f38bdb17d22f4c01b8437187a0e7c2c784a90ff601da1bcc417071900060558beb06f22e4c2d28bed0b96352432880009a9300945868041008a010c5b08d95168500060008d3b804a01bc5864cd599162fa2237c03302b2356c342848d052630e41c743798002009458683791686010c0378379168611bc5ed8bed01562fac2e58d2d0fae2df42fc8bd30b3a30f42288be686f30de45a8846f17b6018c5b7cce50fc70094586813919a90de60128b0d006a11bc5ed83791686018c03e801301aa2d84022800100de1c6c32480ab17d6031c11a8b851a490de601a80010fc60de45d847e3804a2c340218bed01562fac2e5823d00de1c7c696876b0fae09bc5be85f904162f4c2d08d19055a2fba1bccaed15d2088c0ac8d8d0fc60aac14e8b6f063e2d841bc816f02f934965cf8d1583962f1a000c46f17b60094586801d17a6006c5c985c5187a2f9c5f68451168601f403180c7046a00040128b0d00322d4400e8bd300362e4c2378bdb0b8a30f45f38bed08a22d0c03e806318f2035c0638ce506d202ac5f580150b962bb457485f90b422fbc25882ad0c6606ac1a1821d063d00060128b0d003a2f4c00080ab17d61f4c3248b85173e17c4666cd2517d130f61ec8300891f0a9407e446f804a2c340248bed01562fac2e58ae715d611bc01b803317a62d442d1848e88df2fb4237845b1685)) (q (ReplayFast.packedGroup 6 0x11243ee8a8512c626f42108215114a067c07388c48fbb144c292814f029a31e42248d8d060e0c641178039005e053c0a68c79002a067c6e082150fba245c6e28a051b8f08ec2eb8047199709bc66581b29b8b053c0a68c791b87072c52747dd842a052421085a90c72230c45288c50fba08ec3c9838d072203b44d28903039e0f444db4dc1807200bc47f893f029e052c4ac80cd127a116c22889510272255464589429b0b37046c289609b83084410a89f89b7b36f411e8239143936f6292851b0a2614844bc823b18e536e60a7814b019936de066897c9b5f281411c89829b03113c6c04dab86320c3c65a4da199ae01ba6cec34b06e1365e6cb841f0836253a6cbc955084229d26cac6471b2730b412d4d918396298a6c7c1d7129936360a6814f0025361610989449b0330b449e4d6f8222059a6b5c08f02ad35962de85bb0965358e3ba87849aab1b3c30585269aa314c43b84d4d8242049c0094d4789d213b423f84fe9a8311fc27884b49a7706fc0f94d25840a098268ac6750cf6166a685c555057e325c2b94ce78b2e163c34342bf86a60afa63ec7410aed31ae0b1845708890e8e2e084570746314e0508162987f051c612c7410ae52f5e1af836d0dfd2f3e23a844496172f3c58583c517ad098e64d852684330c8c134821884bf098c186825e8f6b14b461f87b4843307ec10c4c19836e0b8a586c23304b9132637184c91619300e13081d104c93006297878a97df121c06e4beb86b2158c3724aed81be2bb25f4c5971a8d196e32d848a97cf0b2c0328c4697b7197429947e98fd21ea25e9c0b318a52f1e2e185bf0db90afe2aa82be8a7314e43da46938ab61a4a5d8c34d0dc5143e3ff850e865b0cb433886d2973f066414382ae972706641574b918bca17fa5c7c19903dd2e2e14282b29703145c2234b738b7a0e8a5b7c1bd05b90bfe2b182fe8847102c2114761865a1d843694b6990021b923f7c7170fdd2d965fd86d28d271a4c3714b61866614f430886d496a31b641154b4383320ac258cc47f09c92c3633786ba91531e2c4544aed8cc60aca22fc40b08bd2bae03080128adf1e8c2b74ae786b21b8c5fa8146900f18f4372477181ce05523b0c771052d1c0e5fd878a8ccf0c4c11546538a6a19ac369450f8cd61ea2264c711100d10de1ae8260881b0ea4264439f8d321b8a1bfc11505850bfe1a982bf8d2a1b8a15ec5ed1b6d09f620a8526841f08a4106c2030c5105c601d8b648173041c34682e080f706dc12d40258b6231fa000c001017209f403d850917b600942ee8c18804b2dcc5a184370ca6000405c807b0a122f6c1bf827d016600945868ae715d605c45b08b7517622d9c5e381d7173e01bc38e871b18d2192465d8193165a0eac107820d057e0af408c82ff0e0e1034381417184fa1d8400080b900f614245ed8b690e3619241cf871d18d230dc5b78b5101aa017c5b98b43086e194c1bf827d004a2c345768ae916ce2c6403e8033019a05c428780330b6e2e2c3334b699686194c5b44b7599ce09f25b7c4370ca602e41bf827d004a2c345a18bc703d22ec45c78b6100be2dcc5b38b6f16312dce03d800104fa177c2ce85fe9687000405c807b0a122f6c0128b0d07922fa46378be6886f10dc13e46ed80be3002333c21b0745194e13e8d41178d01ee13e807b07e62fa21cfc37f0172000411a8259173e08de2ee81b280f709f43b08025161a2f4c00e827d077e0dfc00085df017202cc5738aeb0dda2f6c1cf806100be2e7c5b085dd16e61c7438d8c3718d2192465d8b2d03660eac5e38119057a08d411b84c117d2078c383864707ee2e4c206860117ce16c46c98d07071e0654333865300f50e7e5e986ed17b60094586801d077e0dfc05c839f172616c45b38b1900fa2dcc38d80b9168600025b9c3bf16d30dfc69d4b678e9631fa5a1cb67018e09645cf439f873e09f23b2c235057612fc3b246ed84fa0f9c5f4443797260e7e0f18bc686ff09f40128d0b161909f60128b0d04fa2e4c1bf80471a490dfe1cf8bdb06fe2d4400085e90172018c0128b0d077a10dc5f4437f978e09f45c98beb073e2f6c0e582a5173e174437687d30c920dfa376cbeb04fa2e4c0e58b9f0ba20e7c5ed8beb000217a405c80631b6a14245be8bd307b62fa21bfcb85036a08d415d82f1000217a45768ae90196191c37685990c1a0dfc18f853381ae0a421cfc025161a14cc00a801d17a600645a88017163209f45c985c5178e0a941cf84a917d114ce0128b0d17d60f2c2e78d3b0e36192465d853307551f8e0308b348ecb05b402f8c6b026d1c2602f8d6a8a6712fc13e8b930a661d945b08d1501722e7c59682bb026231ec3844765822a2f1c59681cb173d14ce05c806100be2e7c5b08381822a2cb213ec0b9004a0624299806103ea09f40f942458b4a006c38e871b18d219242568195170a0ca40fd824484fb000405c825100be2d840128b0d02722d445f483811a9a161413e81870e020d040ad86dc8e131f8c5a84533804a2c345f5870917b60f2c2e7804901721d9458c8b1316862e7c29987490c9232ec59683ab097e04545b48b6096870094586804907962c4c6b18bb09627006c3a58d728ecb00940c480b90eca0002384c1890172000401280630e122c643b2c07d16e607cc12c80c68e132fac00085e90172018c6da8025161a) (ReplayFast.packedGroup 6 0x3841c485a90842112445288bb0b0630b446689010aae14c42b88079163a1efc04a83bf0e521cb43c7879112360e446cb800508fa11543bd40e1860e0c641178d8d016a16ac4e28651042a00546c78917007627c41f6878f1236365c616890100f203826cbc14f009e014c4808d99120903860708902938b19442928513006211244e28c3f8292052c45149c5806208546cb88429147160c0bf4651802a23fc018802f129e36144a2865112ba07b44a646518b5212b43a78c690f261f544bb895512b20fe43c789510786173c2fc45ab816a363432889c512a2228c4ae85ab0bd200540a6814f18f230fc2f483b907c2256261fc94f07a2167c4aa8977186e1f542fc85cd077a256426b896a914702d432889c512a217a41dc83e712b116ae3288d8d002a05240a58d85128a16ac451874d0ed6126c13949c58ca202d46c68015185a24f463f895d0bbe27141e2894f02d625624e2c01518fe2574024806f0e3a1c6c6348649138a073c4a385dd1ac127164a285ab114736140c989448ca302d46c68015060e0c6411788a3187e27143288c7f1b8730b44c84c7f8092167c1e585cf086519460248215002a01e43288c7f14fa00f401d89f7136e27c4070c7490e9a001439680e1012131fe1e28b1c8ca3167c1e585cf0ca2356a4e2c01518fe085454c8dc30eaa1da41378235138a00ec4d88db9130a2e1c50481390bd6071c4e88dcb8596294a4e2c5250a2611244e28a709b87167c292814d0a36144c290814f186e31a44f8886118f229c421083d1071931fe29285130bd20ee41df83d9089231fc6168215138a260a63fc043163a29f463f8239170a335c6ad4c7f808629f4502859f16ce370c4f54c3f914608546c68307063208bc2928513088e375c20f8d97155e00f408e8d730e921d343b5826f046a36e44c480431bc12aee1df83d30a122a62451c215016a363400a8307063208bc29281490a260c5461f81890b5631fc3a48dcb1bba111c6ed804916ce0f141e48a75157600ec15b89b3052a228c462808d01c200126edc5250a26111c2d58c7f0e9a1cb43a48215002a0c1c18c822f1bbe0efc6ed8de1802a0524421880f083e365c046803b000a03844d94ddb8006010c04a841f1bb5377e2d58c7f0e9e34b43a6872d042a2d9c6ad8003012a107c6cb898915220f742844ddd987e16ac63f874f1a5a02d46c68015029e052c6308ddd16ce356c02480471b9b26146e68a089bbb372c2ef83bf1bba0f146ef868b14f1377e28985df0a4a05ac2248b789bbb144c18386dd0b5631fc3a78793042a005418c822f154a2a54292851302d6112453884210722234633588d09b9716ac63f874d0e5a177c10a80151b9602540018b67077e349a6ebc215060e0c641178dd69ba72a541e48aaa9b9716ac00a841f1b96374c1df83ef07ba2d9c0248a909bb726242848a909ba7177c6934dcb884216ac2ef8d971a4e0efc1f18b67009229c261fc0b5042a36341838319045e14940a68513029e30fc6e58c790072067c0f184491ba623144d58dd98292039c4524dd38842293a6e5c215002a0c1c18c822f0a2627940238dcb0dba27f46e985df00da14942898dd71bb21a2c2244dd991a21a2c336866b007e231407d88ca9baf14942898447119d372e10a85b51ba6372c2ef868b0bfe27ac1df85a91bab0e34668ccd100dd374e2ef8421083e27ac345811c9ba3124c4654dcf829e052c6e6c259019911b62c3846c987f073c61f4b1d88422c726e5c307063208bc2928513088e04746e3c41f1085363e6c7803d006224226c7c917005e27aa4e2c421108502d618c830f016a1f7661682608c33273c52786038596348a136c03b1346060e0a6814b027227a44e282cb025902d66c68307063208bc3ee8d85016a09b40c189090c06371c4f246038fba09b40c18909060e0c641178d8d016a361400a8603038e186461fc1d713d1230e2ab8c3e8c330054484860303f227dc16589c5008a186403783d1027227ac01d89a28c33172c2cf85250a36144c290871f1a5a1dac3eb8dc10bf225d41df83cb1a3a2182301c5c90be217944f689f70092167c1e584328307230c1838319045e36343ee80b50c0636142d589f10e9a1f6c30c841f0ed63704139814f0296060c066898883070dbc0a4814b0b0e060a461c26d060e0c641178d8d0fba02d46c28015128a23fc2d581930e9219244618947008e350a461c9450b5600540c98c690faa230c6c7895c9187172c2fc83d10796253c4a889590076357c31cc93f0272250a136c307063208bc6c687dd016a361431c89450b5600540a4814b03261d343b58db9127a08f424d826c8c73144c2928d8d006211241838319045e1f7405a8d85029e052c46189f10e9a1f6c3b586391b82030c4c14dc1847a09ba461c031029e052c4f58421118608f40618974816b36144fd85ab12c60054292851313e21d343a7872d0f263704018803b126226f46e58447156e107c05a4dcb829a05240a5813914ce2b244ee8583025a37261768180816b149428d85130a42053c0a588c31176025405a8dc5819a31ca6e0c963002a14940a485130296112454284211186229445d838d07223704498802d01d226f26e0c5250a36144c29083c5079e0f4404a8aa1156e2b5405a8ca118e51f766c68307063208bc292814d0292144c0a78c790072)))) (q (q (q (ReplayFast.packedGroup 6 0x129225ec605029e052c466891b0b9e366449c84bd1b8e0334480804f1b6d371e6db8055009e242c12c89009b6f05340a58d2f075624143ccc4bf025d12f601185a30f3230dc634838d1ae61adc20b8909126a16fc25e4d998bce0df26cbc5c90b9a173c49c891b1b1f135c1de48c991fe038404a8319029a0c1c0a78c79045224241088c5d1262181446442a389ae0a8a464c5bd029a053c31688c9072e004a4e2c0950b7e18140a68513062a14840a78405002617a401c859b06fa12d44e286609b0b30b44c14d3b886a361a650c96b13fe2c4c62e804700862bcc5128dcf133d2f9e5f385eb0bce28925f3caf30bde28725bbc04907552c76533837d14d9291e3028cd8842f161c0bf4197945a28d409bc5bd119503860708a3d1b1a085c51c809506320c1c09b8a47121e0f441e983cb145a28d4518803d007610d411489a9032e16543164a47806228b41e68c3f1469200e0a6814b09b204ba09bc0e1147a363445280151472252c29281490a2604dc018802f005a30fc51689e7135228d422182c9083a1e54126819501ce01cc457413781c228f46c688a5042e005451c8095121e04dc0378803145122962d185a5145a00f44f348038e3a31a461b8015163a292c4528b77145a200c01c89a9076e291c32a82a70d0d200e00a814913ce200c01f4b77802a00f401d89e71352065414982950d66291a452cc69186e0054246838f145a00f44f388a503292c7638e8c37002a1adc52389c5091a129c1c78a2c938b1b6418c830716a618cc0d28228826f05340a58049008e01145188a011396136409b82cb1451085e6c680151472038451e894b012a052c2ce858f0b7a16fc2dd8a2d138a243c01f83d1163a12341c787950e4628a40378047008a085a58eca3d121e0f444f38149163a1d3c401c80303292c7669687931a0e28d40378049008a28c43fd89ca938b291c4f38a2d060e144c18a8521005a26a425d82b709260a5443248d18b7a0fb4465c4350741229625484a713520a54523462f8b0a0e140c040e1829a053c07080128843110c31640e181c228e210bc9cb17ce28020f6c6d90c5d03860708a2d12960c6418782170bbe17942f18a4314020974518842103da243a210c055029e052c1e28cad1b6d085e0708a2d002a02544a58319060e085c0168039121e08a44f3842114862294462c41f146922961e7844d1a0e28c43ca869b0e46272c2d5c04500dd10862d985250a2618145bb862d07ee110a10bc0e1012a16cc10b860516ee0fdc1fe8cb9007e0e460cd862c842f26a404a8a43042e00bc487841f146a11341c88a30883f16cc1fb85fe842f038404a85b3007e0ff42ff41ed83da28a2070c0950b6628e41f985ff06320c3c0a7814b0bbe17942f18a4304ba28c422d8db6816b05340a5812e812b363405a8a41129603845168a39007a279c10b803b135200c4487801513e21d343a7872d1a5a108451e85ab146a107c1e98095000601ba2d5ca3d13ce27c43a78d2d121e16ac0cb8a3100920f2c03741978ff6065a2d5c90f029a052c09c8d3b025a272a210c03d13ce29044a589f10e92192401d89a90062243c0a5839102d628c42f28a01165a04e415d8d2313950e4634d81978272272a070c0b5129629046c685a90842038410b89e7147200bc4878015032e0e343c68649007226a4017890f029a052c09c89cb1452348c09781cb057613645008b2d1461065e1df83d1078a0e4451e40e18a2614941c48449016a252c52084211b1a0c1c18c822f01c200e4514819713520a9c6ec88c4832f26a41c485130a42291c25d8dd081c3144c2928389089202d44a58a41084216a46c68015060e0c6411789e701c200fc514819701f60aa446586dd11a2291a1c8cc5f1461065e21085a90292040424683910f2a09344f840e193ce05244528015005a26a40738149032e1d3c3c989c5072102d605a80e10b5522ee20e88428b5722ec2d58ae3987e2b122d5ca9d089e2aca070c0b5060e0c641178d8d01c22a042d5892f005e3614289852508922584571878f07ca210c20e8ab295c702d46c685ab125e00bc4fc8d8501c22a044b08adf004a1d343b58dc1117730b44ca45ab985a02d46c680e1150200544b085ab15a20f442d189950086356c38e871b1a5a2b1461b864919761f5c164838f170e2acc2468a1918b22b7c45d8581119a2a741d584bf09f123361f0878e917717342e78ae9153a135c1f087f68b572a042d589f90ca3078c53145ab804a1d3c696865115a216ac54e8049078a01ba328c0250e9e34b41e88d5b00de31744ca804715be36e412c8a188b5700943a787931a5a36fc6ad8d07132a328455940e1802a00f4018803b1b0a27e449789bb01c22b1409c89db0b562b4425687490c9205340a58d23025e298c15d84d905962a745968a188b57005409c89db0292052c34d8a9d009201bc1e48ab31a46298c2c18dc881c3258438e8c690326063c6b985af05262b445718ac5094e339c0b540b59b1a0c1c18c822f016a16ac07088bb0a42144c018802d096a14942248651042a233421088cb136a05244e2c0e9114923360188a78917703842d5892488fb01e404a40e1860e0c641178d8d016a16ac32882150a4a144c4e280e1088e371c48f40e18b560c1c18c822f1b1a02d44e288f50ca2085400a852502860524289814b08c2) (ReplayFast.packedGroup 6 0x30dc1c685ad0db22b623ecc6490f7a26423ccc09502e2038418c830704521f64463895d041616fc1368ac1002e233454c80490f3217246c68039136e04e403789d70e3602d465d84bf16ed1e664668a99002e315456d85d9009205340a5806f0e3632ec6978b770f32275a62ac8cd153231541b786e70b021bfa62ac049002e01bc6bf871f046a1dac1354bed8bbe190a469c1cf1105231e04a8307063208a40e78605114f177c441c319061e36523ecc171060e0c64114892b04e7078c489426d829e053463c83bf0f1e09b4659892a84db0efc13683c519662a62136c3bf196629f20b8c09506320534183814f04da05c413987d918f208a41c847d9877e1e3c39083d107962322390c91b0786245a139c09502e2181413683bf01c20c640a68307062a14840a7846d0b7a31e4114827311fe242448f8211004235cc1e3874d1236249439685e90a120eec48084d708fa105c2cd839d0c6219cc3304273860e0c640a7814d04da11b463c822902e20efc070814b07a60f2c55589551a62047454882111ae614241dd87491312136441280790086220c4e9417184da05340a7817104e631e4236c46d07a20f4c53a446d923e0f3448b427382e209b40708149029611b447f8909042235cc3a689250ed609cc1b78585030111b60a6814f07a20f4c1e58a751556255455b811d152208446b9874d0ed609bc11d8a0d1abe004c4e9803b059704e44d9417184da0efc0708095059611b41e883cb0e4225644a78951086a05c46e44721897a17d439044bd8a4a146c289852110c229c45508a95042235cc2de88d1086a00ec1ce874d1362129c3b58aa504de04e435b8235047627445548d53141111b61838319059608a413683bf01c2025418a88ff126224241088d730e9a1dac6e08901094a246c1e18925122e16f4468843500760e7448184a7126a0adc14a88c6859709b41df80e106320534187814f18f211b449889170786246c252890104c208f40a7814d002600e44818149059511b60a7814d18f20efc07083d1079629c4009846d094b0c64187814f0296033462a8d1c88db00e44d78a85063205241878261130608f4165c8a7033e039c469426d829a053c25e826d059631e4252801708da1f645f685cf009201bc38e871b1a5a30dc65d87d716ee372c25f8c2d0fee2a142d1838f091a35d23fbcc5908b6260a3ecc46d097a09b416584a5029e053463c87f71b961f643918c2d1a75372e5648c5914f1363e0218045131a1fec4b84d3b802e356c0378ca1931a0114401897097db005c0a7814d18f2052c5508a7118b21f5c696806f008e011450488d993a2372c096446d84da053c0a682cb18f211b446484bd01c2129400b80950b7e23644668bed0bd628240238c2d00de261438d8c5d8c921f1a5f6c5a30c0a005c323837d1552271438e8c37071a105c35b86290db22a924e2c0171ab601bc4c2804704b2282246cc2cb08da053c0a68c790bea2a544e2878e8c9f105c32748c994f22334538446d897a0b2c2528017029e053463c85cf009201bc38d8cbb16ee12fc236814d02962dac5468d2f025e273a236c4bd04da0b2c25280170b9e0124037871b19762ddc25f871d186e0e9c0a7814d18f217d42d1838f071a123420b8d75080a11b2252cdd112b10e462de8d3a859709b407084bd0bea02541c88017094a0b2c4648de513e923261f08721989607ca252c5cf009221e403789f51a5a1f5c2fc8b7d0b3a16844f589fd07da10d4253839c8723256446488cd0fed09b607084bd04da256446c8dd1128a169400d8bed1a5a1f5c2fc85c90b9a363c650426d897a09b439085250a26053c0a6826d18f2110c04a85bf00261294302839091df08d46dc44a58a4a144c0a7814d04da31e422184bd0bea129462e8a79081210744774c5d897a378413644a5829e053463c8aab1bb629d2136c0e1097a3174165826d1bae3792136c4bd0bea05340a7811d1bb227ec2e584a513d6004c13681f29bb3038408e89f5097a31741658dd90e3a30dc16489eb07b6221262ec0491626047459ac44f185a25d2165c5f50a4a146c289852110c22c4c62e8047008601145508a09130a274459a82cb03f137a6538887913d51c862fa8525029a144c0a78c790886100c3908de794e229d46c2c44f1b091c8600b8de71522173c02487209bcf05340a4814f083a129445785cf0026067c01c88e501ce26c26f2cb1318ba011c0218ac91422373c4c64de3811600126f0c14d029e31e400980391bb6377e4d78ddd900604e44e74ddb9bba1f5461b8ddb059204e440189d29bbb31645be85c90b9a363c5794ddb829a053c63c8013007226cc16489ae9bb3005c6ad806f008e011440189c71b9e25c26ebc2111ae62c4c3a68043008a1dac1378235100636e44b84bed80de01145f64dd191b205340a780130072372649f813917db200c4a148d9829a053c4a888c90b9e012463c894f003a1c863908b7c919325144a8887980922fb23fbcc2d07c2038418c8307061e0c5413088511b7a17c40e387f70ff6135c17081cb05da08a443c8269108112f66e484bd1262172c07088c9122e249447f88d9094a247a46cc3e1185a24c418c830f1202098411e88d89b9312f44928c3f1b8f246c498844d123d36de02a84909b2f107444544bd812a232448b892511fe038425e891f1b2e)) (q (ReplayFast.packedGroup 6 0x242463c8443133636c40a6814f1889266e477891a8c97025c011891b0c9623be22689308c970c1c18c81890452038404a81710042008c07185b30bbe36c465c85ff07e6249204bc09501c205c4010802301c616cc292814d0a36144c290814f0c960efc1e483cf1ba625445388d6718f226c44308211012e236c6598aa091b7053c0a58dc104de35744c24097802e1da43958c69012e039c0c7464b8046192c457cd8112a1220e22689628c9703840b880210046038c04a852506320c1c28980171106062431c82290c96110c5388db110871134542464b8c96220c1838319031208a4421814d029e004c1838319031208a41cb88409107008c292851b0a26148444180e1004205c401180e3115e233e0f18a52915f00840708171004622bc07148c18a4a0c6428d830f0a2614840a7814b04ba3712457c1e3089e30b44bf464b81c2008404a81710046038c10888af03c6192c52948af8a4a146c289852111072cd4430464b889a082c292814d0a36144c290814f18f2110c6d8844f084330b463940e38a4a05340a48513029e25744958aaf1532005c1e480490842192c10889f718f2110c2018a7d115e022c0098039136e038c383c71d00dd038e61b870701c60e2a325c95d12562abc54c842100920f2400b806f0e3a1cac23e8dc2884301241e48017029a053c0a5841d14fa31e44fb821100de1c7c3b5844f1b5a2642011c17100461084495864b029e0534009803b136e04e44eb8d5f1581192e070817100421084495802314fa053c0a68013002a2574557863913ee072c52f4639879e220a210c02303ae1082252ca79079e2aaa210c94d0042295c01085250a2631d42218023149e10740708319060e073c11488cf042227a2011c0231b7e00840118525029a144c0a784a5084231e422188ee8843025401184a50c0a00842d9852506320c1c28982291afa1082252c4a51216008447f802301c20c640a68307061e053c12e8931047618b463c83dd0452242410888c08c5b247c47f85250a26110c48b841d11b512960708021004602542d98525063205341838513029e192c4a380470c721294221808d00de1c6c3248d430c5a258a47ac06f19ae350a31cc64b0042255401183cf129e25646b3869b0c71192e0118dbf0c9523be04a85b306320534183814f0c59192e0708021004602542d98525063205341838513029e129422188ef0c5b1814325862c91df005c477804700de1c6c3248d431aee2b22477c7dd029e053400980391143269409c89c70d3628423eec0170fba283450289e5110700946198d068fbb005c023806f0e3a1c6c63486491a8627ec0128a84894b31d4011c02102e203840a6814f12ba24ac5578a151106011c00b841d079e01bc38e871b186e19241c685890f7a06cc4778990804305c407080210046257456a892b0fba12944508a15008e350c3aa8c691b1a00ec01c8a7d004a27da450c14d029e17c4009803b007229f44fb80250e9e34b46e18db51ab512960708171004624ac3ee8021114212944ae899115aa26dc47a8c4b142923d603c8043002e350c3aa8ac10e0e322c06789d691430f8456047dd82e2008c0108319061e2a643ee88a0917305340a48039091d229e30189d6914305c4011802115aa053c0a5845b019a2642441ca7d18f207ca3ccca1d14121a2e22d897880470c640a7814d060e008c325cc45045107b612e8db8811b005c00e894e8047008418c830f0fba008404a808d004607b432585b301c236e45c88dbd10a2317c63789448c970254046852508d60a0a300c85910fe09a442242838292052c0bf41ed8042038418c830f03da075c12e8db904db36f442c41ed812a07b40a7814d0b6618b400980150b2a0234011802106320c3c13681cf007209742ff83bf07ee0f8c6dc86010e3a30dc325828314f1192e5528aef08b6266a300c06f0092294a141c3b7136909b604a8513060e07b40a7814d002602340a483150a4200fc158828307ee09b2141c0950b6618b42ca85fe84db12cc08041ed83da0252046c5b3086a18b42ca868a80470384010809511fe245c13989310b6624241368023082e18b4300808d03fb075c489408d921216c4108893111ea0c640a18149061e052c485825d0476175c01288b911421d243a6808d0c921f343b5826b03fa06c4141834b064a35a2136c9090b9217942f1890b123608ec02a80250c9606ca011c0250b62008c3a787930e620e32010c0e1012a18143cc839104da16cc6c38417114e073c44188ff1212245c108802500421d34396847d1b9e2402441c0950c0a16cc45381cf0bbe234c3988882928b2a541e28a7891a7006c00b89449107053c0a580950b66361c30288a7018a073c20b839101c2220c02488d313d6253c108806f13061c74395847c91a7220c02480950c0a16cc6c388a7039e105c46983f700de1c7461b838d0b6227d2469c095118f16cc6594883812a16cc6c384170c0a31842ef839114e225444418795071a16c446989ec91071c8c4e28d5b1b722612136c0950f320e440b880e112ba24ac53e801704da27dc01285b10e9e34b44418b671ab6011c4c88dcf1429220e1df83c50f1e2a62136c92b0b7e09b444185c90bd217ac5cb8a1500de1c6c61687d89107181444188c70086373c4c848c78b7e361c20b86050c560e4453e806f0e3a) (ReplayFast.packedGroup 6 0x5340a78069002502561ee8cb2811f0254047896108c20c6418381170292052c6998a62844705240a5862e83ab16c4014874b0325045e11585250292144c0a780ad014e00dc2204095811e25842308525029a144c0a78035022e088c54e8095089e265204ac057125e02546c88a1904462a742ee8041049e023c4b0814b048a1c6c32481d4848b01040378019137635645624095811e258401a84610a26149404a4223849e364450c808f12c200d423085250292144c0a78063132a0b245408441015e088c520844b04890b26031805d125e01044ca824f1b2228640478961006a19445688a6303b6290411c87c70eae1d6c3b58d2d04de01bc10580191a320a944dd424f8782093c02e8a9d078e0794568424f811e25840e9c0351b19045e63c8095888233a2047c089022e265431c808f012a2862047c08f03a609163288ad083a70ee44978017008e01bc38d8cbb0c921c7461b808f022e26540a6814f0ba20b240da8a8118f2018c02f8a9d1856276a047c3b9125e005c08b88f9028627e40478ad107a616940e98a19008e13440378b130489074e08b8995011202560a7814b00c2025412780c2811f27e40e98a810c720c6404483070462023a31cc3b907830f04497408f88c214942898089088e052404783f31589074e1dc892f002e0f3c31c8d0714821e540e987230e2628621dcc11711b6265208bc14d029e045c4978451089e2b7c54e85e900ba0ee40398012822f022408b869b000601a42278a9c8d37298c0e881178782356c66b811687830f241e983cf153a2b446be8a80822f01e40218a1908a22b7c08b89db002e356c38d8005047229041e08d1f15a207a453143c1846a0aec1608cef16e9045e50c801700861a6c6ad871d0e3630dc2278a9d078219240da82bb022d0f062c485d10bb62b44574875907ba0f04540469b87920f4c54e8ad10d362b1208bc14d0296113c54e8067025900163a98649035e02f408b800493ab0f4c2e887a0938b08e442949b18ac6051a4cdc0631b7123fe1e48aba91df167c2fc48db80ae30b2465ca35156e350c50648bb8a7a0ccc36a48af946a113451848a397f20dc2441ca3d079628c2440c3d114f1210e24d884188a2203e2278aa08e5711444b1449b8a4a146c2898521131231cc226898484e704444ea4217829a05246ab42118ac60bfc5fa8ca682d71cac139800309362404030816b008224bc47f80631236242c2ee890913e21d24324821682d71cac47f890f02d60844139890882d7000c24d890100c2242c48780410ece24c4492872b118e0efc1fb816a8ecf08ec3b38d4282d7247c39580030936240402f890500c2242c031891b11fe149428987bb127217840b589170886365a395c0030936240447f872b046a18b2395c90100c2243c49581f712020184485804100c6246c2ee81b30eae1dac407892f0eaa31a46b989090b7e001c0a4814b0e56082c6d181aa8e572404030890b0082018c48d85dd199518b60a580c88937243c001872b123601a44858239061e02cc18c825b11fe0c1c24d822f125e085441d449b8e56246c24d890f000601a44858239061e02cc18c825b10820f8c1ee862c9083126c2d9872b1b76246a24dc0030e56246c4878069121608e40208149029624ac2e8849a903317a46bf480f842a09ba24dc49b1b4d106620c877a8e5724940a4814b02fe160c227891e891f05240a588a312b10fc60a681490032234c247893e842f052c0eac1b3031f08d40644171833601d2070cc0710a1000e00181490296085a04bca7915820f0c54a40218b7a00c41f888ca8007000c010809703aa295a04bc5250a26000c01081710886038418c814d060e052418a814f0e5607640ea81cd0452004c0168073055e023c0c783cd012e26bc40780e71079063e53e818f13ed1f3e619838c8edb0f1c1e68a708e57000c01081d51299118e4218a7083db0fa42734097812e253a010cc2d0041008e292851b0a2614844a8821110c1008618c80230042000c0708095061e096c23181ed1b7a192c39587691ae61d3c3c98171059236ba3b4c99104722852395c9e5047225d2325c6051ad907b6010830f0632096c0f6800288c70c3c18c825b0042000c0708947127a08e40f6c14d029e004c29285130062110c429846300e621420c7c211117505c60a6814f0062004a071c44f1305023e4408819011e2102066c319061e07b204bc21113d5008e001814d029e00bc0094021985a28344aa800301c20c640a68307061e053c12d89890472004c0178229023a084441d400386320c3c0a7814b0042008c0018a9101c62adc04b825d019a116c4c440e3812a181407081710042008c07185df0c8e0c641878d93012f03840b880210046038c00181d714ad000e04b80230006063c20e88ae831f36145384003812e192c477846301c2008420b81710046038c04a852506320534183851b0a2614840a78c79045236c444187cf10c22a8410888db0ed21db43958c691a5a063c03780030122004c073803b13611f3e292851b0a2614840a7814b0092113422789fb18e60844066806f046a1f3a441c88312a123be0a6814f11a631e4046464b812e105c07081710042008c071809506320534183814f11fe246c20e891718f208a46d888ee812f025407081710042008c0718525029a144c0a780970c96))) (q (q (ReplayFast.packedGroup 6 0x85c4ba4223802a088a08cc319061e097408c8a311486116c316897c8447007400d8a2d13ce085e21f818f844e02ba0b0c0071859046608c804706320c3c12e80cf0112050c0b088fb031e001c00a803500de27ec11f88c0831f023c31781611542149428d85130a42052c55b844f019231ca0b0c047011e05240a78d4309221d9c3ad85a3041634b40378015015e10ec21f846314e90466067808f0292053c5048a1d10f227941138035015e10ec2268a0c819f023c001800700820b2c1f88061019e04640b089471412287400b844d00de283469687d70e962344508416180060fc403080cf011e0b2c08c816100be063c04680170032252c4a885af12c624fc6db85a1129a1cbc4b3418f8ba2000c0208007011e01bc38d8d2d0c921f5c5c2818f047622bc51c88d116fa28b20c7cac90446299a0b0c003008228f44ae8a1515aa005c47a41198006001c25e811911b62a6208cc3cb0945033e1658003000e023c0678119097a1d642518a9882330fc404786050006017c03082cb0082085c08c89511412274400b806f0e3619245c28d35046a134455441198006010416583f100c2017c0478605019e085c003848f0166052c00b806f0e3a1c6c3248cbb0232271c0c78b848233173c1d5855908c2023c3028635028634bc26083c1170a2cb411a811909a223f4567816111a22a321e0c635011e2f9c1be8a24842f2a644ae8a1513ae005c2ee87bb00de2b6c38d83c109a1033e047860500060fc402f8061059621040678217153228544eb87bb09a22b6a10bc2cb07e221040018041000e1fe43ad8d2d00de023400b8019127e085c4ac47f985960fc442080cf011e1814001805f00c235fc26887f91412274469a8aa88ff3000c1f8805f00c2010400387f882fb272c6978a4a819f000c02f8061008208d40678a99141205f45c240cf80060104067895d142a005c2ee8ca4819f000c020806d029205f45c28a01128e271c589801713ca207c03781f70e361c7c45c876b134a09bc0678de282fb000c020814902961d5c3ad876b1a5a01bc00b894b02fa0dbc138484191fe2abc1e58a908ff3023c2d780170ff2236c50a89d70f762b6a3fcc5c9079621e4037871b1a5a32ec3eb85f916fa16843fc89c713a61fac4f147f99a5e27fc5678a8d15ee129c53682a719cd16be4ae8943128e25ac1e587ba88b3192465d8db287e30b2c2d783f108b22a6234dc69b0fef0c5429086d90cc111664c28a3112a2023c2518d5b0e3619245c38a090006010422c800310de023a251c3d309462a4222cc951130a023c55088411522128c65684590f31128e1df83d1086a29c222cc1cb14a50fc604785af0b7e0b2c0018041000e220c1e587f907e2005c037871b1a5a32ec3eb84a3131a116424d899711a21fda22cc06512e218d422c44a380060194047845b08b221bc4ee4459808234bc0d68be7011e072c58e43f18b9e0f2c047814311ee24f41f8871d0e3630dc65d83ab08aa1164227895912aa234404684a3129d0fc61f8894c8ff3000c003808f0ff2023400b893d089e255446889588ff301b4001806b0b9e0f2c020814b00de1c6c3248cbb075612fc49787f912f125866cf899e925f0f2c2e78003008201bc38d8cbb075612fc324871d186e0c3c18c825b00da01ac003814b08b624bc50087f98ff22cb2497c3cb089e023c5c38799141a18143238be70d6e288450886d911a218a4502841711f3168c1c6488380060104003808f147a25744c8801711b601bc38d86491106275c0328a150bba1ef2441c99100060b2c0368107110601aa34dc6050d35220e047845b15aa21be2f586050baf06e432345af8596000c020808f06320c3c46984bd00de1c7463485d70b5e06e412d45d7953228c401184ad13d916be001806d03e607042d7886f10f2175a437cd7f011d16be001806d03e60704032804111a6023c16584bd00de1c6c65d871d18d228f44fb895d1322275c0128b6708b634bc53e85af15aa2b6c4378ad8897b336c0018007110612f41e588db8eb20f2455744bd877e2a644a883d307a22a44538839109791d661e583c51582234453e45d792ea116c4fd42cb800601b403482cb03e50ee62eb8d430366090c4be42cb861e000c031831900d2096c0338041000e01b404781f70596206432883b9148628b4500897d147a252c1e88cac87730ee43ac8997132225e45e089828eb30fc438d8d2d0c921f5c3a587c71a522b523a5ca15143a3164502465187b210d21dcc08f077e10d432883d1139e22e409c89ae859701b4001806903ee0c3c031831904b6019c003874b07720efc036808f0ca20f4c23689d316e62aac25482ca8ca3275c45c8139136d0ee6031806700d20104328895d13ae264450a876907711946003804100d2019c0318005029619446de882710a20ebc42b8759022225c23acc3f108a21c6c62e8a1c800b26244e98955141a0fc400b8079047200121f8c06f1ab60fc23a5c30f0006018c18c806904b6019c0478a0112fa28f44a589cb146a005c1e98cc71ab6290c38d86050bd2192469a8a4b0d371b9c3224435886a31c2328c819011d18e65068239131118be21d8ce889a3179c32343c1846a19240d943b9802e356c03c8005800a1c6a164cda10f79024e049872d0e3d093e01482459a1a1e541268192811f023c5718ab2822f) (ReplayFast.packedGroup 6 0x23c1df8cc914fa0f3c557862f15820f1454c8007006626dc09c880313ad04660678119147a085c53e801d030628541518a9904e21774023806f02c21f6438d42718232060c50a8047019e085c53e801d00da023c138806f13ee1c742df8227035630dc0fb82a5054e26dc1db8ad8854704640c18a15008e033c51e821714fa00740478149029e0a8c003806304e2264403789f70e3a1c6c1138c370c9202bc6b082cd882e2d1a151c119019e05340a782a313ee00d400942a3819e060c08c8a15008e085c53e801d00de1c746348c370b6209c41c78195006603ac4db41838232033c0a582a3022e060c52f8045114d060e08c80cf042e29f41518117006a27dc2d88033136e01a400e806f0e3a30dc6348183071d0a8e0478149029e2a6415189f7044e00d405342a38092085c53e8271006626dc2d88049003a023c0a5806f0e3a1c6c52f8c3718d232ec1c783b7032a123456c82930b761a1c32a8adb1a5e229a138c21714fa09362d8801d0292053c03781d50e3a082c61b8379015d085e0478189806e050e21f8ce88233033c036808f0292053c08c8189042e005400e801b0032045c1f88143015e10841138104842f062408c80cf042e093413882cd049a0e9c08b8037119229d2138c0cf0232085c1388117006e00cc25e4271819e04640c48217049a023c0a6814f054631e4210811d156e28d450685a504e10a8e5028c2d008e0a8c03744218b7a30f2151ca2d1b7a0a8a126c08f07e2001c674421783120464067808f049a085c003804100c618bc51a84211419085e1268119059a085a210c9891b421f1a166c08f06320c3c6c98818842f09342d183890312033c0368217146a0b2c01a81f2859718bc0474217985a36f410b804300de0a8e38d8d2d0c921f5c5c2874a842f25e410b8271808e1242126c0cf0232045c01a803300d2168c0c484c1049a26cc62c89bd119a26d2126c119019e168c0c4824d0e3a30dc634838f00d2045c01a85a30305093608b8033006a168c26085f100d201bc021824d1b9e316410b424d8086363c4c442178a4a146c28985210841062608c80cf042e06240038037006600d41658463095a373c25e85a3098231645be89fb137a17345798a67059a33d411a82a30f221e543b5824d04e206541b78c62854731641db8aef0546372a260c00702961f543eb8c3718d234b41c7806f008a060c4d086031355060e1e08182897b052c4d781390c3112b601b80350066023c25e89eb135e260c2d2804300de1c746968c690fae06542fc82950b9a172c5448a8d095a2a1225ec007006a00cc25e814b0f2a30dc39187d500de2df402180450b9a25c44cf82db1a4512f625e871d00de010c65044bd8b460e3c63484bd0fae34b4037804312ea0f044b744bd98d2168c1c7848d011e2df42e684bd1346270c0ca82930cde27042dd86b2897b2df42e68c5918d2168c1c7808f076e0f044fd89ff13fa12b630286550b763362231c0cf042e06240038037006a00cc4f38a2d114a26a4213897d008601bc38e8c3718d20f041c7442782963392165c189000e085c08c82cb00de011c02289c710062842165c0cf031200d40198037042e046469687d70596109c02389d4884f34b43eb871d186e023c502874b134a18142f483b716fa28842e685bb144a19542cd42cb93d627942d1823f8ba217e20c4c2170232033c047814d029e045c2138417087e0624231806f0e3a1c6c61b8649059632c450287c70026018c11f4463829a053c02080128313046408b806d031207ca213cce9019d085e08c80cf00da023c0a4814f002a007400d8019022e050c21f8cc9015e0f6c11389f4828727ac4d785bf044e06ac15281f68233033c036808f0292053c08c8143002a007400d8019042e1184213843f0979109e0a4814f015e089c4f589a30b7a33241d284a9080d085e231808e828701b40478149029e109c0a180a90c5e029c256820b044e1e5410b8104895b105c47c83f08287109c0a1871d00de123e020848e8287022404785250292146c2898521029e30dc63485af098232c420b80af0416089c256814310c116be230806d011e14940a4851b0a2614840a785bd087e33241d280af080e129c1058227095a21844fe80490b9e168403782d916c513060478149029e12f66f484a3844e029a213c007006e00d425e8427082e128c61b88f91bd112f601a8037000e0224292851b0a26148410584a3186e31a42568861028627aa251c707091f053c0a58049008e010c6e64427829202b21e0c0eb0329050e2d181430092173c037871b1a5a32ec3eb83ab084e1b1436387cc8597105c21d843f146a32c451642238292053c1114217849a12b208cc0cf029a052c08c83c105962a842e5821718b21f5c696806f0082011446c4217811e05340a78a71006e004c10b80410f410b2e044808f028605240a780490b9e01bc38e871b1a5a30dc6348cbb0fae0eac24788fb0946109c54282cb087e12b410580ae884f15642e785a316c6109c1c644a391f615642e78089028600dc01a8a8513f6168c6868b63084f102c213448f811e113462c8463006e00d46f4446399d20fc621d843f14e90f06047814d029e005400e801b0596085c22d8aeb047d085e29281490a36144c290814f10c2085c53842cb8292053c542821713f508fe0a4814f1306)) (q (ReplayFast.packedGroup 6 0x50c0e789ed0bca04642d9860503aa29c421f859b044618a20eac48f0499050e082808d019e233c04681051412011c0028119011e27b4126814314e1023608c814f029a004c00280cf011e362408c8117016a0c640a4830f029e0104031825b03aa36f4046822703c602bc20b8a4f003a01bc38e871b186e19241c58237091a2d4a11bc01d071a16242d681b3144107562f18d7e811b07540468a75119600746d041d58292053c4fd8a8500360754037820b0e3a02bc61b8d0e811b05240a7808d041602bc20b82371a861d6c696806f08a200744c1423793ca281400d8cd11a1902363b389e503aa2812002c105016a046404780cf0b66000c00282370482045c03183b5011a336c6d887dd0e5624f2120c119016a04140018005046e010404780cf0b66254400b806f0e36192412080611412350c55086050bbe0de2120c1971085023608c80b5020a000c00282370082023c06785b306320c3c08b806700c60ed412d808d00de1c740f1894d062a0c3c16e814b06fa28144e38979083a01e4418824110e10df6527897f083a2712002c0411522045c0338063000a295a11bccb9019e0df46be80030082041405a80cf011e2544463801700de1c6c324823686fb32e40018041020a02d4067808f07ba254400b806f0e36192411b85df032e018402f8a0913a20df46bc8aa8846f01045508d43141201844214105819e041400b823711a6078c4a64237811e0464082801b003a08dc0a189ea86f3190c31482170b3508de0478119031f05240a784a282fb006c00e8149029e04dc04689eb0876063a082c119011e05f4317810502fa0e9c05a823706f2126c421845b156d0de60a5824580c2339211bc319061e052c12e80c9074e126c4218379141904160be808f019e16cc30285df048a18a4315843b0416089c082808f087e10ec2ef86050c8e08d411b81b9070108de047843f009201bc0ea871b140a192411b4105809201b4082806f0e361924227864712ea08d412c823713c90916047817d023209121c0c049074e07546f342458292053c0548627014d088e2ef8420842f1b9c3fb417d8006023c067817d032e017c03085df0c0a0124037871b197619243238643046a08dc4e38d2f0dce28920cbc5df0c0a0c641878cb50bbe18142eb800282fb05f405a80cf032e149428d85130a42085c639844f156e0fdc5644217889a116c4c483f71319065e024806f0e3619240018061032e11346a18a0d07ee28420cbc04900de1c6c65d800300c2065c1d5805f0c9228741c089dc832f17542ee8a1c82fb023c06788c7009201bc38d8649016a16cc0be8b91074e1e646de823682fb000c18c830f0296018423140b58232033c04783f11462065c20f8a35042e088c52180b5000611c40be40b5811e02d410b811907e228c40cb8cc9145a023c0a4814f0152029c20b820b044e279c2d882448447107c1f888ae842f005c111894a816b107c51a808f02320fc45188197019e28e41f98a2d003a02d42f0817d1b1902d618c830f029602d410b84ad12fa0184231837d011d12b620f8a3507e2113c51844a5889e25f205ac41f07e202d44578a42816b0fc45188049011e04640cb8a39083e28d406783f3145a00740be80b50c0a113c323825912f902d652585d9029a052c50087bb139602d425f83ab025a1e7415d875d165905f6024806f0e36113c65d897d00be05f2238c5df06f9107e067841f07ee28e220fc08f019e046409b8a2d003a0fc4518819700920c64187814b083e105c037871d186e231c6868a4313ce116c0e7897d08c70974064441f96f228e209bc3ef026d065e1df83c50792065a1f8ca3907e20efc10b806312fa033c2f1808f118e290c22888c487e3085c031897d0232045c5008047019e023c51c83e7118e290c656894b0446331a10bc1191b19075e2d987308233033c0478007000600dc08c8a2d03ae0f141e78a31146a28e42f1841e83af0464067821703ae28a210bc119042e28c40038003002a033c0478a0107e2290c663842712f90fc62f18007000616cc3028470842f001c0018119011e033c2d98a2903ae129452180cd035b116c4be4119819e04640d6821707e2075c5298a6708b625fa1f8c007084e000a10bc0cf035a17940038003011e16cc302846319b106b60d68119000e000c04780cf0b6612940038a09143a033434541ad8232001c0018037019e023c0d68047042e25141f880cd1b7a12b438d86491a8606cc2ee8aa0895b005403743f1800e000c2d984a4842f04640038003011e033c2d9821703060fc4252c6050bbe11c62cd846384e210861be87f687e306b400a8007019a126c1bcc047035a01bc38d86491a86203c4654183800e000c1fb8182842f001c0018037077e060c10b83c5079e2a4210bca71079229d20c1c43b08e104660038003019e023c10b81831aee178c0198037000e046401b84a5008e00d400a808f00de1c7438d8c370c92350c1bc838d13ea2b2420b81d5041636c21bcc035011e16242d881b313f608d42d986050b361a6c138c629014618aa08cc119135d085e067821704e2075c52d42a381d603a44094271800e35da10bc0cf000e000c01988a08307178c2d9816187c617fa08ccddd14f1033e036808f019e04641df8cc902c20f2c1e8846d110229c416580070066377a0b0c119019e) (ReplayFast.packedGroup 6 0xc3e2a88c14812b16dc04a43038aba35ba166c56315cd0b2e1958770858f0cec5a142c580522e0a026c04d1ac109b6197826c8483158c12041d786a6075a0a1c33302850a5629a832c804f009c1db405380a634ba071c5bf01c5033615080cc815f17040574273807a3462137c35917ee20042b1824102d21a3408384e684db14ec6b5424f8a620cac2b987a71aa1093607b816284830d643714237866614f43828bfb02aa2bb43d44223820e2e2210bc53501d20ccc0aa41fd836e34220ebc55b073d07561ce854b074506b62a885310ae5065e4ad89590a4d064e3d88168831f157408881688313155c361857518da1efc31a8bf7193a02cc0a341838ae6325c371407b86c601ea0bec31306060664115416b84ba098403e8aea82c30cec33382b0829f0c9c32941438a7a055a09bc06119e9045e01d821b16e504161b68b0e81c700d411381aa81c310bc21e8526819f0b1c17c82c4819b035c64740b5808e2e12057c03b1655025e02c8c7a811f135c357408d8c0a008e2f48642803f160437c401583b60aca002c005002a24940be8d8d00e2005451c8015003e000c187805b0632015c12d808d0046017428d852100b21394047814b0ed2025c41789c7047225c204bc0970042033c1e38a94811b017428d852100b213940a5885704e6209a011c01f0006017428d8521002a0164272808f118e02340f28022811b017404640238006017402b830f00b60c6412d8dbd026e214442b83a90045007e0be8015011e146c290862f031e332400f8d8d00ba016c02b805909ca07ac05780970bbe0412057c14f0292029c1058ce9082e0094071401f82fa007c03a40258b62093a00fc17d19d2023c0a78149014e187c317805d00b6015c6d58104802b005400f805d07d2050a00ac01f000a023c0a4816b004a0efc1f083e707b6247c49589170b4602bc08b8015006600d4481890902c224d42dd80b50faa31642fc89310b9a181466c8655127102d661b8c691962046420b820b015902be1ed891707ce24ac48783bf121617442258b7d12021f4c0318649015e17a44cd83bd046a13640d98051120902be03180cc804b0094002816b011e332400f80af125630fc23640af8b6636ea012c00502d6007c04780af125600944808c3f123e231c2288930815f0014047816b1992245c00f85f5015e168c00381930faa31642fc89310b9a0eec26b8938815f00140b5808f022e062200fcc3f003e001405a8183011e05ac6648721122e168c48d85cf015e247c5b187d501c2064e6348c370b4600540198035071e240c1e0890881c300140b5808f01c2113c48080610313063c0f940e1889e109c480401f816a050c61f817d030602d40478319060e0c3c18a814b00b6015c12d8189003e28245488985170e08e43ab80e10ed61db413785bd1a7232fc664820b004612a40d581e10565007e0c18c3f061e016c18c805704b6146c2928059011e144c290801f131225e44b883c7089a1eec4b08c72803f02d40c18c3f03120c3c02d831900ae096c02c80410296038404783c3078e29d450689d30b7a32fc6648b87095225543aa801f1365062602b8a31094a28d20c1cc3f015e2a64002892b016a2abc0c181439b4a000a05ac0af029a053c05a83f507f205f40a18a99155e004c0c1c057089e26420bec0070056000a0a1c17d011e05240a784a3028505f60a183bf011e0c640a4851b061e14840a780a70152082c20b861f1b1a016c02b8059020a096c26884ed03d6169412780e394e2038c53a40b5815e0014047816b016a062420140b5800a05ac1df83ed016a245a0b0c3b7052a30e205ac08f0876052431780ad002a00cc01a820b1206242408c8b830e9e124c3c989350b761b6405a414380e2000a067c639146902be00280af07fa0fcc48b891b07ee0efc04785b3019e242c6e386050bbe050c0f18909005205843a4878d0232193c68641618bba01543248ce0828700141fe8912819f001405783fd03f902d601485b11a1a0e3c20b848d09d502be04785b31722023c463800506320c3c12e80b5019e001c02080af00ae09b209bc319060e20ec0f28228820b0414292851b0a26148455b8aa1089e31ca082c319061e097408240af800a023c0a4814f02d624c44858cc91a86245c6e38755087631a4057820b044e242408cc0290b62064a067c005011e000c6c6802b0306371a05ac90f011a000c0158d8c811b28c45218057035900160478005019e02342f281d6811b023c0678005077e231c0478119000a023406780b5128a04dc6e940b5811e0464002808d016a0c64187825d187e04160a580c91086126c22d8a90816b2a841e283c9150a2adc4688ac8811b033c002808f0b66178c398402580c6109a002c08f019e16cc00280250bc60582012c08f019e0464002817d026e041405a85b314e20b2c001804100de1c7438d8c370c9200940308a091a862a8430285df0c86166c3238217046a18a416681b2804b146c08285130a4a148404780cf0232001409b8a710596254405a817d00060104037871d18d20094430871b0c92065c55083b9039e2822002c105016a0464067814b000a02340a181cf13da006c0ea8aa1044629c41268041008633944c24223811e05340a4814f087e004c057804100c2082c03789850e3e08f466a41d5811a041404780cf000a))))) (q (q (q (ReplayFast.packedGroup 6 0x26361898305056d26262b68186930b017c030879293070cf40a4897f89d60c7a4bec23d04722e7239cc24317591a062cb858f0d01053e0a783270e7125e600b8c7e92eb058c009850d01b9206615986550c9f206432749718f4615da4b7c323064e211a225c00d0895258e0a5896302e525ae03284e485870d4416149678b861a0a4b1c959063d25862d981f08e97066c3a5495985aa2562487c009121d0316004800701892576008800f0185256e148831e92b303644aac65d052112f61a084bc849b151c1a0809f049925460328c48929f15a469e46c586c61b1214bc321052d25361b78184929700e41144775890e037418b85268e8b17b465e4725805e32da161c7450eea0b0a194c1fb06521c92161c2810585251e2c785bf1025201e1ac88070d251b8e1b181b706b2158c0fe86e305bd033e3958d63019d24be0cd892e928b0d0c18f49398a86112449c84469287149c49fc085082924f6008800f018d24e61c98474926b150c2938431097524c632c8682925f028c114465f8cbe121c148492b851a0b7a3b0c275036e0d8c614448989121982338c6cd051e0c7a29ac6710a6a03ac3b049258642245a076c0ed06ee0a5248fc19b014608b234cc1150d31246e14582e0922f0d341b849138caa1ab21b9c36706e5243e00380c68fc70d943f1490b8caa339c3564879836e01ec12f831310f124261b181b704f20bb44848747101209045f5868d0c6a2c32484c2ed04f20d642b188cb02d202cc083883b907601ea317c167020e30640fe86e70c5d20ee18981fc8e7720ec39d490589061204148442984ae10a247fc27912091cfe39f88fe920b06dc1198c1902da01ea34cc3530d3233c40eb490385a2096a362cbf7100202e418986c4920316e4116473f8e7e1ffc60248ff8a7a0b2a076c32b0a6e03b40aa46d5866614f43828bfb0da91b161ac86c482370d4408d46d58286307c36a46d78a7a0ccc36b814291fb00d401982ae91f72efc5de86b7177123de5f18be50d6e2f7200ac015056d23d621781f487eb18fc1fa41958b620652477c00701fd236e1598039056123665f681f691a7158c1ac8168919f0cfc33e85450db9232e1ac89b091930e6c07d8c40918f348c65b44a38bce128c00948c5840a026c4f746b18b32165435848c189e211fc45cc393188106a60d482b4915f17bc35848798dce21e2453c5670ddd0916130824504b922962df862a914306ec12f48838c6a1b82440c6cf1af521e612a82de90df11fc2788543072612ca092c125023e004a249c6cd09251f3e0198035056906563e7819490c3150c63b4429810610a2428c42f00e91a2e2a5833d0d151a6e1b681290d350dfe34b837e8e430cf407a8720908719f430c48418e8a20ee39a813c905f05d438040b98ac60d645fb88010171206615785c305651d661b28758876b0a141da439d81f2186415a82890739204e0f881f900b6071a407c209063d201e4048747031d200e2b481728ff330243d44731850a1cc23fbc1150e31143e074850e8fc715a409481728ef317bc35646d78e7e1b5a2aec5df0ef1064e2ae81928fbb07fc13a822a8f9b14dc3e647d98a6e0c943e6c0e902a91f1e02b805b04b51ec61d28d71006e08a20d2c33b034a1d2a3d0c33b034a069a371c68d020e1b8a3cec33318151b1e1ac85630d8e2faa3cccb5b160204e45a5479587862c1a3c9c28505b910be02c842e8daf1ffc36b44218d621ba4210478d80b204b23bcc5e10ddd1dc634a82cc8747151c1d1476d863e148c043450f8666302c39f850e8917122c293476986ae1a4a14ec29d063d1d8e19d81a501ea0aba391c72300b204ca0d3c02b045105860d381608ebb016c67a446f80b62ca2014c02908dd1d660928b6e8e9f0da4606474b813e08a2398c12905c10b0e08782c2883b151c20e472f8ac6329a395c34706e1172e2b5836d0b951c8e14380d5055d0dce35386ee84330864191876306e51c860cf82ae8b9b0dac320825d0bde107a2e5c5cd0b96107a38ec6d905691c1e2af88068dc70904363cbf502d102e612080b902d11b165f58bd31361142e2858b808d871b3c101831e897b029425e43738f060dca359c23704fe1de2352c14d050e30322d2c0c10b491a6e35382e08d1703d4629426382be0294131464f8d020aca31cc0ef01ea004a317c31304b9109e2a184268c5b0d2c451818e8c330cf467f46038c0a08aa2ebc33b06260a7411445d581f2061a2e6cd53189a018408245cb8fc6313403281728b5f045409e45ad86260c1415845a5817e004a2adc0c10372099229dc2890cc1144e22483ed088d13ae143801289833034144859a897b152c0b144ad8e6a04fa1f9c6a507e512960dc80c104bd082620784110411128e102826489372cc418f449385120c7a247c31f0406166a238c065189911b610080c688c733cc2318063080d118e02b8cf288a300dc1d2444b802204ca21ec43b08e510be02b8104884f0e4c220442189e22c6220fc56b06da1bba20ec0f902c50fd6320859a87e71a7c2cd43f1840634121e0c3470e710eee38b837087730d04052822e876f18fc68243b586ca0c7a08dc11b0aba05a21d4c71706e90e8e19d80f9014a058a1cfc1a103f10e760d0859a871f0a74118438b834207c21c0c19903f10df62a58c6a86f31744477432d8b9e2d8a0eac5c103a9) (q (ReplayFast.packedGroup 6 0x179c60e864d057606ba23ec04f03c60b94010892d070a1a044ec41af846a06ba1d5c2e50476013c0f18021125a285c02381db147e2b5c6a1875b1a5a0eac53f83cf803a1c4a1d5ca17008e28fc56b8d430eb6034e69684f712be034c56142e58476013c0f18021125a285c02381db147e0b9456b8d430eb61d9c696820b00de007400c8a7f13720c5e152827285cb013c0ed81e300422ac411d8a17062e0b9403185e90a120ef44fa840909e60e1467b42e583c6008454d82e513ea0f1c1d58adc85cb078c54d85dd004224b402385e715ba1eec4ec83ab007a0f3c38982e50e350f3e02f80170032257c67c89b887572a6c4968ab114fe00743f543178d9e0c6c18886cb04b6264c326844f0bd22a6a11dc04f03c600844968a1703b628fc18d8311077e0eac53f89f1079e2ac456183c904ba2b5c11d8a1706220c5c64584a113b20b9c56e82c111ad0f26367831b06221b2c2f4850904b619321d5c3bf009e078c010892d142e076c51f831b061217144fa80d118e2172420b876509f62a6c1e48ac3156212a4180843512be0eac569822f042a11f4139899305d61d4227dc0d1009e078c50b8021125a076c288851f0b9e09cc15382a509f612da3b2c04f03c627641df80d103c600844968ac3095204e44dc472581a62344117468182722b0c4dc85831a9d173e4fa85e915ae082c0238767147d0f1e36686cb0d561ab425f82bb078d116636486cb00461be42c38aac878f2dec4f343ab802e00644a042e58c9232ec59681b30eca0eaa15ec6c90d6e297453584a70d0106c62e8804708b21f4a028ca9714f62b2c2f489f4809f2974011c6c90d96161437c4021839a07740f08023077e013c02881b1057a008418b831105ba1464365851f09ca1aba010c3bf005e0c2418b82e50fa217140688d3909520acc0d58a5505ca1f441df831b06120f1c0108a590c22173a0d8c051009e008c1df81e1039a06c452e87250fa329541e18a508e4b146428f84ed005e0c2418b85c501a20e8469c84a9056606ac25e8a6f06120c5c159831105ba280c4e68a55135a0b0426188e301ce22aa35ac6c90d961bea2e7c301045d06c6011805d077e2e3202ac6cf0d9627f2028c023077e1c92011c023009f07940f08a60804727ec32481e103ba1b3c3658a2b004606c42e889cd00a234d40d98d4314d229bc11a89f6804707340f080230faa30dc02785c90ba201542e7404f83ba07844fd8a2b0c92013c0d88b87036606d411a82bb03c21f844c041b1839a07845014055862e0c440e681e100aa0b7c01786cf0d9a144428f89f50b36281c2e181a11446009c4d3809701aa136458d405585ca284a027c1cd03ba07844fd8a2b0c921b3436589ff009e17b417284e10d6a0aec5098b87036208d43e8898e809f27fc0e681dd03c227ec51586490d9e1b2c0278055130e25ec500823b13ee2a8a500c1b105761f824bdc31b0d9a0c44365823504ba06c42f382bb0d6a136c54b404f839a27fc0ee831b0622013c12e85e70d9e1b2c321404f9416013c633897a930f2e1c02a898693ff27fc18b8311039a078416f875093ff07340ee81e113f628ac3248a03170e26024fec5e90c9927ee3e981e103ca008c53049f78bce19324fac6cf0d9a17142cd40238d9e148c18e85190a2227d401185c50e8a27da011c6cf0d96294462c802314d127e65708c59150527d64fa89f90d921b2c52a8a510b460cb452c85870df1173e2e785d1141527e636786cd0b8a166c2f389f794ba29bc69c86b714d527d652a8a690b9e31642fc859f14a21134010ca65004229624f8ca9b14fe0f1449649ed8b46168454546159136185444549eb8bbe17ac0f949038626240a4c8c363132127a63d381ac8eaf043c4208ca68e5b0cec60686c30c8d11f6026847d0e5a1d5a4f3c5dd19bd11a64428469111527962a184b291df003c47749e3821e0d444ca49dd8a7e13bc5ff415d9aca18a4367815c8d330a0434c43bb87761f2a4b8c56d0dfd1e1e1b889710f0d276e1b7898893af327c48b49d58a62207a4e9c9ab122d274630d8d04937726ec2bb46798c4219e436e49bd86420dc247fc5510ae5060e1ab81828e0f0bb447f455b86d2156a1dbc207076d12261ab870686570cac6a8428f851e1222183c319000a1844183822e83130d640c447eb80aa1faa264c34d099119c60a6867082c316d40b0497d8aaa26f42b9473992fa1ce45ca49cf86621b4a4e5c32f02ad271e5d18afd078a2e9a1bbc3770a7108de11b814306262fca4e2c2890cee198242bc857104d1d063a08574938717c42cd4451887e11424e0c33f0db915be2b78808937b2da43df49bb993e0dd24dbc28913e526d62a686dc936735c4201457b8a8207da20ec33d0839120e241857a876b052c1da49b1864a055a4bac33d0c7213ac4ba48898a5a14ac44449af85de1bf24d5c71517611dfe3bf8786935308dc41b49a58e221af2245c33f1a2a1b720c1c55503050a1e14383170512122a4d1c33d09d618e415949a18a9611024cfcd2b056915ee143857a91fb155c612816690af213408d8856815323f4054499b8cfe0ac2458c52f0a6214b4458488d8a5e14b444640c38012001c061448f8676123a459c52f0a6214ac459499797aa2f741e58b0888a316f422847418e8205a24cac557184a05a24c8c3f30ddd25ce365828512e5) (ReplayFast.packedGroup 6 0x40e58054803f009c00081cb003e170c028401f809200040e581cf0042007c029808f0be2013c4fa859d016a03442fc87d5186e01bc52840d194fe276400e841b008a375205ac0690be2320423085f100d21c32047c0270002072c52a406f803a25da02ac5c500a1014e00081cb00a616fc5324053804e00040e5805194aa013e36786cd1385007e00081cf0392072c02485c913ea008400f86cf0d9a29942df859a803f172436786cd14a2007c1cf859a803f148c23085110c2211042c4858b003a106c1c687910fb6185c535866b0cda1444365851f11d2239c4728691096613c400f8a6e809300040e580211229009e00081cb0042245400081cf004e00f60e58a60804f000401389f50bde072c15e8a6e804f0f2c0248001039629442d18c11065a116200fc6cd0d9617bc3554001809e034c000803d140e01445058a13003e1f5461b8026803f168c36486cb065a007c50740278002034c010890d007a281c1e8804f0476288c068848d0fae34b40134051942608ec51180510d6e289a028c6cd0d9602d2013c01d004e269c01c82a5020603542d589c8807b000402780d3007a282c28c85c50a221b3c291831d0e8a289c11d86b7144500f60108001121a013c0698a130b8a00f450783ed060210d44a48979143500f611d8a230b420f2c02489f5007a11341968a1f0fa61f5c2f38cbb1a5a289c029806f139200644d382a509523402000c0510fa61924010804f03b6000448880d3047624dc35b893b1252015415d82cf1a3e241a02ac6cd0d96023c60e891d185e24ca028c021009e076c00080d30ba21b3c291831d0a32144436486cb00a224642e2823b126e168435b85f9127624a43a28cc3124216044d781ae80a30084027800101a6014449b89290d9a1b2c35b893b00aa0f0c48e80b58bda135c35540558d9a1b243658c5912661bec1768c1c80a308ec0274001809e08ec06980510c921f4c02a83cb016a0de43ad8d2d008e13dc36786c913da000435b896904e62b92000c0d300a219243e980550796011c02781db016a065c24883790eb634b427b879b13ce12fc365823f00021abc2f382eb13f2038c4b240018d9e1b24000896d04e7089c452423f8d9e1b2c32183c715e9065e1e5823b14921adc15383c7149902d602780d300a21d6c69686490fa601541e5823b0f36279c25f804709ee0de4069804f03b6148c28c85110a3e08fc05a8ac701c6065a11fc9f5074e034c02781e30d960bac0cc82e50d5e168435b85f3065a00041c88abe816b06bc05a832d0b4225a40718ae4816b2ad4071895680ab014432487d301a6174402781db0d9a1b2402a80b504e60b242e2823f0b422b3205ac0b504e71b2c53d83d118b20de45658a97011a2b1a068c5a307a2360a05ac6cd0d920b2405a8651152d02d605a83bf07b20de454f40b58b8a0c6c18485110a3e034418084b7045e0c5a02ac0510c921f4c3ad8d2d01a6174402781db047601542e280b5047e0b640d740b5808e167c2d080b5154e2b941e984f707b633244b4423f847e0f4c2fc423f8d9e148c18e85190a222a4c55e874519890156027823b00a219243e980d313da015411f83d307a229da02ac04f0476014432487d30eb634b43aa8c37008e034c36786c900aa0efc1f08a7309ee0de400e88f912a62a7c20b85bf044e18c202ac9ed00aa0f446c1848d0b0613fa02ac6c90d9629cc54586b7151e160404782ed0df9014602380d3009e076c02a83bf07a60f441e5805104e60b6617786b484e709cc51781af146d09ce5c38d4305b206bc53983c9150d06be0d7827285b32ae45498509131506be01e831b06121c9205ac59f0b422b9455e8651154d014651d8d4300a1015602786cd0d920b24023804f03b6034c0d782d91a862e1c2e881b5057602d411a83ab06222bc44ce8055154e1f840d889e08623013c0ed80d3035e0b6402383ab0fae34b46a185d1036a0aec35b83cf06210eae4f6823e86231b343658a8f183a2a1a16cc5d1008e06d415d86cd0d9608ec52486b7149a28ec356808f054e28ca11dc6cd0d920b220d7c0d3009e076c36785230d9a0c7428c85110d9217140d7823b0e8a293435b82c9149108ee4fa8a33054e08ec52442a78d921b2c35b8a4d1476179c52286f9089a160451b423b8b8a1b3436482a70d12129c51d41af808e034c2e8804f1a8608ec0d782a7054a2bc44df85a1003217e416c8712835f011c6a18b87133217142e881b505761b3c291831d0a32144436581af15ea1d1455183ab09ee25940718ae106f21f4c65d89e7022a277c02f831087571c6c65d8d9b13cd06be0238d430d9a1b2435b81ae8623011c071807d15c231e41bc80d50fae26fc6968c9885cb171436786c9054e06645728969087e18c211dc23b01a50b261538966847702d411a86cb019506be4b38af081a7013c0f181db004228fc4968a1704760b941d582c913ea17242f485e715362b743dd89d901a61d6c3de81af1325034e02380d285930eac11d804f03c600844968a17008e076c51f86cf06360c443658a7f003a11f412d89930c9a1724164447d809e078c010892d075608ec50b804708fa06bc3ad8d2d09ee333c4af41af808e06bc56e85db036a0aec3a8447d875608ec02781e3004224b450b804713b211f44af84f70e3619240d78d7915b906be36786cd0d96))) (q (q (ReplayFast.packedGroup 6 0x125c1b847138ace11fc1b68d4d083e05cc4a7870d89da13c428447038a9a11fc33e80f90dfb13c425b46e586da1a9c3984535890e04840778b70815f14bc29a878a806f0d142a68037035e00ec05783a50b7a17c236bc40f0b351b3e09582e2892f1dfc24b458b97f61c143ce858b0f5118c62b2863089e70c8427942f585ea0dfa35dc0f913b914461a585108d6f0c9c6ce46b58ad22c6224cc33519b9125e24b8503093104d62f681348d5705644a581028d1316940b9433d883e0fd4593407f883a03e4142833d05d61c841578001076a01fc344812509051a2614282eb0e421d64009468185d62e2a11ecbf7100208f233cc27500f519ae1ad827903fa30640db83130d1a220c12e4651870a01122ddc5bb0c0e166a037c52d00dd193619d89728c6311fc27784e68c2f152436e42d783ee00bc0f842d185ae0b4418f46158bd609646bf460985162fba2f8c3451369179e0058007026514de4f4832a82732d3409c8b02843309a410c421f8002087a250c3210c59054e29b8152879b052c3a74069879a01a2185c30b120512462b484a087b3002c248432d86b60cb2019c03307b1176e2a4867887e3187c1f8442188421ab2251c5ef0945098e0a4826284330d2410c40298b6200a2143c315050d175e2d9894682c316cc0b045cf8ace324c27b847c87770eec2b945c58d9225122e0c36b063d08f6465823d17d5162e331858a8b57107c128810484e30bac13843c1864e0f043694535986a23fa14ac29505f214d22d1c557194d16863fc83708b3f1a5c35d459d8aae14bc2b9458b81be27722c4c5550dc9160e26d84fc835f15340d7458186e21fbc35e4295852a1ffc38b89bc88b311641ba451b86c607fc130814906820c7c145828d03a6130604c809f002510f60cd81ee878f119c4424271836e3212113c615108905ae239847507de1122022c16b066a0c540228b928323146c29084e30b0a0a0a0b5c3c906ba13041ae8335008a0f1c11382b50db207fc24985bb079210f42b6856104e21a940b580a30f42027c0c886630df20e042fa8ce5083e1a3445886b90aff1fb43d185718aa615ca138c227056a16ec36c86a50c0a09c431485a5014a05fa2b0c261148e096a21ec3c7008a10f42b082270e3915861ae83c9098305f4606443d86ba0f24606817d078e0d740ff8335079201143528227056a16ec21e809d0146187c4bf816b09821f1c4f5443d808a0f1c11382b50b76198c308808906ba0f2460781ff0d4a18a4302804902d602cc04f843d02f21bd42b086d7113e21d43b888368ac320344118211102910f644c86d710390f1e0ff8c1683d7189c37c4191993a018418e404583fe0f2419a835d008a175c183831e808b07fc02281990e79011601983c906ba1a940ff816b066a184430280050926011421f85bd1a6e1582022c0450b0e10f2022c1ff06ba15c43128d3704b616cc2ce83c90c22001460682a1044e00cc0ac86a504160a4c1b78235070206e403a80ff077e16042bf83c703d60644022874d0ed609ac5d045818ae20d740ff803307921a940b587fd06ba15c42d9838102b205fc01981ff0c4a34dc12d81b900ea0efc2ce8227020a160408e8029176516064458465112d15c61ae83c90c2200140ff8335092600cc352816b044e18142608cd90bbe07c22b7c5a504c1158666c825a8a331cec3ce4511914605a2235c53f072611ac27a851d096913ee31383b889ef081c4e844f3922e09bc3c044a78aa20f6a250c4870242139a248c011001e268a23ec6a30d3a166a22ccc9f0ae5113e1a686930e2a0dda226c3450a9a03dc62941d383fe096c60d81d3045110d64208168844b1c145fd879d18261b4a10fc21f044a0c7a20dc5e10cba166a049c0790126356a1f6c6050bd2166a1edc52b0ae500de01b8451074a170436e413580ba04d21e4c02307910f6606a87b887a71b3428886c90a3e1a0c31985c109690f3e3198d1109690f2e2f281ee8793297436486cb070a1bea1e3c47f09de12ca0a9c0e902a50f0e117822b00fa31121d5c361114d0c161898305055d074e2df8a468007074c00143a7801634821c8c65512550e362448bf50ac10de6192872a86ef0c9448b431186b60c42196c2e919090c761ae827718510c5e2b782be86230ba467d4309870e0e140fc4301865e1f32172c5530f69084e5dc8bb307862ed2012c213004908562b6870082af0cbc10a8156816b09dc05a42d986421caa11dc53104750b3e2b6894c85930f2c58242bd8222265215dc573064e0eea153c4650ae90a9638187c084e7345c082423f81d61d5a11dc5710f4e0caa0e4c1410e6a1e141b841af868a058a0cbc335050a0ba41594167850a0ba41ad82dc80a7014c13640e38166059a069c0d308b6113459b40d39736113c59c40d184ee30c2027c04f175102d61ae8cc0815b0d9c43c408f8ace149a037c55706a21d02034c3d10f2901561bb826c80a71c143e0857680a3198c35f404f975e130c5ac40498c0a1824130404582b2169c0568011041603fc24682c4807b16ec36c8d12804f0eb427140218ada1be200fc6cb0d921be2000c001003e0efc69f808e803f009c00081cb14aa00042f88021003e01240e5804f14b2011400081cf0079011603489cd008a304462c8a69119a2972027ca590ff62972010c0210002072c5284021804e) (ReplayFast.packedGroup 6 0xde2b681850ada25c401b8091012a1c5438040958d461a7435383410ace0524365847f0a8e149c126856d02de1c04178810507661f4c239809509e23504210813502722d7204ac3c710a21e62048c97106da00dc0a486cb0ace11fc2a38527049a0d04389870d083e00441008099082204a418f841d05e2323c2c8809109e236a4259809517861edc5e240918ada11cc1e38cb311f500ee48782c9080100de2b68185007625c42b386cb068205242b6836d020a035c4448473012213fc05e8099013e057c380803702761a7435184cd09ae1d3429385f1082a198c05586c309d610bc20185f501e904ee2b689710076041406b8091017a1c0401b815f02b2027c27f84731112159c3658149083e326c03b877509821a2421784030bea192c2f8866301eb15fc35f40bd8ada25c401d810501ae024427f888906da0d040a482150a9a00dc0d780bd01ea1e6c20f40f592e21cdc0d7854d0ada11cc1b685670d960d040a4860b0a4e01dc24380f5085e100c2ef864b071e1cb207ac1af01ea037c2b6847306820524671831f071e192c201806d0ae2050208bc6c308f9035e25e8701022e1cec3ad409192e215b401d80910d461a742b386cb029211cc06b8099013e057c10a80370e9a17c409d80130a6a09443aa413b820a10bc031806108020f1c6938bcd17aa2e645ee8bdf132e2d7c58485a90bba06c42fc40d78ada25c401d8091020a0db41a081490b26056c380879b017b035c3ad4091820a159c1a0850909d2139c2488701075a0ebc24284c10e9a06bc2f8804318a216ac6794043845e08b401c8ce2807715b40c2810712e2159c36581490ada0db409087d501be00ec27f84db099e136420f87010a9a35146aa8043022e1cdc4448473006e191c2ae840300da15c409d40798aee1f2c1d4887e8087040c00484150e761ccc673864680771f5409381290f2a04844b8836d068205242b684bf008601e401d869d0d46024407a8ce3053a08c43a6870081230d040a48bdb02061db4361847d0b6a1c0201dc1290f2a04841b685670d960d040a4841f1b52138c28684850f6a1ebc07a802d007616443b6840107ea192c0b540798242159c365814909ba13841d6841f0e0215342938d550c8e1cec39b87a90829010e0b281510ada082c1e3847515f62c5c3da8b090e02005c59f804303aa01e45e680910e5232ec3a980bd046a172c5cc824317c21e3c5ea83c513cd1f563ca85938ada06bc38045918b1e16422b8c7350f8615c22c8c5930b220a44657450989d2107c28481048fa70db42b3816d010a182c386841506e62f6c36142518c3a02ac2f840d782da05241b681ff0b8a159c1a080d704a216ac1b98bda8e6f14d42b38737013e1e543444737868205241b681ff09261b2c1e6854d035e1e6c1c78737083d182e305893e8f371a74351874d09160e3c36141178a6a0db42a685670682029425e86270e661a2c3cd84430cf60414101811708fa1ef23e8c4ed12aa1b0c20a47bd89da13a46a3851d0a251eee23e84ec871f0c4c1c742e7850a0b9a30fc6250c3e166a35ac6b500251ee6297852b112112760a484ff093a104462147b582da061213ac1ff04ea08a208bc4bd01de1a2c1a08149022d110e313873318a208c208bc063022e338c24941178d1612f4052854b06820524031863919c6104414e82310c4a187c2cd83ad079211d42218117088d16f63278819090a13b22dbc6a90be5118e671806309d10b261d28d710b6e16f4231429d80020a72034cb0b00d20b245e447af824e353467180868f2b02643ca476d990600b4202468986d21a220b7c34102920484093816f02da35344ac8ce301321db23adc6a5127a1d6a3d4c00902051e9e6aa83f08f470e644f2479b824e05b46a686b599c627ba1d9c7330d9212f42a58569029211fc12684ab0a4e10442078d4d1886328c1d986b48f2b027c6a6474b83fe09d43a5479180ea1e623bfcd3f0a1230a23a7c569017e1d3c2d24771813e1d9e01681ae8ecb0ecc0e085f28ec7040c0098099035d1d6e3d781028cc31214330475580221d3e243827c8e970d043a5420d845208b42d9820c8d9b0c145a882b48d57066460b822d0db216b2352c00f000e040a06bc14903fe1aac06b85c48adf19bc35f449781b2096a0c6c0eb092d062e0c5818d0d990d0e075813c834b0dac0ff81490b8a0d0c36481a502fa1a94249862307ea15ba3a6c6230c3a166a3a2c2eb03320a141da83050eb21d8c10080ef00251b86169865d115d1b36385858c846f1c1411b463b8d9a32222ecc28b0b49117631d86e10bb21172212c089071210923a0c93d052118be0db82ed015a02cc31742a58a5e0a942ce42c38586329a39bc62307e9036606c87368e1f1c3c3c5473d8ca630d41ed473780ca04ca371c28505d61b8a0abc53d0e6e1fd40ab88ba8e7707fc13a84fa861b0c3405c47318e86201412088d30d1a041c18843bd8bda0ef2392c40f082211f4389469f890a166a1dec3bd192a018c082412591b604921b3c3670d3e1bba390c4850a751c3620f847f0ad6041438684e68e3b121c00944578ad235340b94451988e06ba0eac34508ae075422881ae8143026c05080128b6b16d42d985f08dfb151c23f86fc88af00ec22b8b730be11c5623f85470e0619f446780f9083a332425d445188a217c224bc3210cde)) (q (ReplayFast.packedGroup 6 0xdcc353869b05c60c4c03086150785035601d84ff01aa04040bf40d584f604a409d80858df2189c48f8475088100ee064827b00761edc3f0828306f60cdc2b48175127a03fc042857b01aa1be439986cd191e339c48985c509da338c1d485fd0d6903562b4837b04f60cdc2e587a303de17ec2fe819902be1ca2042c0850df21ccc366890b08c60352042c5690b9607dc0f785fb0bfa06641d4815f09cd00ee27f83ce80470a0c1bd827b066e15a40ba812908e6243c675803b004602142fd85fd0f5e18ec117864b07fd0216487893d06f609ec19b86b50f1e031c67184cb075a02141e1863b0a4e1d342a7403b921e24f4239803b0592018c1d6840919c617f41e1863b07da0ffe3a683fe88a304a42b4837b04f60cdc005819b061207bc2fd85fd0f5e0f0c31d874d148e0ffe1b986f887d7255427643d38df2083c0cc83a909da255408b410182ea0322061c27b0336030c18481ef02ea17942ff816102021e621e7c5e30fc213a4162c13703ee178409c41418d4e1be2019c3c90a8611fc13d833705061d6c23a82b50a4e1e9c20880330b2615c457d819b028224bc1cd84bb0c4e18941828c230d06165c40940338a860ad401983c908fe12f457d84a9093a0244222805d0df218943dd403388fe00cc3f78074856b159c0f5850a84370eb42db415d8aee12b43e140d587a63332018c4f105061514364847f06f609ec19b8527006232dc03a8593001a003c02e87150fa100c60048031005a197c20a84bb0b2a349a043c1af18860804043404388fe151401986f30fde01d402184e7163217b41ef89130965010e141854508fe1b2429387ef00660dec19b80430102115c1ff8414808711fc2a2803300ea0a0c364837b04f60cdc355804307be1db43ba84508087151423f8d410966035436c8042806700c401684b480531be42b387ef08e60cdc13d837b0af211fc03a815d0052139c2c98159079d00a619b827b06f61be42b385790fde01d41df828308fe1cb436583eb09c633bc15a85a7006602040cc821b023a00a427042b588fe138c1df8283091a0dec19b820b079e05fc2b887750102066415a849f023a0b14270cb3b1792116c5e843cf88fe151c37e84c1173e0f3a1f5c3eb07be07c40cc819d043a00cc18f89310971057614185670fde0cdc13d837b0af211fc27085930a8e058c078815d008513862b387ef00ea0cdc270876d0a8e05d40b180f10f19138613d8337075a13841d586050ff302f432347ef80b2017458c45798056001c0cd8c4d045a258410741b18fa61be43998627123e07542bc86a90362328a3f6cca3075a17ec20246dd8a8a1a84354874d02721b7416982031945183e0958608896f1514278847f096e12d436c87ed080e17ec6518913040636a430747ed8a8235f40fb47eb89e211fc37c86cb0ace1cb40fb81ef0bfa066410e831f12621fac58c8d3d1afa2f6c25c47eb88fe00cc4ac84b91afa138a3edc21d06110f2e13d8007033619141e583088faf159c23887a983ee157409c410384f6189c48f87330fc60dec3ad817f097a1aac128822d19ce040c0ce87a88fa7159c1b986a70fa61f560ea85788fa7066c48f89eb1afd1ede13d800703361e223dac27b02ea12f46918c471a0201945c747af8626080c17087a98d42166a3bac5690ee9197632e821f0be11dd60908ce30ee91e2618481ef0bf6071a21ec43d08ad15e617187a905c1110613d86f90e6615243138789088215e428e85170f3613b435086a90b36349c0ce83088f530a2c0de80f48d9b066436647a38ace0dec13d8337061207dc1c0819d189a057c0e081910e51178e2a085e28af70f9c2bd466785c60b840e78666851b0b8c17085e5039e0c4c146874d0455050e5fd8705028622a23cdcd3f0bc515ee1f4857a8f2b0ebc035478f93660c2221ec5cb08791d6e051875a8eeb258c1e284e28edb0dec13d83370ae205fc10080870ad2305c29189631b5118263f1817f0982056409186088eb7027405285708c8b071c09c417180ba317c0b845e38272178c0fb4391845a1b740ce81cd07221a1a302c5d70c0a18a43798644827307dc09c81ee8b7307dc0f785b919651d4e67183c289bf15a40a586cb0de6107c2a784de8e6f121c67183c48e5b159c626854112d504d6068813504551ca61d484ec8d7f0044005893d08ad148629083a88d6b018402b81f68cbf00240cd84150b2a204a2fcc19b03e117061c2803681530c4c10080a884eb07fc13a81d313de066c33880128b7f0d740ff833701a2143402486288b5308b4114861f062619822c9c17f06f6200a2bfc14d18b515c60bf837b08ad083e107822c8a3f05fc0b6894e82e305c40f8441380ae32421d9c2030026104c1d9450d845e16fc11441038206075448d45098c76187a26bcbe90c8a187c05e449186ba0cdc3a88c9d016a30843fe806519b20ffe62486c2878b147c32f831e8767004c26080868753121432f82f18d86166a168c12319c60b42126c0ff0f31090e1ff8031080d08c668a866083ab04ac09180f48363032c1f8415f8dce057a0b7c67f0f4505ae2a4848a82bf0fc423e415b87ea173a0a0c39b0146111209dc6a70a1104e62dc85fe826b00d46754037806e262207ac6b5013a004a073c2a31036039c43240d788ca222a05ec203045d025636581ff0b81024605286270889) (ReplayFast.packedGroup 6 0x1dc42bb8bb700ea1f143e184ff00821e7c388803109a601ac2e487650bea07941ea83d7023a04643a4864901a606cc0da803d05821af2035c88508ee01ac0f88c71042501ae2da85fe80d3008c01488c70ada00dc13d85c108ee11a40bf828306f6014419b85670de6351c2bc8075001a003c5db84ff099a151c04784150d86181c0be895480a300dc13d8170805301a401480370ada11cc2a0806b0bca071c03285fd0b821edc06b802304f605fc02886f900de13c43cc86a502b21aaa037c553080213a41c483a50d1a244c38185f10c2201bc4318871058620c2037c5530a5a15d43e0877d084501ae3c784f1080d01462b68283006e0dec2a0847304f60cdc2b386f3189a11c4006800f038201440ce81cf07a608742604051806e1bcc2b386cb004615b40bf828306f6154c2e0827b066e07e410685f50bfa169c3f580ff133e16f2014c0690b8200dc13d81f70bf617d40f781990336067401180e7006e0dec00080d70ada154c141817f01fe032c37c806b00521e5427484f10aee1d8c12887c30b361c44028828e807b2c7c5ab823916a900a62a680d70ada11cc0838029007a01bc278825081ff15b41418037066e0dec29080d70ace1bcc44685750f861c4408b83ab0d1a1a7407f842119a61ae208bc26307d503fe4ac811681cf00dc13d85c100d207dc1f380d70ada030e2398bb680d7244c32e86ac80d3035c2b6847300d622142a085c1006e09ec19b856d079601a42eb819d03f233b42da80c30df101a61d08b9100d1030e2b6803700461704141817f01ce0dec2a0827b066e159c3798c4d1a8e00340e0869d01fe073c061820c81ff003c1bd827b066e0c24271819d12aa0bc2073c37b079209ec19b87d712a2019437c831f0c8a311c2f287db035d021e638806880d7170401b827b03ee07bc0ce8c270ada008c2f181390b7206442ca83ab0df20f2406b856d08e605fc2a6806f09d201ac6a384ff0a2e021c04c80c38b4e1e62037c107005200f426a8d450eaa1054006812c807b1ce459f402990a6209c037884c804700dc13d83370ada052c1af802901ce0bb40ba80c319d6008c02b80750d7e040467187530df2032c26582290a1a18742cd81cd03ca086a011c03701ce0bb4014856d007a008c27f847708d22eda061c0e7025200dc176802906be052c13d83370ada001c1648451007a11dc23480c281cf00a401b835f0ad2052c13d83370ada17040ba816d01ce33ac07f8203045e08a42868c17078a000410f824d0c3a1b6c4a1424d8c5216643a0420380ae11b207fc56d006e15a401485c106be05b40738175007a11cc06b86bf0499039e07380730825039e13d87b70589010e0cd86f90b9615e40f74029806e0d7c2b4827b066e15b40b987e3070a05d40908127040610f423980d700521bcc06580e700ea010c07f888f0d9a0a8c5a5404389e2010a073c14b0b8a039c0cc817d09260e040f785e50e99039e0a585c50ad205cc09381210fc61a141488597038e04e425b80e7169500a62b481750fc60e1421e857106be05cc093814b04f60cdc37c86cb0b960c7c28f8199182e05f40f781f10102192c03a84df07fa00a228fc35f02961b2c18f856902e604843f1896305221ddc1d5443d84f60cdc0d3854e840700dc1af856902e6049c0908175070a1f8c0a5827b066e15b418d82030402338c21e847301ae105428f854f8f6e0f2a28fc19b006e09ec039802b15f608b435586db04fa351423f80e7169d10f62b481730242049c67182010fc61be42bc843c8a3707343cc450b821e21ca1cac3950c4a06742fe85c681ab0354274445f8aa6117a271c2ef07011386101860289970d6c31d44c18806101c27887b0896b159c37384ec8967028c1ae81ff066e0a0c3ad817f0bb20c7a256c6f90e6615242e186870f4e23042cd877f00ea351c61381bb03ed12a66a28bb6893b00dc2b681ff066e0d7431d83a902fe1be4364848d0b8a0a2c2398277070a0344122849d02b2339416a87c70f31123613b80b50386146a1d4c38502ea1f8c094813507520b4e0e282d2826b09dc0ff8337026909f636d861d04f90ee61ae827703fe0cdc1c28283091a18ec0bf861f0771127e3d5815e84eb0d7413b8337193a1d6c0b9812704e912761c2848d02fe13040e186ce891b1f8c094825905c5118e13b8c9d04c616fa047c6cb011d110619b8063075a338c1f5850d08370fc423e83aa88131d3411743ff8b6624021f6c3ad0bc213a21f5cd7f0ff10f3e2b38372878713c43f641a78336069a1d4c74d0df10b763f083c507d50b4e35482e28593066c0158229045a0c4c34d82dd0df206fc31187ae851b032407ec28308fe09ec19b856902ea05b407e84f110de147c27286550bda24f448780630c3e1d4a07ec2c507521e6c6a3403d850611fc1bd827b066e15a40ba816d051a13c4272851f00c624f4487875319c633ac1148c170002087c07e803d12aa12e41ee82d2851b05b42b4828306f609ec19b83c9058a0b4c1d4828d05910ea61e486a70dba1be2169c16d02ea0dec13d8337061207dc0cd819d037e33ac3d7863b045e0b4c3a682c98e1a1be2162c5e3058a351a09dc95d0c8a33f46558597182e256a06ac4850d5900ee06480d5007609ec19b8129127a243c08086f90196189c1f8875300c21ad43ac82e30bfa106a080c1290ad2)))) (q (q (q (ReplayFast.packedGroup 6 0xbc01987330156339c3218760806701ac2b6817f01ae00dc001806b001a1bcc01786c906ba07fc19b8149091a18ec0628c8d0ec60e1424e805f05a61d32017c55304ee07fc026803309f6035c444802e80d700dc001835d04ee07fc19b856d0296003437981750b8a01343f1863b05160ea449785a4809b2754026400d8f72154c2b987c117f6003202dc4b301a100be0c4802e80a31b4c43a404190ba02ec41c402397f6008a01ec85b1802212a01dc829180220da019c839112621ac11f8876805f342c415402d805e00b418287a08063342c42e402990e6278c41a402396c208da006c8670f16226a001c0370ada000c00680230062032413d833705da00a40398057127a04040f587528063008c0068003006e15b40648029050601cc02b837b04f60cdc2b48203127a031c3a9807d03d608a460b844105ba087a014c0c9070a00a2011c00d000600dc2b68023019209ec19b835b05da05b40148057059201d2014c0fd0075008e01184130019008e1e4800d000600dc13d83370ada0e141bd85e30796008c03081370c8a36342f2813b09c615a40b6873709d9008e1bd838504f6008c0f781390df20664399828d19cd003600180370ada00a4006835b05da1f8c019807100e605fc3ea80f5097a1a9c07880308067000c006803704f60bb41ad856d0fa606c4018c1030df10036014800d000600dc2b6807300e203d4243801106f61d6c2b886bf097a03bc62380f1006207ac37c85f1121600cc27684e907f20ad2019c3e507be0242018c5670de618cc1ca815f03da13b2006c003005200dc2b6803104f60e143db803301960fc40f586f90e660104006819902d607043c4400d8e6600f4673800c80830e4c1e1400d838e00342b8403d8e6609ec25e84fb040200f40e08c4319cd00f60e38ca30d4900ce1bd83850a8209ec19b856708e231343d181c10bfa073c035841a8063000c01480370ada09ec19b838506f61edc0f781f7000206742fd8031019607ac37c83f10e66328c2cd89130cb200cc01e8191063e08042b8403d875e0f8c1ee80f5088a087433840338a9202943da803309d21ef428b851280670f8c1ee8090806309ec19b803c8053000c01b856d005200c43f181bd006601d40bf802d097900ce13d833705da0d6c0df803300820b6c0d8808480831f54051819b03f2349c2d4403384f60bb41ad87d2806300a4001803704f615b4018805b08de1d7403a83ab03d6247a018c0310b8200a400180370ada00cc1e3847510b2227431e8bba806709ec19b85eb0eb6135a018c03706f617040148541000609ec2b6856708e231343d181c100dd00a6001803704f60cdc2b6802906b60bb43f1803300621d6c0bf86a90d4e135c2a581eb0df20fc424583910bb60102019c1ef03ee06740cd8c2703aa0b8a014c5c1000600dc13d856d0052014401981e503d61d6c11640338ada00dc00185c1005209ec0f885f9033201d40068571097a00cc352405186f609ec2b380510aba1a8c2fc83ab0bd201d402cc0591a8d014613d805103e201be2ff875b07fd014613d8337033a00f60af83ab0eb60faa014c03704f617041bd802303de066c2b6847500060cdc3ad81eb0df208bc399820106fa15c2011c5670f51000e01180c9006e09ec19b802905da0d6c011856d000601440398071050605fc3048087007a06fc0e68229045a0c4c18d82d10f5e0b843118140807b09ec19b82ed06b601c4304800500de06740f2803d0196086c2cd40878d860a2c1d9403d866e1bcc353803d04661654314822e80df07c4116820d0bf61d32028c003006e09ec19b802905da0d6c2b68051037e06f40e6806b079e1be404386231b4a01ba043cda5045901460118469000600dc01482ed04f60cdc018868d0d4e15dc3df8801106a090444e403184660b8c0d38cb6800b1a844954003806e09ec19b802905da0d6c011856d006206fc028800303f217f403583cf0df201bc30787af045618443a680050c7501be114822d06261ebc36c874d05b61982035c4e10c8d000e0de81bf04f60cdc176835b000206740cd800305a21ebc265831f0b360a2c1d9817e80a300a401881bf006e15b423b8469110a34fc03481cf1a4e01442ff803704f60cdc01482ed06b615b42d983ff0df217c430789d50cce21643468183113901a6043830880a309ec19b82ed06b61bcc35385ff041a16cc3078666806300dc13d833700520bb41ad80230ada07bc0fb819d033600c42fd803d0df2010430787950c11010602086a10b361d3405e4041925608cc204403d8ace0dcc35383eb0c1e0b8a018c037066e0d6c2b6847708d20e8461382df04660b8c145860f025605fc11783b30c52221468d86f3138e15dc3df804110b100a601180c90b82008c01b827b0ada00a4018846f039a07643ae88130756163c01e847301ae2edc2788889009b227468588728083227411e8834807b016c01b83370ada01d4015802d02fe06bc10740318046035c01885770f7e2fdc41a88730e5e2272018c0d70ada11cc01480310b8200dc13d86f3007a13c41fe81f1033218cc6698bbc807b00f401b827b0ada11cc06b8031077e12fc59f8bd517322eac2ee89e71a96013201ec5c10ada11cc06b802900620fa45db40318b8200a401b827b004615b423b8469110a0144036820b02fe231c03480cb0df2) (ReplayFast.packedGroup 6 0x213c04a8905005e149c131840b082a107c049859518c900f6140837e8077225440b853710bd00a6011803b007a05d42968028807b00cc2a88277066e00ac06b86f30a5a15cc03b87c0807700ac00280ab0de6225429681750aa215cc3e08bfb0079008e01586cb0ada00ec1428023017a303c1e681490301008e01d802b0d9614b40028023010a2254427800b00f220b2042c989004700cc0118175015e20d2011c02b007600cc379827b05d20cec01586cb050a14b42a885730f8202bc06183b50152207c29685510ae61f041c187050f7e0cec011808511220664163867f041d030e4d4880c815f14b40058858807700ac2968005018602bc43f86cb091a225405985510ae61efc3e08bf717f60c0c0ba86f3007502ae015800501562252061c0af10fe00ac2968175000a22542a885730f822fec379803d8076002c01e40af805614b400288950aa215cc3e087050156205c165885e81571bcc29685510ae61f043828867065602bc4104085828a11ec3e6815301d2021204ec34705ea1caa049c54702c6109425d405b85161d2c2d2805a805725c4015889c810b125417b8418805702140ba80050a5a22540158834810b024c29685550ae61f043828084812700cc296881f035a1efc3e088010e0a075c165887310ce02f43b4885880ef207c11d86d510d100ce002889480570d6415e400b86aa0af2002c88b01ae00ac0028033013a024c03b80ab006a002c3f1403586461e1c1a38872801705b41a2854d0d960da40a586a7079e16ac31f825704b21d3c31d800b07ea16d401a409d8066024c379887e812701dc002856d105d01de001856d0066061c37988450aee1f043828bfb04da14e44104035834607ca019c4650066000c29680350126212443b832300ed024e0668323013900d6061802b000a00cc049854d0d92000c2b48369029614b43f18035017e038c2a9840b13760eec13382fb05fa1c9c0db84790192149a071c323064220f2049c00312de14b4049855513ae15d2061c9db0067035c019800500a705d44b84033815621fc002802b000614b402985550aea1efc3e088010e0a09b401981290185034e0a587e3025201841298166806700cc40a40cd806620fa064c60b018b032420a4035868a1f8c06080bf025215a41b4814b0a6a0a14062800f0c720b9c3448881006a1aa468a82b681870bb4335409d8aaa0d341dd4077868e1e1a002c835000a15b40c28557000614b42b987c117f61bcc04e4005800a030c03b406f836e01ec12f820704661aa43214005906a15b40c287f306720524015835d019a1b243df8bf70aae329c069887704f20bb40db800501c61aa4037812302560b5418f849b040a16d4009800b03ed01be0db82ed04f20d743df87a503fa20ec18980b304ba18d403740e3836e306416f810701c60c2a069cbf70aae329c0158873070a0e1c36240cd8f822fec001809c81970d8c66e407780ee155445f40c9840e0972062c6c902920d141b18285063e081444081c50386345431c86808187155c03b40bd85d20112015c02b111502d631e897c8057035c01580ab05ca226a055c0031089028e3e08bfb013b226c29c88448127227c1728848812319fc07d81a8810f03cc07d8012810b207c13688448057035c015407d9a2a14ea029c82300a62122015c02b113a15dc42c87bf10021222015c6f3005501e61a0874480ef14b41534017802e024a037c46508bd01ae155829c80d30cec1c7406186b6126202fc0031129016e0ff8678809b0d8c138404584ee011201cc3250b4100de29782ba8067155418b402f88ca21ea015c0030c02035c03c400f8c7206ba006c1ab007200d40d7400b80561d9a001c037000609dc328800d0ada00cc37c85450d9200dc001800b001e0d7413b81ff066e0e14141817f0c7613ec23980d7093a1d340e282d3063a00bc2544033801600dc001856d0ace0dcc35386410772002c01b86f30ada000c006800f0aa6035c44685750f7e1f045fb8bfb00760d7413b862e801f0d740ff8337029605d431d800f0df20ea4364862700b5003e09486a70e19002e01b800304ee07fc2b6800b001e00cc37c84fb02fd00ce007800b001a00dc001856d0a8611fc1ae827703fe0cdc1c2828302fe025404784bd082214cc0668c430b2e21bc3e381b90271003e01b80030016035c2b6800d001e1be42a286c908e60d7413b81ff066e0e141418491063e00cc646829118420c7412280610452315c0e781cd176e13c403b8069110900ce19b8c9d016a1ff46108a470a66146c3ee400f8de6159c365847f066e0a0c0bf80950a8e118c0478c8d0c1625541d5400b801a11fc01b800306ba09dc0ff83370ada052c2b4800b00661be42e081eb0b8a1ccc06887dd123e19cc64780cd04ea02746a6800f095900ce2a1814b08fe09dc0ff8337011e104424f892f0e25002e01b8569001a05d40a5847f00060d7413b83370ada002c37c86c90a8a149c0178c9d017e09f409a402f9842182c64d81d2801700dc00180d70ada11cc006817513aa00bc2bb87c109e20e140a58337012a07fc0198c9d0756156c3a88bdb12aa002c3c8403389e21bcc0ff82770b9a1b2c0ba814b06ba0cdc373870d024e04843a884d90b2216fc2ff80891b4a01a40a18886805f0e14061400d806e000c13b8651006e000c035800d0de6)) (q (ReplayFast.packedGroup 6 0xe1430d843b087e0e7425c84fd0af6010205ac1630c9e1664592408381be0d542a881110869008644a808300fe00c400380b9016a008205cc56d02fe1c5405a8061817214ac03040bb91820a8443740b5800600142b6817f0506159c1b086cb06aa155c19a80b508fe218420e80f9081e082449a88c1092619fc1e3847d0b3615dc1d585e90f7e088c25a40b58de602ec05a40c393c620fa05dc52f01730d5405d88c2816b0d542ab80bb028e2fdc3df83db11e1024e0498824810701fc01880070fe6020c0108003104a159c1b086cb010605240018005066a02d423f841d01f2218449a840f01c619fc33b847d0b360a6c14f83870756177c2f581f0816b20dc049c3310aa61cf445e40838e2a20cc29586f30aa615cc3df8801091222fa030c38d11e500c6425800700fe003c3f98031104e018442e821111ae0d6c14282e901721efc2ce885a80c3209c03080f90106225401588d7032e198c049852f10b5024e2ab8573057a1f041798bfb0da6216a015c1110055020e03080f9104e020c46088d7078e31f42d14061904e155c03089e30ae6235c3df8bf7010622540c782f310b61cf446e408382921b2c00483ce80c314bc29588de806315b40bf868b02921b2419a856d006219f446785db0e2a107407c861b06f610ec110843f0136260c24984b90b3613f41d880418bf601c42014031904e155c01883db10a900c641386f302921b243df8bf70b4600c429588e111aa0ba4049806080631efc41386f310ba0d6402082e900610106461803106b60a1405c804080ff2c8c003c00710b100c6018884c800f001c433405393aa02d2021c3bd095e107a01ec1150d2e131a016c1a11335001e0298007070a0e1c0218003066a0db4365814b001e066401682850c9a002436187590402107c1f980c702c209ca016c1990ad60db40a585cb007a07bc0f88105085e00b42ae893d19e6338c249861e8087003c2b586f302ea0cd41b686cb029603bc346838513aa010c2a180c3112a154447f87bf0f5a03a4142806100fe038c2938479098e041c082890f130a020c00940c380f203a2021c17513aa0cd42b586cb029603a4142807901860184327889511de23fc06b81070085032636588610d3a11f420880c90cfe1f3c05340ef8de605d419a86cb0296107c1c2800901d3275442288731136207c0fd8331069e1b040a285530ae61efc35987c080130024306806081cf226c40f8217111d035e3df87ad061e223a003c00710fd014e06b8053103d038e291880e816b0d5c05a40d7913a0d5c31e853112f903362a4867d119e11fc0708c3a80ff047c241407985d61b92034c87303ae22d2003c00710b1010e2be8104800f001c43340378ad20d14364814b089a21842ed8724800f00dc1b7800706de18044ed8069112a154422c852b111e233c03f841d0c22022410c8043107d01a61b786010e2a0334295888e800f15b44ed800f000e0cfc364814b0c4e1ccc05284bd07461bfc33a867b17ae03bc03482a9055a01e42b5848f0886172c2ae88f519c500de4ed80d7000622542a88349006e226a06bc0d70692154c01b40d792de0d241b7856d108e154c134800f0f0e0eec23387b9110e175403f88c110ea010c44a40cd8aa61162064c445190e0e6436b40bd898604f2055cd99136e0fd2051c67d017a041419f841f094a097c27587c901460aca04ec549009a0bac04e80ab1381031633e886e81570dac33d80aa81871ddc1b340bd817a186c310815b08fa19d439040bd8a9227041db816b0cf619042e740af8c42122a055c675013e0fd464284f7038a3452054c5db0a921b2431f86410dce0fd4651848113e61bac30b84bb062a0382051c5db06d6152436484f71806097c18983190376126c651848113e6185c25d86e901c1027e37384f707e5027630d862107e502660db8084801b0d142a68bc70019025618982890ac1024e189830c810311f439040778666089202dc1070c61010e34b81150aa22fc422c87810a061c6201ac11505b2358c3af402b8056140c4f1400f801e222a015c3510d2e064a011c2050025003e00780230056001403b804301ae22542bb87bf0f961dcc38b805b010200d404e883e810300ac011800f00ee010c06b8005112a016c2b5836d0d960dbc06b89bb0c02099c2bb87c30e6a1efc2a8854d029214b44228323081606dc1dd82fb05fa1dec23c847b0a4e223c01781af19360204062405b8aee1f2c38b87bf0ee6016c04e887280b715dc3e5805b0d961c5c42c8349137a01e4433405b868a052402d8094810b0bac3c9407780460dbc10a4043859e008a014c33b0769003e4ed80228013134432385eb0659001e0048007013e003a011c023005221fa017c0df01ee03c409e81070d1100a60158005112a1bcc2968551014615ca011c023005200bc43f403d8e4607ba017c005005e05d429688950aa215cc3df8bf7007a00ec42b403d8aa215cc3e187110e6a1efc3b9833b001620ac1a785af0b3e0dfc06f866304fe066415b402f805e00ee1778044805f00ac379800500561fcc2b683870b9615ac1b0833b05de06640218ced03e2175c2ae86290c0a1ac420f4029804600ac365852d000a00a401d8149068222542a885730f7e1f043e187730efa1cd4436885f022a278c1a1882d027a21f42b580df0a8e058c04c803d069e) (ReplayFast.packedGroup 6 0x61c31c868b034a25d44d1868909d625fc33e867b0cea037419e847900671a3443980330aa21fdc3df403f82da001425f8293001215b400c87010dfe027419f83690296002c44080270566175400284bf052600242b680190e021bfc04e836900160cfc0a58881004e0acc06f844b0bce041c0c385f113461884016c4a516d619041fa807d08f200b4019c4a7111d00b62a887bf0f861eb439a84c7017a1312013c67b0cea34541fa88a0804b1a2c0c34019870e009401383350ada007c00284bf052600241b4814b05de006424185a501f6067c15c8091060a0abc33b867d0df200ac1fa86e1083d00ae189828907ea0972013c16d004b0cd400284bf052600241b481650ada0bbc13c804502ea0094082817310761be43578515004e120c33e88cf0bb60ae429d861b0b3615842e481bb040a097c00980a70bbe02340fb807109fa11d41e3804f17322cfc3f38b16804f0a4c004802505de05d40228105005500961778293001209e40ba8045066a001425f8369029615b401285e70896002c00c80a7110200b401386f30c5624e428e8033083e097c3e485ef18ca0aca019cb6b138a0fd2013c02d06d2052c37c86af0d9219f418f82b313e603cc04b8b31026600440dd85b90949009613c82ef066a0a1438381b700f6097c102879702490066002829300120bbc0ba80450aa200ac37988b3004a15ca008c1bb0bf607da005c313092d0016019889500be001414980090ada05d400c800b0022009c2a1847f0ad2052c37c808f081e0bbc0b6870d09061a8c34e80c90b4a16ec15c40258f821c1407340118032001419a8293001215b401f80250df2150c23f83691006052c047841108ae03ec008839b1876160c33f867707ea107a01fc0050032009e0ba889b111e143c40f400b80320014005856d0df21b2c149800908ea030405f8461066a15a42bb82ef04f2114c013803f008217d41f184e90d1a26943e1403f87ca01cc38e84e4804f0fdc1fc8040804b11fc1b488030242049c2b4814b09e202ec437801102de220433b859b0946009a005c00500320cd40ba856900be0a4c0048369029615b41c286f9070e1b2c012800b10c200442088456801715b414980090df211d41b484610ad2052c45985770f821c1403083ef0aba0fec2fe80650016115c40f819f007e037c3ce8155065e211a032c439087610b404783b70d3d01862308293001215b437c83691006041c0368369029607e40fb839f033e115c1028d25092618fc66c40258ada11d4149800906d2200c002833502960fdc1fc84db083e18fc0fb839f04aa124c66c4019829615a41498009000a017c00c8025017e030403086f302ea00aa030c6c9010e0332020c0c1017e0da40a58060805722742aa89d50ae61f043828845111e0c0440f4025852600241b4856d070a009401583c7176d00ae40185490d9215a40a58d4509fe104406680fb08ad00961c38385052600241b488030d92034c3798175018a009403280410056076403981e504b602c4182402b86d210041cb802a80cb15a41c3838506d2200c2a486f30d92052c26e83ad0a4e104420784570c8634540cf85ad086d0106149800906d2090c015c4571a4a18d444e89d512fa0d4c439402586d2200c2a486c9029613646a284db099e10442078457072e01cc20185fd0bf601f42cd40198ada006423a401b82d618842cd4019805600141c3838500820a4c00483691006049c3798335082e0efc03f8c6107de0fec03285fb0106006c00c802480371b6430d85ad0c86098200cc55308c215dc3e087050f7e1e944008041052600241b480050a921bcc19a81750ad2105c1b7814b046a2704245806709ee103c6aa888108aa112423c82a10112275405080690032006c00e8b448143249c491872680d311546a4871b0e3e32ec3b58b7700d209aa041caff174a2db400e819480ff001419a8293001200ac23083691006041c032830900db01b40ae402596822cf40128b2e80d3272c22e882280cf2f2c5ec802516fd01962a486c906d2052c0cf8457040a27bc18f843b00870a7c4e04041852600241b4802b100600143648549029615b46a28411081e10ac23a845709160fdc1fc838503762ff2015c0050d921bcc0158335052600240698385070e0a4c00480bf08a615a41498009018215b423a8041017e0da40a5804307ca01860fb81f904a6067c4bf40438ad213942748485090e1de416b85a480830fb463080d509c900ae14980090ada11d41fc83f70a920e141c381f704b213dc01581bb091500ae27b856d08ea0fdc1f085490d9215a40a586210856149c24284cd0b3606ec2f9402180ce010a005c20513dd001614980090ada2254002800b030d004623f88c880170da429a868b0b4a231422b4009804201fc0188007001e0cd425f856d106a0d54088818f00162fdc281852f0a621efc0c985770d1a00ac1ad828505d2020c188832d17160abc1d38065000204bc008814d12fe010433e86f906b600243778517116e118420e8221084e0f1a020c2e9050a0cd402086f300c1010629488b3097a02d2015c835097e04c4005852f001e12fc2b680a1090602e4379804106aa063c3a38809001614c425f8069005622b205cc02b10e90286005852b0a5e0284379802b100e23b2050c02b11d5010620e80a101f21074467867d070e))) (q (q (ReplayFast.packedGroup 6 0x24e433984b10956103c2088bcf1946310c00a83b1085e1012013c02b111e03ac3378553004d00ae00c887e804f14ac19083db07761f0417c876f052d00962b680190e01008e00c8b22803f262400cc00510ce1bcc00c8175002e226a00cc6f30031006e0ff8277066e034418385088033226c1528834802f1cfc40f40138ab21032008c3d10865002629280e2800b00142b6818500220a4c01d80088023003c1498009002e15b40028185050605fc20e80f9003e0cd41ae8385070e006437c801b01361a2c009801108ea0f1c27e8bb68027004c6728483015a04c2008c1b900e207dc00885fd0056126c33b86188037150c23f8567011e24d4207867f0cee11f41fa83aa8033107404d868b01f2233c33e85db0e2a210c30d843f0972268c144809509fa005435a4017800a15b46c58019052600242b68283000a06141c283350de605fc345801706d60a140568973036e013404282050dda206200bc005004622542b68019030a1bcc00b80b30f72006c08888fc802f001401181310ada05fc3458019030a0e143798335052600244628017037213ac01340178ada00140bf8293001223140118131112a13e43458019030a0e14379833506d6097c12d8b6b0626005c013807100ba11d41e38024804f004c31c89a301ba195c32740178526002400c825f0046001409888950ada13e40bf8151030a0e143798335082e16e41df802702b2005c088801a804f0a4c004801906d6096c1898551000a0acc331801b0f7215cc06187bf0f822fdc5fd811b139e21d2011c0190ada00140c286f3004602cc3dc801b11860d444394023806600642b3856d000a05fc3458185070a1bcc19a829300120dac36588c5005a159c149800906d600142b6825f04b618fc3738313004e008c038805d00b1008e0028022804f1b9c2b385b903ee17f400a84850102009c27340338032159c2b6800502fe152c0c2838505060a4c00484ff006600fc0dc825918ae324c266808e807f00fc2fe838a807f0cd41b586cb0056220418f847d08520eaa019c0190ace15b4002817f0d1606141c286f3066a0a4c004836b0d962314019802d837200b431c84eb1032324a019c56d000a05fc1498009118a13fc3458019030a0e14379836b04be096c3738313006601c4011c6391346004c331802317dd00ce14980090032097c31f856d09fe159c00281f70bfa0f9c00a8485010213b4013c6630047041c00d85570f7215cc4ca87c105e60d445fd80508037024c41b4019800a15b40c283870ada007c013801b000a0a4c004817f05061a2c00c8c8d0045009e002801b0ada04c427c800505de00fc5ae401b870e0a4c0048005004e15b437c8033029201041ae83350fbe09640dd849309ee006a020c02700660a4c004856d003e1be42a4868b05de0014646814906ba0cd402080570026339403a820502c6124c18f806b054207c430b861b002901061498009004e15b400f803302921a2c00286f90a923234011875105de02cc1ae81f703de010412e84f706260814009806300861a3401f8835059a23f429588f2808713a427f801104620052020c35d066a095c2ef831f189e010a011c35d066a0ba44c28023019500fe2858834806700143f9402785260024177806f052600242b6800502fe231434582ef0df20d7419a80270c2e268c1ec80490372097c46c878d00ba01c427f8d9909d1009e2b686f90526002433d8675004e10dc12f81bb1661009e2b686f90cea19ec0028293001205fc177801f06ba340c0168033004d00b612a81b91305009e12d802706262cc40f885e9055a13a45f784ff005a004a019c107000a18d441a86c7113900b60dc807103ee009e12f825b0bbe2cc200bcaf91642005c588402597ca2d7c2618bd48043118465483c6803301340db8b1504bd00562fd85fd0b350016007856d003e001425f829300120da40a580190e020cfc0138015017e0304124802512fd00562b686ff0e020cfc00f8369030e00fc0e881db03d2079c010867d119e176c05585d518060c4c00a40218ada061c08280210ad6152419f8369029613e4016831f0496107c01989c10fe20102019c5490552036c0d78431085a00ca01fc09d020a112c2f3833f0ada007c01f867d119e176c055884313460c4c2ad403f820a02742b583690ada13e401f80d9005900fe0828021013a15ac2a4833f06d2052c4408247063e092c20f803f13820acc15883d9012e077c020c65b0a4e03842158032807f152406d8d150aba00fc04b82ad03e900fe19f81af055e10c421681dd006710141e38b3f17aa116c5f0402d8a920c4c144828704ca103c32080af07e9009e2b6801905260024013802d02da120c0c3868b0b4900b614980090ada006437f8005004e030405f8701013a15ac19f801f06d2052c0b681870d1618e434484eb12fe037412b84790066107a013c293001215b400c87010dfe02742a4833f000a12fc1b4814b020a002c2f3844b1102009c4e08621005a02ac051402d8ada006438085490526002437f814b06d20cfc00284bf013a04140058881004e27043108021020e00fc27c8041008a037c0168c7a808b15244e0833f035e0adc21d81e303960784203825f078e2d2447b40418ada00640c3403f852600242b680190e021bfc04e856b067e007c0028369029600fc08280bf0182) (ReplayFast.packedGroup 5 0x261a4804d10b1001e002800b106900160048007112a0014250887e800b000400286f51139001e004800d1136001c43f800102f6005a003c0010aca003444d80090696003c43989bd052a1e04447847f09de09bc44e86a70c62041c003400f8012003444d810f000f19b4003400d8012003443f8001001e223c00880158de22272008c0eb0cde0d2c1908563124a132421a87830f0a06340e48691021a1dbc388801d053215bc2d88010801f000400788950aca003443f800908fe13bc00a84f3113900563788000801f003443f84a100110016000817b103e1bdc002400d8dee0002004c8670012227410888730dc6003a004c0090cc60004006881f02f621fc00a800700331bc444d4007864e1adc28880070f0500561a58001020e043c0888873112a1a9c37886311136053c447400d80021f9437a887e80130024006887e80130004378889b0696219c00083270fca207c316814f00122252007c38d10b1003637a8000801705e400040098d76223a002c6df1136000437d8009111e0014403889480130ccc076865310ce1fd45fd88010e620bfc43940078a022d92000c001112d00161ac85630b1620143a1824102d21a3402d4003802e219a000c00510ce002c2aa8001049e207a000c001000a219a000c00b003e00840ba88350002002c002856d001222540018475078e15dc3df8bf71002232c4698beb0482012c08485d30d1e02dc31b889b108a062c006811c8007000c010800b0aaa003c00388c101be1d5c48488728013201c0054003804205d400440018042002c007800700be000c39d80010d3221d2004c0210016155400483db111d00263df8801057e21cc41a8909000d00061b18341029207fc31d84bd014a09dc068801b045214340e280010ac20c742bf870905da366460c40078012155400a80070031005600a817500410026004885d000f001c029800a800f00540ba800b06ae0054003863d0b12202c38b892510fd00860048970803f14bc2aa870e803300c41278810802b20d442c838d00172274004c00510ce007c0138023004a00642b6800f002a00ac0048037112a0d142ed844d06da15ac1338601004218fc32080a90dce0fd465180f113e62ccc34485a5001500862b584f7083e2644346803510e500260158321005a15b40078015006e22542a883450bb60db42b5814b0d960dd422c87810f061e1428285030a0e1eb439a803d10e600bc42283c70726118442c8349065209fc18f8009004208844d0402f805e027c054841e805b15b400c800f002a0d142ed856b0f0e26ec2bb83470c021f0c39a802f015213dc4c88872802b189c39980a5097a)) (q (ReplayFast.packedGroup 4 0x2600080030031001e0bb881e8007001c43f8005106a00040bb881f0006143c447800f10e6002444a80790b162274005c78306ed002600788730002001441a800710fe05dc40f850f111e14fc0018327089e2274005866300221a342c38585001a1e0c0048370801b14f4368870517f601dc4d8879d1176147404480df0c22111c00640118002001441a800f10e605dc40f800710fe113c44e86cb0016198c00186d10022041c00987830e0a2fec3ce88bb01be005c006c00d044d004e0078873000e21fc0008005106a05dc001832702960dd41b880130692303c42c40178002001441a80110226042c083800f10e605dc40f800710fe113c44e800b0cca19a4331850f111e14f400180df01ca0034422801306ea1e0c3c2870517f61c444d888bb0d7a0224045861308d61c2c44285f70b19004e002883506ca026430040118002001441a800f10e605dc40f800710fe113c44e800b0cc6143c44780030a32037c006884500aa222c00887b30f5a1c5c0ab8374802300042ac8013098e221423c84f51171003e0008005106a001c43f8177103e143c447853d064e0d1c1bc83c10f021e0c3c286690f5a1c142c587350f3a22540728697022a160409f80cf0ba2011c0098432801b1b2c0cc898d0051002e003887f02a21fa400180390d1a) (ReplayFast.packedGroup 2 0x4001889b002a0004002883502f221fc003888f02ee207c3ec87050015001e0008005106a05e443f8007001222741a683710f0220043498895001a21cc34a855f13a5001e0008005106a05e443f8325000d00360008005106a05dc40f817910fe002444e81290c621a341bb855f1355))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29019 : (runProg 6 (evenMask 217) (s29019,get4 s29019 0) p29019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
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
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h44 h56 h60 h64 h72 h76 h80 h84 h103 h120 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u81 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u39 := (R (R (R (R (R Z4879 u8 8) u56 56) u72 72) u103 103) u120 120)
  have good : Claims4 f s29019 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1076 93),Z6402,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1866,Z2681⟩,⟨⟨(R u65 Z227 65),(R (R Z4859 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1255 29),Z6550,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2115 109),(R Z2993 u124 124)⟩,⟨⟨(R Z508 u76 76),Z5958,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1484 93),(R Z6831 u28 28),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2297 45),(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z6128 u28 28),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u80 Z1649 80),Z7533,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u128 Z2478 128),Z3614⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4766 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1131,Z6438,Z1131,Z1131⟩,Z1943,Z2777⟩,⟨⟨Z291,Z5088,Z291,Z291⟩,⟨Z1343,Z6586,Z1343,Z1343⟩,Z2171,Z3041⟩,⟨⟨Z551,Z6000,Z551,Z551⟩,⟨(R u29 Z1501 29),(R Z7061 u44 44),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u109 Z2324 109),Z3357⟩,⟨⟨(R u84 Z924 84),Z6170,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1761 u97 97),(R Z7633 u28 28),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2524 49),Z3672⟩⟩,⟨⟨⟨Z88,(R (R Z4803 u8 8) u72 72),Z88,Z88⟩,⟨Z1165,Z6474,Z1165,Z1165⟩,Z1971,Z2831⟩,⟨⟨Z343,Z5421,Z343,Z343⟩,⟨Z1380,(R Z6630 u44 44),Z1380,Z1380⟩,Z2204,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z6036,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1534 93),(R Z7153 u44 44),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u109 Z2357 109),Z3460⟩,⟨⟨(R u84 Z972 84),Z6222,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1819,(R (R Z7712 u28 28) u44 44),Z1819,Z1819⟩,(R u113 Z2556 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4828 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1198,(R Z6512 u28 28),Z1198,Z1198⟩,Z2030,Z2942⟩,⟨⟨(R u12 Z460 12),Z5571,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1409,Z6676,Z1409,Z1409⟩,Z2235,(R Z3232 u64 64)⟩,⟨⟨Z715,Z6082,Z715,Z715⟩,⟨(R u93 Z1583 93),Z7390,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u45 (R u39 Z2397 39) 45),Z3527⟩,⟨⟨(R u84 Z1029 84),Z6284,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1849,(R Z7799 u44 44),Z1849,Z1849⟩,(R u113 Z2603 113),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1091 u81 81),Z6414,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1870,(R u113 Z2714 113)⟩,⟨⟨Z247,(R (R Z4869 u8 8) u72 72),Z247,Z247⟩,⟨(R u93 Z1287 93),Z6558,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u109 Z2128 109),Z2997⟩,⟨⟨(R u12 Z513 12),Z5974,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1488 93),(R Z6856 u44 44),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 Z2312 45),Z3320⟩,⟨⟨Z883,Z6138,Z883,Z883⟩,⟨Z1712,Z7541,Z1712,Z1712⟩,(R u49 Z2490 49),Z3619⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4771 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1142,(R Z6450 u28 28),Z1142,Z1142⟩,Z1951,(R Z2781 u120 120)⟩,⟨⟨(R Z295 u72 72),Z5117,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1349,Z6594,Z1349,Z1349⟩,Z2177,Z3045⟩,⟨⟨Z557,(R Z6004 u44 44),Z557,Z557⟩,⟨(R u29 Z1505 29),Z7085,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2329,Z3372⟩,⟨⟨Z929,Z6186,Z929,Z929⟩,⟨(R u39 Z1770 39),(R Z7653 u44 44),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2528 49),Z3708⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4812 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1177,Z6484,Z1177,Z1177⟩,Z1975,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5469 u56 56) u120 120),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1393,(R Z6638 u44 44),Z1393,Z1393⟩,(R Z2214 u44 44),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6052,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),Z7207,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u109 Z2363 109),Z3488⟩,⟨⟨(R u84 Z1016 84),Z6244,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1825,Z7733,Z1825,Z1825⟩,Z2575,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4836 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1203,(R Z6520 u28 28),Z1203,Z1203⟩,Z2041,(R u60 Z2957 60)⟩,⟨⟨(R u12 Z472 12),Z5624,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1440,Z6682,Z1440,Z1440⟩,Z2239,(R u128 Z3243 128)⟩,⟨⟨(R Z747 u16 16),Z6092,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1593 93),Z7503,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u109 Z2421 109),Z3546⟩,⟨⟨(R u84 Z1033 84),(R Z6358 u28 28),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1853,(R Z7825 u44 44),Z1853,Z1853⟩,(R u113 Z2613 113),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4754 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,(R Z6422 u44 44),Z1107,Z1107⟩,(R u109 Z1906 109),Z2734⟩,⟨⟨(R Z268 u8 8),(R (R Z4887 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1304 u81 81),Z6570,(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2154,(R u60 Z3004 60)⟩,⟨⟨(R u12 Z519 12),Z5984,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1492 93),(R Z6925 u44 44),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2316 109),Z3333⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z6146,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1737 u33 33),(R Z7546 u44 44),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2507 113),Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4775 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1146,Z6458,Z1146,Z1146⟩,Z1957,Z2785⟩,⟨⟨(R Z299 u72 72),Z5163,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1355,Z6608,Z1355,Z1355⟩,Z2182,(R Z3049 u124 124)⟩,⟨⟨(R Z561 u76 76),Z6014,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1509 29),Z7089,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u45 Z2333 45),Z3385⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z6198,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1801,Z7680,Z1801,Z1801⟩,(R u49 Z2532 49),Z3722⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4816 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1184,(R Z6496 u28 28),Z1184,Z1184⟩,(R u39 Z1987 39),(R u49 Z2895 49)⟩,⟨⟨(R u1 Z414 1),Z5479,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1400,Z6654,Z1400,Z1400⟩,Z2220,Z3158⟩,⟨⟨Z671,Z6066,Z671,Z671⟩,⟨(R u29 Z1565 29),Z7285,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u45 Z2383 45),Z3496⟩,⟨⟨(R u84 Z1020 84),Z6258,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1834,Z7744,Z1834,Z1834⟩,(R u49 Z2579 49),Z3773⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4840 u8 8) u72 72),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z6534,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,(R (R (R Z2079 u72 72) u103 103) u120 120),Z2965⟩,⟨⟨Z492,(R (R Z5848 u56 56) u120 120),Z492,Z492⟩,⟨(R (R Z1462 u76 76) u124 124),Z6692,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,Z2270,(R u128 Z3293 128)⟩,⟨⟨Z768,Z6106,Z768,Z768⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z7514 u28 28),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R (R Z2457 u16 16) u44 44),Z3566⟩,⟨⟨(R u84 Z1037 84),Z6370,(R u84 Z1037 84),(R u84 Z1037 84)⟩,Z1857,(R u113 Z2617 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4758 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1119,Z6430,Z1119,Z1119⟩,Z1931,(R Z2757 u56 56)⟩,⟨⟨Z281,(R (R Z4896 u8 8) u72 72),Z281,Z281⟩,⟨(R Z1333 u28 28),Z6578,(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R Z2162 u44 44),Z3018⟩,⟨⟨Z528,Z5992,Z528,Z528⟩,⟨(R u93 Z1496 93),Z7029,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 Z2320 109),Z3341⟩,⟨⟨(R u84 Z920 84),Z6156,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1755,(R Z7605 u44 44),Z1755,Z1755⟩,(R u113 Z2515 113),Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4783 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1154,(R Z6466 u44 44),Z1154,Z1154⟩,Z1965,(R u39 Z2803 39)⟩,⟨⟨(R u39 Z316 39),Z5208,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1359,Z6616,Z1359,Z1359⟩,Z2186,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨(R u12 Z567 12),Z6022,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1529 93),Z7103,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u45 Z2337 45),Z3452⟩,⟨⟨(R u84 Z968 84),Z6212,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z7706 u28 28),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u113 Z2552 113),Z3737⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1193,(R Z6504 u28 28),Z1193,Z1193⟩,(R u39 Z1995 39),(R u113 Z2928 113)⟩,⟨⟨(R u65 Z446 65),(R (R Z5547 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1404,Z6662,Z1404,Z1404⟩,Z2224,(R u128 Z3195 128)⟩,⟨⟨(R u80 Z708 80),(R Z6074 u44 44),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1569 29),(R Z7336 u44 44),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u45 (R u39 Z2393 39) 45),Z3503⟩,⟨⟨(R u84 Z1025 84),Z6272,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1845,(R Z7777 u44 44),Z1845,Z1845⟩,(R u49 Z2589 49),Z3800⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4849 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1232 84),(R Z6542 u44 44),(R u84 Z1232 84),(R u84 Z1232 84)⟩,Z2083,Z2989⟩,⟨⟨Z504,Z5935,Z504,Z504⟩,⟨(R u29 Z1473 29),(R Z6772 u44 44),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R Z2291 u76 76) u124 124),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨(R u80 Z813 80),Z6118,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1640 80),(R Z7524 u44 44),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3589⟩,⟨⟨(R u84 Z1041 84),Z6382,(R u84 Z1041 84),(R u84 Z1041 84)⟩,Z1862,(R (R Z2651 u20 20) u56 56),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1077 93),(R Z6408 u28 28),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1867,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z232 65),(R (R Z4862 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1267 29),Z6552,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R u109 Z2116 109),(R Z2994 u124 124)⟩,⟨⟨(R Z509 u76 76),Z5962,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z6832 u28 28) u44 44),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2298 45),Z3317⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z6130,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u128 Z1650 128),Z7536,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u80 Z2479 80),Z3615⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4767 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1133,Z6440,Z1133,Z1133⟩,Z1945,Z2778⟩,⟨⟨Z292,Z5089,Z292,Z292⟩,⟨Z1346,Z6588,Z1346,Z1346⟩,Z2173,Z3042⟩,⟨⟨Z554,(R Z6001 u44 44),Z554,Z554⟩,⟨(R u29 Z1502 29),Z7082,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u109 Z2325 109),Z3359⟩,⟨⟨(R u84 Z925 84),Z6178,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1762 u97 97),Z7644,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u49 Z2525 49),Z3675⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4804 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1167,Z6478,Z1167,Z1167⟩,Z1972,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨(R Z347 u72 72),Z5422,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1383 u28 28),(R Z6632 u44 44),(R Z1383 u28 28),(R Z1383 u28 28)⟩,Z2209,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z618,Z6038,Z618,Z618⟩,⟨(R u93 Z1535 93),Z7165,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u109 Z2360 109),Z3462⟩,⟨⟨Z979,Z6226,Z979,Z979⟩,⟨Z1821,(R (R Z7715 u28 28) u44 44),Z1821,Z1821⟩,(R u113 Z2557 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4829 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1199,(R Z6514 u28 28),Z1199,Z1199⟩,(R u39 Z2031 39),Z2946⟩,⟨⟨Z466,Z5592,Z466,Z466⟩,⟨Z1410,Z6678,Z1410,Z1410⟩,Z2236,(R Z3234 u64 64)⟩,⟨⟨Z722,Z6086,Z722,Z722⟩,⟨(R u93 Z1590 93),Z7492,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u45 Z2398 45),Z3528⟩,⟨⟨(R u84 Z1030 84),Z6286,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1850,(R Z7800 u44 44),Z1850,Z1850⟩,(R u113 Z2604 113),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,Z6416,Z1095,Z1095⟩,(R u45 (R u39 Z1873 39) 45),(R u113 Z2719 113)⟩,⟨⟨Z255,(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120),Z255,Z255⟩,⟨(R u93 Z1292 93),Z6560,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2133 u97 97),(R Z2998 u124 124)⟩,⟨⟨(R u12 Z516 12),Z5978,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1489 93),Z6857,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2313 109),Z3325⟩,⟨⟨Z900,Z6140,Z900,Z900⟩,⟨(R Z1734 u33 33),Z7542,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u49 Z2495 49),Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4772 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1143,(R Z6452 u28 28),Z1143,Z1143⟩,Z1953,(R Z2782 u120 120)⟩,⟨⟨(R Z296 u72 72),Z5132,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1350,(R Z6602 u44 44),Z1350,Z1350⟩,Z2178,(R Z3046 u124 124)⟩,⟨⟨Z558,Z6006,Z558,Z558⟩,⟨(R u29 Z1506 29),Z7086,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u45 Z2330 45),Z3373⟩,⟨⟨(R Z934 u81 81),(R Z6190 u28 28),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1789 u33 33),(R Z7660 u44 44),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u49 Z2529 49),Z3713⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4813 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1178,Z6486,Z1178,Z1178⟩,Z1976,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5474,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1394,(R Z6640 u44 44),Z1394,Z1394⟩,Z2217,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6054,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),(R Z7240 u28 28),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u109 Z2364 109),Z3489⟩,⟨⟨(R u84 Z1017 84),Z6246,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1828,(R Z7734 u44 44),Z1828,Z1828⟩,(R u49 Z2576 49),Z3764⟩⟩,⟨⟨⟨Z139,(R (R Z4837 u8 8) u72 72),Z139,Z139⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z6524 u28 28),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,Z2067,(R u60 Z2958 60)⟩,⟨⟨(R u12 Z475 12),Z5691,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u84 Z1441 84),Z6683,(R u84 Z1441 84),(R u84 Z1441 84)⟩,Z2240,(R u128 Z3245 128)⟩,⟨⟨(R Z748 u16 16),Z6094,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1594 93),Z7504,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u109 Z2424 109),Z3547⟩,⟨⟨(R u84 Z1034 84),Z6362,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1854,Z7835,Z1854,Z1854⟩,(R u113 Z2614 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4755 u8 8) u72 72),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1108,(R Z6424 u44 44),Z1108,Z1108⟩,(R u109 Z1917 109),Z2743⟩,⟨⟨(R Z269 u8 8),(R (R Z4888 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1307,Z6572,Z1307,Z1307⟩,Z2156,(R u60 Z3005 60)⟩,⟨⟨(R u12 Z521 12),(R Z5986 u28 28),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 Z1493 93),Z6950,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2317 109),Z3335⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6148,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1749,Z7559,Z1749,Z1749⟩,(R u113 Z2508 113),Z3639⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4777 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1147,Z6460,Z1147,Z1147⟩,Z1961,(R Z2786 u120 120)⟩,⟨⟨Z300,Z5176,Z300,Z300⟩,⟨Z1356,Z6610,Z1356,Z1356⟩,Z2183,(R Z3050 u124 124)⟩,⟨⟨(R Z562 u76 76),Z6016,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1510 29),Z7091,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u45 Z2334 45),Z3427⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6202,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1811,(R Z7689 u28 28),Z1811,Z1811⟩,(R u113 Z2549 113),Z3724⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4817 u8 8) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1186,(R Z6498 u28 28),Z1186,Z1186⟩,(R u39 Z1989 39),Z2916⟩,⟨⟨(R u1 Z415 1),(R (R Z5517 u56 56) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1401,Z6656,Z1401,Z1401⟩,Z2221,(R Z3181 u64 64)⟩,⟨⟨(R Z693 u16 16),Z6068,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1566 29),Z7312,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u45 (R u39 Z2384 39) 45),Z3498⟩,⟨⟨(R u84 Z1022 84),Z6262,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1837,Z7761,Z1837,Z1837⟩,(R u49 Z2586 49),Z3793⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z6536,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,(R (R (R Z2080 u72 72) u103 103) u120 120),Z2978⟩,⟨⟨Z495,(R (R Z5849 u56 56) u120 120),Z495,Z495⟩,⟨(R u29 Z1468 29),Z6694,(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2273,(R u128 Z3294 128)⟩,⟨⟨Z776,Z6113,Z776,Z776⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z7515 u28 28) u44 44),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3572⟩,⟨⟨(R u84 Z1038 84),Z6372,(R u84 Z1038 84),(R u84 Z1038 84)⟩,Z1858,Z2626,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4761 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1124,Z6432,Z1124,Z1124⟩,Z1936,Z2768⟩,⟨⟨Z282,(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120),Z282,Z282⟩,⟨Z1337,Z6580,Z1337,Z1337⟩,Z2164,Z3025⟩,⟨⟨Z531,Z5994,Z531,Z531⟩,⟨(R u93 Z1497 93),Z7039,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 Z2321 109),Z3351⟩,⟨⟨(R u84 Z921 84),Z6158,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1756,Z7608,Z1756,Z1756⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4799 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1155,(R Z6468 u44 44),Z1155,Z1155⟩,Z1966,(R u39 Z2804 39)⟩,⟨⟨(R u39 Z320 39),Z5213,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1360,Z6618,Z1360,Z1360⟩,Z2187,(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z6024,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1531 93),Z7129,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u45 Z2338 45),Z3454⟩,⟨⟨(R u84 Z969 84),Z6214,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1815 u97 97),(R Z7708 u28 28),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2553 113),Z3738⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4824 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1195,(R (R Z6506 u28 28) u44 44),Z1195,Z1195⟩,(R u39 Z1996 39),(R u113 Z2933 113)⟩,⟨⟨(R u65 Z447 65),(R (R Z5555 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z6666,Z1406,Z1406⟩,Z2225,(R u128 Z3198 128)⟩,⟨⟨(R u80 Z710 80),(R Z6076 u44 44),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1580 93),(R Z7345 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u45 Z2394 45),Z3505⟩,⟨⟨(R u84 Z1026 84),Z6274,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1846,Z7789,Z1846,Z1846⟩,(R u49 Z2590 49),Z3813⟩⟩,⟨⟨⟨Z218,(R (R Z4850 u8 8) u72 72),Z218,Z218⟩,⟨(R u84 Z1238 84),(R Z6544 u44 44),(R u84 Z1238 84),(R u84 Z1238 84)⟩,(R u45 Z2084 45),Z2990⟩,⟨⟨Z505,Z5939,Z505,Z505⟩,⟨(R u29 Z1475 29),Z6798,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R (R Z2292 u76 76) u124 124),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨(R u80 Z819 80),Z6120,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z7525,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R u80 Z2468 80),Z3591⟩,⟨⟨(R u29 Z1044 29),Z6386,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1863,(R u84 Z2664 84),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3882,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u93 Z1082 93),Z6410,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1868,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z233 65),(R (R (R (R Z4864 u8 8) u56 56) u72 72) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),Z6554,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2121 109),(R Z2995 u124 124)⟩,⟨⟨(R Z511 u76 76),Z5966,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1486 93),Z6840,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2300 45),Z3318⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z6134,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z7539 u44 44),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,(R u128 (R u80 Z2480 80) 128),Z3616⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4769 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1139,Z6442,Z1139,Z1139⟩,Z1946,Z2779⟩,⟨⟨Z293,Z5093,Z293,Z293⟩,⟨Z1347,Z6590,Z1347,Z1347⟩,Z2175,Z3043⟩,⟨⟨Z555,(R Z6002 u44 44),Z555,Z555⟩,⟨(R u29 Z1503 29),Z7083,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u109 Z2326 109),Z3365⟩,⟨⟨Z926,Z6182,Z926,Z926⟩,⟨(R Z1763 u97 97),(R Z7645 u44 44),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u49 Z2526 49),Z3680⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1172,Z6480,Z1172,Z1172⟩,Z1973,(R Z2835 u120 120)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5434,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1384 u28 28),(R Z6634 u44 44),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R Z2211 u44 44),(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6046,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1536 93),Z7205,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u109 Z2361 109),Z3463⟩,⟨⟨Z980,Z6238,Z980,Z980⟩,⟨Z1822,(R (R Z7716 u28 28) u44 44),Z1822,Z1822⟩,(R u113 Z2558 113),Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4831 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1200,(R Z6516 u28 28),Z1200,Z1200⟩,(R u39 Z2032 39),(R u60 Z2947 60)⟩,⟨⟨(R u12 Z470 12),Z5608,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1411,Z6680,Z1411,Z1411⟩,Z2237,(R Z3235 u64 64)⟩,⟨⟨Z724,Z6088,Z724,Z724⟩,⟨(R u93 Z1591 93),Z7493,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u109 Z2409 109),Z3540⟩,⟨⟨(R u84 Z1031 84),Z6350,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1851,(R Z7801 u44 44),Z1851,Z1851⟩,(R u113 Z2605 113),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4751 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1096,Z6418,Z1096,Z1096⟩,(R u45 (R u39 Z1886 39) 45),(R u113 Z2720 113)⟩,⟨⟨Z256,(R (R Z4874 u8 8) u72 72),Z256,Z256⟩,⟨(R u93 Z1293 93),Z6562,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2136,Z2999⟩,⟨⟨(R u12 Z517 12),Z5980,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1490 93),Z6876,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2314 109),Z3328⟩,⟨⟨Z901,(R Z6142 u44 44),Z901,Z901⟩,⟨(R Z1735 u33 33),Z7543,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4773 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1144,Z6454,Z1144,Z1144⟩,Z1954,(R Z2783 u120 120)⟩,⟨⟨(R Z297 u72 72),Z5137,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1353,(R Z6604 u44 44),Z1353,Z1353⟩,Z2179,(R Z3047 u124 124)⟩,⟨⟨(R Z559 u76 76),Z6008,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1507 29),Z7087,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u45 Z2331 45),Z3375⟩,⟨⟨Z936,(R Z6192 u28 28),Z936,Z936⟩,⟨Z1799,(R Z7669 u44 44),Z1799,Z1799⟩,(R u49 Z2530 49),Z3716⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4814 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1179,Z6488,Z1179,Z1179⟩,(R u39 Z1983 39),(R Z2839 u103 103)⟩,⟨⟨(R Z352 u103 103),Z5476,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1395,(R Z6644 u44 44),Z1395,Z1395⟩,Z2218,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6058 u28 28),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),(R (R Z7241 u28 28) u44 44),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u109 Z2365 109),Z3491⟩,⟨⟨(R u84 Z1018 84),(R Z6252 u28 28),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1830,(R Z7741 u44 44),Z1830,Z1830⟩,(R u49 Z2577 49),Z3765⟩⟩,⟨⟨⟨Z141,(R (R Z4838 u8 8) u72 72),Z141,Z141⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z6526 u28 28),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,(R (R Z2077 u103 103) u120 120),(R u60 Z2959 60)⟩,⟨⟨Z478,Z5692,Z478,Z478⟩,⟨(R u84 Z1444 84),Z6684,(R u84 Z1444 84),(R u84 Z1444 84)⟩,Z2241,(R u128 Z3246 128)⟩,⟨⟨(R u80 Z755 80),Z6096,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1595 93),(R Z7505 u44 44),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2435,Z3550⟩,⟨⟨(R u84 Z1035 84),Z6366,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1855,Z7844,Z1855,Z1855⟩,(R u113 Z2615 113),Z3863⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4756 u8 8) u72 72),Z35,Z35⟩,⟨Z1111,Z6426,Z1111,Z1111⟩,(R (R Z1920 u97 97) u103 103),Z2754⟩,⟨⟨(R Z270 u8 8),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1327,(R Z6574 u44 44),Z1327,Z1327⟩,(R Z2158 u44 44),(R u60 Z3006 60)⟩,⟨⟨(R u12 Z522 12),(R Z5988 u28 28),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1494 93),Z6951,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2318 109),Z3337⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6150,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1750,(R Z7571 u44 44),Z1750,Z1750⟩,(R u113 Z2511 113),Z3641⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,Z6462,Z1148,Z1148⟩,Z1962,Z2787⟩,⟨⟨Z314,(R (R Z5179 u56 56) u120 120),Z314,Z314⟩,⟨Z1357,Z6612,Z1357,Z1357⟩,Z2184,Z3051⟩,⟨⟨(R Z563 u76 76),Z6018,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1527 93),Z7093,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u45 Z2335 45),Z3434⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R Z6206 u44 44),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z7697 u28 28),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2550 113),Z3733⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4819 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1187,(R Z6500 u28 28),Z1187,Z1187⟩,(R u39 Z1990 39),(R u113 Z2921 113)⟩,⟨⟨(R u65 Z434 65),Z5525,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,Z6658,Z1402,Z1402⟩,Z2222,(R Z3182 u64 64)⟩,⟨⟨(R Z694 u16 16),Z6070,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1567 29),Z7324,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u45 Z2385 45),Z3500⟩,⟨⟨(R u84 Z1023 84),(R Z6266 u44 44),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1843 u44 44),(R Z7769 u44 44),(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u49 Z2587 49),Z3794⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4847 u8 8) u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u84 Z1228 84),Z6538,(R u84 Z1228 84),(R u84 Z1228 84)⟩,(R (R (R Z2081 u72 72) u103 103) u120 120),Z2979⟩,⟨⟨Z502,Z5875,Z502,Z502⟩,⟨(R u29 Z1469 29),Z6696,(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2279,(R u128 Z3300 128)⟩,⟨⟨(R u80 Z806 80),Z6114,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z7522,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R (R Z2459 u16 16) u64 64),Z3575⟩,⟨⟨(R u84 Z1039 84),(R Z6374 u44 44),(R u84 Z1039 84),(R u84 Z1039 84)⟩,Z1859,Z2628,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4763 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1127,Z6434,Z1127,Z1127⟩,Z1937,Z2769⟩,⟨⟨Z283,(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120),Z283,Z283⟩,⟨Z1341,Z6582,Z1341,Z1341⟩,Z2166,Z3037⟩,⟨⟨Z538,Z5996,Z538,Z538⟩,⟨(R u93 Z1498 93),Z7054,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u109 Z2322 109),Z3352⟩,⟨⟨(R u84 Z922 84),Z6160,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1759 u97 97),(R Z7614 u44 44),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2522,Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4800 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1158,Z6470,Z1158,Z1158⟩,Z1967,(R u39 Z2807 39)⟩,⟨⟨(R Z321 u8 8),(R (R Z5294 u56 56) u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1374,Z6620,Z1374,Z1374⟩,Z2188,(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64)⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z6030,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1532 93),(R Z7130 u44 44),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u45 Z2339 45),Z3456⟩,⟨⟨(R u84 Z970 84),Z6218,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z7709 u28 28),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u113 Z2554 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4825 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1196,(R (R Z6508 u28 28) u44 44),Z1196,Z1196⟩,(R u39 Z1998 39),(R u113 Z2934 113)⟩,⟨⟨Z455,(R (R Z5568 u56 56) u120 120),Z455,Z455⟩,⟨Z1407,Z6668,Z1407,Z1407⟩,Z2230,Z3209⟩,⟨⟨(R u80 Z711 80),Z6078,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1581 93),(R (R Z7346 u28 28) u44 44),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u45 Z2395 45),Z3506⟩,⟨⟨(R u84 Z1027 84),Z6278,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1847,(R Z7797 u44 44),Z1847,Z1847⟩,(R u49 Z2591 49),Z3816⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4852 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6546,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u45 Z2090 45),Z2991⟩,⟨⟨(R Z506 u76 76),Z5947,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1476 29),Z6821,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R (R Z2293 u76 76) u124 124),(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z6122,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u80 Z1644 80),Z7531,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u80 Z2474 80),Z3594⟩,⟨⟨(R Z1065 u17 17),Z6390,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1864,(R u84 Z2670 84),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),Z6412,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1869,(R u113 Z2713 113)⟩,⟨⟨Z244,(R (R Z4866 u8 8) u72 72),Z244,Z244⟩,⟨(R u93 Z1286 93),Z6556,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u109 Z2122 109),(R Z2996 u124 124)⟩,⟨⟨Z512,Z5968,Z512,Z512⟩,⟨(R u93 Z1487 93),Z6848,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2301 45),Z3319⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z6136,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z7540,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,(R u128 (R u80 Z2481 80) 128),Z3618⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4770 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1140,Z6444,Z1140,Z1140⟩,Z1948,Z2780⟩,⟨⟨(R Z294 u72 72),(R (R Z5111 u56 56) u120 120),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1348,Z6592,Z1348,Z1348⟩,Z2176,Z3044⟩,⟨⟨Z556,(R Z6003 u44 44),Z556,Z556⟩,⟨(R u29 Z1504 29),(R Z7084 u28 28),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u109 Z2328 109),Z3366⟩,⟨⟨Z927,Z6184,Z927,Z927⟩,⟨Z1765,Z7652,Z1765,Z1765⟩,(R u49 Z2527 49),Z3684⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4811 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1175,Z6482,Z1175,Z1175⟩,Z1974,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5439 u56 56) u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1385 u28 28),(R Z6636 u44 44),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R Z2212 u44 44),(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6050,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),Z7206,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u109 Z2362 109),Z3465⟩,⟨⟨(R Z988 u81 81),Z6242,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1824,(R Z7725 u28 28),Z1824,Z1824⟩,Z2574,Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1201,(R Z6518 u28 28),Z1201,Z1201⟩,(R u39 Z2035 39),Z2956⟩,⟨⟨(R u12 Z471 12),Z5618,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1412,Z6681,Z1412,Z1412⟩,Z2238,(R u128 Z3242 128)⟩,⟨⟨(R Z746 u16 16),Z6090,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1592 93),(R Z7494 u44 44),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u109 Z2420 109),Z3545⟩,⟨⟨(R u84 Z1032 84),Z6354,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1852,Z7810,Z1852,Z1852⟩,(R u113 Z2612 113),Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4753 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1106,Z6420,Z1106,Z1106⟩,(R u109 Z1905 109),Z2731⟩,⟨⟨Z267,(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120),Z267,Z267⟩,⟨(R u93 Z1299 93),Z6564,(R u93 Z1299 93),(R u93 Z1299 93)⟩,Z2145,(R u60 Z3000 60)⟩,⟨⟨(R u12 Z518 12),Z5982,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1491 93),Z6887,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2315 109),Z3331⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R Z6144 u44 44),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1736 u33 33),Z7544,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2506 113),Z3633⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4774 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1145,Z6456,Z1145,Z1145⟩,Z1956,(R Z2784 u120 120)⟩,⟨⟨Z298,Z5148,Z298,Z298⟩,⟨Z1354,Z6606,Z1354,Z1354⟩,Z2180,(R Z3048 u124 124)⟩,⟨⟨(R Z560 u76 76),Z6010,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1508 29),(R Z7088 u44 44),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u45 Z2332 45),Z3382⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z6194,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1800,(R Z7671 u44 44),Z1800,Z1800⟩,(R u49 Z2531 49),Z3719⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4815 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1180,(R Z6494 u28 28),Z1180,Z1180⟩,(R u39 Z1984 39),Z2893⟩,⟨⟨(R u1 Z408 1),(R (R Z5477 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1396,(R Z6646 u44 44),Z1396,Z1396⟩,Z2219,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6062,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),(R Z7265 u44 44),(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2381,Z3495⟩,⟨⟨(R u84 Z1019 84),Z6254,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1831,Z7742,Z1831,Z1831⟩,(R u49 Z2578 49),Z3767⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4839 u8 8) u72 72),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z6528 u28 28),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,(R (R Z2078 u72 72) u103 103),(R u60 Z2962 60)⟩,⟨⟨Z491,(R (R Z5757 u56 56) u120 120),Z491,Z491⟩,⟨(R u84 Z1450 84),Z6690,(R u84 Z1450 84),(R u84 Z1450 84)⟩,Z2269,Z3263⟩,⟨⟨(R u80 Z756 80),Z6102,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1606,(R Z7513 u28 28),Z1606,Z1606⟩,(R (R Z2456 u44 44) u64 64),Z3564⟩,⟨⟨(R u84 Z1036 84),Z6368,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1856,Z7846,Z1856,Z1856⟩,(R u113 Z2616 113),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4757 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,Z6428,Z1114,Z1114⟩,Z1924,(R Z2755 u56 56)⟩,⟨⟨(R Z273 u8 8),(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R Z1330 u28 28),(R Z6576 u44 44),(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R Z2160 u44 44),(R u60 Z3009 60)⟩,⟨⟨Z524,Z5990,Z524,Z524⟩,⟨(R u93 Z1495 93),(R Z7009 u44 44),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2319 109),Z3339⟩,⟨⟨(R Z908 u17 17),Z6154,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1751,Z7599,Z1751,Z1751⟩,(R u113 Z2512 113),Z3642⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4782 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1149,Z6464,Z1149,Z1149⟩,Z1963,(R u39 Z2801 39)⟩,⟨⟨(R u39 Z315 39),(R (R Z5188 u56 56) u120 120),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1358,Z6614,Z1358,Z1358⟩,Z2185,(R u60 Z3054 60)⟩,⟨⟨Z564,Z6020,Z564,Z564⟩,⟨(R u93 Z1528 93),Z7099,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u45 Z2336 45),Z3451⟩,⟨⟨(R u84 Z967 84),Z6210,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7705 u28 28) u44 44),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u113 Z2551 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4820 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1190,(R Z6502 u28 28),Z1190,Z1190⟩,(R u39 Z1994 39),(R u113 Z2927 113)⟩,⟨⟨(R u65 Z440 65),(R (R Z5528 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1403,Z6660,Z1403,Z1403⟩,Z2223,Z3183⟩,⟨⟨(R Z695 u16 16),Z6072,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1568 29),Z7335,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u45 Z2386 45),Z3501⟩,⟨⟨(R u84 Z1024 84),Z6270,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1844 u44 44),Z7770,(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u49 Z2588 49),Z3799⟩⟩,⟨⟨⟨Z194,(R (R Z4848 u8 8) u72 72),Z194,Z194⟩,⟨Z1229,Z6540,Z1229,Z1229⟩,(R (R Z2082 u72 72) u120 120),Z2982⟩,⟨⟨Z503,Z5879,Z503,Z503⟩,⟨(R u29 Z1472 29),Z6702,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R Z2290 u76 76),(R u128 Z3306 128)⟩,⟨⟨(R u80 Z807 80),Z6115,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z7523,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3578⟩,⟨⟨(R u84 Z1040 84),Z6378,(R u84 Z1040 84),(R u84 Z1040 84)⟩,Z1861,(R u60 Z2636 60),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1128,Z6436,Z1128,Z1128⟩,Z1940,Z2770⟩,⟨⟨Z290,(R (R Z4903 u8 8) u72 72),Z290,Z290⟩,⟨Z1342,Z6584,Z1342,Z1342⟩,Z2170,Z3038⟩,⟨⟨Z550,Z5998,Z550,Z550⟩,⟨(R u93 Z1499 93),Z7060,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u109 Z2323 109),Z3353⟩,⟨⟨(R u84 Z923 84),Z6162,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1760 u97 97),Z7625,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u49 Z2523 49),Z3656⟩⟩,⟨⟨⟨Z87,(R (R Z4801 u8 8) u72 72),Z87,Z87⟩,⟨Z1160,Z6472,Z1160,Z1160⟩,Z1969,Z2828⟩,⟨⟨Z340,(R (R Z5309 u56 56) u120 120),Z340,Z340⟩,⟨Z1377,Z6624,Z1377,Z1377⟩,Z2189,(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z6034,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1533 93),(R Z7145 u44 44),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u109 Z2356 109),Z3458⟩,⟨⟨(R u84 Z971 84),Z6220,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1818,(R Z7710 u28 28),Z1818,Z1818⟩,(R u113 Z2555 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4827 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1197,(R Z6510 u28 28),Z1197,Z1197⟩,(R u39 Z2001 39),(R u113 Z2939 113)⟩,⟨⟨Z459,Z5570,Z459,Z459⟩,⟨Z1408,Z6674,Z1408,Z1408⟩,Z2231,Z3211⟩,⟨⟨(R u80 Z712 80),Z6080,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1582 93),(R Z7370 u44 44),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u45 (R u39 Z2396 39) 45),Z3517⟩,⟨⟨(R u84 Z1028 84),Z6280,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1848,(R Z7798 u44 44),Z1848,Z1848⟩,(R u113 Z2602 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,Z6548,Z1254,Z1254⟩,(R u109 Z2110 109),Z2992⟩,⟨⟨(R Z507 u76 76),Z5954,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1483 29),(R Z6822 u44 44),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R (R Z2294 u76 76) u124 124),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z6126 u28 28),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u128 Z1645 128),(R Z7532 u44 44),(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u128 (R u80 Z2477 80) 128),Z3613⟩,⟨⟨(R u93 Z1070 93),Z6394,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1865,(R (R Z2675 u120 120) u124 124),Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29019 ok29019)
