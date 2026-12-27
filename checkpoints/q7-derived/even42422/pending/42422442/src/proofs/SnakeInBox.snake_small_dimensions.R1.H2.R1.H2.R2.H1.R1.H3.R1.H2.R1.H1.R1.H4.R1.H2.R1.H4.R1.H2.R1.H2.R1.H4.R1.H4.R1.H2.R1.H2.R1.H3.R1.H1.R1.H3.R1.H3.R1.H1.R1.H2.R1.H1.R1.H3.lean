import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s28304 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (node (lf 11068532857727317475340) (lf 8855355976573503766558) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15638077641) (lf 1080976068271784012) (lf 15638077641) (lf 15638077641)) (node (lf 13282160193960348811304) (lf 972874286468104212) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1155085) (lf 89620666974236) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 131949851967528) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470319301) (lf 747682759824424974) (lf 134704470319301) (lf 134704470319301)) (node (lf 131407344877742) (lf 9076626837863919976486) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 99516339626117) (lf 112163273293900) (lf 99516339626117) (lf 99516339626117)) (node (lf 516147) (lf 819750798149206062) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 972868789379727398) (lf 1810635) (lf 1810635)) (lf 135805995245751)) (node (node (lf 14966579343) (lf 1080949679992717340) (lf 14966579343) (lf 14966579343)) (node (lf 175926223028280) (lf 12080627764) (lf 175926223028280) (lf 175926223028280)) (node (lf 843843) (lf 138005085552756) (lf 843843) (lf 843843)) (lf 3473693))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486540) (lf 963857190132301854) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249052438445024641036) (lf 138552156323916) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9224444023324234301610) (lf 972874286602321942) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112710479093893) (lf 954849988058832926) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 819749695416352812) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 138002669142036) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175177937) (lf 114362364067908) (lf 16175177937) (lf 16175177937))) (node (node (lf 100615985488019) (lf 15033983072) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056371) (lf 1008901980485697582) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 138003206242392) (lf 8389402717) (lf 8389402717)) (lf 14020088513050675216444)) (node (node (lf 1400995) (lf 10470015004) (lf 1400995) (lf 1400995)) (node (lf 97926681115943860034904130) (lf 8855401025763917086774) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876069) (lf 792723703766220812) (lf 1876069) (lf 1876069)) (lf 3457325))) (node (node (node (lf 13221666949) (lf 3244399) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971431) (lf 963869282075574312) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197556295) (lf 1135039055815114830) (lf 61028197556295) (lf 61028197556295)) (node (lf 130307900154029) (lf 7305658340891777351716) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96217938911371) (lf 918828892922937388) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669463) (lf 918828890439909420) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 1130512368188047382) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880243) (lf 9076689898154307928120) (lf 16577880243) (lf 16577880243))) (node (node (lf 5973155861) (lf 1008892084880736284) (lf 5973155861) (lf 5973155861)) (node (lf 12953559213) (lf 138550143057966) (lf 12953559213) (lf 12953559213)) (node (lf 16980353181) (lf 1062950677531951160) (lf 16980353181) (lf 16980353181)) (lf 16175079617)) (node (node (lf 30239724216359) (lf 8264916051025648255006) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821732469624815622) (lf 9298077853035035983936) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 936831195394785294) (lf 15906676901) (lf 15906676901)) (lf 3408193))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 1008918473160097832) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1080981566769725526) (lf 14295916691) (lf 14295916691)) (node (lf 62129856929839) (lf 972891879727890468) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161191059) (lf 105558351306816) (lf 14161191059) (lf 14161191059)) (node (lf 4362543159) (lf 9298167914032467279916) (lf 4362543159) (lf 4362543159)) (node (lf 123709622509769) (lf 891802896575283236) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104664461525) (lf 8560262135479863541828) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478164998020038606860) (lf 9297969746852769595420) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309023) (lf 112162266251316) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 1130538759554515012) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 1333096278779019300) (lf 7896026205547059920926) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1477237857281687620) (lf 1080969472141819968) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16040927463) (lf 936849887092736014) (lf 16040927463) (lf 16040927463)) (lf 3424585)))) (node (node (node (node (lf 548883) (lf 3178841) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 963857187447881758) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302231115) (lf 116561923440716) (lf 5302231115) (lf 5302231115)) (node (lf 1080992019110461640) (lf 7969885233938512265236) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 24740957888523) (lf 85767142006812) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702322573461) (lf 783720898397323308) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771093) (lf 138002669092878) (lf 134704738771093) (lf 134704738771093)) (node (lf 202317723697256) (lf 972891879862108198) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 810733704834072708) (lf 117660831105102) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 94905178124558540946620442) (lf 8855301942174068244526) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 1071947981182058534) (lf 1827019) (lf 1827019)) (lf 135805928128694)) (node (node (lf 15101075615) (lf 116558702215196) (lf 15101075615) (lf 15101075615)) (node (lf 12953526449) (lf 8265006136212335362102) (lf 12953526449) (lf 12953526449)) (node (lf 1892581) (lf 1130533263338471512) (lf 1892581) (lf 1892581)) (lf 3440927))) (node (node (node (lf 2483134469) (lf 3228003) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 138549069316126) (lf 61026049777679) (lf 61026049777679)) (node (lf 112713566560397) (lf 1080980466318344270) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930637) (lf 7969822184643240591382) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918820095354028164) (lf 1080950779504255006) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424767508503) (lf 819749698637578284) (lf 65424767508503) (lf 65424767508503)) (node (lf 103366625961301253300994070) (lf 1130531059751780372) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175145137) (lf 118761215885400) (lf 16175145137) (lf 16175145137))) (node (node (lf 118208171532423) (lf 16107044899) (lf 118208171532423) (lf 118208171532423)) (node (lf 9224227824150015983770) (lf 95665967972398) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 130853696135278) (lf 8389369933) (lf 8389369933)) (lf 16980484317)) (node (node (lf 88255274414891845003001860) (lf 86866653413406) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747322053) (lf 123157516910646) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 828759097855115276) (lf 7047258149) (lf 7047258149)) (lf 3375413))) (node (node (node (lf 2617368583) (lf 3457393) (lf 2617368583) (lf 2617368583)) (node (lf 8781442908838841073806) (lf 1135006070465789992) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920488879339945998) (lf 138546921832526) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104396091597) (lf 828759099465728036) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95667109314694) (lf 918833285130903604) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802505322663) (lf 1080958476085739564) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 1044920335768289302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329415253) (lf 1071971072872398904) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 153937533927446) (lf 94568469331996) (lf 153937533927446) (lf 153937533927446)) (node (lf 12685058205) (lf 100067638165556) (lf 12685058205) (lf 12685058205)) (node (lf 8523620447) (lf 1130538758749208632) (lf 8523620447) (lf 8523620447)) (lf 138554573062336)) (node (node (lf 88859811120685952352403462) (lf 783713201815928862) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007083520135) (lf 1080969471202017344) (lf 127007083520135) (lf 127007083520135)) (node (lf 9003074085041038983332) (lf 6789140487533087719438) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522881))) (node (node (node (lf 13422870660) (lf 3441021) (lf 13422870660) (lf 13422870660)) (node (lf 16308936883) (lf 639016) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 138553498501216) (lf 1744981) (lf 1744981)) (node (lf 62129856700463) (lf 1098992669294493732) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7748434236364146507923) (lf 1135012667535679552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639465) (lf 138550008840236) (lf 3825639465) (lf 3825639465)) (node (lf 123159866687688) (lf 138002669273124) (lf 123159866687688) (lf 123159866687688)) (node (lf 1135041812513980628) (lf 1107999870830952518) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14832345229) (lf 7527136358968959959068) (lf 14832345229) (lf 14832345229)) (node (lf 8523341855) (lf 12080234548) (lf 8523341855) (lf 8523341855)) (node (lf 193520556818524) (lf 1130522267014070342) (lf 193520556818524) (lf 193520556818524)) (lf 3408145)) (node (node (lf 3020251147) (lf 7527136360068471586846) (lf 3020251147) (lf 3020251147)) (node (lf 119311039013063) (lf 1080973869248528456) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577847527) (lf 7969885230639977381902) (lf 16577847527) (lf 16577847527)) (lf 3375437)))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 1134993975838097438) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772246155) (lf 117661435084876) (lf 15772246155) (lf 15772246155)) (node (lf 131957033582792) (lf 936838892513165334) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 5167620109) (lf 10469531676) (lf 5167620109) (lf 5167620109)) (node (lf 134702591025301) (lf 95669054717996) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117540287063797563540) (lf 1130485979774369812) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074449) (lf 9003056034351061729318) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 954862087519248516) (lf 8456355907) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1548443) (lf 900815588220796974) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 138001058758712) (lf 2056403) (lf 2056403)) (lf 1024123)) (node (node (lf 15033958558) (lf 8855401011470265925660) (lf 15033958558) (lf 15033958558)) (node (lf 581699) (lf 8855355989767643299894) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1130538760896692312) (lf 1876131) (lf 1876131)) (lf 3195173))) (node (node (node (lf 1155205) (lf 3211625) (lf 1155205) (lf 1155205)) (node (lf 97318524510375) (lf 11543085096) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793800333) (lf 1080981565829988430) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824881924623630630988) (lf 936856484699471894) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1171471) (lf 94568939094056) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 105564659515436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 747682760361295894) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913395) (lf 1062968271127281752) (lf 7986913395) (lf 7986913395))) (node (node (lf 963857191810515078) (lf 138546921832515) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389140541) (lf 8265105211006091182126) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 1130511270958104632) (lf 15101305037) (lf 15101305037)) (lf 69826975227999)) (node (node (lf 125905692565637) (lf 86869874638878) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 12214845494) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 936849886958518284) (lf 7852564549) (lf 7852564549)) (lf 3506485))) (node (node (node (lf 4765048839) (lf 3309941) (lf 4765048839) (lf 4765048839)) (node (lf 106114751783085) (lf 12214255656) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353737) (lf 131955623329876) (lf 132506252353737) (lf 132506252353737)) (node (lf 139104127590573) (lf 1071953479344177188) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 18253725708) (lf 1008905279020490804) (lf 18253725708) (lf 18253725708)) (node (lf 9076653869361651925142) (lf 8855392013067104190508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288983) (lf 1130534358420930582) (lf 6510288983) (lf 6510288983)) (node (lf 68727329300533) (lf 9076770962947600744504) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1286299) (lf 7822203199355556839452) (lf 1286299) (lf 1286299)) (node (lf 16980091037) (lf 864790089736650804) (lf 16980091037) (lf 16980091037)) (node (lf 6376054815) (lf 114362363183131) (lf 6376054815) (lf 6376054815)) (lf 3195139)) (node (node (lf 127005875298439) (lf 95668115193886) (lf 127005875298439) (lf 127005875298439)) (node (lf 1035937878814244998) (lf 116561118134336) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274567) (lf 936839991487938574) (lf 7047274567) (lf 7047274567)) (lf 3227973))) (node (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 8929043885775664726162) (lf 1135023662652096552) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 16107159664) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826438094895) (lf 828759099599945766) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3557007381) (lf 13422362691) (lf 3557007381) (lf 3557007381)) (node (lf 105565532897460) (lf 8264952088618760306734) (lf 105565532897460) (lf 105565532897460)) (node (lf 761931) (lf 1071946881670430756) (lf 761931) (lf 761931)) (node (lf 1135041811574325428) (lf 1108004269548552280) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10551816850382935736334) (lf 7822338307344378200092) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819292335) (lf 8855401024664405458996) (lf 12819292335) (lf 12819292335)) (node (lf 15101305049) (lf 1130534361642156102) (lf 15101305049) (lf 15101305049)) (lf 3522833)) (node (node (lf 11745452171) (lf 8855337962174994251806) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 116561655005256) (lf 15638012103) (lf 15638012103)) (node (lf 16577781927) (lf 1071971070053826574) (lf 16577781927) (lf 16577781927)) (lf 3359055)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 954849990877544478) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336231399437) (lf 9298167931624653324364) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 8560036930209727168534) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049483) (lf 810734798842003486) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424759956) (lf 98967589650476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834291348) (lf 828747553519894548) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 132507191877809) (lf 1044936280431722552) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3691241495) (lf 14228676692) (lf 3691241495) (lf 3691241495)) (node (lf 1564827) (lf 112161863598126) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 138001998282822) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2056427)) (node (node (lf 352291) (lf 9298167905236374257692) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 963870381587415094) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1130537662861443182) (lf 1892515) (lf 1892515)) (lf 3309863))) (node (node (node (lf 10000375941) (lf 3195245) (lf 10000375941) (lf 10000375941)) (node (lf 131403519221927) (lf 11677319208) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707800064226900869260) (lf 15033172046) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873101) (lf 972891878788366358) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5301854223) (lf 783720904101576748) (lf 5301854223) (lf 5301854223)) (node (lf 105015777091735) (lf 8265060173910305767468) (lf 105015777091735) (lf 105015777091735)) (node (lf 118211661586583) (lf 828747553654112278) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896691) (lf 7969876246530466807864) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026205551422750854) (lf 86871887822876) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094009373) (lf 963865986225324078) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 972878684984377400) (lf 16980353237) (lf 16980353237)) (lf 14093884496544365527102)) (node (node (lf 1026915284114751620) (lf 7527046288075924013086) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670170696942895236) (lf 918839882334961728) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 8560262104693537964044) (lf 15638241477) (lf 15638241477)) (lf 3391803))) (node (node (node (lf 1630343) (lf 3309943) (lf 1630343) (lf 1630343)) (node (lf 105564995961004) (lf 1008911876090232872) (lf 105564995961004) (lf 105564995961004)) (node (lf 5839167571) (lf 1135023662786642004) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007368016167084) (lf 9002839860469435924516) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 2228236) (lf 918834384642424867) (lf 2228236) (lf 2228236)) (node (lf 1515577) (lf 117659287601196) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 1130494776941264932) (lf 6510288969) (lf 6510288969)) (node (lf 13724936101521842143284) (lf 7969885260326791331908) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1286173) (lf 6715425576528734748700) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 109963242962996) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 1130522266879852612) (lf 15101321431) (lf 15101321431)) (lf 3416479)) (node (node (lf 31338833174565) (lf 98966650126366) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259987013) (lf 963875881829974080) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 972874286065451022) (lf 7449927719) (lf 7449927719)) (lf 3211591))) (node (node (node (lf 11476787339) (lf 3473791) (lf 11476787339) (lf 11476787339)) (node (lf 93089501971846011145191444) (lf 1135030259721961512) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762089264516544363790356) (lf 138000521592844) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 131957436268774) (lf 7305739406784581795878) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 83418980840616371454885892) (lf 963882476215304259) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516157) (lf 819750794927980590) (lf 516157) (lf 516157)) (node (lf 680011) (lf 1130511269750145062) (lf 680011) (lf 680011)) (lf 69826975162423)) (node (node (lf 10671546511) (lf 112160655638556) (lf 10671546511) (lf 10671546511)) (node (lf 1441187619047702584) (lf 1008905281033994292) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843417) (lf 138004280246376) (lf 1843417) (lf 1843417)) (lf 3490073)) (node (node (lf 1417261) (lf 918821190637289502) (lf 1417261) (lf 1417261)) (node (lf 14564270277) (lf 13422805064) (lf 14564270277) (lf 14564270277)) (node (lf 62129453998121) (lf 6789140490831622602772) (lf 62129453998121) (lf 62129453998121)) (lf 3277139))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 286725) (lf 286725)) (node (lf 11068532865973856059404) (lf 112160789856286) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15638143177) (lf 13690847308) (lf 15638143177) (lf 15638143177)) (node (lf 13282160193960214593576) (lf 8560117993903508357140) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1946263563) (lf 864776894858919964) (lf 1946263563) (lf 1946263563)) (node (lf 134702591025331) (lf 16912449576) (lf 134702591025331) (lf 134702591025331)) (node (lf 117112149942421) (lf 96767426281486) (lf 117112149942421) (lf 117112149942421)) (node (lf 1974385) (lf 936857585284857894) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670533) (lf 116553870327843) (lf 117108525670533) (lf 117108525670533)) (node (lf 516139) (lf 7527136368864564609070) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 1130522264866586662) (lf 2056413) (lf 2056413)) (lf 135805189939383)) (node (node (lf 8191210140077751713934) (lf 10469621788) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223011896) (lf 1135006070600597556) (lf 175926223011896) (lf 175926223011896)) (node (lf 942147) (lf 138005219770486) (lf 942147) (lf 942147)) (lf 3490077))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 123155906297886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124504285601153036) (lf 13691240524) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1941613) (lf 1107982275423682582) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 963877533244899358) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339772796967) (lf 7896026213243641315372) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426781003847) (lf 972862741596012564) (lf 65426781003847) (lf 65426781003847)) (node (lf 16175177905) (lf 114362498285638) (lf 16175177905) (lf 16175177905))) (node (node (lf 118208171532435) (lf 123156242088032) (lf 118208171532435) (lf 118208171532435)) (node (lf 1400987) (lf 1080959575597367342) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 127555161251944) (lf 6510321693) (lf 6510321693)) (lf 14020088513050138345532)) (node (node (lf 1466531) (lf 1134992876461064220) (lf 1466531) (lf 1466531)) (node (lf 97926090784102505085681668) (lf 117659958689846) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315726437) (lf 936838891842076684) (lf 7315726437) (lf 7315726437)) (lf 3359023))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 1008905279020367912) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 131949851967566) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091621) (lf 936839992964333604) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 96217938911367) (lf 918841537910636588) (lf 96217938911367) (lf 96217938911367)) (node (lf 100617327796375) (lf 954857684640317484) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 138002669158422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16309182643) (lf 972891881070067768) (lf 16309182643) (lf 16309182643))) (node (node (lf 153935386165268) (lf 10469310492) (lf 153935386165268) (lf 153935386165268)) (node (lf 12953559197) (lf 11677974574) (lf 12953559197) (lf 12953559197)) (node (lf 9298167940976408625308) (lf 1130533261190987832) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 16913400032)) (node (node (lf 88859811120685952419553314) (lf 94568603549726) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 98531217821735768159698950) (lf 918839885556187200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547845) (lf 7969669057857863204878) (lf 16443547845) (lf 16443547845)) (lf 3440961))) (node (node (node (lf 13355901063) (lf 3375485) (lf 13355901063) (lf 13355901063)) (node (lf 3691421747) (lf 13690830888) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 138552827412566) (lf 16309215443) (lf 16309215443)) (node (lf 62129856897071) (lf 1044949473765949476) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013723795) (lf 954868679756505152) (lf 12013723795) (lf 12013723795)) (node (lf 3825655849) (lf 1008900882987483180) (lf 3825655849) (lf 3825655849)) (node (lf 123709622493385) (lf 114360215437339) (lf 123709622493385) (lf 123709622493385)) (node (lf 139104664461493) (lf 9076770969544670511172) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10537312397) (lf 810733703289798684) (lf 10537312397) (lf 10537312397)) (node (lf 8523341879) (lf 9298077846437966217268) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348696) (lf 138002669551686) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3383707)) (node (node (lf 1333122668064743462) (lf 8264961087021922041886) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 119310502125765) (lf 138551351017536) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 8560117990604973473806) (lf 16577798375) (lf 16577798375)) (lf 3457353)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577771) (lf 1008893184392675358) (lf 130304007577771) (lf 130304007577771)) (node (lf 99740291179273090748661770) (lf 9298113888429124780108) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957033582820) (lf 1071971070456479764) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1946263557) (lf 954848888547205148) (lf 1946263557) (lf 1946263557)) (node (lf 103916265447573) (lf 7822203208151649861676) (lf 103916265447573) (lf 103916265447573)) (node (lf 134705007206597) (lf 972862741193359374) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107241) (lf 1044949473900167206) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954848892909928580) (lf 639011) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564861) (lf 105564793733166) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 1130537658029604902) (lf 2056415) (lf 2056415)) (lf 135805122822326)) (node (node (lf 15101075613) (lf 9298113862040845713436) (lf 15101075613) (lf 15101075613)) (node (lf 1581241) (lf 8855301946572114755638) (lf 1581241) (lf 1581241)) (node (lf 1925349) (lf 1071975468972752984) (lf 1925349) (lf 1925349)) (lf 3473695))) (node (node (node (lf 4630618117) (lf 3260771) (lf 4630618117) (lf 4630618117)) (node (lf 11142112669538808283150) (lf 10604232734) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130306155323589) (lf 14227767374) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930605) (lf 8560117995003019984918) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828891447050372) (lf 10603749406) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424633258007) (lf 7527136367765052981292) (lf 65424633258007) (lf 65424633258007)) (node (lf 103367511432038939215151126) (lf 1062934734143586324) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132506789224625) (lf 127557308907624) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118209782210711) (lf 16107044931) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575925) (lf 116559910174766) (lf 4362575925) (lf 4362575925)) (node (lf 6241755165) (lf 138005085290612) (lf 6241755165) (lf 6241755165)) (lf 16980484285)) (node (node (lf 88255274414894044026257412) (lf 1008893184392364062) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907840344261) (lf 1008906380545622070) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 114361021595660) (lf 7852630117) (lf 7852630117)) (lf 3391797))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715651726) (lf 900819985864507432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085556937) (lf 117661971955796) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104396091565) (lf 114361021792292) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95668115988618) (lf 98961281540148) (lf 95668115988618) (lf 95668115988618)) (node (lf 135801968320663) (lf 11543363628) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 1130531059885998102) (lf 1777753) (lf 1777753)) (node (lf 68727329415221) (lf 1107999869891428408) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 153937533927444) (lf 774704906270769180) (lf 153937533927444) (lf 153937533927444)) (node (lf 16980091061) (lf 9297978767246163886132) (lf 16980091061) (lf 16980091061)) (node (lf 6510338079) (lf 891820483057057819) (lf 6510338079) (lf 6510338079)) (lf 16107962560)) (node (node (lf 100617059360903) (lf 7895990176750040891422) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023044231) (lf 12885540928) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892455) (lf 936838891976294414) (lf 1892455) (lf 1892455)) (lf 3547567))) (node (node (node (lf 13422870660) (lf 3473789) (lf 13422870660) (lf 13422870660)) (node (lf 12282388627) (lf 8456355880) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 15033417824) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826438324271) (lf 1107999868549251108) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1220629) (lf 105561572532288) (lf 1220629) (lf 1220629)) (node (lf 4362543145) (lf 11543756844) (lf 4362543145) (lf 4362543145)) (node (lf 123159866671304) (lf 972867689868099620) (lf 123159866671304) (lf 123159866671304)) (node (lf 1135041812513980596) (lf 1044953874765250648) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14832607389) (lf 7822284264148849655836) (lf 14832607389) (lf 14832607389)) (node (lf 12953575607) (lf 98964502855732) (lf 12953575607) (lf 12953575607)) (node (lf 193520556818520) (lf 1130531063107223622) (lf 193520556818520) (lf 193520556818520)) (lf 3440913)) (node (node (lf 11745468587) (lf 864777995108745246) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035271) (lf 13422411848) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 9076689875064563744782) (lf 16040911047) (lf 16040911047)) (lf 3391821)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 86869874950174) (lf 130304007577765) (lf 130304007577765)) (node (lf 1053954476615417994) (lf 9298122895628379537484) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131957033566408) (lf 8560027923010472411158) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 5167751181) (lf 1134992876326379548) (lf 5167751181) (lf 5167751181)) (node (lf 134702322458773) (lf 783720901618548780) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 738675560972320788) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192074417) (lf 891813893100847160) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237015) (lf 963886881576763476) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 109962840309806) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 107763951951940) (lf 1728667) (lf 1728667)) (lf 1040507)) (node (node (lf 15033958556) (lf 117658213859356) (lf 15033958556) (lf 15033958556)) (node (lf 614467) (lf 112162400469046) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1062977065811017832) (lf 1925351) (lf 1925351)) (lf 3309861))) (node (node (node (lf 1220741) (lf 3309929) (lf 1220741) (lf 1220741)) (node (lf 97318524510351) (lf 918829986595848232) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886822541) (lf 14362001486) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824881924623630630956) (lf 7969876227838769135638) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2080497675) (lf 109962102112296) (lf 2080497675) (lf 2080497675)) (node (lf 101717107957927) (lf 864785694911365164) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 1130494776001740822) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852679251) (lf 1071975470382039128) (lf 7852679251) (lf 7852679251))) (node (node (lf 963870386419851410) (lf 6641539521041959993372) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094074925) (lf 8855401021365870575662) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 1130512370469748792) (lf 16980386013) (lf 16980386013)) (lf 69826975227967)) (node (node (lf 125906229436549) (lf 6715389548831227346974) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 1135007170112225334) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 936856484028383244) (lf 6778560549) (lf 6778560549)) (lf 3359031))) (node (node (node (lf 1171591) (lf 3162487) (lf 1171591) (lf 1171591)) (node (lf 132503030849709) (lf 1135007169977434152) (lf 132503030849709) (lf 132503030849709)) (node (lf 131956429430988) (lf 1080980467258097748) (lf 131956429430988) (lf 131956429430988)) (node (lf 130307497500845) (lf 7305739405685070168100) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 18253725708) (lf 1080962874132160564) (lf 18253725708) (lf 18253725708)) (node (lf 9076626847213796245654) (lf 116559775957036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401673) (lf 1130537656955863062) (lf 5973401673) (lf 5973401673)) (node (lf 68727329169461) (lf 9003056044246666379320) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302683) (lf 7895990175650529263644) (lf 1302683) (lf 1302683)) (node (lf 9298023808193998979228) (lf 8265006135112823734324) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8523604047) (lf 138002669535300) (lf 8523604047) (lf 8523604047)) (lf 3219847)) (node (node (lf 819750800901554310) (lf 783713205037154334) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486466154191170060422) (lf 9298113881832055013440) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 828759097989333006) (lf 7047274535) (lf 7047274535)) (lf 3293509))) (node (node (node (lf 9597722763) (lf 3383707) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 1008923970718318632) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 16912466044) (lf 51132995510293) (lf 51132995510293)) (node (lf 110620845065368920025317422) (lf 114361021808678) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5704491029) (lf 112155421147203) (lf 5704491029) (lf 5704491029)) (node (lf 12416630964) (lf 98967723868206) (lf 12416630964) (lf 12416630964)) (node (lf 761883) (lf 96768164585510) (lf 761883) (lf 761883)) (node (lf 2023543) (lf 8707908156658962727000) (lf 2023543) (lf 2023543))) (node (node (lf 10551960965571011592206) (lf 7896125283639350624284) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292319) (lf 117659824472116) (lf 12819292319) (lf 12819292319)) (node (lf 1843421) (lf 1130537660177088582) (lf 1843421) (lf 1843421)) (lf 3178773)) (node (node (lf 15772016811) (lf 109961766567966) (lf 15772016811) (lf 15772016811)) (node (lf 119311039013061) (lf 117661166649416) (lf 119311039013061) (lf 119311039013061)) (node (lf 15503777959) (lf 8781623034677966864398) (lf 15503777959) (lf 15503777959)) (lf 3457359)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 6936768500368374268044) (lf 8855401012569777553438) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59929625468997) (lf 1008918475173527628) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726059) (lf 828759098526203926) (lf 15906726059) (lf 15906726059))) (node (node (lf 112710479093899) (lf 864777994370547742) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002839869819446395028) (lf 9297969755648862617644) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 1130511268542185492) (lf 1761367) (lf 1761367)) (node (lf 16175177961) (lf 1062950678941237304) (lf 16175177961) (lf 16175177961))) (node (node (lf 5838725143) (lf 116556688949315) (lf 5838725143) (lf 5838725143)) (node (lf 2056383) (lf 9298077843139431333934) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 13960085659) (lf 1810525) (lf 1810525)) (lf 2072701)) (node (node (lf 417827) (lf 131951865233436) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 1008906378532208694) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 792714907673067532) (lf 1990891) (lf 1990891)) (lf 3326247))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 131404458762415) (lf 95665967710248) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898132620) (lf 1135030259721961550) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873069) (lf 1044949472826425366) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5301985295) (lf 878297596391964716) (lf 5301985295) (lf 5301985295)) (node (lf 135802505339063) (lf 8855355984270085161004) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653068487) (lf 1130504671606538262) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662547) (lf 936857586492817464) (lf 16443662547) (lf 16443662547))) (node (node (lf 3825393685) (lf 810733698323644444) (lf 3825393685) (lf 3825393685)) (node (lf 8389107757) (lf 123156980039726) (lf 8389107757) (lf 8389107757)) (node (lf 14832803997) (lf 1130522266074546232) (lf 14832803997) (lf 14832803997)) (lf 16980517089)) (node (node (lf 1026919682161262724) (lf 774706002561171486) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172895966150788) (lf 7822338327135587500096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 936830095883141134) (lf 15638241445) (lf 15638241445)) (lf 3506491))) (node (node (node (lf 10134610055) (lf 3342711) (lf 10134610055) (lf 10134610055)) (node (lf 1080969475564880044) (lf 12885426216) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 102158438002440724053245970) (lf 123159664394326) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8855504637150434525356) (lf 936856485638996004) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1543675923) (lf 100060793167926) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 9298122878036193493036) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792317210438565960) (lf 96768030367780) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104664576213) (lf 9076689904751377694788) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478020865789331144716) (lf 7527082315773431414812) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592287) (lf 7822338320538517733428) (lf 4362592287) (lf 4362592287)) (node (lf 15101321375) (lf 1062957274601717828) (lf 15101321375) (lf 15101321375)) (lf 3449251)) (node (node (lf 57727112241189) (lf 9297969747952281223198) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745223) (lf 123158187999296) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 1044931880103510030) (lf 7986798663) (lf 7986798663)) (lf 3260743))) (node (node (node (lf 13624270987) (lf 3506559) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 123153758814248) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632852) (lf 1130512367516958732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1080995317913796782) (lf 936849888703348774) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339626131) (lf 1080976068271767619) (lf 99516339626131) (lf 99516339626131)) (node (lf 499755) (lf 7896026214343152943150) (lf 499755) (lf 499755)) (node (lf 104576584825608356753915930) (lf 891803996086911014) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 69826975031351)) (node (node (lf 12819095703) (lf 9298077833243826683932) (lf 12819095703) (lf 12819095703)) (node (lf 1441187619047702584) (lf 131953475846196) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843409) (lf 129756331991148) (lf 1843409) (lf 1843409)) (lf 3375389)) (node (node (lf 59926403915789) (lf 7822338308443889827870) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012101) (lf 1135017065716875336) (lf 15638012101) (lf 15638012101)) (node (lf 13282160193960349040712) (lf 936838892378947604) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3375445))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 548869) (lf 548869)) (node (lf 11068532865973856010252) (lf 9298077834343338311710) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8560262142083443769540) (lf 1135019264605536332) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404873) (lf 9002839851673342902292) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3020005387) (lf 900809546141335580) (lf 3020005387) (lf 3020005387)) (node (lf 99517816152213) (lf 1032232) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 1130512367651176462) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856946281) (lf 8560181054193896308774) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136348821) (lf 116553870327875) (lf 117110136348821) (lf 117110136348821)) (node (lf 516123) (lf 864786791201767470) (lf 516123) (lf 516123)) (node (lf 1810587) (lf 1044926383417786406) (lf 1810587) (lf 1810587)) (lf 135805928259798)) (node (node (lf 12953313437) (lf 1134992876326469660) (lf 12953313437) (lf 12953313437)) (node (lf 1581247) (lf 7527136373262611120182) (lf 1581247) (lf 1581247)) (node (lf 942115) (lf 1130531064315183192) (lf 942115) (lf 942115)) (lf 3359007))) (node (node (node (lf 1089541) (lf 3162467) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488437388) (lf 9298167906335885885470) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323595) (lf 1135019264740130892) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792478797) (lf 7305739397988488773654) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552966797) (lf 1008895937332641822) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772698647) (lf 100067101294636) (lf 31339772698647) (lf 31339772698647)) (node (lf 65427317907527) (lf 1130522263658627092) (lf 65427317907527) (lf 65427317907527)) (node (lf 132507057660081) (lf 972886382975057990) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118209782145171) (lf 123153758814275) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056363) (lf 11677581358) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 138004279984232) (lf 8389369941) (lf 8389369941)) (lf 114852565098911132447113276)) (node (node (lf 1351717) (lf 783713199668396062) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 963870384271835190) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 7969732107153134878732) (lf 7852597349) (lf 7852597349)) (lf 3457327))) (node (node (node (lf 1105927) (lf 3375473) (lf 1105927) (lf 1105927)) (node (lf 7010555477762724118670) (lf 1080962874132037672) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920488879339946054) (lf 16912449614) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 132507057823949) (lf 7969741127546529169444) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 783713206178758790) (lf 864790088998453300) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968418983) (lf 963864884029276204) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076770979996205891734) (lf 972862741730230294) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9224480056519836713138) (lf 1044949475108126776) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 153937533648916) (lf 6641602571436743295004) (lf 153937533648916) (lf 153937533648916)) (node (lf 16980123837) (lf 1135002772065714222) (lf 16980123837) (lf 16980123837)) (node (lf 6510338135) (lf 1130534360702631992) (lf 6510338135) (lf 6510338135)) (lf 16913400000)) (node (node (lf 88859811084653856798556166) (lf 7379481342685233922078) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023060679) (lf 954868679756595264) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 9076473702282449567758) (lf 16443547813) (lf 16443547813)) (lf 3473729))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 12282405043) (lf 117653516173352) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 14362329174) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574799) (lf 1062963872275464228) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14161207443) (lf 963875879145463872) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542185) (lf 131952938975276) (lf 35737953542185) (lf 35737953542185)) (node (lf 1008925627905638600) (lf 114360216412196) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 139104664330421) (lf 972891882009591878) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12684861589) (lf 7527091322972686172188) (lf 12684861589) (lf 12684861589)) (node (lf 4228243487) (lf 963869282075787316) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348696) (lf 972886377069330459) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244301)) (node (node (lf 1400875) (lf 8855256897381701435422) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 12885934144) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 8781478919489890746382) (lf 15638257863) (lf 15638257863)) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 1080950779504345118) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772262603) (lf 8265105227498765598796) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461640) (lf 6125057705276382412822) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3020005381) (lf 963856087936163868) (lf 3020005381) (lf 3020005381)) (node (lf 101716973625493) (lf 7895990184446622285868) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 1130522263255973902) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194349) (lf 1071971071664439334) (lf 16175194349) (lf 16175194349))) (node (node (lf 954862087519248530) (lf 639043) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548467) (lf 9298023799943902789678) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 1130538757541249062) (lf 1826971) (lf 1826971)) (lf 1112522164304265398)) (node (node (lf 12886196380) (lf 954848891365916700) (lf 12886196380) (lf 12886196380)) (node (lf 1581233) (lf 105565330604086) (lf 1581233) (lf 1581233)) (node (lf 1990885) (lf 1130534362850115672) (lf 1990885) (lf 1990885)) (lf 3490079))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852366) (lf 94563234840616) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306155323533) (lf 1135023662652096590) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722466349) (lf 9076626829067826954262) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828892453707914) (lf 1134993975838007326) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424633159703) (lf 864785691690139692) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 1130537656821645332) (lf 119311441748119) (lf 119311441748119)) (node (lf 16174948529) (lf 129756332163180) (lf 16174948529) (lf 16174948529))) (node (node (lf 118209782145159) (lf 16912449603) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575917) (lf 9298113871936450363438) (lf 4362575917) (lf 4362575917)) (node (lf 8389369885) (lf 135251742646390) (lf 8389369885) (lf 8389369885)) (lf 139104664527037)) (node (node (lf 99517413499013) (lf 1080950779504033822) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342661) (lf 131953610063926) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 972874285931233292) (lf 7315693637) (lf 7315693637)) (lf 3424565))) (node (node (node (lf 2617434119) (lf 3195253) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959783715618958) (lf 918834384642424872) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579145) (lf 963886876946251860) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057627309) (lf 972874287541846052) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 95668115988614) (lf 107214463942708) (lf 95668115988614) (lf 95668115988614)) (node (lf 7010591510958326464662) (lf 1135001672419491884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401685) (lf 1062934734277804054) (lf 5973401685) (lf 5973401685)) (node (lf 64329148440629) (lf 8560262128882793775160) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 237595) (lf 7527055294175667142684) (lf 237595) (lf 237595)) (node (lf 12684992669) (lf 819754096684089396) (lf 12684992669) (lf 12684992669)) (node (lf 6376054863) (lf 891820488761327684) (lf 6376054863) (lf 6376054863)) (lf 138554573062336)) (node (node (lf 127005875364007) (lf 8264925058224903012382) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575462789314) (lf 1135012667535769664) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449944167) (lf 792724803412082702) (lf 7449944167) (lf 7449944167)) (lf 3178821))) (node (node (node (lf 1638534) (lf 3506557) (lf 1638534) (lf 1638534)) (node (lf 16308953267) (lf 1080980466318344232) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 1135030259856408672) (lf 64327403610181) (lf 64327403610181)) (node (lf 69826438291535) (lf 8560262117887677497380) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1946329107) (lf 109956397858883) (lf 1946329107) (lf 1946329107)) (node (lf 106115288719541) (lf 1135001672554086444) (lf 106115288719541) (lf 106115288719541)) (node (lf 778333) (lf 1044925283906158628) (lf 778333) (lf 778333)) (node (lf 1135041812513849524) (lf 1062968273274765400) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 8117414155484147122316) (lf 105563585773596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 116560312827956) (lf 12953575599) (lf 12953575599)) (node (lf 193520556802136) (lf 1062958374113345606) (lf 193520556802136) (lf 193520556802136)) (lf 3457297)) (node (node (lf 11611234443) (lf 105563719991326) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 1135017065582280776) (lf 14027399367) (lf 14027399367)) (node (lf 16040911015) (lf 972891878251495438) (lf 16040911015) (lf 16040911015)) (lf 3457357)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 8855392005370522796062) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 963882478899740748) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 792724803948953622) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217805837) (lf 85770363232284) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936804533563976614036) (lf 8264952087519248678956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 747682760227078164) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175194321) (lf 114361558761528) (lf 16175194321) (lf 16175194321))) (node (node (lf 2080563219) (lf 1080980466318344259) (lf 2080563219) (lf 2080563219)) (node (lf 1564851) (lf 7822338317239982850094) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 138001864065092) (lf 2056395) (lf 2056395)) (lf 2072827)) (node (node (lf 303139) (lf 963856090620674076) (lf 303139) (lf 303139)) (node (lf 680003) (lf 9298077847537477845046) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1099008061853302892) (lf 1990887) (lf 1990887)) (lf 3326245))) (node (node (node (lf 1351813) (lf 3342697) (lf 1351813) (lf 1351813)) (node (lf 105015240155303) (lf 95662746484776) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132676) (lf 1135024762163740750) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016382146554406048989228) (lf 9076680872263355498518) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3154239495) (lf 116561319460904) (lf 3154239495) (lf 3154239495)) (node (lf 101717107957911) (lf 900814488709169196) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 96767426347030) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852679219) (lf 1108004267401068632) (lf 7852679219) (lf 7852679219))) (node (node (lf 963870385950048390) (lf 7526983236581629083676) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074909) (lf 117659421818926) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 114361558589496) (lf 15101304989) (lf 15101304989)) (lf 14093884496544902529118)) (node (node (lf 810742502000967812) (lf 7084324430306089467934) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172896167502018) (lf 109964048269376) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 972891878117277708) (lf 15906709733) (lf 15906709733)) (lf 3424567))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 132504104607919) (lf 100064014286888) (lf 132504104607919) (lf 132504104607919)) (node (lf 131956429430984) (lf 138552693194836) (lf 131956429430984) (lf 131956429430984)) (node (lf 139104127393965) (lf 936849888569131044) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 18253725708) (lf 12080144436) (lf 18253725708) (lf 18253725708)) (node (lf 9076653869361651826838) (lf 954857687458938924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 1130538756467507222) (lf 6510288981) (lf 6510288981)) (node (lf 13724936101522781667380) (lf 9076843020541638803512) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1269907) (lf 95667980976156) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 105565196386356) (lf 1564735) (lf 1564735)) (node (lf 6375989279) (lf 972885277557686299) (lf 6375989279) (lf 6375989279)) (lf 3293443)) (node (node (lf 1035923583015338118) (lf 7527082316872943042590) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575395639430) (lf 954868682575216704) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986864231) (lf 891809492772634638) (lf 7986864231) (lf 7986864231)) (lf 3342661))) (node (node (node (lf 11476770955) (lf 3408255) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 14362001448) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 16846028827) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192090799) (lf 1044931881714122790) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5704687637) (lf 112163272900684) (lf 5704687637) (lf 5704687637)) (node (lf 12886417590) (lf 7084369475098456277038) (lf 12886417590) (lf 12886417590)) (node (lf 778323) (lf 828753601303609382) (lf 778323) (lf 778323)) (lf 69826975260759)) (node (node (lf 10551960982613777399830) (lf 8265060165114212745244) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 963869284760207412) (lf 12819226783) (lf 12819226783)) (node (lf 15101272273) (lf 1130538759688732742) (lf 15101272273) (lf 15101272273)) (lf 3375385)) (node (node (lf 15771984011) (lf 9298059819944828796958) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035269) (lf 123158724870216) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 9076770939857856561166) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539279)))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488486564) (lf 117658348077086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 131955086458956) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 891809493309505558) (lf 16040943819) (lf 16040943819))) (node (node (lf 112711552835723) (lf 900809546275553310) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002857884217955877012) (lf 810742499382820908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 891797948303196180) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507057856721) (lf 1071957878195994680) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5838921751) (lf 14362001475) (lf 5838921751) (lf 5838921751)) (node (lf 1466539) (lf 954858784151945262) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 16846028976) (lf 6510321749) (lf 6510321749)) (lf 68727329366077)) (node (node (lf 1351843) (lf 1080949680932519964) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 12214452278) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 936830095748923404) (lf 1925315) (lf 1925315)) (lf 3457321))) (node (node (node (lf 13221601413) (lf 3162479) (lf 13221601413) (lf 13221601413)) (node (lf 131403519221903) (lf 98961281417256) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 123153758814286) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 1107999867609726998) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43433863536651) (lf 864785690951942188) (lf 43433863536651) (lf 43433863536651)) (node (lf 101717107859607) (lf 112161729380396) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 882790749182656534) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662515) (lf 7969885253729721565240) (lf 16443662515) (lf 16443662515))) (node (node (lf 5972877333) (lf 954848888546983964) (lf 5972877333) (lf 5972877333)) (node (lf 8389107741) (lf 131953073193006) (lf 8389107741) (lf 8389107741)) (node (lf 16980353229) (lf 1044936279022436408) (lf 16980353229) (lf 16980353229)) (lf 16980517057)) (node (node (lf 8412526040113556504708) (lf 7822194193255813709854) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 8265060184905422045248) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 792716007318929422) (lf 16443613413) (lf 16443613413)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 131954281685166) (lf 13422362664) (lf 131954281685166) (lf 131954281685166)) (node (lf 14430150867) (lf 131955757547606) (lf 14430150867) (lf 14430150867)) (node (lf 9298226494919463764140) (lf 936857585150640164) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10134659219) (lf 100064014393398) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 963864886713696300) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509781) (lf 828752501791981604) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664576181) (lf 972891881875374148) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164980977407000588) (lf 8855247889082935050268) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523358271) (lf 7896125296833490157620) (lf 8523358271) (lf 8523358271)) (node (lf 14967038111) (lf 1130534361507938372) (lf 14967038111) (lf 14967038111)) (lf 3482023)) (node (node (lf 57728185999399) (lf 7084369466302363254814) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745221) (lf 1008911878103760960) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 1071953477867782158) (lf 7986798631) (lf 7986798631)) (lf 3293511))) (node (node (node (lf 13624500363) (lf 3539327) (lf 13624500363) (lf 13624500363)) (node (lf 93091568025198314593337364) (lf 16107044904) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974708232082422267924) (lf 138002669076492) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 131957436268718) (lf 7969822193439333613606) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 117108525670547) (lf 13690830915) (lf 117108525670547) (lf 117108525670547)) (node (lf 499739) (lf 8264961095818015064110) (lf 499739) (lf 499739)) (node (lf 1827037) (lf 1130512369261789222) (lf 1827037) (lf 1827037)) (lf 13798732086116386390070)) (node (node (lf 14966579351) (lf 918820094346887196) (lf 14966579351) (lf 14966579351)) (node (lf 1441187619047702584) (lf 1080962875072053300) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 138004548681836) (lf 843877) (lf 843877)) (lf 3391773)) (node (node (lf 11068316684945203691532) (lf 7896125284738862252062) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128107668971721) (lf 963882476215320652) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807456308923179341512744) (lf 6789149498030877360148) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391829))))) (node (node (node (node (node (lf 548871) (lf 3539287) (lf 548871) (lf 548871)) (node (lf 97318390292645) (lf 918821193858514974) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663051) (lf 112158642389068) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 7969876226739257507860) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5167489035) (lf 918841536836894748) (lf 5167489035) (lf 5167489035)) (node (lf 134702322573477) (lf 7084333445201925619756) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307415701) (lf 114359612325902) (lf 119311307415701) (lf 119311307415701)) (node (lf 202317723713644) (lf 8781541983078813581350) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 117110136283269) (lf 117653516173379) (lf 117110136283269) (lf 117110136283269)) (node (lf 1007679) (lf 8265006131814288850990) (lf 1007679) (lf 1007679)) (node (lf 1827027) (lf 1062940781927301158) (lf 1827027) (lf 1827027)) (lf 135805928259766)) (node (node (lf 15100797085) (lf 85770363322396) (lf 15100797085) (lf 15100797085)) (node (lf 12953526449) (lf 864791189248278582) (lf 12953526449) (lf 12953526449)) (node (lf 106994141370981130044981282) (lf 1062968269717995608) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408159))) (node (node (node (lf 1409392645) (lf 3195235) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 131951999451166) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 963886874261880910) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792478765) (lf 936849887629606934) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 774704907278172292) (lf 1008913529518686238) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424767508519) (lf 9297978762848117375020) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 1044920335634071572) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175145169) (lf 1107994371796418630) (lf 16175145169) (lf 16175145169))) (node (node (lf 100615985488007) (lf 123158389571680) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056347) (lf 1135002771931119662) (lf 2056347) (lf 2056347)) (node (lf 6241820701) (lf 129754184507500) (lf 6241820701) (lf 6241820701)) (lf 16980549869)) (node (node (lf 29140078370853) (lf 918821190502776862) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115941660810297348) (lf 8855446061760190873654) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 7969741114352389636108) (lf 7047258181) (lf 7047258181)) (lf 3522863))) (node (node (node (lf 1543626759) (lf 3408241) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959783715651750) (lf 12080021544) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322848423038629232654) (lf 1032270) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 132507057823917) (lf 9002758795676143108132) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 86871016292486) (lf 900818886352986164) (lf 86871016292486) (lf 86871016292486)) (node (lf 105015642742935) (lf 1008900880974069804) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 1130522263792844822) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007157) (lf 1062963873617641528) (lf 2007157) (lf 2007157))) (node (node (lf 1261056277933637652) (lf 8264916049926136627228) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12685058221) (lf 7896026217641687826484) (lf 12685058221) (lf 12685058221)) (node (lf 6510338127) (lf 1130537659237564472) (lf 6510338127) (lf 6510338127)) (lf 16913268928)) (node (node (lf 88859811120682653817520134) (lf 7527055295275178770462) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118210990497927) (lf 1008911876090347584) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 792723703900438542) (lf 15369543845) (lf 15369543845)) (lf 3506497))) (node (node (node (lf 1097860) (lf 3416479) (lf 1097860) (lf 1097860)) (node (lf 12148170899) (lf 123151745400872) (lf 12148170899) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 131956428636256) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826572574767) (lf 1071971071530221604) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161436819) (lf 12885450816) (lf 14161436819) (lf 14161436819)) (node (lf 4362543157) (lf 1080958477025542188) (lf 4362543157) (lf 4362543157)) (node (lf 123159866687700) (lf 114360216150052) (lf 123159866687700) (lf 123159866687700)) (node (lf 134705544077493) (lf 1044949476047650886) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12684861581) (lf 100066027552796) (lf 12684861581) (lf 12684861581)) (node (lf 8523341871) (lf 1008905279020580916) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348696) (lf 972886381565771846) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375377)) (node (node (lf 3154485291) (lf 100066161770526) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 1135012667670364224) (lf 13490512069) (lf 13490512069)) (node (lf 15638257831) (lf 936857583674245134) (lf 15638257831) (lf 15638257831)) (lf 3244363)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 130303739125925) (lf 10603839518) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 8855401037858544992332) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542600) (lf 6789140491931134230550) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3020136461) (lf 1080949679992627228) (lf 3020136461) (lf 3020136461)) (node (lf 134702591025317) (lf 8264925065921484406828) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406084) (lf 698140415546802196) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175194345) (lf 8560262118987189125158) (lf 16175194345) (lf 16175194345))) (node (node (lf 954862087049461892) (lf 138546787237955) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548459) (lf 864786794422992942) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 101166882185272) (lf 1728715) (lf 1728715)) (lf 2056315)) (node (node (lf 15033680028) (lf 8265105201110486532124) (lf 15033680028) (lf 15033680028)) (node (lf 565315) (lf 864791192469504054) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1130537661385048152) (lf 1876163) (lf 1876163)) (lf 3522847))) (node (node (node (lf 4630814725) (lf 3178857) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567594819598) (lf 1008900880973791272) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306960629957) (lf 116556688949326) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 7305793441184017317910) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828892453707908) (lf 86869874860062) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93694038668630720082395158) (lf 8265006130714777223212) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610110881943) (lf 738675561106538518) (lf 122610110881943) (lf 122610110881943)) (node (lf 8892402629997261095088) (lf 130855843790958) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 819742003734659206) (lf 1032259) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575901) (lf 954858786970566702) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 138005219508342) (lf 15101305045) (lf 15101305045)) (lf 9335178535360133824700)) (node (node (lf 125906229502117) (lf 10603528222) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853765) (lf 138550679928886) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 1107982274752593932) (lf 7315693605) (lf 7315693605)) (lf 3473717))) (node (node (node (lf 4764917767) (lf 3277173) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 963870381587218472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353741) (lf 123159530176596) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127590605) (lf 1044931881579905060) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 783713206178758790) (lf 954870335466537012) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925158) (lf 94566456344620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 1130533258909286422) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329300565) (lf 8781623057767711047736) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 253979) (lf 783712102304301084) (lf 253979) (lf 253979)) (node (lf 16980091053) (lf 7527136372163099492404) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 1130512371275055172) (lf 8523604055) (lf 8523604055)) (lf 3187075)) (node (node (lf 127005338427527) (lf 8855220868584682405918) (lf 127005338427527) (lf 127005338427527)) (node (lf 963880284776317062) (lf 105561572622400) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986815079) (lf 6789149494732342476814) (lf 7986815079) (lf 7986815079)) (lf 3195205))) (node (node (node (lf 1638532) (lf 3539325) (lf 1638532) (lf 1638532)) (node (lf 16308920467) (lf 14227767336) (lf 16308920467) (lf 16308920467)) (node (lf 48933972254741) (lf 138554572243056) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438291503) (lf 9003056033251550101540) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5704425491) (lf 13422362659) (lf 5704425491) (lf 5704425491)) (node (lf 105565532897460) (lf 7896017207143898185774) (lf 105565532897460) (lf 105565532897460)) (node (lf 761939) (lf 1062939682415673380) (lf 761939) (lf 761939)) (node (lf 1103514964915290292) (lf 1071975472529522776) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1302559) (lf 109961632350236) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 8265105214304626065460) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 1130533262130511942) (lf 1843423) (lf 1843423)) (lf 3490065)) (node (node (lf 15772000427) (lf 9298023791147809767454) (lf 15772000427) (lf 15772000427)) (node (lf 14564270279) (lf 109959619133512) (lf 14564270279) (lf 14564270279)) (node (lf 16577781959) (lf 1044949472289554446) (lf 16577781959) (lf 16577781959)) (lf 3490125)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 130304812884133) (lf 116558836432926) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710789) (lf 123158993305676) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 6789149499130388987926) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017453136196747268) (lf 86865915215902) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 9002857885867424759972) (lf 8855247897879028072492) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 96767426330644) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194289) (lf 972878686393663544) (lf 16175194289) (lf 16175194289))) (node (node (lf 5838659603) (lf 14227767363) (lf 5838659603) (lf 5838659603)) (node (lf 1564843) (lf 7896125293534955274286) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 108863463579718) (lf 1663131) (lf 1663131)) (lf 2056435)) (node (node (lf 319523) (lf 123155772080156) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 954863182198456374) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1130537662727225452) (lf 1892547) (lf 1892547)) (lf 3162407))) (node (node (node (lf 1613957) (lf 3178861) (lf 1613957) (lf 1613957)) (node (lf 97318524477583) (lf 1008901980485435432) (lf 97318524477583) (lf 97318524477583)) (node (lf 8117504253868195217548) (lf 117656200593486) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091627) (lf 936857584211116054) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3154370575) (lf 548904) (lf 3154370575) (lf 3154370575)) (node (lf 135802102669491) (lf 7822338316140471222316) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 138000521674774) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896947) (lf 936856486981173304) (lf 7986896947) (lf 7986896947))) (node (node (lf 963870386419851398) (lf 7895918118056491204636) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107765) (lf 9298122879135705120814) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 138002669436984) (lf 14832804045) (lf 14832804045)) (lf 14093884496544902398014)) (node (node (lf 1026919682631049378) (lf 7379472335485979164702) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412634141899923931268) (lf 900825487046672448) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 1098992667683880972) (lf 16443580645) (lf 16443580645)) (lf 3359035))) (node (node (node (lf 1368199) (lf 3277175) (lf 1368199) (lf 1368199)) (node (lf 132504104607917) (lf 918839882200645672) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 14228111444) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167116) (lf 7969822192339821985828) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2228238) (lf 98964502765620) (lf 2228238) (lf 2228238)) (node (lf 9076653868811560468630) (lf 8265105209906579554348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385289) (lf 747687708499165220) (lf 5973385289) (lf 5973385289)) (node (lf 13724904574675183108148) (lf 936857587298123844) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1269899) (lf 783712105525526556) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 864790092957876276) (lf 4362592311) (lf 4362592311)) (node (lf 8523603999) (lf 972885279906660420) (lf 8523603999) (lf 8523603999)) (lf 3350935)) (node (node (lf 1035927981061849222) (lf 8264952079822667284510) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646665) (lf 117660629778496) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 114361021612046) (lf 7449927751) (lf 7449927751)) (lf 3162439))) (node (node (node (lf 13624254603) (lf 3441023) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864357) (lf 15033172008) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632900) (lf 96767426265100) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192058031) (lf 1107982276497424422) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801187861) (lf 954875276826345539) (lf 46732801187861) (lf 46732801187861)) (node (lf 12886417588) (lf 7527091332868290822190) (lf 12886417588) (lf 12886417588)) (node (lf 778315) (lf 1130504672680280102) (lf 778315) (lf 778315)) (lf 69826975162455)) (node (node (lf 10551960982613777399822) (lf 8855355975473992138780) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1581121) (lf 123157382692916) (lf 1581121) (lf 1581121)) (node (lf 15101272273) (lf 138003206504536) (lf 15101272273) (lf 15101272273)) (lf 3424537)) (node (node (lf 8633859947400709554314) (lf 900806795349000222) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399365) (lf 138551887888456) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 792716007721582612) (lf 1908841) (lf 1908841)) (lf 3162451)))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 8707655931444491223180) (lf 9298122870339612098590) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124504285601153092) (lf 9298239989218691383372) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15772246187) (lf 114361021677590) (lf 15772246187) (lf 15772246187))) (node (node (lf 95118293049477) (lf 86866653634590) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857885867424645268) (lf 7527091331768779194412) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 1130512368053829652) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057856689) (lf 1107986675215024184) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 47832447049751) (lf 15033172035) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466523) (lf 963865983540903982) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 118759068229720) (lf 6510321741) (lf 6510321741)) (lf 14020088513050675347516)) (node (node (lf 1368227) (lf 138548935098396) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 1135007169977630774) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 792716007184711692) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391789))) (node (node (node (lf 11074183301) (lf 3211631) (lf 11074183301) (lf 11074183301)) (node (lf 96218744414351) (lf 954862082686615592) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 16107044942) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639725) (lf 792724804888477732) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43433863667727) (lf 900814494413422636) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669479) (lf 9298077842039919706156) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 1130511268676403222) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880275) (lf 8560181064089500958776) (lf 16577880275) (lf 16577880275))) (node (node (lf 5973155863) (lf 963856087935942684) (lf 5973155863) (lf 5973155863)) (node (lf 12953559221) (lf 1080959576537169966) (lf 12953559221) (lf 12953559221)) (node (lf 14832738461) (lf 1130531062167699512) (lf 14832738461) (lf 14832738461)) (lf 16980385985)) (node (node (lf 1368103) (lf 7895981169550786134046) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 112163071557696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 7305586271203111387150) (lf 15906676933) (lf 15906676933)) (lf 3375425))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 131954281685164) (lf 954875276826345512) (lf 131954281685164) (lf 131954281685164)) (node (lf 16309199059) (lf 9298239994716249522262) (lf 16309199059) (lf 16309199059)) (node (lf 1957999) (lf 8560181053094384680996) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 918839882200670272) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 123156845821996) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441764553) (lf 1130504672546062372) (lf 119311441764553) (lf 119311441764553)) (node (lf 134706483601589) (lf 1107999870696734788) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10478164998020038606868) (lf 98966515908636) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309039) (lf 8855355988668131672116) (lf 4228309039) (lf 4228309039)) (node (lf 123160269340830) (lf 1130537660042870852) (lf 123160269340830) (lf 123160269340830)) (lf 3514795)) (node (node (lf 57728185999397) (lf 7527091324072197799966) (lf 57728185999397) (lf 57728185999397)) (node (lf 1477229061188665412) (lf 131954281152576) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 6912794663) (lf 1107982274886811662) (lf 6912794663) (lf 6912794663)) (lf 3342663))) (node (node (node (lf 7453250302387237781643) (lf 109962102112323) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568025198314593222676) (lf 1135039055815114792) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762974726248130400518164) (lf 738675560569667598) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 131957436235950) (lf 9002839861568947552294) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 117110136283283) (lf 112158642372675) (lf 117110136283283) (lf 117110136283283)) (node (lf 1007677) (lf 100067235512366) (lf 1007677) (lf 1007677)) (node (lf 1810643) (lf 138002669289510) (lf 1810643) (lf 1810643)) (lf 13798700558169410289718)) (node (node (lf 12819095695) (lf 963856087936253980) (lf 12819095695) (lf 12819095695)) (node (lf 175926223028284) (lf 138550545711156) (lf 175926223028284) (lf 175926223028284)) (node (lf 942181) (lf 138004682899566) (lf 942181) (lf 942181)) (lf 3440925)) (node (node (lf 11068532865973856059428) (lf 8265060166213724373022) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14564335817) (lf 1008918473160114252) (lf 14564335817) (lf 14564335817)) (node (lf 13282128667113555558440) (lf 828759098391986196) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p28304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x67c0eb5051844e033a827c7dd208a0712826c3910bb612741e0502b8712065c341825d044e072415082f4895f174c152902b1fda12ba825c57909d1412608e83c0a08f0a440875045902a1e62821c5090869410640a8799106607242fd82270d060972257c5a30bfd12b625784ad0a3140fe1608e6aa07b19642cd86e89fcb0e3c2d8846d074d131e1cc83e71fc913162628507098d3e1e0328f86a077117426150398d72170c2cf503788de0e9a81ac5c3090a3f9a3e4c3970f9140ce01c8163201540c61c3818c85ab176c25383c085a70b4c18a82d4808f011c038800aa057065c815502f80220034097502d801a04c2815c5d3009a071a1e6c39907990a7e201806e85370a7c186829a9ed701947b541378062019c00b80aa826704dc00c813285cb0b9437846fd8b9e169435885fb105e217c42986fca053067401d81b48de30bac5aa46ed8de216343765027889614c421f50258e2214a40498fcd0c5e080c811c86b0f43212c3d050218ba217fa80fc5c70379407603980a6a0370dc4166501981ba04c280bcec51d921a147634f1f845a1c4c78f5015812625d2809c0dd021d4046082829890ef01cc055470b8e2a1d1a384c7090b2a1c2a3dacead1d5e1a14755411186da0442158c2b110ee21743da500f8e0e1c1416584c0a01b0b04260500b80e602a2804c15702a202a2803c45f0d8940163ec884d90c22132801c073018d40060d081ed00453ffe15381c69ffb006c2cf4ffb8bbe3fe61c883be9fef0e4402883c0909f210c4274ff584ca0ca27f9c04102153fc60cf85ed0b3d3fbe07284ad08cd3fb633f882e9f6700647d94feb83d609127f4c47710d21ffe42e87fe908f1c444234fe7872e0fe47f2c03707713f8e2cf87170d7e14627f0c5e10c153f7e18487bf10e61eda432c8650eb31d6440c85669fbb0e3c1d24fdb90be1f5a38fc7110e3d3f6602a80688d771c5c35d420b84160ca235dc6bb0a313f5e2d383dd0bfd02be06e810a815b02b400780ae9f8f3f1c2b34fd58a6e0ea421b4fd3829e0d8408c81749fa3053c1b280bf02ed3ea61ac8fa89f9f1b8436d859e9f9b0cec31787229f970cc429085451f9315a47e3c37f1f8b207c41087c6822307ac128824a821b043400881109f87067401a85c5051e06ea037c06f001a01b23a9c00b0ea61d427e0c61d08250f5603183d49f7f15a439c8fbd9e16205a3bbc81b097b21743bb43d5873212f42f783d49f77067c15e81d68917122427344818902122c28c4fb9833e179c0ea4fb78dfe15fc2ff4fb582f204c47d9c01f018d3ec60c8853503193ebe13683289f5b14dc21d4fa784ca0b3a062c1791f4e03127d5c041021d3ea6198837e9f4f007c0984ef79dee25e47d2c09312913e8e06e81349f430e5c0ce804300453e7e22e85188f231e442ff483d90be20f23c8c83110c21e421f5c3eb0bca3e6a78ec0df06511e5601f8293021d1d5e0bc8f1c846b1d5c3ca407f82ae01fa118c23504620ca27cec07b018d0f3e1cc83ce9f370e641e84f8d8bd617cc1234f8787323e323c2cf870f093e6632f824a9f2f111c7cac75d0f151d8e3b187849f27170432d4f1d818e007c09747f39e3a1fca7c8c6170cf13e3e1c58e1a9f1b17cc1e84f8b8be2075a7c4c0e3025d3e1e43988169f0b040c07e80229f0707ac1254f818a6e12427bfc5ef1efb0e641ea4f7b9ec615a27bcc3990be60f527bbc531089610da7bac18713f93dce22e84968ecb21543b247f190e61fc241dc85510753dc635c86e89edf14c421b4f6d90c21f3a7b5c5f303ad3da641d88550fa1200643988009ecf1df440c475d8eba1fca3cfc8670f3d1d8e3b18f65902e15a27b1cf171031201641088048eb71d6c40147938fa620543c94f618a7a10f27afc3411e813c1e2c38f070f99001e00380010b4e0e942ff8f5d8f9e21844184f5b82a6055c0634845908a1a1a7acc7ad10ba21a27abc5e90cf121c643888730f51184e0f582468c2318442c486129eab16542cd86789ea716242c586789ea33bfc4364f4f8102188c7a04f4d8bd21c1a422c87110e62112424c75d10913cae19c8f2a9e973c2c4314f498e26154c33287349e8f0b5c7a2c31d049d3d0e0d081a306513d060f582209e0b1c4c3328f049e7f103c28c4f3d8e2a0d3c32a872e9e431c447904f3b801e031a79ccf2306f93cde3ae876d01a93cd63e0877d90ce1df23b7c7c701aa1d7e3af876e9e6709f4798c7c10f57219c3d54f2f87360e7428c4f2d81d61b1c2494f2b8a5a18ac3914f2984ca3c9a78ac0b90aaa3c52793c1eb068e0ca2792c14d0a5a057a791cf170f813c8629687208f93170c1dc467f90be1e5a33ec67d0b2619fa066c0b91e1d032e065801701991d863b087c88f4f1d843d348258e26154c39c474f8e9e20942c34f1f9e361ce278ec84b10f13c6e43c87a590961e923d1c8730f453c6622e8492908f1a1c39188471e2f219c4324f0f8e263c3a78ac14f06b60dfc0bb8f138f7e3c4643987849e1f15540a7866506d21ce40bb8f0d90f61e36410878c9e1721cc4384f09868e0872783c85f10493c161ae85530e720dfc781c87110e61efa780c5470a96283a77fc75f0f053bf60a6808f02c23bee06a8ef98efa219c3b44ef7811e024455e43838a8e15a21c0c38305f20e022b6c40d086915ae2b684ed0ad53bd617083570701) (ReplayFast.packedGroup 6 0x154037828180ce082601b840481b700cc3c1402580da39740238e6107b617441c885f7093e04f409f83c11bf639543ee8033102a01bc0338833080a006401285fb0b4a39a42469046804b011c7308e4b00da39742e8839107b6127c1e087dd102a1e6409f8e552056009205ec5bf20cd011e2b88047096a0b6426581490eea21cc4068e4b070e08246fd8e111006396c0168fef00da39742e8839119d233946738ce305ea0a0417b82b9056a39ac3dd86830bf620c4417886110be1f3c3eb83a7074a0f041df847308d6102425284fa808f08246fd84b51fde00940368e5d0ba233a467280db1c960e1c03782f505ee0fe415082651cb600b402385fb0d0609741b887ba808f065c0368e5d0ba20e44418882f10c2217c3a887970fae002c0e483bf044e02f40368e5d0ba2019c00780311b46011c82d47bb84ba3c9c12f47b7832e17441c89021105e217c3cb87d72092071a104c033041238443c1c05500cd082625a8e4b00de0fe472d908100a6372c72e80251fde065c03685d119d233941c3820905ea0bdc6d1802b008e17ec34185a184ba097c2c2c3711e51011e1c88831105e218442f87510fae011c08b83c0896b12d42b8c3d700dd12d603680251caa07747f784cb1cba17446738ce30b42150c8108dfb105e04ec42f8e110ae21e5c02a84b51cb600441fc8068804b01b472e8e4300ae00941eb83d90f6d07863c1830901df20843dd40259c8600946fd80878066009e02b8066804b390c02b806d1cba174401280870fb21f7443088150f9e20cc0778e6120f2368c01390371cb605ae01b806681df0b6403684cb1fde17fc72581e107121e7442587c5103a15ac1c0857917b5021e0eb8e6b00ae01b472e85d107220f0416a849b1c220af4396402580ae395409d8e11041639540a08e611fde04ec708805700da39742e883911cd6392c401907900de019c72d8da3004a05ac24d84e107821ef43ec87dd05c6218440a87cf0ea221641d383a50dfe03bc2c2808700153fbe03685a50b4e39a481a8e5a8f7b01b472e85d107224084418882f10c2217c3e787d70782126c27384e908d20fe472d802d074d075e02b81d68f371ef43cd4fed83ba41da7f3c40f087516862d0806d0ba207742ff882f10be1e5c83b8e1100aa037425a45a180da16842d38fe69f6f014c0344f8b80ce399600780c8817b02f47324e678bd21c12732c0531b95200e01b83f91fb11cb609a801100cd17760168fd71eba40da2b8c02d072220c4417886110be1f3c3eb83a5074e0f041df847308d6153420484fb100612aa2a1c1dd0bba0b2e7f685fe8417067c1658f8a82d701540338011002a41e46d1802d00da169c2e8839119d23394098813506e605f40bc82c31b96399c3ec87dd10c220543e78833074a0e9c2fd8415083a11a423a86831cca39a42de820b0b36186c30c8fef06521464396857102d6150a733c19f1f6e0f440ea85ed1ccd3ed602a8fb49e773cec03341d7833e075a84cc477212f20643fec8670ff940de1c785a7206d425679a8378a1170e4484540e58d7614640728466906b173c41a5093871e0e9a848c197038d41de0cb85d320ed41661a58328a09f065c1e88229209d3ede11b82391b960f44733485b8b7a416241ac83510b63eda7b5c19f1ed5422e24f83c09007200c42e8810a0cb0e2c17b4f6b857a3daa82ec05f1ef91d663ac87fc83af17c40eb4f7980ca3de241fcf5d204112ee25d9064904f19cc2c3883f10c2209a7dfc5370925398e2a48fbe8d271a4c306483990c220e23dbc7b71cb501b67258e6300da0f5c82e484190aa2102838c179026112d602884b4a0c7003c83647b7806e01a224cc8730f6e0c22036c06d00b201b40228e631cba0e4424c805500ae014c7088e431b96177c725829f1cc2127c1e087dd102a1e640cb838705ea0a840e48227045241c412e4fe7a0c63f9c72d50878b26182a81fc6b90e09126672a80551c220a7c84543d18bae110c7fc406d9cc60f4403643a3806601a2036ce631cba0e44843829f00da019c73083fb0022009401980311cb637ec6d1846f21223eec81f8e4300a2177c1e08e4b0fb221843e7849907460e9c7348415083a1684732869f0c16164c3938656a123398c03380331bf60a7c730813d1c210f461cc85e507e20f42847c19f1ed5423624484ea8933009401b8fe51cb5125624a84ff0931422e09f8e60a11304f4841503f8936127481f813487730e5c1dc50879caa01bc20190859cc20504841cdfb210300cc03344b5a0aa177415084b51cd541fe2f1860aa0fb143c28484bea0f70c7412250798062019a83bc2a5038d419e1cb803d20cd418e243848920c6396a145c29105ed0a0616082f484130e1c1048163031a0bdc17a837305160a0419445dd832e177283ac6150c693c1e30a8f06a0e70a4408650718d26399a837c163031941b60bc80c69f7308dc7dc506b8b2e1664011506987220ab416a9055208b41143ee506788660eda218c43108521462832c4b70a3112d625a8134a0c716c473442c98e4e1d12162c2c505920ca2830c69f0c15417e43088270b0d082e32b865b0e5a082a429c85f10a541763548610a0b703246e542098072058c03a8209014d3ffe2da860a8bbb17747ff41d7857e075a82cc6b90e4e1ba282bc1f3065141560cb85df038d3eee2f38fbaa0a7)) (q (ReplayFast.packedGroup 6 0x438e0f38202a1c3069c13d47258c5e14a439250df8a521fba86ec4090845436e2928720a1b31ffc23d45878396406a005c00b0b0d18ee323863b0b3d435e1ae8736a187154c8614805866e1b4c39044ab900a12aa86ac55506d2430a304c5e70c11434e3338738a1a3099414c50cf8a1210ea866c5bf0771432e7918722a193143c21d4f59866e3d6439050c79e161ce2862c26b08c203a2861c6650e71430610d90bf8b8206ea85ec727043942ee22e84c0a1731b1c14c50b78812112285ac05d0045211633388450e7142ce7ca8448a1630da439b90af9e1a05da856c55308124292855c6710e7142a637d8c5ca14f03c40af4f599eb209f2852c7390fe61122851c36d0495428637d8736a13f427421047a78f4e1fd284ec7e70f012016402887a8fd71fac436509b8b8a06da848c4130a31422e43587e7084542262de86eb0b36195a0dac03f0369421608986f305a1420e3b6878aa0ef16ec838c0350371416637786e904ca4162077c45901dd41b602d90708b6311d42d850698d221832833c03b037141262e39048896712cc7be50638d7a09c2830c03f0b8a0a4c0dd505b8b8e010c1dd439b80ee0e6a82ac59b0b161bba827c0dd051a043a824c0430771411e02d906c8f9301043e450418072029a81ec28d037540e62d98fdc87eb0fd43065037881a119a81ac26505a140ae3538610a04b17140dd501f80ae10fa807c3471e81401e2dd81b88fab00bc2d98ffb04ea08d63ea823503513fee23790929fdf00d43c14fed806220327e8c03500d13f3601a821e9f83171c0dd4fbb87fe01ba7dcc05720f13d1e2e381b89e7b08440dc4f2b806a06d2794c053087f00d403344398872140421f4f218c9a1aba77ec37305a139ae027908a9c1f127c7074e698ace1eec40c4e6184ca0a5272ec405006e009a72dc26d0d8939560f9859e9c9f12341dd4e4b80ea07da721c561032138fe2688c5c9c23123c0874e0d8bc216d4345860a9bf7127c70645a185ea168417b4dcb86e606426d1c58505e933a62b0818e99cf0e3412f4ce58bd63df215ac2b50269338e0268fec95f30a4424748738a6210d2433c5a50bfd16c62d890928b7300dc2dc83b68c1f178c307486184ce03a242fcb1f023e2be242ec05700d521662f1903e90af09ac07448219042392242ac53710a3124428784368c07015c40f4601905e15f6301857d0c011f2624687c89097103c03f484386e23d1a3ccd09100161e622fec5fd0b4e00b44188f6d212517f62d385fc905b18848228750905716fc1db48299eaa399a410ce4f03ba38fa40fc2390bda0752072cf2f01c920562f8900e90270ce477e43a580720e922a1c5d30a8520462eb904e895f0774257480f86764092062c05b01891d5e02d8756901b014c03346938bc21a4a401c5b520c11fe61cb90388fef014483442d587220b52172c37705c91fbe3888fcc82bf05340af4171829e05c20bbc14f02ed1c963888724835706540d541a9832a06a20b0c14d02c1056e0a6815a82bb05340ae43a1871e0e820bac14f02e905ce0a781728393065c0e443c187220f020e2c1970389070e0cb81c28e6f1c4c39b47358e261cd23e5c7111e551c86388872087870e441e147238e221c8a39cc7130e710e9e1ee83a68f1f1f2c3c747718f961dc23f6c821103d1fae41087ee8ef320843bc400b902a002a3eec8150fb91f9e42587ec8fc7212c3f1479d90961e723b6c84b0ed91f8642e87e08f5b21743d647bb90ce1eea184c86706111f9643387ea8f7b21cc3de47b390e61eca3dcc8430f711f5e421885688172154205445b90be116a3aac85f0ea9161e41685868fa720ac2c347cf9052161a27dc81109f51ef640684fa8f77203c27d445b8fee116a3dcc7f908b5102e3f3840a8eab1f9420543098f720c22005c75500150f4639385bd2079012e02583d08f2f015483c475180a24152397c19d203d1b1638b90068c4301447fd439b87363f022eec5551fa103a60aa80e8896b1c5c36241f7834207da0eac19f03a9104e1cd841282db05440b641bd833a06f20ddc19d037506de0ce81b6837306740dc41d3833e074a1ddc3970775119e38c862087a70e641e94271834609c21cec39d08cd06d60ce81b48307054c0c144a58e2a1cba239c33d1e410ede1cb83b6876b0e5c1da420b80c2082a235c0611f750ae602e8fb8850714f479e406d863a0c5c167402580da397401282b900aa012c141406d857201540368f6b1caa3e1c1f7908480db0ae402a806d0507372c831806680db0ae41ea8e6b1c8601b42358e4b03ba395403783e71cb60fbc73083d700aa0124841806d0b4e174c15c805519ca33a41d3846f08e61f4c1508067070e205481782ef106621440bd82730bf61a0c3dd82831cd21ac436b447380da169c2e98197074e1f4c1c3904088d701b403783e71cb60fbc73083d71c86174c15c80550bba420a165c3dd0bb9071e2e981970596071a112c057033e08dc0ea421f843e0c3c11242b98572015c2358e61094a11cc01244a588d6398415c80571c22013c72e84738be60fbc7cd446b8572015c8448e108573384472182b91cc204f46fd804d004a00cc1edc05900cd0efe34285fa81df13ec18480ef10250ae602682b8874f00b481b43a582c6042400f80a6857300941f7806e808f185c32b402580da17dc02380251c22) (ReplayFast.packedGroup 6 0x1ede12688350f6e33cc0ee8d0e8f6f015c3db4835849a1e6441a81df03b6009c67a483599ba07740138cd6885b10b480447d58452110c42f89c88f6f41e40144799806a16623a8c15102a640c22ccc21321dd0f0e1e18d008113054c6bd806f07ae1d446ad808919de00bc2d983ff08020fb46c38d931ada17443db81db03be341c6a08599199a39ac3ec8f6d1ff632ac01987988b3316643c147b780de35ec1f68d6d0802364c3a88d5b011233bc2d983d7107e01bc6bd83ff1b0e1d446ad808919de16cc01783d702aa05448498ffb08d232ac3a9c0330215022601a806f1af602242008d9281131d440378d7b0a0a144c1ff8753091e02246bd806f07fe361c3a98d950ea2356c23685130a0a123c1f68d6d0ba2169c0ce83d702aa055c655802d1ff61f347ed8e6b199a015448c80228ea701bc6bd83ff1b0e3f0c6a08753028232aa3a9c15502a20a4c08447519af61a761fb806e8d230c8c188815102ae02a4056803b04391a2e2ab81768c1b014c7ad442b8a5a0cf439143f58bba0f76789837c849b05440a9824c878704f464a408b8052011419181510a1a0c64289815318ee014c6418d1b00aa015c02c8577196a33cc1228d171a3e13040cb85df093e022c1dbc9cb01762822045c39100e202e405b83c312a61f6408a808b0ea50b066798cb506320c7c0a98d0f059a0a944f080b715f509361c5818c838705440a9818e827316d4843865a825f00fc12640cf8d1a17a47c8408982aa054401f810a8093185c7f84029819e348c21580491a1e31dc1fa8323062204bc0e1819d033e086c66d8cf3005216a40ef85d3011222cc2ff88b1106220bc04a8f6d02723f7468b83e71a25070e0678d230856012468783f5025e070c265815502a2055c0a98023072e0e6416084050af6063a160c0cf1a4610ac0248d0f07ea04bc03481c3806e00d40198d1319b6325c0ef87d4825f0f7445c83b6811305440ce888103b6336a024c42b019e348c1fa815502a60224098812f05420af41608cf31a5a012445d88870d1618344188f6d0d21012628984cb0a1a12fc1cc8d2d0ba6126c0aa815702a60edc011819d19b616a40ed81c7106a01243cd8c8320a2070a044c42b02aa055c65a87510d3a0e5c0448023033e33ca34ec4cb0d3a1e660aa81510a0a144c0858af90211022665a804d019e348c2e983f508561d441db8c77064605541888157072e3e84011821b19b600a42d481db01120f9c3db8d16811301340cb815102a621fc44288bf113a022408a81190f310ede1eb83dd1a26346c2df83b68ea31d4421548bb87ba22e2443c1db110d1d4665a80330d3b04f464b4691806e00cc68983a7192d1a2e2d385a91a26010c66d460d8b9e17fa215cd1b0aee347a1dbc42b076d033e68d80cf0c120fd42da869d0c1504e60cf8cf300a2177c0ce8cdb02aa054c33f8fdb1cd641341e08cb51a5a126c09c82c10542343c0ec87508c1305540ab906a8a2f164c32e40cf806e0fd42da851706460c4428280cf0d16185c2f080350436196c21b84010c19033e3488d1f006e344c1fa85b518ee0c8c18885050a2600d4019821b192e12442378d1b0d3a10043048d290646054418c8cf3048e033c64182291516023c4a846918aee346a1fac3f50d2222e601b8d128d2331dc69383f50d2207ec443c03519b51a462828517073e10f463b8d27083a0c441918221157915de0a881530aee063a2ccc2bd205d1646290858f8a96442a1fac311064608842c783f4819f055c0a980ce87eb0fd418883230442145c0aa83190a0a055c0a98d2718ee34a466d88bb03f610f41cb8023033e091c67988b90452033c64143f586220c8c110851702aa14140ab8d2718ee221c66d81fb117610ec21e83970046067c67985990b2222c40ed8d230d220fd245dccdb03f605540ab88bb083a346c6898397004616441fb83b6910f31dc69383110646088428b815502a214140ab819d1f42008c21e8d13083a230c04788868b1f05540ab81b9033a163c01148c186b60df245dc15502ae23044618022917305540ab88bb1172008a0b9c11b02e5450604a81608c8b18e4322859ea27f147c04a8161213a44aa89ec5211e721c8a89dc7190c3a146289cc1a1033e091289bc523214d44d60918129004544ce22686490a7a117426f83a92222123c2b68fcea2631524389814d0a461eea897c45d09be1242126c293049944b60f8824aa257147c86e51298c8618dc2cf51278dba1b8c2cf4f1f83ce02ec78f4bd98a8a15245ec51258b2a16243774f1f86ce19c478f51238a464422890c52322123d9c2b3511f8a8e4476291910922373d9c2b45119817205dc88bc7850ad544562b580d50ee31dc4411511382da1f2421c51118c0a0f1420243b98b861f241dc910f814205b2886c50f0a12130a885c177040b1e142b34201840a0bec10051098672023c0b0510786de1d2a882c6190825440e22c84cd08f544061cd8518a11714a48458724a1ff0cb4871424d8b8a06f2124c24d062e09223f7c51f10ca1fba87ec4590f7943ee0368246a1f319c411650f79e061cda87ac1e7101d43ce23280e8a1b301740e94869a1b221a2878c3690aae1ce2877c5c103711e9e11687a7089142e607590b8a1db14a439150eb83960bca7ccc0b11f3106de2e081b6a1d31e8c11650e7836e43962e285c10949))) (q (q (ReplayFast.packedGroup 6 0x43fe87f832d0f3e451a8b3c50f09814596858842ea2c71c9c11151618e4e0a6a8afc31704454576197842ea2b72e6c855c553215545268a4816c99e70d6c687487d99e621f28acc3c70989455e48491559e1a05d2842c909210a05d28a9c4ff0a1e10f28a8c1a31e793e668788f990d153ade20e8eb6a29f1c8c7a8883ea29b3c5c3be852d107e1c8c0408623201d433e27e90cea2971c640f78328a29314fc60b4d358aae34d23afc75f01ad398e0528e62a28f1f041bf4f379e6e1e2a7d6c0811f5945161b28176a28705541338f26a28314b419e911902bd3e8e0618fa28fd7437c3f58d04a27f040488750d99ba64364738513d8f2e060a88ccf5108e5444e3d08780a21711347905101875244ba658c347041a32c2876c169014a440286dc6e905313da67b48634a1ab436c62750d381f6040401150b985c22ea20b8cf1302e142d604887e721b942c679a837ea14f14dc68b50a19e260dfa843c3a90871404636383492021420e7898176a0d7188c38f4d058a5218bc6825051868e0c74142821aa07304140c9500983ca0ca216fc1c105be39c268fc3ab1a3d3ff618e830f0646362a7fdc31d061e0a5a7d1c0c100453e8614b8299007e06e27bdc43d07e610ea7a3c5290a5a25d279ec26700453c7e1a38f271e8609a42cf4efd8a6e0ea466d848e9167015c4594e638a7e05b272ac2b90539393e363829c9b8700dc68f475f8ebe1f1a6cac2471a9a092a0fbc40d081e07da6c9c1f1049d362e7a18e550651361e05c88a29af72e6c05c89e29adb00ec8034d67973602ec57e4d3d86b234f26adc1bf03c5353602e90529a833cd41c04d3d86ae2bf269cc269065134d605b81769a5b34b459080b9139934b605b80bb141534a61ee8fd2809720bc7ed804a9a4f00f41dd4d23803e04d235fc6bf0b3d347e20280591ef9074e02b81d29a3702940c94d17875210d2689c07903ed343e05c855502ed3426082816c9a0f02ec06b4d0581264372680c45f091d32d63178cb499f7024c06a4cf583de40da679c76106f933c61a680a5044133be19890df101e21bc1818ced8ec20dfa675c373065133860f7846699bb00ec79e4cdb8a1e10d266bc347020a02940b64ccd8c5243b2664c52d221133163e5852d1ea2442265ec2eb070132e610f822303d6097265ac093040532c60b18294995f099477e4cab868e094c0d78ca783d60872651c09301b1327633a86770b3d326629f9112992f1c4c73149198a76246264ac3312279324e2a39118991f0ce489f43b58b860ed2645c36721a50efe2e683be990f154c78f41738aa205ca641c5572161320619a90a698ff00b47fd42b581c60ad222dc39508b51ee61ca87b888170e4c205475587261d5263bc33912a124262ab890891870d8c461483f867a20fa402c02f20711c9629288048b6300b42d842d586761c92027c04f05a9204614488108fab170c3ea4afb80863d1a2dcc3fb0b711cbe021872e95170da47888f0b15152be686a8fbd07052a2e2ab890902ea1bcc08984c293c3147c2b449518a56450248cc2b90b8206ec489c10302d924261b48736919f0cf4296877d1e2e057c85c8472919b1494079833d02bd230e2a790a087730cb41bc43b5876a14fc1dc48bf8a4e442245dc5571e223c2c0ba82a90e6d10be295842e917315242b348b380a60922458c5450a46159a451c1772106035a44ec551023605d2443c4d10ad522162a587130ad2398c40b865f1e22044405881769103159c43fcfbd0e6d217e123824b00e642d241fc52d02c120d624e8dc2885f02440b042a3854608aa213c427085e1462408c0df20c51f560208e4e877f168c1df47b7805e16cc849479980aa3e8a34fc11b023a279a216c15502ae10b21e1c5eb0cf10226045869f0786022234fc00d006200a2349c051102115de02e90028a1b00747fe45058cae028c32c442d833a00ec01143c3885a346a18ccf7b0e450ae601d82b88583010c2cc42b98b8208640dc424d849a01540a881530f2e0b04014424d849a0ae401987b7063201bc2008d1a863305440a982c1871a063215cc577053e1a7c12681550a1a144c0ab885f058210041fd83f109820c640cf805700461a4c15c85130a0a12441268c8f198a32f42378cb506220c7c1e146938a261414248824d06220c7c64e8d671a9a11bc68b83c38f320f0c14a8275119d0ae60ab815500ae067c01185130a0a124412686931a3e328c188831f0f32180c15c83c3052a362c645827508862332349c15702aa015c0cf802302a6127c48988a30d260ae448480b9190d1a4e64b846f1a250f0e3cc8024863320d41e181d9027e347c3cc8cea8583093434f885f0b6a0c44286831f0a262174035805300b2130441a82c1192a34046408cfb093e33cc3cc8693052a335c684827508862d92160c8350a1a144c260824d063e0c64166832303b21f541228d1f1a2e320c24f82c08fab16d4191831902a61e643498ce118fe093c3ea8cf0906b32c40ec8cb50f3232ba34fc24d0d3e20fc41a885f9972326409e8d38907f003401880291007179c4014835806a20d4675813f195d20d60ec83c319611a7e006803100521a7c20186108aef093441a883f10be32e464c813d1a7215dc69a485f806a077c657813b192520fe6648ca7027634f241ac24d0f6f1edc69e8d230f3233b40ec80271a09) (ReplayFast.packedGroup 6 0x47168e2824aa03b4074053801703e244b48e2c2450bda414a80acadf011e265a7cfc5371f3d251e80a894701222ae28e1d079238300c400b80a68edf1dbc1c05015811e405289fc53f069244fa8dfd08120f205b28dec4650a3105161548144a3770cb41bf51b98d761ba28dbd1b520ce0a52842c10b16762b7c6358c871871408e2ab83692109080686f9023040142167888f0b210946d614a85c5053103960be80e4a367018c09a51ad86ce02ec338855308121e9a675c26519d50b5663682d51835469e14b85c11f410806049862f0401429629e86490949402680490a4a34b444c10151a3837e0b3a8cfc12b22f5466e1ae837ea14b0ce414b8299034a03ac852815aa31715740c151839e460dfa8bacf2308e543e61b380bb21f132d60858ade85ab0cec16a90231969456e2ae812b0305455e2f88706a233446466450a5a22607f2151c7870f160c243d282a29ceb077c73a5059811e469a78dcd130651372e27e84909b47144428184909a7b02ec06a4cb19df20362103c527040d1fde83c81c18062462a085c1c102161fdc38a81c31b4632c2683c64b0e9532c665881c105b2341a658c10b17b52bf62a990a48b3b0d84451422f8a4e0cbc103c0f302bd07062ce810b0382094c3a541d5839e093a0e0c7f70e2a0d1c0e18cb11e86042c0c985410322167412e864b094a1b9436e86e30382099482c8207229646840f680fb03a200742cb8f2f03aa05f48bd41d1a24e008c0e8812722f507060858dcb217234f41c087bf1e162bf453b8b3b18d607041178c389b9729645c48b0717ba07048d64cb1821606441aa837306ea32c485c83810f7e3c2c6e54afd95fa456c5d54dcb967631ac8558c38996329645c48f1b160d22960298057048916766e5810b0fee1c540e181930a8216743938347114a32c4883c31d050e0872452c347043e0a4c0b6459d8a821c541a384a5220e0c742ce88a5053516761a382850b39441e1a38329041e0a5a86cd17517b5372e0858dcb062e042c0c8910702161fdc1a3864b17b6088485c80811e1f0e04598c7c512471db406c459d843205b2085c38b0215068e079910282171fdc38a8b31038616143fb834716620db4128873d03d61c5408581a304d21674787818521b2090c2f69053003a01844918183009213f48ab821ca1b30d1c1b682510e2a450c0f581111b2a165c86c4f0f96620db412887f7068e1cf42ce8715021609a40f5818f0a823c3c2f69053003a455c10e86510091455e1348347035e0a1c02484a48c130d1c0d691828b3b1fdc38a810b0346450c0f583470c260914304859d21b33e8c0d6821b043a028c81991608b3b165c2ce86789e1f288c08880b118d6319c7878c388c1b0d1c0d6919a8c1331ac8c28a22821707ac1a383290112022c31186910146042c02b860920a5042e0f5860d0489008600a802102152cc653b838d1661081e1a38329040e0a526b3d081006600640854ba785c62ea2598cba706de359c5984d2d8bda19ea598cb3116762ea417181c11a5a43625d3c7f7070a1cf45d38d6718d6455c5114ba7974e0b8c59d91a503a639c28abc55706d20994167917b0de6044c8ab518d8bc6468c3835187812205728aac33d085d3d6e32f90f09e4b0cf47924f1b83823c6c5ee47f78e8e0e143fb8746924f142c0c148a786d2155c8aa90f08fef0e2c3fb48a582c6086a3fbc7f704a2359c3fb8251124e07ac1228613114a014c4534923801a005c1a381af043a086c32980a8914f3d6c49148a583d6091430991850e862294453860d231946161b49186a29b0cf48a6517b84ca0b32493c7f704a2054c8bd861292471d0c4938923231945ee0f583470e861a3410e819d124246323fbd1850fee2f6a727c33d1c9d1fde1c587f69dff020477f514f867a14b48a74ddf9e16230a3fbd19f0fee359e02b91b29a5b02ec61c47f78fee2cc6132917b05991fde8cf87f7236601540298d2d1752374c6de82a51b991fde8d9805500a601640c1855d0fee28dc57e8b3105c6047470d47f780de0f5c6ef8d670e121fda6efc06f0806377c6b3cd670176299c0e082e31ce1377e6e98dbd027e37623fbcdcd1ba6376c6ea8dbd1bbe07743fb51b3868e420483c8067035a0a548d8c31d043546be41d8634a35b0d7c78d4cd78a76335a8d5c3290a2a01fa5d3cba715f946a61ce8518a34f3bec41f51a583822e9a08fc55106d2230c08f9154974f2e9c4f18bab23130d948c451a38b1a182a8cfc38d233d45ee1a3805522f6019a78dcbc7045f08bc78d90aa9dff3bfc41f517b835a45ea8d0c347035a040414a4f8b80a63e2a8cfd18517b5467602a8182a33700c410d518783d6091430980b10cbe461c345519980aa465e02981828e5b01543965195802204d28c9c1cd048d464612582450bda463e02b9052a31b32ac33a8677193a1c5c78f518b802e02a28c4c6671a6a461e78690f0a30b0ddc3a3502fa05e1e0a655c6471955460e04f821a845f19c41174c4f89ae313a684c53b1a11341e1c08b3b0f8a1db46838c38a303155c7e9422f817608ba8bfc35705c20df2727cf2508e603ac727517d81721554451517b80660a528bcc26701ba0a528bbc3310e4145d61758a76a2e706fc16951718f7e0e02658c15119620ca28b7c1cd203545b62a98736a2d717a43865169865e0d6429390b102bd)) (q (ReplayFast.packedGroup 6 0x9c28f2c25106da0d048f2427981d609e285cc3692171480e13682ce85ab0d7416a4c0d981a02444c74f999e223c2c7cc4f598da6149407a8f58a40300448055165865e459213dc26305b609ea8ffc0f71ea21c928fec2e7212a32028fdc6cb20bd0ac608e82b0a3f30d5c1ae8baaa3eb3c44785868b21e202c48fa51f7817205ca8fac65f049d47ce35c8706a3e314ac86e51ef8bca167a8adc6690891444e00680c8a1c70dcc8ad4951a1c6444c4a851ed8d72449438343b986ae0ee2157c1bf055d0ac61b186fb0562230a8f5c1a723b547a61618244a16b42d443551e79e223c2c811831d1f3147960f58f4f10ea1e1c7cc5087889a421a8f0ce9b0a1e3f528edcf2b1c9135ee6bd8dfea36f14b46404d4d8bce353207bc3350a4e03dc0af50d988ba43628cac35706f93d3e19e852d0efa3c5c7a74f9986d23e6286cc6f3098504260198108a10b45547a88ccc9e9f20fc7a78722a03b0d8c8614f5b80863f023d6c77f0f5a09e26bdd08100660064084427b86f23cc413d49478f5a1e22490c0110032019a36cc221043a1b5601d90248aff00ec01c8294850f2ea463586fb18b5090636c857f0da907461ae90c2825f0cb40ff410ba3c64654055402180421d2c010828702a204bc1a58715210a06441ba8f430a82042c13281d1094a1a8c346824102da040407d901d0492072c840424182c639520e8d085004206441ba828702a204bc1a587150216099419481f120123d0c2a091b702da0a4408080fb12420742085c12f02160084842819106ea0a1c2a0834b05ea24844a384a5215e1a8c3468f5b063a3654120816c928f00840978921050e05441a58715210a06441ba8f430a821b743718727193a46dc0b68289020203ec6c58d7b203a09040e786a90d5a251c21d8c990a120f240c185f502521c224a3d085050e0544097834b0e2a00840c883751e861b8c36e810b124232742a091b702da0a246c582410d5a436417a8946a36f020401090d91e1e2f6a8b7c32d0405251e56f8c17012636c2143c19300430e2c1438265025e042c84291db00420db40e1834b0e2a0ca40f890091e8636a41c6812f021609942a090af210a0db44a350af8696469c2524947825e0d2c2a0816d01f6040413290851242008c89381cb13c617a41674021871a0082057c0af23a10086132818f06960db40e190090e2a3d0c4a38021069600548939041853200fc14b494784ca07348bd82cf02f217a412440218696099438a832903e241048e88021234e129429e894720290086132834b0e2a1b9436e86e3004202bc8b78d8aa08341048db501d83023cbc7d1501588a636aa7adc16305720a6a143c287030a42ba6d4c163236d0a1e7ad810b071a42141b68287203a40546d44287871a042c0978f5b06961b9439391e1050e2b7c8e18774a3c7005c00680aaa3c3359c8a451df8aae0da40ba51dd86961b9429c84a491770da445d468b86d21a2a8edc73d025d3e061d981071f01476629b843d0a1e125a300c67f07ae18028d5c037087145268e88035052920161eb8804989f313c5fa50b986fa3c4c8c04927a1722e241718a588463054c1b882bd0461165e2cb85e91b26008a118c237124e08c2097c12f0e8d44e60f8809b109504be1c6812ea1ab02c48c5412f8e8e0e2c09750af9752288c61c85550b3b02e42ce4f8989be117474dc3a91f0135ee0118fa303e246aa65ac1270b0d06ce0d9829a98f30184124412f825e1d1a5d3c0b919050b5643e87388483068408080fb1f4644b412481cf004504be6348c79025e09041a482650532040484290810f06161a120d08518f205441a4836d025e0b54120826502162e9c1328349236a04048428cb50396019a65ac78322f5090613286b9048234e20d0c1a1033e091a5d3c2ab0dd10b5663c8185210a0db409786c7196a09944f18067001e44fc063824b03ca203c16a89ff17fe0da42ab8d8693c7072c2c3805b049104be634812f0e851dd674d8e4903f636a2155c3491a1204148db412f98f204bc155869514ee2e9c74a42ab830a42141b682ab063a092c123805d1f1229dc5d38e1b1752046451142ab830a0d24842836d053203ac0858adf0676421453b8ba718d62ea43ba8a22825f31e40c283491242042c56f833b210a0db4363812f0cbe19dc33a89e30556342437386df193a1434801913893c72eac4f18d7b21e20da42ab90ae8557288c15590d4825f31e41a4810b15be42141b6812f063a0a248a491d88aef092c2bb8246a3b3092c123805d14ee2e9c83c8da8825f04bc63c51d78b8610f2097c10b06922b7c842836d02a229dc5d38d11065207944078c17227e47440b1812f1b5239240fd8e9b0d423a528e8c295236a06e28a4c0810126452286ac86321a90aae78891cb055630f28e4c05320051dd608c82ab0eea050a82bc5c10cb131e60c98c7918d1402638c9056848309041674c79831e054c8e88265196a42141b6833f021647244cb808f2012470c63c51d5847e406a8e8cc69196a42141b6810b239240748e88996a3a7117426f85370752123a8e8c08f1b523d6e5d38a7685573c2c7ad871306c2053c7888f0b0d160aac058849903ca092a8e7c1270242008a8e6d1c500c209128e5c3611a1d0aae1b1855712120aac0ba51c98d8e44644cb501da38e407269cc7171a71471e01c803b0535) (ReplayFast.packedGroup 6 0x340c02885b108ea1f3433f8fdb0c423fdc24d88290e12363415081c90ce219a46294d15806a0a34490810e8bb70ff495f86830bb634548158d849a2b0ffc68a8d2f0a161bcc28883bd0992412a68ad2bf0d571ab469045dba57e1a0c2ed83fd0ae234543558d850b4e17ec4178fdb009e3fbc66346ab8d5634961fe92bf0d5a3492355cd15257e169c34185db0ae24b5c81e85fb105e3f6c02786aaa5af1ab468846ab9a5e1aaa68ad2bf0d5a345296ac715071615ec3a446ab8d5632ca827ccf91a6240f60288542a05700d46ac85a70bb615c428185111f86123c6c785fb106220bc7b68fdb07b2013c652904f198d34b638c82391a5934be01a83ff1fb1217601f903c8d5700d41ff885c87fb40ac1fe85bb0d5634bc83485110a06123c28583bd0de612fc68a8d2125a234aa969c46d189534be2dd86ab1a5e178c353860a8d571aac95fc715257d41a638b871520c241a2968c46d093a312a834cda30dd110d62f09068857314542818437057210d2967c5150a060b04956843aa51b18543428634a0af1e6c0e44e11833a16ec82b44b38a06144406e84b31c2149fe38c8717073249fa824d049090e4a32965c03f209d0f661ec85b0896312c438252b58e2e1c549654f5d9eba4ad2966c05f01914b2e14786eaa5930e2c38551ef9f6641b282bc7190e2e0e648f746a58d4a415a242c5c70e2e1c542424fdd883a3f72242c4850dd1415e38c871520ad4b1e38c83c2a0af084c82b52c585c22f7a961ccff00a2358a960c5890e090e5e38c8717033a0e5c2e3859ea57f15ec3a152bd8ba2174c67e52bb8b4e16946af4fd180ae3f4295cc629063140862d383d920414ade24e85db0dfd4ad62e985fea3d30c748f452b38cce325a958c33b0c560c62957c40d08754ab61088afa9fef177c7fb41ab805e06aa87bc35d0a9e43dc930487d90fa435a91cc5492472435a955c1a705d23922280c50f0a02123a954c5592175440e29b848e8eb314742a2875922054a9e08c836124894a9629a816c9e3314bc26e8f188563098c15852a3866218ac86591baa5431a1c424881ca45f48bc3e3529f86ee45ea94ec63d206d4a6e32786e1094942ce05f90b290d31c943698868a30f0d9c44051378a56461a7a3c5211e8d42ae1b390aa86470cd489b4311864602243118311044122161b4888490bf068442f43198a420c6257ac36315e9431e2a490c70acd2c061ae835906ae2c0292ec399033e497294cc4d115b14a5e19d8720a52b0ce40b0529386160b42948c5490a961514510528f8b860eea946c4850531163e05b858ea51701842fa52899ea2437a943c35b11394a160309018a5071df441f8081068e088418e88cea28b02dc8a2528195da45544a55247a48e15a293fc5f30b3d349e26c8bf8886710cc69341f583ea119a025c04b077d0f4e2c483d2a4fb143c2808492a47348e443d50c7a18e205a93dc54921ad49e618a830b052d49de2a4835d1f9149d62b592739f8a0e02938c01f002202aa937c541094946e62e191b8a4db0d7464b526b863a09946ca52698022099c07f91d09a130d2468446c584d21b12675c15319d5499e32591dc9027148c40952658e0e1322931c32f02c12c5628f851d16294986198919aa4bf170432e51b58692434c8a891b4a4bb17cc322525b8a46147449e5107868e441a92cc34b224e1292440c5491101495e29e8434a4ab099c19082692351494e1a4915105320a5c0ce90d2a4a3170483845178b12145a927c35b06fd02a62bf80a89d8f1484291851f12f51b1636f86c497e7134426c8bf285272bec2488293091d262e29085230a3a262a75bceb71d8d49363be8160a4972efc5588c7712d9349e2df8d26a49301647e852478f0a05d2922c54b040a05d2841c35b2105490e0bc80e8a483170c374523f863a0c3c14e51719e2245c25f8c4d509b22fc28bdc5610325017602d805d22f548f6290851f14092f06290851f178148ee1a481511e7b3d0c79e8328a4731fb42b44f239e460e0291bc5950b121ba28c1c331230645da91ac4d5142d3ac678b90de9c9b3ac46d681fb1c9905de2b4878502ed48ce26a8bd08b1f0d942c752318a42147c28e8c0aa36b05b401184ff01d1436e8da90daa45f1fb42b5522d89a21354625521589b20f7a3afc75f0701444e2688bd69a47005c691508b8c5e0cec8454951812a18b44a841b795f606dc81484389e7714ac6404f2f88ba2a2a701c6c724291bae2e286ea9bfb014c79d4df9801e444a6f1c00f001a031a35fcf2f0d7e14626e7cdfd1c06076c6fc4dc99b9e37240ed8de2a42f154c05d9216a457069c52c4e63869a398a914c8a500cd244e29d834d013e244a8f3c16d20c2086a69ac3671a693e567ca90b6a3b3157481d509b86e2479a397d09b036e40a439781b523b1489e788889ca44b4204911c0330032043a13ec433092907a6195827c810b07a40428202a4430ddc0c8521f807e086a54ac32b065a2a52909c78701d6484a90ec4630a313f8e2f78fe2a4371934678521987fe0e8a90bc671216d4856075827ca4271eac13e5211813e05b28d1c7870f160c243d28261234608aa907c2e71a823202906c34f0651481629b843d240a10ea905c5c30ddd482603d8412a40f007c00c80c8a40b0ea422a47ad86520694130833501e21eb46405085867a4212361c6c308ca)))) (q (q (q (ReplayFast.packedGroup 6 0x33fc0329080800736046a98f6d0b6232846bc85a7071e140c38a8511000e00ac6bb848f1fca11b400183a114e228fc31291fa800f34dc6bc8d811aa6169c1c787151b061ac4077908f19fe065c2a182a70e9e001c3128a5281df0c6c19082cf05a2019425940878002358c7088d79009e360401681f91aa631d42b8870f010e33fc847806505420afc6c180ef1afe207c68e40ef8b9e1ac42d3838f0c2a1a141df86fd106220bc399873110723db482f8853251a18cc0cc800303361bfc20b841b0e3a03bc84940878002358c0278d81005a354c04381b107b501c64188f6d07b201c2043ce111af2174c0cb85a7071e0e642b887190a2a1c5c193850b0a0606747f1885d0b3e360c65085eb0d6216c47838d7e809f00046b18e111af20e646a985710e32145438b83270a16140c0ce85c520c249fc7f1859f1942172c95a8d8319fe0c6c1908d37059e07741538a4b05960fbc6bb402d8002358c7088d79057215c40168c7d010e013c6be409783ba34743018cfe810f1c6438a925e809f354c38a841d1842354c2d383d91eda20c41df8d7f083a2af43158d1d0d2e3072016c2b9005900ae38b84b08003000415c802b18fa00b60438d1c8057000415c802d009e08946bc83fd009600ac6be85a70ba215c438c83d91eda20c404b81b5051a34dc0ee8cff1a3a0efc1c48d7e812f169c1ec8f6d106210746c085030e2a1444650849708ea2adc605862b0bf5012e0258d1c805707e40278001044a35e42d385711afa00ac6bf86150d0a025c63e841d1ed20f6204bc00109b500ae000802b00e3136c63e402b800235f40fc804f044a35e42d3802d0ae21c6419283130a160c6c040802b083a0f6411087d107121d9467f81dd1a6e00d47948c8900e2025c0ac8783030640c21fec5a70ae21c642e28d1d009633746be8c7d083a0f643e8883b088207e49468d7f071233fc0ee83fc8883171483843fd9f8634da112c001057216ec11285bb009e000415c85710e321c5c0ce8d7d088235fc2eb861507fa167c2f185e71b0633fc2388c7d1ada136e1088d1c88e3065c2d68391083a0f643e68fdb0e9e3fdc37a8c2287fb00046be84411afe185402785ad0b760ae42b88015200e07e41fe8cdd18fa10741ec890111ea1f4433291ae88831a3c38c85e10cf10e2611c85ed0d01013e0008d5280971c6438a85c104261972016c0011aa611042dd83890b5a012c01680eb00020ae42b8819d08e2136c2348da321261f347ed803508063f643078cc3009e360a26dc7170e2a1ba2238c0eb0e321c5c28187150a22125c6c08a5d08ea298c53888b50c52167c3028a6c88830e2402580eb00020ae42b885030e2a144422085c5092e35e42e88d8108ea29c452f86290bf911060008d79071216b4000857107fa337463e83d91eda20c481043fd800234721c4c04b00020ae42b887190e2e1c546be85c10cae1a0c34d8d790ba217f423484750dd23602112c7190e2a0892025c001057234740258c7d010f084409b404b8002021c1c48d7d083a012a1ecc02b1fb90e2601f85991a39089634d865680970004025408780023282025c2b914c5000602584cb102a34942e88001009615c495d80870bfe20bc7ed8e6b1fde32fa043cd250002012c2e88571010e11b47f78fd719a620bc7ed8e6a810f012c26585110a06123c53780018096132c40a804b09960ff42818511091e000404382251fde332a112c13f1a7d021e68a8ca91fde04f466540018096132c2888503091e00d42b885d1257600046af80871cd61e0c66940878ae21f643ee8f6d106631fc6568d151a8e07746858d2b0d4a180c6cb83bf1b31000602584cb0a22140c24783bd0a16407c00080870226127c26083d9009615c42e88e6b0fba20cc28883bd0a16132c08984c10e2e0c6c19082cd0e1a17a411281dd1a8a34441df86a51a85089609f8cf6810f000480f804b2576132c2888503091e00d404387831966077465d40878ba200d402585710e320e247f780871a2a32441d38f6d106217ec1df86831eae3342000d01f2576012c26585110a06123c2b88441000211b42388d61197e326c965904e8003407c220804b006a089426d800107131e0c65f40018ae20e2440588091eda3f6c7f2800120990e262b88389087d136e3c18cd4844b142c1de84cb0a2212fc281848f044a312c0ee849d1a190e2638a805519aa127465b84db0ac20e2435687488883142c1de804b0996144425f85d10a06123c2b8849f1cd61f6c3eb92d31ac233e435882ad256d0f6638a8c6318961b4c236847116e60a3464d42258a160ef42658511097e35249688d30810f32dc3528cce809715c42ed86ab1a5e363c2208d591a76364404381dd1a0634842f886a50c0608946c48d8d00963232043cd3b0b4a17444338831105e3db433f8fdb07b2329435980871a051ace0288ce3038e3fdc66385758542126c3cc444187fe363c69785db0ae21c3c38a857517ea2fe45fb85a50ba20e4429085490ac6205c40c8f0b1e2e1cdc39a82f9060a0d9c39186850c2a0efc417883d0ce611043de86b311de1d3a34cc6991a59363e1fe8fbb1b0934be7dd8d8f102b171483446ab8d5615d496446ab8bb60ff41de85710e2e142c28185111b0a35646c885d1256a123c6c786ab102a329442e85890e0a40343834815877a1c5c288850b102a) (ReplayFast.packedGroup 6 0x110411c4c7b86ba31d6195852d23f9302e3be8f171e4a3cb439042a9a166177210bd095040d083e107821706510a9615482a51ced0a9e71182a71c292fe620780c897eb2bec9288438966703c41738d4102b50f3e02f83ce962314742b34ab7875a028421b4a71807a10cc1dd85c30949005600a925294bf005492c4a5d802a454252bc0152369294e00a8f3c949b005491d4a4b802a434a51fc015239d271600a8fa292a3005478f493d802a362a49dc0151ff9217e00a885e885b00542164049802a012231dc0150c75248e00a8c9c9203005489a48f5802a44a2477c0152265191600a86449173005489348b5802a3e12434c0152001219e00a8ff090cb00547e7459f802a167a011c015004521367cd8593082519ee29085490cf521162928868907b1d848bf4839800220f441c8cde907b00040ef81dd19b120e60ef81db19ed20ce17090b88cb316d432c48318bce463a32cc69b0cb10dee7ef837a82d701640b548219d621f0240fc81f10422ccc3328b38904319c43348c60903f30dc58f8667186115d61738574902b117426e848e901703cc0ae48099f523c4c69a47dd863a0c3c14a404380862bec8078fc0833b291c1738a5a832f06740cb47db8866482c25245c1802a17040244029802a10b401447d9802240b23ebc6b924051f467768db5083a3b720cad0ab1e1a1772005c1950b6600bc00547cd8ac21d1a3e1c5610e951e663b0841a8b330d742a485210b311d9629188b91f8a08e2242c32b090908e619782388e6b0da444e84d1222d1cce1b388448e630e346ee46b386d61aca38ec2ed1f4d1c3e2a48c8a8e1b0d9c95946fd86da0944309436182320d82374c5490ad11ace17690348d570da444e465d904219740ec8e748b2302dc2c846a586d2324a34ec5210ad11a662a491208d03102433fc3670ce202ec57e467b90ca1c8a2ddc3250b75197673881db1d3118ce491881c8c5f10041914625834e3682307c1bb043917fe39c8f0324c117f61ad91ba8bdb0b6481a45db8a8e15922ebc35906fd173e950856a8b8f493440c45bb800208722d8d0570fbd16b619c89508b4f0004192831304a208722d2c62d191d168e12883a08b330cc47e3457d85ce46522bad2871e2623022b8c561244108162688205250d150e268811b2489140e7e2837c89b713542b28f67040d12ce32f844889633d9c19144af8d461292243c14b097a1f0c1be448585ce0df223ac64b194d11c61a8816c886b0cfc21a429986960a62220cf3502bd10d613282ed0531106e198917e882f0994176836b059910067b3856a87fb42dc3f8877a87f73ef42b143f39d1a110c6e843db865e3c121ecc2511ebd0efe2ac84be835f06bc75243a78ab213021d0c36d1fd50e6684b847886c3152c1b09246844b08947924397a51231da184c19903360c221c4c253201d007605c868a802b007400a8066864f0cfc165c26505da233a15cc091213d0a4e1c5928284831dfc3ff847884730d741be42259ea210aa0e3c6c701d645020d8c081229d06be75a84a71c41067607a80f11279065e51f80f3127503be22e8dcb2175025e19d862b0a421c8a035ceab03be3a52027c5ef0ff100060008197009e11a4077404f832e067469b804f1aee00041cb850b06360c84288806b1af238442f185e7097e0b3c09f814119861e64650406b832e067469b804f1aee01ac8308141194101ae0cb804f1aee00041cb8f5b04e615c46c085a500d635fc0d783bf012e35f20d7c1970ae200041cb8f5b04e6013c6bb8d810b4a0c4c0ce8321053234dc418882f109a3f6c36b86b11b0617bc2f88d6319fe4b0c09f81dd038e3fdc2ba8cc2833b013c0cb80011eb6171c2818511051e217424980ee80d717ac2f685e91ac64b0c0358d82832f1a74000404f80023d6c1898321009e065c1f99048832f06740cb8d80833b12140004197809e00047ad831306421b1c14c848701df416c9678d1c812f0b0468e408794ae0b845264071867a3ce4215406b8d62413480286d6809f15e4964404b8ac21d0a016c6fb150900ae1fd806e800f1c543a1400380b210fa000c001000600ac01680071ad500b62dd8e11080210d40258d708057000c000804f0056353c6ae8695258d00ae0278003000e00ac0168683000215c46b88d19006a1a6467e806b25aa34ca035c4af0f063302016c0010ae2140c288802d000e35c46998fbb1ad201ac2be88311eda0e9c64f90611ae6123c236869514d901ae0ee806a805b001c01585a3000215c40168f6d106217ec2e792bd03ae35d2035cd190d3233f2027c00300561a142d180010ae2140c28880071a9e346402583ff1ad20efc4188f6d109a0f641d38c7b193e08448309029052635cc139846d04820e8431786ad15a1012e01a865f0ae20c94285831b1fa23edc0358cfd190a093c02a82291622060c05c89c4805b00046a785710a0614447e18d730b62327c68a8fbb091d00ae00080071ade1a9468c400787da4922001c2b90006012c6be4003805a354c0008d631c2235e42d38571000635fc03883be8007021c69b80011ac638446bc802d1aa6169c2b887190bd6025c00186830cf63474108823918fa33fc7ae83d8800700b40ce87170e3200046b183990bd6167c0d881af1c2235e40438d37012e013c6c08d530ae215f4418882f1eda16c465080030ba6)) (q (ReplayFast.packedGroup 6 0x1ef43dd877b0f7e218c3c38f25040e32043908fd301d61b1c46b88dd023604ec46088e31e32239246ed1df02ea0d6c47548d781d636a48ef88d7086a23726d4c13d02760e2c6d1c38f07223af41f38eb89b4315542ab89109b331b1c8e94d978e7e23aa6c8c3950722046c2544b238aba42ea506c2e9029511fe19f8ff488fb11f4277847e939f273c05d80b71419273e59180b9139d363e0b1921f021d13b605d83590a8e13b47e4838305f643a440b4d8d9202060a14acd09020a0d24155820d0529362e0c3834904ca04146848d83030a1d1a6c4c6330ad5360e8ee86e51ca93606132906705390dee1ae871303ce0cb41bd4d7f83d60c34135821d1a4a00ec01142e585ca06726bec2bd057e443214cc265053135e66b684f10cfd35de6b18f671e751ba629486e89aeb0e4c1ca87ba9ae70cac078909502b5214629b914108e603ac4368eff10a1211631e859e89eb1354392884510da13d43f684709ae30b741708b54846b0764739402f805e08d21f1c3e3099135be78085689adb0d9c3388c969ad30d647e44d638a3e1ba242fc26b10bd358619692769abf079c8d64d5d894212747124d4783d6093a52fc3151e89295e3e387ed0d3b152434e46219e1607422d8c6291a8d014602885b10c410a167128e2d093a38a2009c0130509013e009804e9497004c52f4a3f8026295a35fc0130d7d27160098a4a9247004c51f45978026165a480c013138918ee009863a91eb004c49148ef8026240245cc01311e922d600988ee8c8b004c3224865802622e23fcc01311691ede00987f88b67004c432459f8026167a011c013004508d63db85b304693566529850f1d35354e09e81411c35353e2ac8f7c994332847d44d499fa63c4c77a4d478a5232126a2c697049d350e2a492b09a7f0cc4423c5210c56211a216c0b90aaa10b20b8cef5023205c269dc521070534de314852906ba3212699c45d09ba130a698c55921b134be1ba8cf69a5b2bec01f8494858f14f425242c3858e0b0c1944d2b84d643ca692c2531e81348e1a8926e9a43004400681349a330cec791872299ab33541914d17843e3d6c21c406b80d60092519c195146534561b8831d04da0122686c16f0ae109ee195827a94a714dc529420f8002083a55bc53f156d15d619585749017149c4054d0b862a47a2158c2dd056132462ae8c90991f0044647471d86d61c7240ac52f102933d629e929a835716cc0d5493b862e24ea2ddc3130b75067e0cf927e86bf190467a42a386be0a8a2cbc5f10b2d340e0a890ec84f70d5c13d4cff869a479a67ec3491b51042e691810a863f0d6487f42b3863e4952118c2b3046124ee192893a99db05bc2b0819119da1cf45348a7d019a2a1225ac26d096933e61a882830caa02947319061197133b62908a828f4f07ac90d44ed86b213b427884490f4e1fd417d8cec8a07140c2b34cf78e2a4832342c6851909338e16d826303d1204e2a4911a88eb0d3c23a44af8176204a00dc3510a8212ba009c0130036019a66fc34b19d533761b882d696670cbc5994cd9991602dc79b4cd58efa20646464cd386e6467a65fc6c7197d33461bb8744999f149c63f46178c2e0c047ac4cc78a963f4a660d17506f9085e1978216997f03ac78c4229845239ca65dc5490e7132de047815a88e3135458842ad86924a92153c54108e10a9665b82a5054e386a152c2ad054a39c265bce9f054a388a529c44d1a2d25461fb83ff092921be0b7818c8c2f185c3924657866a47f230bc86f0ec2121223ac25308e914162a585570aaa30f2216d08307010e8618582cc850b0dc40f5824b02a20d34194826b04da170404c809f004500e604980911295005600a831106da07ac19f831f00720e8414a4015996e0db40f5833f085a1414784803b002a02741428a528b8f0be42e3460d83d6229200ac1eb196e1614216836d1e4e1414784803b220e32fc04c88a5002914164a88561085a0db465b81eb067e34e401c914304320a6c2de80490a0a183442f450584320a6c2de87271e86450c30b868d0a0a195c4e280a5031d0126125804904892546216803912a232ec10c916092a3254465dc021085a07ac784803b06da32dc2c2833f031632ec65fd00b0382471265dc09d19752546216836d03d60cfc65b8951013a028c65dc8a514a5254601c842d04320a6c2de895106da32dc79386570b26185c93549518e820082433c6550e8510b619f81eb043610fc142c1eb06da229201cc1eb196e0cfc1b6803920a20c44194403983d600e4784833f06da32dc1428329074322942164039996e188c044858506da058c0f580390b12194c81982450382414a01cc36d196e188c04481eb067e34e47a180392286217c10c861712a2219c2f083a10cba27141b689af230a2a1265bc33f0642000414a8033196d068612581a1138932de1b6832524510f761ee8174996709942c34cad8a5e0ea47bb84e30a1e1242654c7110a4a1eea653c35b214245121fec3fd085d32960f9929c899f133c2b54ca19e2617723c2c01d0f0a0e0a64fc77101ad32762688566993715145884c9188ca048c2614c8f803e006400a4c8d89a222c2645c54b2289322604791a52245321619890cb06fd31fe197808f21624a52081c3510a82040c8874c7d86ba12122e0c1eb048a3d042e0821a8883188c8ee4239865e) (ReplayFast.packedGroup 6 0x147c47e42fd925e0f842a482fc8573152417f82a70102150488082b911e10e661c783950a3a0e6458840bd88ba14ec27d86e523ba041468480bd092d10ce2198d2289f7150422e86e5020a139626f849289af061445544d387220e4c2a3844488430e541c9814f0a9639a21f3c465024603ec430430784be426a17fc351071e0e5485286c7122e147484c856681f3224407c83e107ce1084473800924e90bf62b388230ec20e541c982ff1cd20c1417e84d285ff0c1c17f84d380120df2263c6c70505108608d8185114214ec1a1847702da03ac6848899084215aa23bc0811b11108640d84bd141a225a1f3c3e10a8a0e441ca84a90eb6206c2b540f981f20f821e9c3510a8229c415380410faa0eec2df8d2281f303e4234849b000a0e3c1c8842107a635546a583ef09c90f4e07c842108d2126c002839107ce13941e98d6487cf03e4210839107ce0fe46b243d380b20f4c26344218a3a153c3898395072639a207cc0f9112a11dc49888ab030a1494210838f072a134c23c87fd1032326c00288d1000a0082269c3e10a8a2c442928711072a0e441c98817104620043de876109520c1417e813b06fa239a23bc3e10a8a126c28e83510a8211a4002838f072a0e4c58884e7102e20643fe847908ee03ac363816d1a4610cc6ab8d550f790f86002891e81f300141ca8393029e154408d8d91100e1d6c3c780f902ea0c1c27d851d1249001600288e707c21d0449543e1925e062445580cd12190f7e09682d286f33c5c3be8f25197e11ca120c5591a6508e63728282800b0de4002858b02de23c40c3886f125e1cec496887b0a5a247411c824109ae245a1bcc92b0b1600140c38379125e0d7428088ed1112236c197837f0f8a1db43f180d707be02c426990e3120d0de61ab8005071e0e4417088f111220cbc1bc87c50fc60f842fc88b68b1722ac38f890c8b0322b437f890e88430e3c1ca87250da63fa21efc38f07220f7a20dc58b08250906120889085730e3c1c880d907be1f843b540058b020014228841b0842112c47d82b9030e223a20dc581000a112c210841b11e60ae40c388888837160421085010836061c44a441b88420014228844b0fe50016210800508361dcc4418851115e227c280873b115114061ae850090a3001420d8773110610840c388950e762142441c8ad030e224a428c88f06ba140444443af875e44ba3f9c32f057223fc47d8f0511e51dce497841b125a1084197873b12563c144864241922e0e3c1ca852701e60904117441b8836222c27184cb0ee6245a280d0c30fe61e3220dc41b125d06c61d488510d8e3bf4280862303623f5243dc52d029a1c441ca83930a9e1ef43df9260883721ec2a7888d1106222c48b814d02b2106a446c87b08420014437854f0e220e541c9814d0a5a1ef43bd915d1e4a20fc47e80eb0102478243dc91d10f6220c445814d02b2245c20d85531219222e002886e9107001429685251116061c450487b800a21ec296886e90f71084002823910df22ac0c38890847300241ae8331047232fc66048538d8e1c8c3118efc8ee714b41c7839501e609044664421884206242c0c005115510863b9800511d223ac44d88e10b02154c388838f072a0e4c0a6852d0f7a1fa4429842111bd214e296839507261c440a687bd0ef6105419e852d107e057c04080eb01e636d23c6c55307220e4c33284448843024421047738e7e239a2c0c1871105001600285810ee6365a15cc38f0726457429582b88ee71604488871f86b61bfe2aa8391072602e47cb8d0e8b0715b42cf4581800a1cec294c3690726243405c892b0cca2bf207cc55706d2227426680f888371c441ca83930f7a1dec466889081f31e243ad8d90800b24b46d080050316235c4484005800a21bc473835b066203e485088dc81f3046c0a78711083635d42948393072a32a478b833111fa245c07c891c8a37245408288d288370d6c198914681f30ea440a86c702c61c7c3119026800b235c388814f072a0e4c00288eb06d203e43dd8787003a238207cc8830a6a15e4294852511be238c45e910110c6489c4724005800a15e40b7841b01f2063220dc35b0e22053c1ca83930f7a1eec3df87871b52106c0ba40f98a4a245c294853506b600142bc80f90f1a05d444e8113083636a43df8f0b11f24404687890688370e3c1c8813f1c120f9c70340f98f8e36a4004c2eb116d001646b87110af2053c2c18009000a0e542c0839301d6146c44688dd0f0e1e24788878d1e2e32a46ba875b0f7e21ec29488bd06620d6c20d83dd090a050407c8d910ee6214c37f90d7125d22f644188e31b6a237c22583a91d36029424a850f117a1b1c853833b20d5223628d88d70e82062c44a888f114e1994444451b91ae15e409e813b1b460e2c09e813b0236044c07588c511ce1c442bc814f072a0e4c19888c10f7e1f0478587bd1952146c294890511f20e3c1c8910107523a6c4468ed908c2026c0508059004524167888904918b04ec08d811301d61c442bc814f072a0e4c4628ca91aea14a46da833111821efc78885791e1632b4482c91b003a2412656ccad11f323fc47c8d3121ad36d64718cad11bd231609d811b022603ac43a87c11b5223ac47288c51212156407a86f32076238a6d4c3311181231644182ad1189235e3888579029e0e541c9852d067a))) (q (q (ReplayFast.packedGroup 6 0x34dc4ca438990761f3a005c00b01da0cc404183890faa2c7c78a89ca8fab0e246198ca114390e261c48b348fa7309c7828c4c8713061c4c98fa90f821df479280eb0a5a498c040822f06b2460c3638c850c4614c42bd843b189615e493e400b81da0e240414005800a002a3e7c0050f9d1e3e00287d28e9f00143a7438987120cc43c78b1717fa0d641bf87bf1e1642ac60a478f80122cd21c4c389166a3ea43df8f11143a02dc3ea438987121e3c0c3897f0d0226523f0c2e117451e3e0c389728713061c4a940ed81061e3c5eb874101060e243f08c5d031233143f180ed137d1f8e50e91e518c903b666280ed019a2b723f0c38901060624065867d103e28743aa87d50f0e0e2c2bc877d1bca37cc0a08f248fab1a2c59c85dd186d1f263e49181003a2e623e4cba5239630da3d3cc61210a30521c4c0830e8226441c4893712fe03344ca43898312020a0d0c37502a619341a381eb04a632ac1c48d390b76028c47a914303411e4622584e303611e3e041818b17ad1dae5d280cd17311d5605b80b9163d1c7e79b868a8d13193405290ce8c570e7c23e40838106316a1d2cd59074a421a181c64d014a421a041cc630606020a1ccc2530f4d0c0e6198d3b10461d841c082eb14e906a61358900825f0e0c3b5408d8a424a8c1cc8d3f012e18ac18182eb05ce21ac43687a110921fb48b7812f0d1215ac04685a90352173426c87908c2f0bac1738a408c13151c6b4408381062f5a294c0010539099e12981eb069a0dd40a98cab1a72182447a824b034203ec8a182670a22490a276c66909d90cee1ac86568107020c62d40ed81da25fa062c33b108d020e0418c63018a1c7c0c2861704a214a230bc61715b11c7e0418c63018a061412a85288c6b2b641cb8c108a53264c23983411e9e206429444739866447c56c445b880e1122076cc31198a2b12041cc63018a1d0c0c28c650e3e2cd40fc85210a9215a440c8f170efa205c78586830e220d9c6b68c970e6e19ac4bf814d22aa20fc4668f2508e610ac04180ed0b561ac431a88370eaa116c3de471f8a921c7c4a9911d15191c7e29085491ada1c7c88e8ac48e3f148438f478d866e4ae23b9c5490ad220643be878d0e1a1dca3c6cb71064626423b9c95306462bba30bc6170a9226546628c608ed715a42a48c368e3f35b44bf40c5818a064238ec2e11a511bfe42987208d3b001419d83690a4215a464b881710323c447858f17003a242494b87230d6217542d58627104d185e958911d132116767a788188b0302941ec40c5818a3192151c54b1746167461940c598b6031430b82a304a207ac1b68581143a3e6440b869c85470a8c290871d13961c3450d4617818a063c12b861703d60db43d386ff143a3e6440b86e91a762ff237fc2570f4e0db40f58a1f18263e6440b8d628c2f185c37f871d8a52205c7888d3516691bfe30b8521139635b45044617943e2cdc0ca8c34818b031462d45f996de2b5c539859185d247aa2c0ca1f18be033461a42a3943e2cdc8c48c5e818b0e340c780c505460b6450e8c630a4216040998ba302320b749538b73245a05040828df68b03426c40b85299a7630ca151ca1d06d214a42c08c630676053c3898b35174634d405b81e70545160616c836b18c60cec59a8369029e1c4c69a80b703ce320c37991a28a5314a454640c5818a28742c881330b023e3a2c8cc630a4215241c5909b1ec9031659a80c502660e2c70d858b943a160608c8ba2818b0d9c29481e70716287469a80b70f16320c6e987a50de603148b9822a8a532b6c94c8591137d146e35992850e39140631d8d7e89cb19c485640bf8aaa02fa071c081054d02fe33480bf1f2a1772030c0e300c1135e17b82d280c3018409a44d38ce249b224bc66524d90f860f583710b0a461469c85bb039a18ea07ec0fd1d350e5652b9260872707ac1114005925e0f842a480050a460e541c99131086720642b4400986b24592002c0050012247a210c08101d60a9a20fc2e70c2d0fa62508eda876b15744778182860f3cc467140098012224217ed1bb060e1efa07cc5e305fa182a004c0f900120fa217fc35105fe0ed421982a68723026c050802285fb16dc2da8d228013002449680f9072224bc26c88f1083e23f428f80bd0a921c4c2b483950726205c41187bd0ec20c140a782fc883f22d4486892b0cca140426988e70fea06143c7801d11550ebe29d812911de1fe41d743e989aa245a1ccc62b1a3100261f488ab030a239c00483810f8e1fb41cc43e98a961c44290814f07260e543de8817073334ec486439189a2247217ec8ab11aa061424288e681f3224449783e101f21484389842109ae0bf21c7c53b08ba139217ec59911cd0ae639e819081f303e448e892f07c2224415c82fd071e15ac40b87f1030a1cf4454878d113d0e3e39e852885fb224415c892f030a22b41b48580857324b449783e111220ae447382fd071e0e441cc8469017a15ac40b881d10463c2c3f1876118fa232c0e8851b242a22d446343998ad603ac40c87fd122e0e3c1ca851d08f10bfe02087c9219a348a17ec35d01d615243898005071e0e541c8839305fa147c2b1881710321ef43f2841f0c46348c3ea8d551a96354424483e909d50bf61cc856b11ee208c05e8761090a232215cc2b9000a1d2a15cc891125e0f8447382b905fa) (ReplayFast.packedGroup 6 0xe341c283450e2a099423f81ed015240520aec3a500161cfc62d806d074a002c39e838d0e7e05740f182a39326148c3b98c6483c719548ee84e707b6207c33e8eb282bb002c1d2873d0e7e01b40ae80fd98b61d540f180fd0382358c63241c190321df479d8b7282bb01b400583a50546070439f873d04fa0e2c1c6834500421d540f1815d087e0a920aec06d074a002c39f80210eaa03ac230815c854b1f7485e829a85471cf439f8c5b04fa1d54384838d1b5e1c7c59a870d18c909f6606875503c6024407ecc0f182a1c3458b40df91ea0922036c00b00da1cf41d2406d874a062c62d800b04fa348c3f083a525220e2c1c283b701be0a9c1a2842508be287415188010ad61f8c2b484cb245a2fcc0508ced01fa1b8437281bd0722072c32e8fe110b201b42bb42a38fc2002c1d28345076e0e2c13e8d2301be0a9c2128a1d070a02040c581510e2a04cc38482a3091618cc2b584cb245a38fc5f980fd0dc21b6c1c89063127a073c152876a89174a4404086330fc50a8e15380810dca0f6c151445f802a1e42212c081084a287213ec0df00160a9c1d287e125221c9c13e838b0c460edc040845f143a2004245427d8ad609f4916448b8fc2037c1db800b074a0e2c39382a7143a4a440c5855f0f9209f62b587e3099609f222fc733084b336459a43b7871a0e92151ca1d222a02e461940df874a0edc1b6816303161f840058541068a1c541c6838b01be1c9c3f9848b20c20a8c91286e10db610942fc848d0dc241849488a1d10021f8c2b48f6119da103c20687f90b66073c32e8fe110b243ea212d06102a204cc4088709065224f40f887f9039e0a945278aa3168e0ba43ba42a39a120f6c3fa40df874a0e2c1c683b706da062c3f0800b0a82348c06f8425036a489415185f92522287440384cb17e620043f185690c9e18f41d48ced091e117c2cf81cd0cba3f842f190fa900f15ac400c81721363192151c18b18b60a8c50e47c9902e3c443e4442580160e941db838d0716348c06f81630316342407d810109ce0f6c877842481bf0db40b1834503d6005410d891901bd1fd67268ad88abf0f6c2738c5b0ad6205c50e8e9718ca22ec5d140df82a207ac6c780df19ed10961d2800b1a461f842a08151068a1c5414b8269073a157c28c8ea9084a114a3f9c25103d633fa1dbc3a50fc20edc065881f0e6319f439847778eee28323f1c79d0ad2147c60a4733a522286c4e5873314411f860c283a487b748b462d43a580160e9439d83da8fa7073466e45ff812605c21edcc5d07b62f5c4c9832f18ca3c1461945299a8208ba1edcbd70bfe0f6c3f9852919f2002a1edcc5d17ae1f843e9897317fa0f6c60a47d393260cbc632835d0fa51f861d287e117fa30540668f748fc30e940c38c651866155450e47d39e0a45944bf46d58396210a2aac0b90aaa00743328f9480c3018412245ff830e0e961d28c5a8a5314a456c43a58e962f5c3e985ff18ca1b542a4800b0c9211c4625856b23ba132c1d28bf28fab0a0c23a834f0c92349401d81a120491f4e2ff8c6517ae1e7436ac35d10461d848dd8ad88bff064c0c88c650e96002c3258d23069e17fc23a8d2504ce1b522ffc5ff16691e766b18c108f2307ac36c4763813e008a230c77d103204ba071c7f901c503f623080fc8eab148c28f89728e4b0ba40a4463f8ca218fc2cf471f98c242a45d043898b560e22374cf63070519ce8aa8f670dd1195e19a81608c530cf42968629216a33321c4c38920e918867a587248c2f14842b48f6321bd17fe6bc8c32876f1d541db41e39322078c4ca45f78a961d8c64541e3931e1c344a9417181721c7a076c35b02e1002e63180ed0016078a294c5292375078e19881e30a531efc7888a1d06b628746878c328017020c00580ed15b2061c294926118c914a63e0877d1992264a227c67310821f3a0f1c7f306fd002e04180ed001618840f183770cae06340f1844f0cbe264c2968153241e14a40d08b6516ea0d742a985fe889f054c1b881e306620ddc2fb8529089e094c0d0861705ee3a52294c7d50a5a483c198837f23061f04363877d045e3c94075879116e20d1c2c282650a511e4619887d30f2201ba2fbc99512fe24fc1758f05070226443e2844f04a63c843ce86130bee356a32bc08301da002c31081e306ee0634041800b0c421fd432f80ed0fc6078c198837f0f7e3c2c3f081a1100214b432b8b65104a2dd2400c995104a25fa3fac0ed0106002c31081e306ee0634041800b0c420dd40f587e1089e094c79086131a9a092a3f1c35d06ae2e923f0ccd101d91e9e2d586d78dae213c3c746858e2e3eba0f1c1870fe60cc41cc837f0f8a1e743df8f0b1e221f8c1b88e6303d61e9c3f08d0f0fea30dc53291f521e206fc11b81cb22721fe417581e3184e149434247e3830e1fcc1cc833106fe1efc7858f110fe61e9c3e487e194420744504462181da188400583770fc6063412987f303d605441a68a1d0fea1efc6d484850fc231941f08b728feb3c4468787c9186e0dc47cc47e38fc61fce1ad8a1c8fc70cc41bf87bf0f823c4478b87a7199a2ff468789fc8f4f30c46878a1a8c43002c07680830c42061c12989930a5a483c3d387d586ba31923d3c33122ca0dfc5ae914d0f811886041818701da1f543d3835d24c245943df8c0f0c422ff23eac9731322)) (q (ReplayFast.packedGroup 6 0x13fc28781ef0d7d1c7e44787830d3600d403544fb8ac2070c4488101070a0e2c1c6806f068208d40c784fb0a7e398c41291bf01b621ec02c85c51d52131443786f3054a48d45d383b68b8b137c1fc8403244a10e444b806a89f71584080838d07160e144488235031e01bc2e2808100621e5c83c80591b12132c33e84fb0e8517161c6838b070a08d40c781c30cfa1d0c15385c52102036c02c84fb09be100c912806b0e3e225e828820e89f7131407c806b0e3e101485f84fb07a52186035843f00b221bc43042358aba438c0c181d30f0600d401282351d29225632a828320c2087a449d081087e0a6a448ca69150a35e451c421b864a086a447c7971f9a1e0a446cb250f0a222e51585f71685222631f874291071c0c169470788c61c1a43fc45d092221bc034487b90ce433a248c03700661242437c05500b242ea436c7e10bee02dc290851f19063092435c7010b3d12d623184b490c3416c20248258146209242fd0e3031e216622f885382c604960928d2a904b02740528824896b1c0425a48518e1a2bca0b8d235054a05c41db484f876e48d400e82a48f2b0f643ca821c903f213c05b881e909f284c05d89d2909b007c00892070769212e2028037251d211e012884703be076474548479d8a076c73d484184a207ac1a090c107b1144e28986c29077063c1c2918a904f055478e4825831e0e141da413b9c023a5c09d8e208d871444361832880ff008c22f807e903f02e459448078a42147c58d4801a296167a3fac0bb016e283a3bbc0f509aa1ddc2b244db8a46136a3f9c4ff19b50f8e096812507c50ec637383b0897f117425f806320751f8e7818fa8838f474c0e38f888fc3283c5158d7913a11f265e58d79161503de5c08c5701ee26823cec1eb1a5d1e5601d900a8f23028c68b477382aa46f2080c10122f51dae26a8a1487c70f8c04e80228ec7029432a84388eab33e43a647339f5610e20bbc54b02ed1c7e3da89cf1bad195e30e92088c6718cc320cd71171905760ae8a168c6735c4319463d825a0494011463385ce2d22315c2e1175d166e1708afe8b2718ac21c450d84e2165482944f584ca0b5a245c6530c82167a1f1c3e3004510961cc80ca84fb1c0c380850c8247043c26f8b2282030d342b081910aba048c1f38101014a398c66b913f0cae164c0c183170e8e088e32a82830f2a088a080c5610322109427a855d0916048c1f38101013e106c2c990e30132008c0408059098a1bcc6c482a5076e35e458a827c8b2715840c8812307ce040404c809f00a6008a27ac1010102132c6c444ad979e02ec5874289993e15aa080c101054e1f320bfc547189104062b0819102460f9c144817f0f9a1584029810085131f342b081910aba122c0c1831702460f9c212834d03da1e548b1427d8512152443f827c891715840c8812307ce04a40bd848b0f9a04060a88101054d0a261ae836715e9040608081ed10d20a2467b448b813218ca212c561024602f43a343cb8a42147c61041238ac20f2c2b081230e8d106e1ba8d8c87b70b841738b4c84df03d427a412387b6132c2458561032205442ae87150a8207b482a841b04de048c1a68727084a11de23b816c884b0d340b1810f007e109411183170305122e2b0819107b6048c2a087150aba0d340a8845d1226137c28c81ed09121b6c0b680990826164c2458023109a03a41359264891715840c8855d00b2132439991f28247150438a834d02a204ac091812902f612b431e848b001e104c2cd827122950f6e2a087150ac206442ae834d02a20f6c0b68099013e23bc0f6874b0e3e4154209851908ca122c02c84c523da1cce02990e28e3f026404f88ef0a821c542ae834d02a211748ec8b230dc21b6c3998d030bde167c383837503d6094c42f914a87b715042b08191069a05440b1871f03da1d2c1ed92250e671c542ae845d23b22c8c36d85190bde1c1c2d990e308224b3238fc5610322048c094871f0b8a122a38fc561032205ec0948123025618f60a8891310d218f467b4425a446481c21243cb87961d1a1d8c3b12205195e094817911de0f8e434884a8797398c052853f0322157432a82830796488c32b874b0faa1ccc38f84eb1ef6113428783e308711cce892905523da1edc8718bf91ec11c7e2ae8c9109863eac8a946579cc606441e582830caa029409187951f56087c21c86ad0e950f2e14187151cc614fc2ae815108ba244c2448519081e103447787f90b660f2c591463da0c607b2319c09f11dd17e665e8a488b8b027c2afc033054d122e087802301320a9a212ce65021d106e00f8465212109f61c1827c84df07ac1ba855d02a21c542a081ed084a33dc831826f003e1194377841b0a3111ce1cc8cf888c30cac7e4445f81321d8a212c34d02a207ac1b886850e96192c23a8d230b8a1bba1edc64b1a490ede26a8c56854b135461542a384d633da13ecd63180507b66838d2283c72d046bc8c44838335e45b4415d8da62762097c1dd1d1103f62b0806d031d02a61d2800b0e7e316c03680a908e6264a054c3a5071a0e2c054801500161cfc036834518b603f432a8f410102264c291812f10321df432b8b7281fb264c632879d03823042054c3a5071a002c39e873f00da02a40f182a318b502a61d2800b0e7e01b439e80fd00da0e94005873f0e7a09f40ae81c30716) (ReplayFast.packedGroup 6 0x42ac386898118ee2b222d2c67d0b5a169459f45ad871a3abc6d585ad01262b9a3fac94f18ee2a222d2cb2912ae169454945ad8cd2199c4c385ad159d1f2628f8f010ad2205c7888f0b0fea1f2440089d121e22d0a400c51f0e1a28ac05fc0bf188d187e30f83288feb289c61f85dd16791f263fa87c9164a2be45a147f58e1a19a462344d389a62caa3e4c9c90cca274a03fc86900fd13961b384e48f2b0b9c6b945df8696360a028c5df00a10b961bb82e4852b0c7414a447f86d611fa3acc32d1e091ca600880a8802b094400a471f865e33021eec35b07b91c1e26887588e030ce464442058aa20812252c34f0c961292361c2e11725183e290860e8bdb135428e85ec8c1f0cc428145ed85ce0cac281459b870217b454c405d80ba390a269cc510e1a315a208c4d51311048e5658c45072e260a02ec05d1632308c080cd791805017602e81231686147c6b081011521048e28f810100ba048c62385490ad2208c3b080791595048e28f854709a615a4411876115d601e61ac91ba80bb0174008841080bb01745818bb902022aac6438bc280bb15848bd851f0c1e04042a087150aba054c02e845d017a14642cd83730256438c4268df900f621dc0648413054e017c31b812321764234691405da2f6147c30781010b360dcc8718df910ee0a9c02e884d021d01761b983510e2a33ac03c8d13019218dc02e82911a45183e08085610cfa114c30786c31609183e12d860f161e2c243328eae8c1f096c3078eae8d872f243868bce8c1f19a43388be087f70fec85545c195d62af46b188230ec23bd455244118b82183c6bc84108d4f199c5e4460f979a183c582459b8022166a208c4111619166e2cd867f8f922f922cdc59b09e2147c6018c230cfe2c622cdcb010d22151c1c18fc9102e208c1968f0b0ec20e0435390ab0b351a9e77a8aa88d232b2c6b08c4688232c1454384111605183e5dc90f515591716152856a8823151c30b41f5882207d22e0cbe7161e2acc87a8bc28abf31245678cef180d06f64e282a6807f06f401f803b054d14ee018855e805307ac014431189be40ea15bc089056e0c42286d199112503be0778024877700dc1dd449190de124403344c9a0261322285c45f02c643ca280c66918e113ee61f8b3d0ce231c2247cc2318e645544d043f789b22c4a106c7010e0608321efc70709890e3e3fa8b25017227421c2c1710c1509c62a390b684db371c6ed81db1b9903be73981db1d55022e1b586848053072c136802906510046008810101de09440f58561070a33c41a0821d07b220940c780c3087d004608080ef04a2022c0f5834106da004434285610716005413883f71bc60e3c121857710810e3e2b0810101de0044128808b03d60d041b6868507ee0f7c13886fd0d1a0e3a1fbc36d04a20d0408885a30b82072c42f43df8ac20404077801104a2022c0f5834106da1a14138818f071600543a1871519ee09ac0098de307ee18fc0e687030dfa0f7c42043f7820215840f5834106da1a14138818f0e861c540098251071f0f644529002802709442d181cb002509c61c5818521c604ac1fb819f0c7622220cfc1cd1105004608080ef04a20db40f5838b002a00440cf81110aee378c420419f802203bc08082510716005404581eb06821584247819f1bc63ecc138858d1eaa1a34307419f820203bc2d1819f0d1a3ee41ec419f8b4609441b683411eaa3ee42e0401182020d040778251011607ac1b6838b002a1b0c2b0855d030a0e3c08886fd018605e40cf84fb0022402a27dc0c310820046008850c87ef09440f583410f29067e1b681eb068233dc19487430e2e169c3239157033e13221c7c101030a15741a080ef04a2022c0f5836d07160054361856107ee195c24783210a320e3c3468794871f1d0c7aa8729071d123e1b681eb19ee123c33b874287ef04042ae83f701dd123e1b681eb0682402419486790d1a169a1fbc36d04a207ac0c1812923890f7e1c583f7031e117c0e583de87ef438c095824305a50e3e138920107b10e1632688668117022404582b78c461a42136c26d039a140211ac1cb0b45086605d89a8841b0adc40040ef912204041c2838b071a03bc03783410ac208343538f8b043208d40c7845d09be14ec1fb91bf225e123c02b90610cb908d6080820d0e7a01bc0778385071a086422692311ade205c788884f04410866350855d111e060a106c0ef0ac2114c080838d0e860834065818f104a2254731420d88a619547c58185071a223c41d41ef8a3e147460440ef9f1603ba0b8c3c50bc613120b4c4fd208503be2b081c3112213ec080838507160e340378341046a063c38f80ef0d1214fc73180a50c9a46fc2e2843b00b2459a077c101071a0e2c27d889100de0e142b081c30e3e08d40c781ef010205a40b180ef0996100c2b5911500d6205c40f82191e161abc32f90f10fc103be83c8059010204040378341100e142c754817101de16e4035821900d610141068f5b20b60ca4883838e900f131443084c10d1e181c302869b0a1e144467086be83df04041c6838b09f622440378385046a1cf40f784cb09be48c4110c7e10b1e22320f7c101071a0e2c27d889100de0e142b081c30e3e08d40c7873d068207bc27e91bf00b21314379886d100e22344e841ef90c2181c30283f10d36131426085bb0442))))) (q (q (q (q (ReplayFast.packedGroup 6 0x266c182898281a71524268851f0ac620743b688190efa205c7858091085e0be439c865f022202c406942998f76078c2a484d10a3e158c40b8f0b11860a645d6870d15fd0a663dd81e3100e1524268851f0ac6205c3f88f0b10320a644cd870d060a253a14cc54909a2147c2b188190efa024489b8d77101603ac14c885116f50a6617682990dca134a403c04b03c71cf43dd81e30a92134428f8563102e3c2c4618967102e3c2c4618673175d078e1a08ce902a6078c0f5808b0c6a191c31d88f5039a1bf231ac7f707b1078e3dd851f03c615242688563102e3c2c31a895483c719cc0f147bb807602a23d9cddf102d1b0e37290d0860b1c4c20486651e92430c22284a3060a1eea1fdc51f07f518d685589828a870da42a144538dee1b5a1dccf0b16162f948558bca872f0e5c51543278a3e0ee464688190efa31dc426924b064e2ba21dcc63518c50e5e5a18c65055f0d942a140e389aa49d202ec35d06b6281a01dc807109e0e5c229803b0d8620940088b93157a308c1ab83b9065a1c4c2a487bf0f8e0b5478587ed0cbe49ec23886f3181202f45b082630f660e5c5c9805d06ea300c1c1856b09e6132c24c91d903ca044c3ab82af049d00ee4128453100e0e5c02e884f1846438c06180c10162004455e883b00762af46118b611ac20b9c0f780e30edd213e0088453072e308455e8c23107b14846b0471d957a0cb45018b930a960d6c38e483b983a1d64601445388a60e5c5df48258ac2114c0c8480788a645ea2e0cc81169d157e171814888a717042af84528de3442455d4453872e308c1cb8a03072e114c60e869d819a300a21ac9b9117e0ce40af89fb01d61b9421a4691926a32044ea45c1872e308a2cdc97919022d82229c3971846114c2afc1850a9200441cb8abd223a25e2229c39718460e5c39e854908a6205c78880110d060174113859b14063f4c2af459b902e0e5c02e8a0304aa223a2afcb9511b21a7454f4453907615a21cbc453072e13de1bb87c288a70e5c008851f0b36114c27b832d17620d5c7e485470d2113de008859b15d5114e2cd84f70abe0e5c008845300ba438c01d80b115d6024c3b782e71701166e2cd851f072e358400885c08b37147c1cb8d611ac6208c3b08c7d0abe13dc008845300ba00ec54c455f872e0044229805d0b362094378832d100e157a412c3970a3e3584378c3970a3e017422980110de2166e28f90e30162166c2af8383103a1db467d8aea8b37147c6b188230ec2358463e92390de60dd4095859a89ef4a7c1cbc39709ee114c3f2c1850f8513de1cb88250fca2684211c0930a3e447463b84f70f021f9c211862d18e11f9604985491ac6447440c87e5133618b48958982904b0e5c0088aeb00222b944a48d6310321df440b8f0b002210bc17c90c31595204e0a990e302561e6623f823f082d0e5e1cb8453030a2f941cb8453030a0044247cab10a3e15242b4881d0eda328a1cbc3970022147c39e8798872f004424785470a920e5a247c51f0ad220643be848f0c2e31dc4cf448f891e4a0201dc35121c6030c060812b0aba0dd40a983e704ca21840de89c509ea106c804803b0e06219414e465b8a8e15245e746198c32196a403c54713c2224c41e8822872f0e5c567479997ca204c9254397930e0e5c62446f195d615242b4882315d21e6455244538de2114c44646f1900e20643f2851f0de22094049862d21ba283a412c011100e270a378c6f1144e201e2b081910de20044403881d0eda328c40e876d159e02e406b4807902e017441288171e22152c7e988070a3e213a412c38b071a426a378c51f104a15840c8885f10323c5c39e80110de11fbe2a489c30fde28a242fc56110be0642448c3711fe9217e39e88191e2e0044448885e912f42048a448939766185c554489180ba205c788801d04aa3c442a58fd300220e2c84d8b9f0c2e2a82447c38b213520964f0854b1049223628f882491130b844f34825904a15a2441c35d145521ee17389d890db00040144867979a09bc5e248618e2a05441a8837104ca0ca40f890090a8207340e58a4b10ca06f44e286431b01217e63990df15d51bc651490df138506760ce82e90de11f863f08aa8909f2ec457c8b9c900f205c7888806909b320463b8a988fc32be455044538a9627820f0c2ed0029031633480c4824720fc63b8aec820305340f0910880bb048c58c8101024601743f08453184520ee2908c2088a721046bc856108a630040c291891075210629189788fc31f840918c228fc3017409181010a4235e43f0483b819627e405d838d1bad040602e81230bee04045038185024604040088c07158212bc4be4101824604023f0c73d180917760c28a288b4b06144e144e589aa2b4a091c4e50b4a00440918b4515261fac59444e58b4a048c008851f0a9215a440c8f171682437c548448f929219cc57441238b4a017409181850022123c2a389e1102e3c442ee87e0891f147c2fb89bb21ea2842091c0110b4a123c05d8122891f048c2a389e109ca20643be848e904b151c2a48a12900f3f4c5d647f589b227ca114ceaf0452375a30fc61f082506ce373810703651f2607f8107004516b626a8c2e8b4b017439e87c90ac2017439e84530022147c0c280ad0b4a15242b488190b5a1df43fa880192aa447c54845ad90321df440b8f0b0a3e) (ReplayFast.packedGroup 6 0x78421a41bf940225dc291854282e7004c2a4803b02e606fc2778521182613441658bc109a648c476385211b1600a45b142cb837e0b2c76341bf821615843a481bf059706140b941bf8076004c085817300160c1440b8f0b118620641658c21037e0e545c241bf9e2e1df40a98c1d0e1e025c1ca896908462c0c55582650b0a0d1c00081be859700ec009810b00160c1440b8f0b1186206478b877d059625945ca8b91107e1f2c215870f01022a7c31183d915ed0b2e009810b0076002c18288190efa205c78582cb12f6307c64084970e1e2d8c0f08b1a8597004c18288191e2e205c78582cb0e1e025c182881908320cfc1768265157a0054467894c85971df44bb86f119020d041658b5e82e7004c085803b02e6148491e8c1f1826046c4538665180905ce009810b02e60f2c2a18a01140a0c9c1ca89e8864f150c0098305102e3c2c38789c7140a206478b80971372230c4ef881d0eda15240f089d5066e0c6431185a7064d0f2e01d806d02e73b1c00987bb0a86280a085c013184605cc0f7848f0796004c01d806d09561c242b286e51a12499c00d810b1726047437d8e228acb2d841588b928957123c2b28013007601b42558d8b16c2170663e859b8f8e1fb44434565891e0f2c0b9803b002601b40f7873d177e15940f192670e391596501857516c1158e08f8b928abf046c355878916c2298c25e872489a72e54110c8c3023a08821e5c3cb02e7004c611848f02e6004c269855f060a208c3b08cbd14c5157e28f848e89a7004c01d84d30957004c25544d380da150c39e89e882e705cc269451f807601b2269c0131846123c009803b00da150c50184ab830a2efa247c03b0026123c4bc8c11184613443b282eb14c5123e009848f0a463b1c39e8968892f442455f448f80261eec247873d177d123e20c8bbf12f20c1440c88171e16308c461833f18420b2c5c944238b8225a220cc30510321df42cd43fb92fa150c49a43db938a05b2091c25306e60d340a981eb02450e5e491841a860b151464e42e5997a2a0a138c3590909099e007800d013e06f2102c03b01f907b61c5801483c7099408285df1a1106fe78b877d1c9d01fe1ed8380807307c4448402985ce49d2009c01300760ddc1d2888710461d8465e8a850076004c014803900fe358c4118761197a147c6b08a3080ff358c4118761197a147c1bb83a524721bec5288d6310461d8465e807f02e61c540a88585147105ce1bb87cc80ff358c4118761102e1e8c1bb851f24721bcc1ae85610bae0bec1c082d9032209948d0834906e632bc7d38121024e06fc434822b19d602c428a807e80734a7c00940298052004c6b188230ec231f428f838105d600e2014c0131ac6208c3b08c7d0a3e35840b98a991ac6208c3b08c7d00760ddc1d2851f24721bec5a4864b1ac6208c3b08c7d10321df48ae803b06ee0e9428f820503c6257c4ec802915e5078e6b188230ec231f40e041738026358c411876118fa05cc19885f882e7004c28f803b06ee0e94268835d0a920b942814039948a125c51e401380262f940098039091d048e01486850c8e18ec47a919281a7209c087402984a607ac1b9834d02a2349410e85bb013200a41948245018635fa01cc0130ac21d2c01c803b0026034c5ec8e4304ce048c1d240d38076004c01c8bd90ac2034c0f6864b00760d341d2812303d6094c36c412389a22c2c1fd8bca81a7004c3e64039a2f6004e069851f007600e403684d10a8a159440e876d0026328c5754013807600e428f8013024605cc0c2806d09a20c120b9c03b04e201b2091c013007600e4036851f0a8a13442b3881b097a078c5d8803b03c206141cb4013807600e403681230a3e15142688c7117021e3463987150025048e28f812302e609c40c284d10a3e0c164d892a714a909c60f0818514760abc4d84173824615142688567103612f40f181731761078e08e855e82e707840c2888a8247095c39e854509a2159c40c8f1718e62e0419b87230c4616ec009c01317624a9c088c1851455004e2a284d10ace205c788818514560e5c0b980b1002500e601d8111007226842118aea807300e409189951296151430b82708247078c39e812284e31cf44d141e38efa20646468c648223147c39484d10a8a159440e876d1342024406c40d381a60614088803b00da147c2a18d63103a1db465189c2822309c401d811100da358c40b8f0b118620743b687f11032147c2a1854903c627941828a0e83c71c5403681e3064f004c14cc0b101ad078e2a181e313a109c639e811084431bec2554111830a147c01d806d0a8613443f781850222012a0f1c70d144d044601d806d0a3e15242688567102e3c2c46185430222279c0f081eb06da095c40c8f17102e1fc41a1851f1452276419b87230c460f642d3821d0132004c01480b10dfa197c1388a0e8223147c03684d10441034e0f187bb01a60a64268873d0a3e15242b388170fe23c2c08888188533147c2a484d10ace205c78588c3223a2a94268851f0a92159c88e881905321df489b80eb1aee0d1454c8ad305da1b0a14cc7fd0efa134428f845901e6202c898841908f1078e3dd80d30076078c069899f0a92185c4a441e38a3e15242688567102e3c2c4618673223a0c9c55340d38f761524268851f0ac6205c78587f11032078c14c80d30223)) (q (ReplayFast.packedGroup 6 0x134a2b1c56317da175e0828f888553159439e86110ca102f60258561031e02f42a5865109e214742eb866b0cd20aa2335d189185d19462c782a50f0a0eda041c03b099648d404187f48c63159403c862d9456186e6bc8a0e8c2f148c38645f98bf230b2308c5210a3a17142fcc19518b1177e0ca8be48baf30a40ca8c528b8b148428e8c2c8acb2bcc03c83b10ac2063c2b2873d13a22d0429085c50e7a2d04290854b0bae2bfc13282ed0bbe205c4318471252e404459545df86d6408c5a145d78a420d822e2ca910e52150c5a145af8a4214745964565967a27445a184db819a2c921d8c0791c85020e29b83a908ba474c88883b10dbe19142c1407981062bcc03c80830216136c2d78565030a1ca42d7833f0ad620643fe8b4312aa05cc2918aff04ca0bb44678b41050608e436381a3165516be2688b348acb06142b588190efa25548918a9089b7061400889551522447c5924079810601e458544af8df62d221c4c6230711126688f8b688383113426f86fe81f725844a292b112b9020e04180790382126407d8b8116f61c34291895e81f712643948b8116aa1a0c268873d16fe03ec4af41c1810612bc0e08a9d12c6447c5b544af810601e424cc18516a235e45ab44498c0e347a1c4c4072409029e37391c7014d0d9e05883b4861319c43534101895e2baa07dc3670a46220486386f50dee19ac07d4083810601e408042938176327c2ed4101852604041848d7913050c260c2829383fa2f92116c669179d07f66bc8bca820306144d0408380f2020c08581011af207f439e8be483fb35e425781fd09a21ca457541fd8cfa148c1c188170fe21e8c6bc80bb095e14f438a854702a615840fe822d00220a0c27386dd063e11246f98407240e06048d4422d817612bc2a38ae715aa19a426d82fb05f208b20fecd790dca4774141862315ce066e33485ce8203042c0258523070620646bc84af0ac22bac3a38c7304ae193414940838106042a07dc5490a46159c40c877d22424554184408380f203ec041873d1795020e62384150ac20e242688729010615940f3833906ce152438986830a46448c04781010ef61e043be870103363c2c3d088190e6e32ec0fe85d50d6e19ac2d7874f106e18c424c91188acb2b3426a84d90b8a2b0a1c4c3670d06148c86391870cd619bc1c487290ac9102e3c787cf0f72102c73445658a92148c2b388191e2e1df40ac91210ac60cf439086b106110e262918367218e19bc33591870dea15243419121188a0c262a485230ace206478b90c70e26053419e867b0e420c241c440fb8a46311c2b280fb09aa134426c85df0dca02a48e98bea8acb148c62385610aca1a6426a84d109b2020c2eb85df8e1a30a22ebc5230e1a31040e38be88acb148c623856101f6135426884d90e52020c2b28acd0b8b071c55a40fb86ce148c863866701f515963868ad08abf004c5b1431786960c5a280c53d0dca477422e84271ee50c7e2808c4681f719c461f407980f203ec57943178dca42943a540fb80f20c5c07d8a91065a2c94085831f16850e562689274863f3c1493b8b3d0a3a19248ee8b2a862f01e45a08395168501e603c8b691af22e02111c5210a46258203cc0790abe03ee1bb929f01f633e408540fba53e042c93382670696029473180fb112a088c356831710d21a247c5919c80f3042c2af929f063e171403c87c70fda159428e8c2b1af2315a2e2cacb1af22baa2b2c3830b890c7e1a586e523ba3424852862301020c7c56584ed15c9158e56691231309157e94f855f0e5200441ac8fcb0ac648b462280bb0511157e1ac85610abe020c7e583590aca158e6c58d090102311431580bb0edd157e1bb85610076158c2908fa90f8e1fb41c1855f0b89158e2b18c728acb2ba46228c55065a151c28e8fc88ac735e42b08563010615941ac8d8b1f9616660b98bae8ac735e401d85630acb0a942cc8c448ac70ddc2b0855fa0723e24037451f934634ec4c344d39346448c57644ab89b215aa24cc6b50336152439c84710cde1b5a24bc6231f5910664e0841913ad123e32886e11a450a8e19582a306f90e8618683a0886b1b948e9442383e63d5a20cc1a7135505d60ba8f110f7e46ea1fdc2e71e6612121f0d07b05ad00fe1a8854121ca00fa1e7c31d04d201221e6c40906dd0f2e39391a6870b0e1430841998332066c24c436f8a9a43f2193c34707c10b6e19e8c0a841f083c1e642cb85b6098c1bd42a39e6209fa04ac52b0c5a025463b909d21b9083e1e7820e844307ac1b882a2841f17ac7c38248840b244c3fc90c5004506fe0df895b01ea25c20dfc0f101e62d6a085c10b0026308a0b9c4d10a920d8c37d822109de2202085c17302161f0a0b9c1bf030a00ec0098173182213442a4820509de148c1108964840b004c18288171e16230c5c941738f7606fc0b9810b030a004c4208013183a0dbc0a983450e2a0c1440b88191e161df4387841905da09946758205041e302455e88bf12f1083e00981e1163108168ee86e50c360a5c1078f9283df14e437290ae837f004c01d81bf1822004c268854903de13bc2b1822113bd07be2a183050f66277a0dfc173037e081419384d1002607bc0f1855f05950c9e2a182cb8026280a102c51f037f05cc0858013040a06fc42083fb0a860c1440b88191e161df43878691138e) (ReplayFast.packedGroup 6 0x1e1462241b989b22fda0d9c0070e7a004451441698ac200440c84007800e042a09ad08f231e17c426240e58ada19e200aca69150a03344d74007800e1584008818f03220cfc1c58743227e04143728cf50761001e008856103220e3413980bd01ca158400381c308fe07c4132836d067e4024008818f227e1d0c29e82ed002a474409a81690a3620a412440e5871a158400a80a90e120044099922d09ce09cc05e836d031e05a407281ae802b0e3400a80ff02d344fc40641358796474452581cf138903fe0088ce8802b15843a18273017a0db419f8015058e193c1e7838b234d00562b08743000e09cc05e836d067e004437186dd002a0994176818f038644e467e893d037a04b40cf4015871615843a186dd0dc61c9c13980bd06da00440c7913f01fe00540b48f4d026a01bc02c9191098a0c741fc8cfd087105a68518249039e24ea09ac5610e861b747a68455078e0ffc26240ff802240ba000c2651122000414b40a789fe4322028cfed23550046008810a809f07cc125402f9c72129c7724015a38a0c740f88cfd147d00462b0804f002a09cc05e801104aa00ba008c04f0022362c2b081930022099400a8273017a068419f838b01fd00be18b87468023013c00a8273017a0dd42b08011030a34241f3870b05ea026c061829503dd00462b08193009e14dc234801504e602f40d0801109360dd419f838b0e1249a43628051018605e44808107076606cc272802f00622152017c49b0ac213a4017869b026900be24d856109d209cc05e88f50e121abc32280a71ef210fc1eb8563004a00bc76b8edf094e38c2053c49b0e120fbc2fa40518e121b141c58273017a01bc0538050826b18142c140a780ae10fc8e290810fb9014612482450d1a23d40f880a7210d013e00a8273017a0dd42b0804f0182030c107825504661c2c0f78192809f0acc008849b245a09cc05e80150ac210d435186970d5a095489c913f0692126c27381a106ea089c09a81830e8e433c0b490a5194a0bfc57d886507ae06e417a82310542210c0278ded1dde3b94744844300a106e60b18cfd0fba075452e41358d2e1aa412a81a112460bd43a38709214a32943718865037245e409a91b3251510d613980bd0ac200541f3d139227e0d240d08375030a1d1c85286e30dba23d41258249063a24ec43081cf05ea27148e842b38ac2005413980bd041e09540c9420f8022083c24d922d0ac209a62738ea8841f139400a41efa27e2932072cf790bd60922030c15301c9005608585610e960e341c5806104e602f40c081530ac2001c0f78799002a0dd43a186e50a1900561c5801109361c242b08743245a139c13980bd00c2030c0f7833f0a8a0dd400a8185030215ac40b866b0fe2083c7bc81ae841f14f4058849b112e0c741598247080e12ca0f7c17900c102be77184a71c6501861c58061067e09cc05e83750ac200543a1838d03de477467a83ce80c30e2c008849b04e602f41ba8561002a01840c1874309fa10d413980bd06ea01840c18509071a09a4008849b245a158427387091de238e41f384a7041e3b92030c273017a0054134833f00c209940c28121015e15fc82083d108723fcc57d8e6080c309cc05e801109360e3400a833f06ea061403042698716004424d8273017a0dd42b0801504d2060c22a874309fa14241f3843584ca406c35990af039a40fa1f3c38d030a15843a18273017a005419f837507ce019c6b388a5063a47421f3c00d075a471418e83cb0afe3d82134c01104e602f41c6801509360cfc1ba818500c2099407fccb5112d018669080af063a0182008c3e704d203f401d801104e602f426f80c1018603fc037401184e602f41f382690022137c280818507d61cf412a8561086a18442758ea88c2309547548403018609542b1c38b0cdd1406134803b09cb113403744df84e602f41f38011067e09a412a83752316438c1c5863084d31eec13480a881ff137c7c4856301fd10d62b588190efa262c30842698096054c2ae8273017a0f9c394826909ca03040618501030a0fac21a838d1d5110d60a9855d04e602f41f3872909ca030406185010ac210d427545018e2a1f2428040ff81fe008a21ac4cb04e602f41f3872904d213940618185086a15ac40c877d07160e3420186510cdf10fc03544e5871a0e2c13980bd06ea462c094871510260cfc27242698e520f9c19f8273017a1c544098269071a0e2c1ba918b0c6304a4272d1c5063a225a134c56108aa10d41f387150e5218c419f818504e602f41f5881307160e3413443eb89ca0a9488f841084d3157413980bd0186158422a80c1208e0fac2b588190efa194444b83ed087e09a426291570cb90fae0b883eb07bf0f7c260466b90321df46158983117e2b2a328d25b0c2318444a14631899602c4144462d8eda035a308c61101e629ba308c94302be0ce451845eb848a3d547a985eb12750f9e13980bd0ac20e9401d83e70325158e22e8f8087cf0dd41f3913f120244e41da40bd817a159403c8562812f279404b89b28ac7158c31645998b3231ca2b1c4d106ca445c44e44d3902e15aa1d8c1b9053508ae416822a81fb1cf40054013882a004a05ec07901fa02f431842a9838e2faa05ec3b10aca01e405e8565055200ec39e80110a9645143c38f110efa205c2fb85210956158c0ca8bfb0bae))) (q (q (ReplayFast.packedGroup 6 0x2360fe8004810b00146bc82a5000a35e42a4803b00f202342e280850acd02363e180051af2042c2a4803b00f209cc0a9871506a242943639055011a01b439480b508e2159c5658bc509e60b2c1738b9706f60dcc87182611e3502d601d8079000a35e4046872910461d8463e81ce811b00a46154085902e208c7858761215631f44334005807601e408580050e3609bc042808d0e52002c05a80c50646071c3be8819095634ec5f740c58e36147c4c3881d017618b205ac1c31319023666a89a0810b00ec0c2803b00f2001419b8521011a02d4042806d038214840858bcf1a760a4c40c8145176d02d601d8079000a0cdc137852117aa1824617408d807601e400283370a421c6c05a8729018a1824621808d159d02d6002803b00f209bc05a83370a421c6c08585610a8a0c1407f8817179e12b45f080c50fe2456c18c80a5071102d65ea8c5306b2023456a8fcb0e51001601d8079000a061405a873d1346335439480e2816b00ec00280b5030a01e408b8729188e04044d04117821615842a28cd509a226744c3856b017619a440b91150b9e1fc4040862307fd038e576911f189102d601d8079000a061422d80b5070616b42b540b5903209cc3be80f6800b1f0c002808518e6042c01d83a500f222d4693856b103a208c3b6876104e212b406b4085807601e45f2859b04e100162b08193007601e4002808502fe08aa042c10b007601e41a88649214a0edc3638c570a3a03d4042832b0381021628e810b0cb62f3c23883cf052620640408bb70ffa11342c9402981ea1c1a002c03b00f200145f38c5905ce038a002c03b00f209cc0ea867d0a3a13540028729007e096c0148be118860cac30440298ad62074411876d0ec209c45598bcf045a066c69e81fb1ca1001607a810b08b21c1c26384d1000a14740148bd4800b13441828819103a206c411879f0ffa212425e876104e22f545f08ab301ea1c1c23c81e706661b1c36680b51a46188c04281ff0d0e09d43308663028e045c002422b97ce31641ac85ec8383182462340ff86b2118201dc0ff0076274207fc03b0c3603fa0a2cf17038103fe515803b99d203fc01d822b06d22d042908145164908ae01d8b42823f14845a0403b823e1ca40368c8b1e22205c3c38f17007603fc1b3822b032a12ac1578521051e4a5c6cc8bea855f322c788881704560654622422b98e634ec623411f87ce000407f8425023e2dfc29082ec823f322c212811f032a3c4440b84cf0f121d6c25e878b0f4a02dc1b2854b09a20abc08d84ef0a4212a4392822b15d11096157852118e508ae0f3822a87cf126c64580b71e22205c1b384550ac2042c212830307ce2fcc2748dec86cf03fc23b83670b5e1e1458e856504de2c9a1b3c0ff08ee35e41b385f90a420a942c7436799163c4440b836688ef11dc2b28b4504de2cba23bcc8b1e22205c1b38c591a7630ba233c5d5089d116e291851d131903fe07f845588aa274422d84550c35116e515845588aa2cf422d845509b5116e5a1845588aa35e48c48c3e88ab31c4645878b0eba02dc2a585f709e2456c62343678a9611c219dc983164a148c19d40d58102028404d836701a9112628e832b08e2140c40c83010f5607a21cbc26b072d09de13b8ae8886b1f643c140b5816a0a221ffd2050cd2116a1f3c44d17e615aa149c4d905250f3e69e87710bb506d681481b502d90f2e08d8dbc8767015409843b184a6184a19fc7130e2231ca18bc6c704fd0c2632b851884ff0ccc0d382e904fd0c1e186929285db00042a189d8857724e435589a0845b0c2411641ad8bbe2f2a082c1ad02090ae61b890fa8347149c0d1422197e2313a0aac15504410ace0a9879c8557159457842978a3a1dda14ac033021d083615d820c851f2b2c3c28aea84ef447c622427584ee09d4383426993ea27dc6a189f084670c1c2be417782ee33ca118c44d0dfd083e88d815e83df387c754849f1d4507b671e8ef1093e3ba20eacc2f165e2f542768c52839f2f2c5858c871561072e2c4844883872b5488f8c2e818b2f9c5e78be1018a2aca0dec93b08cd06ce80e8a0e82ef3c4c2fe4169872205b20a2c0b902ed016e02d8c78817b02f4518403982ae00e2082c28f1a5902f6891894280231484291899e800300442b08191000209cc0f680bc8003000408540ff8ac20ae2041c371039613d2003c1cd09e900060b480070366148407f800109a213640368083076e175c69340838022020c0a281051f121e145f541458f0a0a92041c7f5089a020a000c0ff227e06cc290800704e602f412a81450a96159c40b88191e2e06f4176909b05da09940a8833f15d64a5c3638001191e07c401180550b0d06f60d98145037a14849538bb0837b148495387851739051607f814504ca0bb415580111456001c13980bd04aa0514176826501fe44fc0a881b30a420cfc00885610a92159c40c8f1713864a5c3638001191e07c4011858713c618f434a8268828b004451580ff0a7e06cc290833f002215242b3881b097a279c1b18881028a03ac23b4145828a052a0d9c0070e7a03fc0d984d109aa06e403685d718a906ce00381b301fe06f413980bd0ad60bb412a873d102e426c63941bd8e7a06f462a81050b3201b47c481b91f12070c6638f1117ee205c25541c397661a945cf41bd8a3a135439e92a71766) (ReplayFast.packedGroup 6 0x23bc8ec84cb0ad502d601485c100fd02161ba8923039a210c0d482d6809700a403f854918fa1efc78590d70de61f143b6809702161924002800100960dd404280b509962fc4648844d01aa1ccc15340b5805202d403f4085805201fc63e87c70fda48b42b5404b80fe15240148c7d0f8e1fb4238804b142d01fe085809700520ddc2b08085020222d4693807f03210406085809706a24294363804b00520edc080807f8ad6042c04b808506a24294363800500520cac173853f1032208c3d5876106fa01fc18090e303d2030c075811e82030b9c50c8f0101ea1122042c029010a01b207fc55d075e0c42071c0c1227103169398d3a816715c4014409789ee00a203fc00100fd012e6868029809600a4002809704aa042c1cc853f000216940c28343036a03144d7404b800a042c04b802901661484025825507320d0c29f8001036a0a3c3c280c514d102ce01480b3012e1cf42ee40c587164aaa059c0970052012c1b4873d0a92361c62240978052012c2a4810b018a1c6c290826f066e025c26884d900da1ca40c280b301c615a440c8f170e421b1c8e98269136d038e3b592b1137902ce04b84d10e52042c03684d9018a0cdc290804b0a921e1407180b301fe2eb45f482dd04c6044207fc52125620d843f040b3809603142908785012e134439480b281c700a404b84d10e52042c03680c50a420d0c0258549000a038c0928f6481c714843c280b384de30a429087850a924ac40714097818a0cdc13785210052012c2a4810b000a159c33d88171032188c7858f170b021c8436886cb01fe050c0c28013012e040408b40138a92159c40b8f0b1e221c4c009814f06d2324c34591df21e224240cc80b3022a175430a840a828703fc002810b0052031419b804b0cf6188c2c085490a42159c40c8f17102e3c4415886ab030a025a07fc0c5066e012c002810b005219ec311858104de15242908567102e0d0c085800501fe0da4649854300da049461540ff8b4a4ac40c28a26818b00a40258185018a03fa088c145198d03fe2a48a27187e0da46c340c581fe00a408884d100da0614394804b0286136408580c50fea279c4e182dd04c606cc199887100d1031608580cd173a2b2c0628bea828b251c034414381fe0444014810b09a201b40c2872909b2132c0258005028a1fd451489c3141e0ea47c491d30cca03ac36389af05d209fc3d487af0f623c2c3b688490ef23d2406c868702861bcc0408623022644347b04145868603340928acb17d629a43d48f8923a603ac18b4117944e0d8c08b411180520614088804b144e0da408bcc93187d0446088856b102e3c2c014804b030a04042b588171e2203346638b9c822303fc2b081170e860014085804b00520d0c2b58817024a061408841259e163c4429f868b23be43c448480b10226197c37991390daa1fe408fc12502d1045e0148185009601b439a8a29009600a40c2806d0e6a04464d7856b103612f46c48421141903fe07f84d518a200a40c284d5009648d40668c2a81ff00a40c280fe820306cc4f340ff81fe012c50b8549052e26ba07fc04b06d2324c6158549052e29a2071c54915860a5c51640699f12380c8e940298f9a00a4002810b0f86012c0a885610e2a040c0c8837501c603fc03688b50aba3e7c20783b5018601a207fc2b11719038e00285610052042c3e18351214a33d436d88f503220dd465285b302060734071849b0f8600a408580ff06a242940008005073200fc3248561156204040409087193213a43568e4c8203362407fc10b09b2444c45a8bb481c701b438190e302561574060839705ad00a6014923301c6206c25e8bd1000218cc07a814a805315843a387c317a200140258549021619241a890a5005201b40718e4321c602c42ae812b103a1db440c87fd102e1fc491986c706e2158428e80f508fa11ec1cf84f908ae2f2c22383bd098213ac22680d50871038e919856a80531b1c0148bd08097012c5f281851456311c69d80b9193d012e0258be50e7a31ca025c04b0f8503168e98f8906660b741318cc70d8e484a025c04b018a01b40c28a2b000a042c046854b01c611745758c47066602e454282e901ae0a240d388a30ed2132c69383010f5609e474d40e38a96315c14b8a84818b0444268856b103612f440b8f11023647dc3928a6a811b0294239865507b101e60f583710d0a23d412981eb06e21a141d881cd10da18ec10e403b84a60c9a002c08d000a2c9401d8729100100ee01d8079000a023466a8954811b00ec0c28005007601e4062867f18fa1f043be832312aa0314046867f007601e463e87c70fda1524002811f0ad102360628549011a1f0c0858005007601e439483a5039e31f43e387ed08e22cac45a83f70ad503160028b42811b0314046803b00f217040e740c5811a1344085803b00f2398c075867f06560b9c1ae8486811b001401d8079161e02161738394800b00146bc8085018a1cf404680e309a2002c39484d902160fac4c182a91889038e046803b000a35e403c854913063354890872915950316002808d1af2260c30b8c3e811b00ec0c28085800a35e401d8079010a0cec5e540858f8600146bc810b007601e4042808d0996134426c806d018a2f2c1958c7d0f823c5c6228beb0a4208c2062c8b517d50236002803b00f2023405ad22f18f9)) (q (ReplayFast.packedGroup 6 0x455c426380022aba12dc00115bd09560008a42846b000451b4233800228ba118c00114b108b60008a78845700044ba42238002265a107c00114f507fe000894083fb000453041e9800230ea0f3c001173507560008bc6839f000453341c780022c820e1c001160d07060008b3a8373000463341b58002282a0d4c00116cd066e0008c3882ff0004512417380022f720b4c001183505760008c6c829f00045714143867232da044c089024a050c0ed8e2b093e3afa0a5c1df03ba391a0a4ce911cde076476941479996361424f8d6a828b138c24a41439cf2127c70b41259d9a076c73e40899cae383c72940798c46191c0448078823f23d408bc93b0495045638b87190b3d04460008c6a816702cc4f7410b8812422a080c00117b503fe0008aaf24562d4a07dc001083103de0008a9481eb000453b40e38c42242206ac15d145103160008a22817b0cac11940b580022ea2059c9e913d61fac4da40a3800227044ff87eb141501fe1ae82fc80430004010404b80020a1a014c551194d004e0008c3c8023000439d8bdc800b1504252812310220aca000c0010022004c24c800500222a62002c07f014602cc05a8029002201fc02580050e7a088c394855f0a8605cc32689db00d22d2a05ac0a300fe012c39e801101662e0a051c029002201fc02580050e7a088c39489630216150c0b9864d12662564034c5a70145012e00880b50a92012c05e8069223a2a5a034c0bd009601a40088cc5153102f60258069016601fa025c0b50a9201fc03485210e36004401480050ac203ec394810b110a15a40b98933103a25640a9876d009502d603f8069002200a44b18b7d198a2a74059c72909a20402034c011005200142b080130a4601fc03485490166157c88e85691536207439488850eda05cc4ed8b4b02a6012a059c0690a92004c00880b3223a2a62059c07f068a01a42a480130a46004401480050ac21ca4128810b01aa195426884af1e82159c44080810b8d01a60088b808097031414c85a280270044014895e8023012c00984cb0022148c034854902161344394800b01ee14dc22e827705b610ca034c011076e349c268810b0016071c6394011899600a420889a109a21524394810b12920ccc008899f09b24ac44b7899b089a260c37486fe809701fc009804b0e7a01a429180b50a92446c1914069805210444d084d10e52042c4c98949066613644b7896704c60b7408887a900d1012e03f83450e2a004c26580bd0a9202cc39480e3021614f407a80f719ea012a07bc02907d503d688e929881c702cc03f83450e2a004c2658029082214e40858cf51326012e22e804b02a604ac2ae851920761034381886a817b004c07180b5876e349c07a833509a2042c05a8547188d02d629180b51f1203ac10740b5a23a2b72059c4d10025025e2d98e5a802703dc2a480b501ee025c07f80bd0166152408a85210ace206419b8f170e42002c36586d1103612f440e876d0cf6001403f836d08d200a44b3801305ba052408990d501ad02ce07f80bd01ee045429085490ace205c785802901650456014899e817b18bc05e4101800a1ca412883410b3a22c205ec1010a42025c03f80e30a92159c40c8f1700520cdc33d8623102e3c4408a894902161c84363881b097a1df439780bd034e283401280eb12a201ba009c5490ace205c78880290576004c49c4115821600a400287290b4e028c15d4101805203fc4cf40c583d60d0404581cd0916169c06240ff81ee152407f807f016a00a439e810109a604461b185491e161ce44cd866513050406014896681ff03dc2a480b500fe1cf403f80f701fe042c014899b068a00a42b5881710323c2c3be87ab12920ccc4c190c30cca0c042e78623058e02f436382e921c103fe00280290ac2035408540f78c5e038a07accd50e51038e01489a081ab1c5432a80c5831e028e0a9837103d60d041ec8329014602741358901046a008a059c8c312cd025e04b8549016602d629184b10acd02ce2b5881b097a00a44c4802901ea28344a14097880200a407b407f805245ea025cce9005300a4000810b000a02cc1cc804b00fe025c54c883d16fd025e05a80b30052000408580c509a2136404b806c818b02cc085804b00fe0d7400283990052000454c922f237502d603f804b000a042c0598399005200045b68a990a3a358203fc07f030a00a40008b5481671f9403fc001005201fc4ec4097916a2d6203fc561244200a4000804b012e01fc014800116aa1cf45bf40978a421e145b4407f809600a400089d9005200045bd80cd16d1012e0148001170100a6085800500520b9c03f80b301c6025c2a4835d18fa1efc3e087c71e163c5c3f690d70de6012c290860f22ee0c1426586c700da476422e81290ff23efa025c029012e31f43e387ed0a921efc78590d70de6001408580b301c601fc02585c100da03fc0dc856a812f00a404b852105ce49cc1c18c46812f012c639407f8096001404b868300520cac173822700fe15241ae8c7d05aa1efc3e087c71e163c5c3f690d708e2175405a8521192a45dc69d86150b561b2c481844e816b00a4025807f0a9231f43e387ed08e2315203fc2e700fe09bc0628c2e80ff31242a38c5924e611c2025c005021600a403f854918fa1efc3e38f0b0fda435c379804b020602d403680b301c6) (ReplayFast.packedGroup 6 0x18400d803d0132081201ec02300a6018400d803d07a61c6c341800106e615040a9802110ee02ac9388183231601d40b18507007e348c24983f9105500fe1a8871b0d060004342829307a6170c03b8073007e073447a88b903ea025a03bd03f0b2e00fa039c71b0d06135c000403f8222096c0e08d5f0335006e01e83d30e361a0c000837306a2054c0108715024204ac491845f00e601dc03a803f06520b0c15a801b02fa120200dc71b0d060004691801b0c861a6c68a865d061a083a030c05300460f4c38d868300020dcc15387f9091a120c0208d2300361a343c185410e2a01840c0912d024901860a9851900f6060a029c02307a615040a98715002e014c153848d0906348c00d86370d1a104c28c818100ae092409240538e361a0c00091e302460492011c71b0d0600041b983510a82054c01090a500a6449482a80232446049c1538e6300c203243ed87b70d7a1a1416882d721d6392a064c64909ca495a030c12706e614248cb402380420d448528053224a1c6c341800106e61c54030850f0a12103c070903f01ce0a9c011882701ba09ac0c182d7047e0322073c0a10722248c08140e180a60184207871b0d0600041b9802121c604ac06480e110a60e42070c3510e361a0c0008715054e008c41382f707d5008e29d802280c319241a890a50a82054c010871500c215743b986bb0722475c377406180420d448529055224a1c6c3418001207e0d4485283730a82054c38a806101d2060c28c86bb073a038407382a71cc60ca416b823f1c9503a628380e90722040e0b1885681d319242a090cf087a113417f40538c921c6c34180010206014c491840f04c1014e08186490e361a0c000826900a60604130850f00f603243fc8023072e03a2134c6490e361a0c000837303061424130ca5300dd09561a483da82c314dc296833d0efa3c5c16d81610856143c24b4241812247c207dc35d090a1efc78582e706ee155c2ba890904820f72038c2e106ba0cc463a821700e21c7c19180fb05a9090608986f304820e92110c3cd0ef5079e0f382eb05d209fa0f3c23105ce09520e3c7e3215506d61ae8364809f104c30e804e835301bc7b5846b1cb90576033806f00b2101207dc6b10c2a1be43d3407f8d0601fa05ec0fb0172026e0e781a9034e09ba008c5571a9100160e382af017606d2000c2a907fe06e400280110a82000425282cb0d8e064408083810f8a1db4180809b02b9000608083010372000424287c50eda02d405e825b19f60a4a05ec001090a1f143b68351214a1b1c05e809b81d60a9c04080d080230ffc0c9400585520ffc0dc809b0602064c0c8864b1a461b1c00280eb1cc6004405a827b034a11d40924011854e02642a0837b032202c4147801105620e940b483750769001613982f10c96348c363830502ba05a412980051bfd05760008485017a0cac3df828907f63c2c13082b3079e079a04dc2a907fe064c0ae819103721ab4010830505e2026c087c04b0e123b2a04dc1b90162043c00d82a706a21c5429d81510442026c1da837507c1088601080ab24e201d4831832906ea049614983110221043e2ae80210d5a006c2a0810f0996049443f8220824b20442ae83510a821c5429d8319024a44448f982692026130a092c319091a05ac80984c0821f006c40880210aba0bc4182803f0d520d442a08715024a1bcc134810f211a14ec1f783190991043e648853b021d09a62ae815108ba122425f851909861fe40bd807d80fa0ca2092c2690db612247688e571e9a47cc8ab85ef10de0e8c76781251cfa3af41eb869284d3488c8f68ed124323b2a0b4c1d50176070a0aec19102ba008402583050e120bc474f415d8162064c2a0835102ba0dd48c58129237d05760c982cb062e008401f82ef23b605a407f80bb02ba0b7c0f3413f86ce04fc134427184e206144a441c7816e02e40e343ff83721cf415443f786e60b4c167817914bd0fae18e91d487cf094c7c143e19a3609621e7d0ab03810ef663890a917590e261c48a82876f163496040e3935a2a0453680e314fd0ebe122842304910e5613c82e901e90e2653786d3148d0cde1b883e084570cdc0c1413f8126023c115413b8276354c6fb813f1bfd0e0e6d68d9b027a367a1bec5cd0ba2174c743437b869a48421b3c0911f490d96196882106f90d8e5dd809112d50d863278844835b27b40d68b0a868b194c1d5902686670ccc52d434389ea135a14ec29d04ca0bd219dcd5d1d810ce673f81db02910cde185915e866b0bac1718b8c810f021c17582e317090cce17582e114a10c9e59286651685025e04b859e86470d7443e431988ba119408742ed86620d742a782eb042e01c416a871f05da43da15dc25b034e09e2155c0c5030a088a0adc0d91df2056a072cf9101c908d608d811d13c905a611a82bb25560aaa0aec53b004d004e0b4814f00261fac0ae4317846a02ec0e7431183361a040e0430d83fa073c3408234860b04041738301804209e217ec30d2361001e1b88703000d0bb630a86b10b56114a000c00123f10b2e00089268577000454742af80022732154c00118d10a960008c18853300044cc429780022ffa149c001182d0a3e0008b88851300045d5428780022ef213fc00116a509e60008b7684ef00045bc427580022b82138c001138109be0008ac684d3)))) (q (q (q (ReplayFast.packedGroup 6 0x61c29a91c91cc6156400980f903d60544124824507360c5418d850b0a3201642318f4d098903e60008187205d027e0008013030e023407c80010ab214ec037902f00ce138402c83df10de05c41e9809e81f3000429d806905e218cc0c3806700b215e4023c3a502661c2410c4013800214d4009804706f61e0a023c0db0027011c29d8001008e1cec03482f705a60d3438a815103d60dc434280f90026123c0dd8111039617a408741118002044407cc001008e1cec03482f705a603e4046815502a207ac1b8834d0d0a4a9422f806f101a09c402c824f042a348c2b7857b0af2399c437884a808f00041b8834d03d6011c952814b04a63fb4122414b80d21d120a4c579000104762bd8000822301a40c3906e818b02240ef81d91c31027e2bd815c808f05440f58371069a1a140348047013e03143a2404780d20bdc023834d014a044408e823d0292052c06d82d2829705440f58371069a1a14733414980020e6429a81510ab20c6489d83e3033e19e208ec1eb21823d02088c37103d6043a023c00100d20bdc0a881eb06e20d34342818720de031406d82d3059a0c840098047021f20341274047800201a41a6804719723d6c375810e808f000484480470b7e043e40a8e66818b0ec447a86471a4901a60c58000804341140d74001800201a4062400182de063c0c8838b00420e341ca80011d29017e02f8f9c8207298c542855514d10006081806f00021d0a081c73f0e7a06e40ac82ab0336033408840ff8c0e1a6c34781f502f903de7708db9027e3bca011c0230296052207ace4d0fa22af206ec3d10399030606e84fa81370d6c0ba407586b20472034c075071a01d40c2838b00420e540348d7a80fb03046c94075800a064a011c3391cb1006e03e80f4800b061c010801b000a01d40db8185030e008c0dc825f043a03fc07b809b1e0a053a011c01b030e06140114075800a061c00d8185014a01d421c87630c9a1d3203ac01b000a01bc73180a51eb60eb41d490131f5601d41cc864d0d12481c11540758036061c0c28754800b01bc0c38005003606143aa8187030a001403a874c8203043c0814075800a061412f8187003614fc1a890e700ea087200dc25b0202006c0374101830e0a4a00dc101030e06140b480050e8e061c0c281e705ee05a400d8e951e1e1a8c75b4101830e06140804169830a1d2a0a7c14f041e069c13b406980d2088a09fc41d03f62af2092c0bd1e09048e14e82f682134a1c78887bf070246ec1758a3081c30f547bc82ce80fb01f428c40d39d6e36c205ec32f065a2522051ca6315062a1451881b514b501ce070896c80d303c41804049881a1962009c1eb06e21614069400188a21134091838d000a0494009873d0d06000408480490531004e1b680210e3604241a081eb00d20124111400582460e340098073024606142288021072a0e3400280cb0716374a009c451089a048c01081850e7a004c05181e902fe0a942ff82748147028c2828369114602f405c8297040209ba084c021015a04fc0c7816f060204240fe81ff039e427479d4109860224840848f2b1b36189410241238d5a11440cd84510042113411681e702460fb40b481731d26110c34a8e9c82e7008417b41698042079c3af4123850e075409181690386035c3b387f1242e05ca091c0210d5a064417b8375046209fc17481511a2208cc1a6812303d64644194826b101908ce13f82310b22098a039c695055d01a615b8f4704460c04640819b0f0201cc3f380690c460904149422d88a2064a0e7c23303fa073c682822c855f06141b681eb0aee1a841ec428989024902138c3710c1904361448bba8087010c21c4077821a01da0f6c2711bd900be0f6802f0942127471b428f851e0abc25084a71bd10abe41a8dbe85530bd40308de0851f37ac6fa849f1b890a265e9896b06c60cf477d842e850b02940c6427b893e3aea13cc3750ab644f2138cde7093e3702135c031006a0bf2134c6c10e0900b60168a5084c300dc3c1425b830e008212bc05920f10876012857b00420e548328e4884330a1410c8ebd094e3b4210cc49f067508160788270839b12d41b041cb869e18fc65c40af815e3b620e0c3d70bf506be1eb83c0832f0f5c7fc40799f1a01e20c0c44d0395032629c80c88117022c525417d822a1afa08ec2e707e9043e0d7849f093a388a081ce1d035e128475340f58c3e146205bc0b70432269205bc0b7017228d2074c0a7219e10ec261840d10d5039e2f980651a9d03860798bd081bb0c9c333831e81931b6c68040bb98a203cc4cd40b596f60b9c5ef408b8a66008203ccf7920ba0912024c159031e1cf4180804903820aa48db877b1e16066c855811080d316ec3d6821c8093054c12b834106d605640f5808b00d218d40f5864700f2030402440698c9a01a204cc553017619c48d682fb07f9025e2668bd080f71cb4406818280ef1bb40cb83891c09008e0118746809701ec0258077030e470a03bc07b00de1134010839505e6043a025c1a10faa094c0f582f300161c2404b8077072a012c716811d016901de12981eb012e0dd42ad8076812f0dd43ab91cc80f715741ba80310f0601de7f6818280eb0aec07a4073816a0b7413c40438086087a030c3350665014e346824a807f1a6c21c403d80c6339200dc0230e361a0c00083d300a6) (ReplayFast.packedGroup 6 0xa240cf8023053618cc06a80b91b91033e16086a3019e216c12f822b24f2004a024c1170056070c0e6403380660eb40188209156e14ec7318049087100060378117071a062c0c98001101a05e402882090d4616d4062400186ea00040c18783075a075c1044197820201bc08b8003032e06141ba81ab02e600040c18783075a07640ebc439007e3834401822a8357040403781171fda20341d68051035600fc14c41ab822e01bc40683ad000607620cbc1490202045c0cb802b0356070c01f82970871070e354828504bd06ae1c68100832f040449083b3015e01bc08b8003080a0824013819704a22bec03580a8832f000c08080af12420ecc08b806f080a0824013819700ce0ea41d2825f00d63d6c659818d1cc606a417582e303ba27745c380cd171d06a613a8ec2832f094c1c68afb00d60e92057c10100de045c0018149070e02bc12f86a90d2e101410482f507562bec013880d00ce1e0c1b88843049e01140f9893b04fa172c1d2802500061a0c072c197046102be08b810102920e1c037800304a602bc0c283750356070c0c180010f0606a407241c3822e01bc4068fed02f208240e1838483570dd408b8253070e248403781ab101a3fb483682370412070c83f820483570dd408b818504a60e1c037818300021cb43c182bd01cb070c10483ad01ca08aa057c101070e37f4057806f022e06340098e63014a036c0e18213000e0bd2057c10112420ecc0a48387000602bc11d86031cce0812057c117070e0e9412981f900de10541af81df0056084417a82f7004a0dc413981ab0456075c05741df822e0e1c037840504120eac013859f045617d41b8870883bb0bac1718b8a8203077408080370006045c037802700ce20341fc83ab0492015447a81df04920eac47a8003098a0ebc1b88f4c83bf09241d2802f041e45aa0eec36d020200dc001806f004e019c40683f902fe01541d784c50335040608b806f000604040ecc1490809040608b802b0201045e0b8806e820307640728101049220c42f38371022d04067f681cd0a1e10342cf85e300de100c08780a91f6a04020ecc5b508723fb483c8057049201bc02a85b50396100c30381fd1052066e08080a881cb23d407240c5a0fe1312044c4c5074901ae044806b03be07747228dfb1c8101ae03580c503b23a3c24f8e8480d739b472f849f1c25000e0b5806f04ae0a4c1378003034e01ac2f983c90336197414cc38d052f339c32a874483370e2c0d387450e561c9c840812280d701bc12b81a7052609bc0018361091601ac673865d07161d12035cf79211e05c40cd818b1afa1d141c6806a84df17941f2826e8527095c037817105260f9401f429382d601bc12b8003034e49740d381710d4603ba0b3c14b0b3e15b431c860a82c747040b181670245084e0a5859f09164aba108c2130422069a0a3c839028d0176002829300ba12143df8f11052e281c679803a852f0a4c002805d090a1efc5018f11003a00ea149c17f177d0a1e08e8e9484ff2f940668bca84f30244658913684ef0334639410995d6023c4d0403b82fe061c4858c45188e2f2c1ae803b130631d453482eb197a0bb410b87c1186606ec61540fb97960d7463a890b14d2498417687c1037630ca01dc187188a05fc5e58331188e00145078833173a05441ae8809164a09dc61580fb16d205240b4803b14d232f408487bf1e5e0e9213bc17f1796311c0028a0f030e31144048b25066220cc5ce855702a20d7448586830a4a107c5b4803b14d22b2c1759183190a0c8c16a86cf0d92189c23342759c4e133408d8a17000a359a137cfff034d09ae23181bc8447087c3ba822284c7110c6f041c18d3e162a0cbc5a90382076c4178fdb1d060fcc0cb425b8c8a06f211ec35b110508d61978331133d08ce38485e90e0a1b0416642319dd63b9c24f8e3a845b06140c14119846a2e8408c8a1a835720143c981aa8457097c6a3825c8447034c55e42158756069a107c371075d081617b84f505e9080620b8f5a815f02bc100849d093e38d2100c3e91c5d07fe5ef8c1d22ca266a0dec59f11ea06f20fec1930a1e18741e184c081eb087c07a40f781ee39b205ec0bd233507ee6158acb1306333c5e541578296055c79f41f59272280c3148a0e83d316f47b841e78b6a0e12000c279000107569548000839f0e9c00040e781ce000207dc0fb000107367b78000839721cc00041c3868a00020a2c145000106ee1bc800083730ab400041b7902a00020dad2a50001069e813800083373ddc00041938ab200020c8c4dd0001063e27180008317138400041898a5e00020c3c73b000106162ad800082ff1d0400041758e7e00020b9c189000105c6225800082df15cc00041698ade00020aac5350001053e2998000829714c40004111a0ba3de412440e5800214c42f080e4821f0efc0004013800214d41a691bf00ae004a043c0010ab214d40a883a700be1462009c1490002004c034834d030e14d404391bf00b203e61778633008d021e000801301f20d3429a8559010e00cc18c84c101c701648df409f9f3a0922043c0010ab2004c07c809f00d20d340f58187254a398c0878253042241e410a805910de0e9c262851306aa08ec8c684c50de60004177857b010e2dec42380e2810f0bbc80b8641010e0bac17385b11491043e000834d254a)) (q (ReplayFast.packedGroup 6 0x13141ef86f306e200a452f83e7049e00940f28033085a280c514880f138500ce05980b919062f0c5f3880f156500a60108371000a37f4006811d0d2e09c4122831d004a03bc051400d800a008408e800d005201bc6fe8041031601ac0238033080a009c1d580de808f01bc0b58059078a41e432281a6808b143c1354041805200340028155004201bc4908dfd008205ac02c8391237e069c185830f00a50106037818b0e2e064c2318157000a047426080330c7a40ba014c021001a0474014868f124200ac4598391007d00a61d2800d000a24846fe83b3005200ec4d780b9079500a60108399001a00042c6859520e201bc08e81491b86009c077402580420b6480d8060801b05a40a4800c8033047417a806101a9003601080412272055408e86a30d2e015c21c800d04aa0bdc0ce816b01a9003602b800d0d4604740b58438801b00340108399000a0474351805708722bec0aa843b081a029c34b86a9030e01bc02a8027075213041d28025005200640dc818101f100660208021001a04740138a5f087201bc1d583a900aa011400c8399000a1a0c14a81651f420b64023823106fa0392023c03b008e296a014c055000a008437692370f6e06e4041828b0051015e002811d0d2e1aa40aa8041030e00841cc8151014241bc0ae8afb085241e402b806f075246e408e8163053603f202bc11d0d5202840b5815c808f10b44d74041800a37f2014c061008d008601081730052061c5428a3914b60104541402980ae00840a48187000a01bc04b8b0b17ca00a45df8099007500a602b8021023a05240c3800500de025c5f1833d036200a45e84097867e053408e8cbd05d608d43df87c10a523c2c3be915d014a0d640cc8097023a00ec8558c5702c231ca052cb19168206c459540979812308c6108c7b03760bb41d240578042061c002896d12aa267c4d08041838e00ea014c0f30a4e057c1dc877a8047062422e849080430e3c011817f031a00840c3806f0196047401480b7074a015c0c580a50c9a398c10a81a7008203a41544023823a032c0bf806f0042063402b80a50c9a069c0a48ded014e0c0c73180230ebe036c0b58097039e02a2010c021150a008401d813d00761a0451c413d9466269a02bc2591bad0086065811d00421a5c1c78dd6804305240bf806f00463ec40c680cb023a008440f8de11bda37c417a82f705420d248df804500ae016402a8dd11bce07b46e085d9035e04f43ef8dbb0f360a340e480250452076c3548dee804305240bf806f00463ec40c680cb00760e3c08e8de11be20bd417b86710cda0a841a491bf008a015c02c80551ba2379c0f680208053296c4d78a3915060cc40144181836a06e417b83a082f7311c4d0800502ee28aa0a5c409088903a60a58fe7087618f407487032219059e22c84cd08f1051e1b88f7d1efe01e418e87d2804300840e4412fa4f23fec1234119950a0bac5f241018626086a073cf7901ce130a07ec19d01ab00ec75d82631d91033e234846f08da36748398db6818b4b145d640af89763dfa036c5bf030a054c28c84270c31002e54c8b8116d21d645aa400380c20bd40234001829200040058f8b030a01b40c1837303a60c2c18a8173124201bc0028117000602bc0c3806b05ea10141d48ff321b63d6c42340af8016061403780011f1601b40c183730616045c4908173000a000c12e80af080a0ea47f982f5027502be05785b70b6a0b1c3a240af818a41fc06a406d822e01bc00187830f2e0eb40d381cd0a1e01b40c5810f080a178c0578ffe80db045c037800b00023e2c3c183ad0f2e073428a81a701b6015421f817b02e6000c3968149080a02bc0eb87450592195439581f7024633ac024c19d1d29008e17581ac80170524011800b019e24841d980011f16000c0368e670091033e07e83a480db01bc0018117001601ac1048027080a00040bf818d00da2bec12c80ee80db002c011806f00d605fc00181170412019c0228027030224841d980011f161a0c731835f0b3e172c1d28405075201b442e80e5004901b60368ec3025e08c2036c09705d606a2035c117005602ba005c02300de000408b8003019e052420282090752002c490802707660e74035818d0cfa05a4054838d07161ed40a3824d084d01ae036806904ba07ba005c02312420ecc00089cf019e01bc0018117029208240138f8b080a040412e838702ea002c147806b04021c22080cdd91b7a37541368119093e3d6c20b83a4819f033c03740d584ba066a067c0010046033c201843520fe000c7c580490151033e20180230b1216d410a907900aa02a43828fed0002000c024c38f051d008e08b8003004600ac024806f015e033c2da82150fe61e5c0e740cf818a41fc3cb907d039902be302860702cd012614f80238046062c0374023822e000c03784050412008c1d4838b00d20e346b387830275008e08b800100060824024802304ba09643c1864d014e073a011c0490006045c104818d0f06073c05380230c9a33e43a240238006045c104802700023e2c2028afb004501260018117080a08240008fed20de06340138e6315f60964011c38f04d9000608b80030296040403780af032e064c0c5838d000206340a88dfd0066009c033878310de13140e7850f0a22012420283ab019e10ec956906f014a097c01d818704b6) (ReplayFast.packedGroup 6 0x45c494340078696099438a80070b0a402401b808a807b062c0969158806b063c01a403b8e2a337a01cc103005100de0c380dc806b05c40d840338006079a018c32b00e900b60018138805710140374029800629f2013c03b187d0096001825e804306440ea401f8006097200dc2e7054500663328e0a801f053c38a845d00da06da006c7510b41000e0bf8003031a06140a9800d00de008408e81490032094c007910b0c9a010c0d087910cee16ec025809d02ba248c1d58431008a009a007c01902de052401081eb04a60dd40c2815300061fdc4528029087e019c03c8f8d043e04040079105243a18ea00cc14900420dd40c28187001a01bc001811d0032007c056801b05ea0184396807b006e08b46e180b10a2e034c012401b803e00ec00c816f029200841ba81870006009c0bc8127024200a41ea8f7919ca3df4127807d07ee006c2ca8085061e0b6417b839d020a041c09186c71dee00ac1c08bbf17c6042c558402b9dee2cc2013c02106ea00aa00fc019029200841ba801f004e00ae11680c300523de47bf8342804f05240108179024e00a47bc802680530034037811d0501009e0938375023a0f546728f7d049201f404286a3006246aa00fc72d004201bc384806105ea0e941ba800d044e1a0c1168219211e41742e58595000200b47168e811daa013430081c4803305240108375030a061c006806f0006047449091c300461d4c00c82f500c2007c5fa8027045a106c09a820900a20f1434686a31b2a19743ee8076804f0524006806f004204740bc8783041200dc84781a70d1a1a8c124401f80de006403082f50006470c0b78149001a008408e801f02f204a43c1843f041200dc84784b900361a3434b822280370dd40c28153049e297c18783250035007e03082f5000624840c280230ea6470c010800d023a106c09a8037006a009c069884714c500660018921030a05240118753238605bc0a98187001a01bc010811d21c604ac061880d087e082401b83c5003e00641f5802700521bb4669823704861aba014c00d0006008408e84b50b920a6c08a81bd033a0d4c886807701a60b140df8dce804f1a8c09d401f901a00dc08e843700a2011c88681e90969006609581850292008c00c800312421d4c8e18ef70705006616c90e3101a00dc01080c3087e02c400181850292008c8e18187001a047411b86a31dee006400f80cf1b65009655e897920b2308200fc7d101ee36946d381db14c50066068876d0f8a0e04086400d80de0fc4001818d00de181c3028115004204740a9800d0d521a6c00c82f505ee161483b8fed043a203401580511d5a36ac09f8ea08033052434d86a9004200340618003023a007c7f6802b087e420407a821f0032050477b8d9a803f0084006869b0d52047400f8fed0085007e03786070c0a1a6c3478021001a007c11f90370b3e35340bc815306ea1a14183811d0d723bf40c3800320ee0d4c6b3829a803f1a3c354800d00420dd40c2806f0c0e18141d8824720ee24ec00f817907d60f7c38482190749007e010819d00c21f5c09740198d520a1a006c02106ea08b408e8797005601543c180db007e10fc00786a9009e01bc303860500420dd408f822d030a054c08e816f0d1e1a6c35d8249049648fc235819d0445000e0378003001a0bdc1a4801782aa038a006c021002e094c001800d000a055401d811d0032007c1e386a3237e04dc0b58349033a034c02e8abd13aa05dc5a7401f80420dc47bc801f23de00f452f80e0803f3de401083710686406c2f782688033000c8478017003200140aa80211bfa01648df830f1a89006600181550616038a00bc01900c2005c1434019804205540018019002e0034002815106e2007c0c980250972009c189851900be013c0078066804f00640aa91be804b0094010801706e2047481a8048804b00940018021002e006400f83c502aa0dc4006815107aa12dc0148033015e013c00780268067055418991be8053062c0c9800502aa0544010811d1bc6031c7ce8087048603fc08a86af0b7e0572012c0210006005c00c801f03160dc4002802507aa12dc80d831d0642021c12240258042000c00b8019003e064c1b8800d02aa0544167834305720c8425c83091a15007e7bc8f7f19ca0ae200cc0170006008403183c900ca0f1c088801906e208cc1a14017800600340a8802105ea0bdc1b8834904ca402400f801700c60f241e38083082600a200fc2f505ee0d240108155023a007c12a8d1d0071007e0108005001a000c17a82f70692007c0c58371200600940f88039048a144415e82bf01cd009600280030042003417a82f70692007c42c80310155007e1b8814702aa47bc3ec813120320af4122801f02da07ac0554019874a001417a806102661a7c70d4003829200146fe802502aa0084001837100321aa4347824b11660c3c8df4019800a00940018921076637f40068021023a0824202802700ce005c00c86750cee1a5c2098337005305a40aa8151076e05f200cc00512420ecc6fe800d004222cc00c884314be094c1b883b7059a04dc1dd8d0905ed009608e818b0052009420240298316064c002815502a2008435486050c0e1a6c3478115008a1464260810f00b6082c04f4025800a062c0c38193001a00ec0108dfd0b72008c01b83bb20b6009c03387830b12))) (q (q (ReplayFast.packedGroup 6 0x1bc01a8be28023001c0b9800300162efc00083a5000a25b40398bd11e4a068c2638be28017001c0b98001074a0014001896d029a2f2c027852b0c522f8c5f2800b00221dec3f48f3b048211045aa40118cca1c4c204854d1e161fc43de8f490946052a005c00702e6000c002896d17962f94389852b00020e940a6807317a2088489b4001800e05cc001800512da002c039800104f22efa000c06f02e2002c003817300062f2c0278be5000a01cc52d800100ba359c00c400f97c60036064800114b5002e037818b004500262968711029a03cc1b784070016059a001c007000a05cc001802713060cbc0068009008e2b2c0478b3316d2311c1ae919b03f61f04372877d028601bc07583a9028900260068007000a000c4c1832f00120dfc3e0877d045e30ac0078c4505061b6c0008a68801f000c6238007000a260c197800906fe1f043be822f185605cc07d400980060022006c007000600144c18c0322ca00261ae8c468007001c0028173001a002402d835d00060044033400380b6003c02a835d000e0cbc002804b017a023c63f87bf0f822ccc2938f0b0f3e0134028916d23ba1b943118003040601940f2803a80230024006805b001e01542a9835d000e0cbc0b9865505060d3c363801100c6013416a80f10f2a006c0308081034a0e4a008c715000e00140b981530472014402082170b0a01a2007c55306ba014c003800502e6054c2968c7b00e2071c63f804d00b2015c025834706e607ac69c80290002019a005c39f0395002600381730086001c0b98005001200341978f05001e0114599800b002603ac0798c570dca0524008849480270cbc0ad400f801200341978f050caa04740078b8105ce2ccc294808118ae10e4008c3a900dd003e14186dd00022a12004c00d065e3c140038c2322ca18a404a800901220d5c6398aeb16862ccc5d881eb00762e02006c007000a00341758942801b001c002804907021efc78581d11341001e00a8377031a003400e801500ea001c5078a2b1e0a07443ac82fb10f2270c3d2808d21f22742003c075001a0074003801123120334007808d1649004600a835b0021001e00a835b000e00468be8c46800f044c0a4807502a2003400a801d06ee46240668b25011a004408d8acb173a0e942fe807f06e21efc02f845d000e0bda007c01d002a155c066809b1595003600a800d001e004c5c980ed0172300a009c01d001e00340098bb10aaa2e72009c00f002a03b400880b9188d003e00a801d001a279c77a87bf1e1606cc515400d802a00740068a03001e28a411e85b0801f003450180171272004c0a880150e2a08f4515800f138616144e88681141d005e00a823d22c9003600a835b002e00742d8801306ee0634006801f0f7e0b9200fc0151e2233cc6224017803a1a746114013802a007c0098b610656493c3df8f1119e6300a009c015003e0d6c00e9165002626842aa89828027005c00f8015002600845c08b430062311a010c01d23121554592401f802a00744ec832b14563c145074017802a005c50189c3047a003a00bc015002e2af40bb8c02802f00541ad800f15d600541ad800f003a1554565400f802a46ec0498b30801b00541bb800f074a1c54006815900420e043df8f11003e0a1c00b8113004a477c01f817b15d5005e0178017052204dc153401786a2348c0a4811d005a005c015402f84ce00bc6918149023a00cc0ae402f84ca0d440a882910dc60a9c106850b007a01ba012c01d004a02fc5a1402580c2229a010c01505d600e2007c715002a00741bb811b006e1544175809b023228c48c4803f14710036130811d0292005400e8377001e00bc1ad917d00d6300c661816b001a00941e980210e1100361bb85b11c3e18ac0068e2680d700541bb8043002a003c08e83770e2a007c70f402f823a00541bb8cc31c3e0034713888905ce01d44ec81e307a5003e08e8149002a00741bb816b00d601b401783a503de01d438a83d3001a078c43d800e80eb00541bb804280db280c4f381c106ae07542d883d3145101ae0a4811b074a00be0ea83d3008500960178088803f007c01f8024801f389c13d8ec28007000c007400d80060032011c169004501a600180c480cf000c0ff406580060ef2031c0030169018600180c080bf05a4545405d80063d5202dc00318e101660018bac80af000c59e4055800631ba029c003125101460018c50809f000c5ef404d80062dea025c00315c90126001899a8087000c3a2401d80060054513802719e63c443df8cbd0051005600180150092289c021899b004e31c400e817518dd01260c68043800600540348bde802b005403489ed002a01a413f4015831a010c49c8015138633140ba8a28802b05d40018043141e28ac332801501960e3c3984015808628ac51481f50682283c49c82511e9e21d480e8f4913ce1bcc0f089d923fe03c450b91410d8e396c00080148087012402180cd0172268402681750095013600180cb01821cc2025cc73068209447a7876901ad010e0248983188e4624592817523ca010a024c04902ea011a024c0cd13422bac66281750085011e6228983198a2b2a01fc151007d0076001801d032a1e1c59e877d23ca33245724045811e042456581251561010e6228277145101060018c510176266c5ef9169167900fe2c28012806f) (ReplayFast.packedGroup 2 0x23c06c400d800e05cc0018bcb000a25b4027800d1e1600445e8820705f2430c5f24011800e05cc001800b177e00144b6800f829201bc1d48035001d003600381730006002c5df800512da1fec008852d0a4e2f8c5e8814900de0ea40064011800e05cc001800b177e00144b6910919022ac45aa80110472)) (q (ReplayFast.packedGroup 1 0xc5e5800100162efc08b800d0efe1ffc3bd83a5000a25b407981a300221b1c1418be3044a188c0044011800e000c0b9800d000a25b43c0876d1562) (ReplayFast.packedGroup 0 0xe00140b9800312da002c5df8001001e2f42000c00702e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28304 : (runProg 6 (evenMask 217) (s28304,get4 s28304 0) p28304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h8 h12 h24 h40 h60 h64 h68 h72 h76 h80 h84 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28304 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1118 u24 24),Z5281,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u68 Z1863 68),(R Z5792 u103 103),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2653 u60 60),(R Z7231 u24 24),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z247,(R Z4126 u84 84),Z247,Z247⟩,⟨Z1336,(R (R Z5414 u84 84) u127 127),Z1336,Z1336⟩,⟨Z2170,Z6118,Z2170,Z2170⟩,⟨(R (R Z2839 u103 103) u127 127),Z7586,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z502,(R Z4620 u127 127),Z502,Z502⟩,⟨(R u29 Z1473 29),(R Z5531 u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),Z6422,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3041⟩,⟨⟨(R u80 Z759 80),(R Z5168 u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z5651 u60 60) u124 124) u127 127),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2497 49),(R Z6620 u40 40),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1145,(R Z5302 u127 127),Z1145,Z1145⟩,⟨(R Z1946 u40 40),(R (R Z5814 u60 60) u124 124),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2731,(R Z7336 u24 24),Z2731,Z2731⟩⟩,⟨⟨Z291,Z4227,Z291,Z291⟩,⟨Z1360,(R Z5446 u103 103),Z1360,Z1360⟩,⟨Z2199,(R Z6204 u40 40),Z2199,Z2199⟩,⟨(R u128 Z2880 128),(R (R Z7644 u24 24) u40 40),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z550,(R (R Z4700 u60 60) u124 124),Z550,Z550⟩,⟨(R u93 Z1495 93),(R Z5561 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),(R Z6468 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5191 u60 60) u124 124) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1733,Z5694,Z1733,Z1733⟩,⟨Z2522,(R Z6947 u24 24),Z2522,Z2522⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1187,(R Z5346 u84 84),Z1187,Z1187⟩,⟨Z1989,(R Z5833 u103 103),Z1989,Z1989⟩,⟨Z2770,Z7492,Z2770,Z2770⟩⟩,⟨⟨Z340,Z4334,Z340,Z340⟩,⟨Z1396,(R Z5480 u127 127),Z1396,Z1396⟩,⟨Z2237,Z6260,Z2237,Z2237⟩,⟨(R u113 Z2934 113),Z7703,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z581 12),(R Z5083 u84 84),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1528 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2365 109),Z6514,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u128 Z3310 128)⟩,⟨⟨Z941,Z5217,Z941,Z941⟩,⟨Z1789,Z5723,Z1789,Z1789⟩,⟨(R u113 Z2555 113),(R Z7060 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,(R Z5385 u84 84),Z1254,Z1254⟩,⟨(R u109 Z2116 109),(R Z5859 u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2791,(R Z7539 u40 40),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z441 65),(R Z4523 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1419 12),Z5501,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2273,Z6366,Z2273,Z2273⟩,⟨Z2989,Z7748,Z2989,Z2989⟩⟩,⟨⟨(R Z695 u16 16),Z5125,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5622 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,Z6564,Z2435,Z2435⟩,Z3339⟩,⟨⟨(R (R Z1010 u4 4) u24 24),Z5252,(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,⟨(R (R Z1841 u4 4) u40 40),(R Z5749 u127 127),(R (R Z1841 u4 4) u40 40),(R (R Z1841 u4 4) u40 40)⟩,⟨(R u113 Z2602 113),(R Z7120 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3725,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1124,(R Z5286 u103 103),Z1124,Z1124⟩,⟨(R u45 Z1873 45),(R (R Z5799 u60 60) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2675 u124 124),Z7258,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z255,(R Z4159 u103 103),Z255,Z255⟩,⟨Z1343,(R Z5423 u103 103),Z1343,Z1343⟩,⟨Z2178,(R Z6140 u40 40),Z2178,Z2178⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z7605 u40 40),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4628 u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1483 29),Z5538,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),Z6434,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R u80 Z813 80),(R (R Z5175 u60 60) u124 124),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u128 Z1650 128),Z5658,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2506 113),Z6636,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3769,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,(R (R Z5310 u60 60) u124 124),Z1167,Z1167⟩,⟨Z1957,(R Z5819 u103 103),Z1957,Z1957⟩,⟨Z2748,Z7346,Z2748,Z2748⟩⟩,⟨⟨(R Z295 u72 72),Z4239,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1370,(R Z5453 u127 127),Z1370,Z1370⟩,⟨Z2211,Z6212,Z2211,Z2211⟩,⟨(R u128 Z2884 128),(R (R Z7660 u24 24) u40 40),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z556,(R (R Z4709 u60 60) u124 124),Z556,Z556⟩,⟨(R u93 Z1499 93),(R (R Z5565 u103 103) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),(R Z6478 u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3198 128)⟩,⟨⟨Z907,(R (R Z5200 u84 84) u103 103),Z907,Z907⟩,⟨Z1749,(R (R Z5699 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u49 Z2526 49),(R Z6971 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1197,(R Z5350 u84 84),Z1197,Z1197⟩,⟨(R Z2001 u40 40),(R (R Z5837 u103 103) u127 127),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2774,(R Z7501 u24 24),Z2774,Z2774⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4435,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1404,(R Z5484 u103 103),Z1404,Z1404⟩,⟨Z2241,Z6270,Z2241,Z2241⟩,⟨Z2952,(R Z7708 u40 40),Z2952,Z2952⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R Z5099 u60 60) u124 124),(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5595 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2385 45),Z6528,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨Z962,(R Z5227 u103 103),Z962,Z962⟩,⟨Z1801,(R Z5728 u103 103),Z1801,Z1801⟩,⟨Z2574,Z7084,Z2574,Z2574⟩,Z3619⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u76 76),Z3876,(R (R (R u68 Z189 68) u72 72) u76 76),(R (R (R u68 Z189 68) u72 72) u76 76)⟩,⟨(R u93 Z1287 93),(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,(R (R Z5866 u60 60) u124 124),Z2136,Z2136⟩,⟨Z2797,(R Z7543 u40 40),Z2797,Z2797⟩⟩,⟨⟨Z455,Z4547,Z455,Z455⟩,⟨(R u12 Z1427 12),(R (R Z5506 u60 60) u124 124),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6372 u40 40),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2993 u124 124),(R Z7774 u40 40),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 Z712 80),Z5139,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1569 29),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6576,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3393⟩,⟨⟨(R u29 Z1050 29),Z5259,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1849,(R Z5764 u103 103),Z1849,Z1849⟩,⟨(R u113 Z2612 113),Z7138,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1133,(R Z5290 u103 103),Z1133,Z1133⟩,⟨(R u109 Z1917 109),(R (R Z5804 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7312 u40 40),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u8 Z262 8),(R (R Z4179 u60 60) u124 124),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1349,(R (R Z5428 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2184,Z6172,Z2184,Z2184⟩,⟨Z2872,Z7620,Z2872,Z2872⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4647 u103 103) u127 127),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1487 93),(R Z5543 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),(R Z6452 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z5179,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5676,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z6648,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3794,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1175,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1175,Z1175⟩,⟨Z1968,(R Z5824 u103 103),Z1968,Z1968⟩,⟨Z2755,(R Z7354 u40 40),Z2755,Z2755⟩⟩,⟨⟨Z300,(R Z4254 u84 84),Z300,Z300⟩,⟨Z1383,(R (R Z5461 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2223,Z6242,Z2223,Z2223⟩,⟨(R u49 Z2895 49),(R Z7668 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4731 u127 127),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1504 29),Z5572,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),Z6496,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3228⟩,⟨⟨Z928,(R (R Z5207 u84 84) u127 127),Z928,Z928⟩,⟨Z1755,(R (R (R Z5706 u60 60) u124 124) u127 127),Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R Z6984 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1229,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1229,Z1229⟩,⟨Z2073,(R (R Z5847 u60 60) u124 124),Z2073,Z2073⟩,⟨Z2778,(R Z7508 u24 24),Z2778,Z2778⟩⟩,⟨⟨(R (R (R u8 (R Z374 u4 4) 8) u16 16) u24 24),Z4451,(R (R (R u8 (R Z374 u4 4) 8) u16 16) u24 24),(R (R (R u8 (R Z374 u4 4) 8) u16 16) u24 24)⟩,⟨Z1409,Z5490,Z1409,Z1409⟩,⟨(R u12 Z2249 12),Z6280,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2964,Z7716,Z2964,Z2964⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5108,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1536 93),(R Z5600 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2395 45),(R Z6537 u40 40),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3319⟩,⟨⟨Z982,(R (R Z5232 u60 60) u124 124),Z982,Z982⟩,⟨(R Z1814 u103 103),(R (R Z5735 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2578 49),(R Z7099 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1304,(R Z5401 u84 84),Z1304,Z1304⟩,⟨Z2152,(R (R (R Z5870 u60 60) u124 124) u127 127),Z2152,Z2152⟩,⟨Z2807,(R Z7567 u24 24),Z2807,Z2807⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4579 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5516,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2299 45),Z6386,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2998 u124 124),(R Z7801 u40 40),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z745 u16 16),Z5158,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1590 93),Z5639,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2474 80),Z6588,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3399⟩,⟨⟨(R u93 Z1082 93),Z5273,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u68 Z1854 68),(R (R Z5771 u60 60) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2616 113),(R Z7148 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,(R Z5297 u127 127),Z1140,Z1140⟩,⟨Z1931,Z5809,Z1931,Z1931⟩,⟨(R u113 Z2713 113),Z7326,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z281,Z4203,Z281,Z281⟩,⟨Z1356,(R (R Z5440 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2188,Z6190,Z2188,Z2188⟩,⟨Z2876,(R Z7637 u24 24),Z2876,Z2876⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4664 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1491 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),(R Z6460 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5185,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5681 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z6692,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1181,(R (R (R Z5337 u60 60) u84 84) u124 124),Z1181,Z1181⟩,⟨Z1973,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1973,Z1973⟩,⟨Z2763,(R Z7370 u40 40),Z2763,Z2763⟩⟩,⟨⟨(R u8 Z309 8),Z4314,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1392,Z5476,Z1392,Z1392⟩,⟨Z2230,Z6250,Z2230,Z2230⟩,⟨(R u113 Z2921 113),Z7690,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z564,(R (R Z5070 u60 60) u124 124),Z564,Z564⟩,⟨(R u29 Z1508 29),(R Z5576 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2361 109),Z6506,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z932 u84 84),Z5213,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1762,(R Z5717 u103 103),Z1762,Z1762⟩,⟨(R u113 Z2551 113),Z7016,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3856,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5368 u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u45 Z2084 45),(R Z5852 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2782,Z7519,Z2782,Z2782⟩⟩,⟨⟨(R (R (R (R u8 (R Z379 u4 4) 8) u16 16) u24 24) u40 40),Z4477,(R (R (R (R u8 (R Z379 u4 4) 8) u16 16) u24 24) u40 40),(R (R (R (R u8 (R Z379 u4 4) 8) u16 16) u24 24) u40 40)⟩,⟨Z1413,(R (R Z5496 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u12 Z2260 12),Z6352,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2972 u60 60),Z7734,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z671,Z5115,Z671,Z671⟩,⟨(R u29 Z1555 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),Z6544,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3331⟩,⟨⟨Z991,(R (R Z5244 u60 60) u124 124),Z991,Z991⟩,⟨Z1821,(R Z5742 u127 127),Z1821,Z1821⟩,⟨(R u49 Z2588 49),(R Z7111 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3884,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1328,(R Z5410 u84 84),Z1328,Z1328⟩,⟨Z2158,(R Z6056 u24 24),Z2158,Z2158⟩,⟨(R (R Z2834 u103 103) u127 127),Z7579,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z484,Z4599,Z484,Z484⟩,⟨(R u29 Z1468 29),(R Z5524 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2306 45),Z6412,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3017⟩,⟨⟨(R u80 Z755 80),(R (R Z5162 u60 60) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5646 u127 127),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z6608 u40 40),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3437⟩,⟨⟨Z1095,(R Z5277 u103 103),Z1095,Z1095⟩,⟨(R u68 Z1859 68),(R (R (R Z5787 u60 60) u124 124) u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2647,Z7204,Z2647,Z2647⟩,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1119 u24 24),(R (R Z5282 u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u68 Z1864 68),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2654 u60 60),Z7242,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u8 Z249 8),Z4147,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1337,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1337,Z1337⟩,⟨Z2171,(R Z6122 u24 24),Z2171,Z2171⟩,⟨Z2840,(R Z7597 u40 40),Z2840,Z2840⟩⟩,⟨⟨Z503,(R Z4621 u103 103),Z503,Z503⟩,⟨(R u29 Z1474 29),Z5533,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),Z6424,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3045⟩,⟨⟨Z776,(R (R (R Z5169 u60 60) u103 103) u124 124),Z776,Z776⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5652 u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2502 49),(R Z6624 u40 40),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,(R (R Z5304 u60 60) u124 124),Z1146,Z1146⟩,⟨(R Z1948 u40 40),(R (R (R Z5815 u60 60) u124 124) u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2734,(R Z7341 u24 24),Z2734,Z2734⟩⟩,⟨⟨Z292,Z4232,Z292,Z292⟩,⟨Z1362,Z5448,Z1362,Z1362⟩,⟨Z2203,Z6206,Z2203,Z2203⟩,⟨(R u128 Z2881 128),(R (R Z7652 u24 24) u40 40),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z551,(R Z4706 u127 127),Z551,Z551⟩,⟨(R u93 Z1496 93),(R Z5562 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),(R Z6470 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5192 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1734,(R (R Z5695 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u49 Z2523 49),(R Z6951 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R Z5347 u84 84),Z1193,Z1193⟩,⟨Z1996,(R (R Z5834 u103 103) u127 127),Z1996,Z1996⟩,⟨Z2771,(R Z7493 u40 40),Z2771,Z2771⟩⟩,⟨⟨Z343,Z4336,Z343,Z343⟩,⟨Z1400,(R Z5481 u103 103),Z1400,Z1400⟩,⟨Z2238,(R Z6264 u40 40),Z2238,Z2238⟩,⟨(R u113 Z2939 113),(R Z7705 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R (R Z5085 u60 60) u84 84) u124 124),(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u93 Z1529 93),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2381,Z6516,Z2381,Z2381⟩,(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨Z958,(R (R Z5219 u60 60) u124 124),Z958,Z958⟩,⟨Z1791,(R Z5724 u127 127),Z1791,Z1791⟩,⟨(R u113 Z2556 113),Z7061,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),(R (R Z5860 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2794,(R Z7540 u40 40),Z2794,Z2794⟩⟩,⟨⟨(R u65 Z446 65),Z4527,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1421 12),(R Z5502 u127 127),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2279,(R Z6369 u40 40),Z2279,Z2279⟩,⟨Z2990,Z7752,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z708 80),(R Z5126 u127 127),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1566 29),Z5623,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6572 u40 40),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3341⟩,⟨⟨(R (R Z1014 u4 4) u24 24),Z5253,(R (R Z1014 u4 4) u24 24),(R (R Z1014 u4 4) u24 24)⟩,⟨Z1846,(R (R Z5750 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2603 113),Z7122,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1125,(R Z5287 u103 103),Z1125,Z1125⟩,⟨Z1894,Z5800,Z1894,Z1894⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7268 u40 40),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u8 Z258 8),Z4163,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1345,Z5424,Z1345,Z1345⟩,⟨Z2179,Z6142,Z2179,Z2179⟩,⟨Z2867,(R Z7606 u40 40),Z2867,Z2867⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4637 u60 60) u103 103) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1484 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z6440,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R u80 Z819 80),Z5176,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5659,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2507 113),Z6638,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3771,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1169 u24 24),(R (R (R Z5311 u60 60) u124 124) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1962,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1962,Z1962⟩,⟨Z2749,Z7347,Z2749,Z2749⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4243 u60 60) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1376,Z5455,Z1376,Z1376⟩,⟨Z2212,Z6214,Z2212,Z2212⟩,⟨Z2885,(R (R Z7661 u24 24) u40 40),Z2885,Z2885⟩⟩,⟨⟨Z557,(R (R Z4711 u60 60) u124 124),Z557,Z557⟩,⟨(R u29 Z1501 29),(R (R Z5569 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2338 45),(R Z6484 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 Z3199 128)⟩,⟨⟨Z908,(R Z5203 u84 84),Z908,Z908⟩,⟨Z1750,(R Z5701 u127 127),Z1750,Z1750⟩,⟨(R u49 Z2527 49),(R (R Z6974 u24 24) u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1198,(R Z5353 u84 84),Z1198,Z1198⟩,⟨Z2067,(R (R Z5840 u60 60) u124 124),Z2067,Z2067⟩,⟨Z2775,(R (R Z7504 u24 24) u40 40),Z2775,Z2775⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4439 u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1406,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1406,Z1406⟩,⟨Z2242,Z6272,Z2242,Z2242⟩,⟨Z2953,(R Z7710 u40 40),Z2953,Z2953⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R Z5101 u127 127),(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u93 Z1533 93),Z5596,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2386 45),Z6533,(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨Z979,Z5229,Z979,Z979⟩,⟨Z1811,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1811,Z1811⟩,⟨Z2575,(R Z7087 u40 40),Z2575,Z2575⟩,Z3620⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u84 84),Z3877,(R (R (R u68 Z190 68) u72 72) u84 84),(R (R (R u68 Z190 68) u72 72) u84 84)⟩,⟨(R u93 Z1292 93),(R (R (R Z5396 u84 84) u103 103) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2145,(R (R (R Z5867 u60 60) u124 124) u127 127),Z2145,Z2145⟩,⟨Z2802,(R Z7544 u40 40),Z2802,Z2802⟩⟩,⟨⟨Z459,(R Z4551 u127 127),Z459,Z459⟩,⟨(R u12 Z1430 12),(R (R (R Z5507 u60 60) u124 124) u127 127),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6374,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R Z2994 u124 124),(R Z7797 u40 40),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z713 80),Z5141,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1580 93),(R (R Z5631 u103 103) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6580,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3394⟩,⟨⟨(R u93 Z1070 93),(R Z5260 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1850,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z7143,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1134,(R (R Z5291 u103 103) u127 127),Z1134,Z1134⟩,⟨(R Z1920 u103 103),Z5805,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7314,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u8 Z263 8),Z4183,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1353,(R Z5430 u127 127),Z1353,Z1353⟩,⟨Z2185,Z6178,Z2185,Z2185⟩,⟨Z2873,(R Z7634 u24 24),Z2873,Z2873⟩⟩,⟨⟨Z512,Z4652,Z512,Z512⟩,⟨(R u93 Z1488 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),(R Z6454 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z5180 u60 60) u124 124),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5677 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z6654,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3799,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1177,(R Z5331 u84 84),Z1177,Z1177⟩,⟨Z1969,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1969,Z1969⟩,⟨Z2756,Z7355,Z2756,Z2756⟩⟩,⟨⟨(R u8 Z302 8),(R Z4274 u84 84),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1388,(R Z5463 u127 127),Z1388,Z1388⟩,⟨Z2224,Z6244,Z2224,Z2224⟩,⟨(R u49 Z2901 49),(R Z7669 u24 24),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z561 u76 76),Z5060,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1505 29),Z5573,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),Z6500,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3229⟩,⟨⟨Z929,Z5210,Z929,Z929⟩,⟨Z1756,(R Z5707 u127 127),Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R Z6993 u40 40),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3850,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1231,(R Z5361 u84 84),Z1231,Z1231⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5849 u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2779,Z7513,Z2779,Z2779⟩⟩,⟨⟨(R (R (R u8 (R Z375 u4 4) 8) u16 16) u40 40),Z4455,(R (R (R u8 (R Z375 u4 4) 8) u16 16) u40 40),(R (R (R u8 (R Z375 u4 4) 8) u16 16) u40 40)⟩,⟨Z1410,(R (R Z5491 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u12 Z2251 12),Z6284,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2965,Z7720,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5109,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1552,Z5603,Z1552,Z1552⟩,⟨(R u45 Z2396 45),(R Z6540 u40 40),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3320⟩,⟨⟨(R Z983 u84 84),(R Z5234 u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1815,Z5736,Z1815,Z1815⟩,⟨(R u49 Z2579 49),(R Z7107 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3881,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,(R Z5403 u84 84),Z1307,Z1307⟩,⟨Z2154,(R (R (R Z5872 u60 60) u124 124) u127 127),Z2154,Z2154⟩,⟨Z2810,(R (R Z7570 u24 24) u40 40),Z2810,Z2810⟩⟩,⟨⟨(R u12 Z472 12),(R Z4591 u103 103),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z5518 u60 60) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2301 45),(R Z6402 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2999,Z7818,Z2999,Z2999⟩⟩,⟨⟨(R Z746 u16 16),Z5159,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6592,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3412⟩,⟨⟨(R u93 Z1083 93),(R (R Z5274 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1855,(R (R Z5776 u60 60) u124 124),Z1855,Z1855⟩,⟨(R u113 Z2617 113),Z7154,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1142,Z5299,Z1142,Z1142⟩,⟨Z1941,(R Z5810 u127 127),Z1941,Z1941⟩,⟨(R u113 Z2714 113),(R Z7332 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z282,Z4211,Z282,Z282⟩,⟨Z1357,Z5441,Z1357,Z1357⟩,⟨Z2189,Z6196,Z2189,Z2189⟩,⟨(R u128 Z2877 128),(R Z7638 u24 24),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4671 u127 127),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1492 93),Z5557,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,(R (R Z6462 u24 24) u40 40),Z2329,Z2329⟩,Z3158⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5187 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5682 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6905 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1183,(R (R Z5339 u84 84) u127 127),Z1183,Z1183⟩,⟨Z1974,(R Z5830 u103 103),Z1974,Z1974⟩,⟨Z2764,(R Z7371 u40 40),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z310 8),Z4316,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1393,Z5477,Z1393,Z1393⟩,⟨Z2232,Z6252,Z2232,Z2232⟩,⟨(R u113 Z2927 113),(R Z7697 u40 40),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z568 12),(R Z5075 u84 84),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1509 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2362 109),Z6508,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u128 Z3304 128)⟩,⟨⟨(R Z933 u84 84),(R Z5214 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1763,Z5718,Z1763,Z1763⟩,⟨(R u113 Z2552 113),(R Z7045 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3857,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1251 u72 72),(R (R (R Z5370 u60 60) u84 84) u124 124),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2107,(R (R Z5854 u60 60) u124 124),Z2107,Z2107⟩,⟨Z2783,(R Z7523 u40 40),Z2783,Z2783⟩⟩,⟨⟨(R u1 Z408 1),(R Z4483 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,Z5497,Z1414,Z1414⟩,⟨(R Z2263 u60 60),(R Z6354 u24 24),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2978,Z7739,Z2978,Z2978⟩⟩,⟨⟨(R Z692 u16 16),Z5118,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1556 29),Z5618,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2412 109),Z6550,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3333⟩,⟨⟨Z993,Z5245,Z993,Z993⟩,⟨Z1826,(R (R Z5744 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u49 Z2589 49),(R Z7112 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3885,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1329,(R (R Z5411 u84 84) u127 127),Z1329,Z1329⟩,⟨Z2159,Z6068,Z2159,Z2159⟩,⟨(R Z2835 u127 127),(R Z7580 u40 40),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z491,Z4607,Z491,Z491⟩,⟨(R u29 Z1470 29),Z5526,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2312 45),Z6414,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3018⟩,⟨⟨(R u80 Z756 80),Z5163,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5647 u60 60) u124 124),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z6610 u40 40),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3451⟩,⟨⟨Z1114,Z5278,Z1114,Z1114⟩,⟨(R u68 Z1860 68),(R Z5788 u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2649 u60 60),(R Z7207 u40 40),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1121 u24 24),Z5283,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1865,(R Z5794 u103 103),Z1865,Z1865⟩,⟨Z2660,Z7245,Z2660,Z2660⟩⟩,⟨⟨(R u8 Z250 8),Z4150,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1341,(R (R (R (R Z5416 u60 60) u84 84) u124 124) u127 127),Z1341,Z1341⟩,⟨Z2176,Z6136,Z2176,Z2176⟩,⟨Z2841,Z7599,Z2841,Z2841⟩⟩,⟨⟨Z504,(R Z4623 u103 103),Z504,Z504⟩,⟨(R u29 Z1475 29),(R Z5534 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2317 109),Z6426,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u80 Z806 80),(R Z5170 u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5654,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2503 49),Z6632,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3460⟩⟩,⟨⟨⟨Z35,Z3765,Z35,Z35⟩,⟨Z1147,Z5305,Z1147,Z1147⟩,⟨Z1953,(R Z5816 u127 127),Z1953,Z1953⟩,⟨Z2742,Z7344,Z2742,Z2742⟩⟩,⟨⟨Z293,Z4234,Z293,Z293⟩,⟨Z1368,(R (R Z5451 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2206,Z6208,Z2206,Z2206⟩,⟨Z2882,(R Z7653 u24 24),Z2882,Z2882⟩⟩,⟨⟨Z554,(R Z4707 u127 127),Z554,Z554⟩,⟨(R u93 Z1497 93),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),(R Z6472 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3183⟩,⟨⟨Z883,(R Z5194 u84 84),Z883,Z883⟩,⟨Z1735,(R Z5697 u127 127),Z1735,Z1735⟩,⟨(R u49 Z2524 49),Z6952,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3540⟩⟩,⟨⟨⟨Z88,Z3826,Z88,Z88⟩,⟨Z1195,(R Z5348 u84 84),Z1195,Z1195⟩,⟨(R Z1998 u40 40),(R (R (R Z5835 u60 60) u103 103) u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2772,Z7494,Z2772,Z2772⟩⟩,⟨⟨(R Z347 u72 72),Z4427,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1401,(R Z5482 u103 103),Z1401,Z1401⟩,⟨Z2239,Z6266,Z2239,Z2239⟩,⟨Z2942,(R Z7706 u40 40),Z2942,Z2942⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),Z5089,(R (R u12 (R Z587 u4 4) 12) u16 16),(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R u93 Z1530 93),(R Z5586 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2383 45),Z6520,(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨Z959,Z5225,Z959,Z959⟩,⟨Z1799,(R Z5725 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2557 113),Z7066,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1281 93),(R (R Z5391 u84 84) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R (R (R Z5861 u60 60) u124 124) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2795,(R Z7541 u40 40),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z447 65),Z4531,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1424,(R (R Z5503 u60 60) u124 124),Z1424,Z1424⟩,⟨(R Z2290 u76 76),(R Z6370 u40 40),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2991,(R Z7769 u40 40),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z709 80),Z5129,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1567 29),(R Z5626 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6573,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3375⟩,⟨⟨Z1042,Z5254,Z1042,Z1042⟩,⟨Z1847,(R (R (R Z5751 u60 60) u124 124) u127 127),Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z7124,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1127,(R Z5288 u103 103),Z1127,Z1127⟩,⟨(R u109 Z1905 109),Z5802,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2677 u84 84),Z7307,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u8 Z259 8),Z4167,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨Z1347,Z5425,Z1347,Z1347⟩,⟨Z2182,Z6144,Z2182,Z2182⟩,⟨(R u128 Z2868 128),(R Z7608 u40 40),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z508 u76 76),(R (R (R Z4639 u60 60) u103 103) u124 124),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1485 93),Z5540,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z6444,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z5177 u127 127),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z5660 u60 60) u124 124),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 Z2508 113),Z6640,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1172 u24 24),(R (R Z5319 u84 84) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1966,(R Z5821 u103 103),Z1966,Z1966⟩,⟨Z2750,Z7351,Z2750,Z2750⟩⟩,⟨⟨(R Z297 u72 72),Z4247,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1380,(R Z5456 u103 103),Z1380,Z1380⟩,⟨Z2219,Z6224,Z2219,Z2219⟩,⟨(R u128 Z2886 128),(R (R Z7662 u24 24) u40 40),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨Z558,(R (R Z4723 u60 60) u124 124),Z558,Z558⟩,⟨(R u29 Z1502 29),Z5570,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2339 45),(R Z6486 u24 24),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3202⟩,⟨⟨Z926,(R Z5204 u84 84),Z926,Z926⟩,⟨Z1751,(R (R Z5702 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u49 Z2528 49),(R Z6975 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3843,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1199,(R Z5354 u84 84),Z1199,Z1199⟩,⟨Z2068,(R Z5842 u127 127),Z2068,Z2068⟩,⟨Z2776,(R Z7505 u24 24),Z2776,Z2776⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4440 u103 103),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1407,(R Z5486 u103 103),Z1407,Z1407⟩,⟨(R u12 Z2246 12),Z6274,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2956,Z7712,Z2956,Z2956⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5106,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),(R Z5597 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2393 45),Z6534,(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z980,Z5230,Z980,Z980⟩,⟨(R Z1812 u103 103),(R Z5730 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2576 49),(R Z7095 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3632⟩⟩,⟨⟨⟨(R (R (R (R u68 Z192 68) u72 72) u76 76) u84 84),Z3878,(R (R (R (R u68 Z192 68) u72 72) u76 76) u84 84),(R (R (R (R u68 Z192 68) u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1293 93),(R Z5399 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,(R Z5868 u127 127),Z2150,Z2150⟩,⟨Z2804,Z7546,Z2804,Z2804⟩⟩,⟨⟨(R u12 Z460 12),(R Z4559 u103 103),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1440,(R Z5508 u127 127),Z1440,Z1440⟩,⟨(R u45 Z2297 45),Z6378,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2995 u124 124),(R Z7798 u40 40),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z722,(R (R Z5145 u60 60) u124 124),Z722,Z722⟩,⟨(R u93 Z1581 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6582,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,Z3395⟩,⟨⟨(R u93 Z1076 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u68 Z1851 68),(R Z5766 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2614 113),(R Z7145 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1137,Z5294,Z1137,Z1137⟩,⟨Z1924,(R Z5806 u127 127),Z1924,Z1924⟩,⟨(R u49 Z2682 49),(R Z7320 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z267,(R Z4187 u127 127),Z267,Z267⟩,⟨Z1354,Z5438,Z1354,Z1354⟩,⟨Z2186,Z6182,Z2186,Z2186⟩,⟨(R u128 Z2874 128),(R (R Z7635 u24 24) u40 40),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u12 Z513 12),Z4659,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1489 93),Z5552,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),(R Z6456 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5182 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5678,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z6678,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3800,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1179,(R (R Z5332 u84 84) u103 103),Z1179,Z1179⟩,⟨Z1971,(R Z5826 u103 103),Z1971,Z1971⟩,⟨Z2757,Z7360,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z306 8),(R Z4288 u84 84),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1389,(R Z5465 u103 103),Z1389,Z1389⟩,⟨Z2225,(R Z6246 u24 24),Z2225,Z2225⟩,⟨(R u49 Z2902 49),(R Z7671 u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z562 u76 76),Z5064,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1506 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2359 109),(R Z6502 u40 40),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z930 u84 84),Z5211,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1759,(R (R Z5714 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u113 Z2549 113),(R Z7009 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3854,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1236,(R (R Z5362 u84 84) u127 127),Z1236,Z1236⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5850 u60 60) u124 124),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2780,(R Z7514 u40 40),Z2780,Z2780⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R Z4459 u60 60) u124 124),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1411,(R Z5493 u127 127),Z1411,Z1411⟩,⟨(R u12 Z2255 12),Z6288,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2969 u60 60),Z7721,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5112 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R (R Z5605 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u45 Z2397 45),Z6541,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3325⟩,⟨⟨(R Z985 u84 84),Z5238,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1817 u103 103),(R Z5737 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2586 49),(R Z7109 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3882,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1321,Z1321⟩,⟨Z2156,(R Z5922 u40 40),Z2156,Z2156⟩,⟨Z2817,(R Z7572 u24 24),Z2817,Z2817⟩⟩,⟨⟨(R u12 Z475 12),(R Z4592 u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5521,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2302 45),Z6406,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3011⟩,⟨⟨(R Z747 u16 16),Z5160,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1593 93),(R Z5642 u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u128 Z2478 128),Z6596,(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3432⟩,⟨⟨(R u93 Z1088 93),Z5275,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1856,(R (R Z5780 u60 60) u124 124),Z1856,Z1856⟩,⟨Z2626,Z7156,Z2626,Z2626⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1143,(R (R Z5300 u60 60) u124 124),Z1143,Z1143⟩,⟨Z1943,(R (R Z5811 u60 60) u124 124),Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R Z7334 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z283,Z4214,Z283,Z283⟩,⟨Z1358,(R Z5442 u127 127),Z1358,Z1358⟩,⟨Z2197,Z6198,Z2197,Z2197⟩,⟨Z2878,(R Z7639 u24 24),Z2878,Z2878⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4683 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1493 93),(R Z5559 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),(R (R Z6464 u24 24) u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3176⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5189 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),(R Z6909 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1184,(R (R Z5344 u84 84) u103 103),Z1184,Z1184⟩,⟨Z1975,(R (R Z5831 u103 103) u127 127),Z1975,Z1975⟩,⟨Z2768,(R Z7375 u40 40),Z2768,Z2768⟩⟩,⟨⟨Z316,Z4327,Z316,Z316⟩,⟨Z1394,(R (R Z5478 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2235,Z6254,Z2235,Z2235⟩,⟨(R u113 Z2928 113),Z7698,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z569 12),(R Z5081 u84 84),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1510 29),(R (R Z5581 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2363 109),Z6510,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 Z3305 128)⟩,⟨⟨Z934,Z5215,Z934,Z934⟩,⟨Z1765,Z5720,Z1765,Z1765⟩,⟨(R u113 Z2553 113),(R Z7056 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R (R Z5379 u60 60) u84 84) u124 124),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u109 Z2110 109),(R (R Z5857 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2785,(R Z7531 u40 40),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z434 65),(R Z4511 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1416 12),(R Z5498 u127 127),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2269,Z6358,Z2269,Z2269⟩,⟨Z2979,(R Z7741 u40 40),Z2979,Z2979⟩⟩,⟨⟨(R Z693 u16 16),Z5123,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1557 29),Z5619,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2421 109),Z6556,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3335⟩,⟨⟨Z998,Z5247,Z998,Z998⟩,⟨Z1832,(R Z5746 u127 127),Z1832,Z1832⟩,⟨(R u49 Z2590 49),(R Z7114 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3886,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1330,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1330,Z1330⟩,⟨Z2160,(R Z6072 u40 40),Z2160,Z2160⟩,⟨(R (R Z2837 u103 103) u127 127),Z7581,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z492,(R (R Z4611 u60 60) u124 124),Z492,Z492⟩,⟨(R u29 Z1471 29),Z5527,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2313 109),Z6416,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3021 u60 60)⟩,⟨⟨(R u80 Z757 80),(R Z5164 u127 127),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5649 u127 127),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),(R Z6612 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3452⟩,⟨⟨(R Z1116 u24 24),Z5279,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1861,(R Z5790 u103 103),Z1861,Z1861⟩,⟨Z2651,Z7216,Z2651,Z2651⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3724,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1122,(R Z5284 u127 127),Z1122,Z1122⟩,⟨Z1871,(R (R Z5795 u103 103) u127 127),Z1871,Z1871⟩,⟨Z2666,Z7250,Z2666,Z2666⟩⟩,⟨⟨(R u8 Z251 8),Z4156,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1342,Z5420,Z1342,Z1342⟩,⟨Z2177,(R Z6138 u40 40),Z2177,Z2177⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),Z7601,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z505,(R Z4627 u103 103),Z505,Z505⟩,⟨(R u29 Z1476 29),Z5537,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2318 109),Z6430,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u80 Z807 80),(R (R Z5171 u103 103) u127 127),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1649 80),(R Z5655 u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2505 49),Z6634,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1148,(R (R Z5307 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1956,(R Z5817 u103 103),Z1956,Z1956⟩,⟨Z2743,(R Z7345 u40 40),Z2743,Z2743⟩⟩,⟨⟨(R Z294 u72 72),Z4236,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1369,Z5452,Z1369,Z1369⟩,⟨Z2209,Z6210,Z2209,Z2209⟩,⟨(R u128 Z2883 128),(R Z7658 u24 24),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z555,(R Z4708 u127 127),Z555,Z555⟩,⟨(R u93 Z1498 93),(R Z5564 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2336 45),(R Z6474 u24 24),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 Z3195 128)⟩,⟨⟨Z894,(R Z5199 u84 84),Z894,Z894⟩,⟨Z1736,Z5698,Z1736,Z1736⟩,⟨(R u49 Z2525 49),Z6964,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3827,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1196,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1196,Z1196⟩,⟨(R Z1999 u40 40),(R (R (R (R Z5836 u60 60) u103 103) u124 124) u127 127),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2773,Z7498,Z2773,Z2773⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4431,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1403,(R Z5483 u103 103),Z1403,Z1403⟩,⟨Z2240,Z6268,Z2240,Z2240⟩,⟨Z2946,(R Z7707 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z5097,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1531 93),Z5592,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2384 45),Z6524,(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z960,Z5226,Z960,Z960⟩,⟨Z1800,(R Z5727 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2558 113),(R Z7083 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3618⟩⟩,⟨⟨⟨(R (R (R (R u68 Z188 68) u72 72) u76 76) u84 84),Z3875,(R (R (R (R u68 Z188 68) u72 72) u76 76) u84 84),(R (R (R (R u68 Z188 68) u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1286 93),(R (R Z5392 u84 84) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2133,(R (R Z5863 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2796,(R Z7542 u40 40),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4543 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u12 Z1425 12),(R Z5505 u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6371 u40 40),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z2992,(R Z7770 u40 40),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z5135 u60 60) u124 124),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1568 29),(R Z5627 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6574,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3392⟩,⟨⟨(R u29 Z1044 29),(R (R Z5255 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u68 Z1848 68),(R Z5752 u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2605 113),(R Z7137 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1128,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1128,Z1128⟩,⟨(R u109 Z1906 109),Z5803,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7309,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u8 Z261 8),Z4175,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1348,Z5426,Z1348,Z1348⟩,⟨Z2183,Z6170,Z2183,Z2183⟩,⟨(R u128 Z2871 128),Z7612,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4643 u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1486 93),(R Z5541 u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),(R Z6450 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3105⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z5178,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5662 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),Z6644,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1173 u24 24),(R Z5322 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1967,(R (R Z5822 u103 103) u127 127),Z1967,Z1967⟩,⟨Z2754,Z7353,Z2754,Z2754⟩⟩,⟨⟨(R Z299 u72 72),(R Z4251 u127 127),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1381,Z5459,Z1381,Z1381⟩,⟨Z2222,Z6238,Z2222,Z2222⟩,⟨Z2889,(R (R Z7663 u24 24) u40 40),Z2889,Z2889⟩⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4727 u60 60) u124 124) u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1503 29),(R Z5571 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2356 109),(R Z6488 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3209⟩,⟨⟨Z927,(R (R (R Z5205 u60 60) u84 84) u124 124),Z927,Z927⟩,⟨Z1753,(R (R Z5705 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u49 Z2529 49),(R Z6980 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3847,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1200,(R Z5357 u84 84),Z1200,Z1200⟩,⟨Z2070,(R (R Z5844 u60 60) u124 124),Z2070,Z2070⟩,⟨Z2777,(R Z7506 u24 24),Z2777,Z2777⟩⟩,⟨⟨(R Z352 u103 103),Z4444,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1408,(R (R Z5487 u103 103) u127 127),Z1408,Z1408⟩,⟨Z2247,Z6276,Z2247,Z2247⟩,⟨Z2963,Z7714,Z2963,Z2963⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5107 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1535 93),Z5599,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2394 45),Z6536,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3318⟩,⟨⟨Z981,Z5231,Z981,Z981⟩,⟨(R Z1813 u103 103),(R (R Z5731 u103 103) u127 127),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2577 49),Z7096,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3633⟩⟩,⟨⟨⟨(R (R (R (R u68 Z193 68) u72 72) u76 76) u84 84),Z3879,(R (R (R (R u68 Z193 68) u72 72) u76 76) u84 84),(R (R (R (R u68 Z193 68) u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1299 93),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2151,(R (R Z5869 u60 60) u124 124),Z2151,Z2151⟩,⟨Z2805,Z7554,Z2805,Z2805⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z4577 u60 60) u124 124),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5515,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2298 45),Z6382,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2996 u124 124),(R Z7799 u40 40),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z724,(R (R Z5154 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1582 93),Z5638,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6584,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3397⟩,⟨⟨(R u93 Z1077 93),Z5266,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u68 Z1853 68),(R (R Z5767 u103 103) u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u113 Z2615 113),(R Z7146 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1139,(R (R Z5295 u60 60) u124 124),Z1139,Z1139⟩,⟨Z1930,(R (R Z5808 u60 60) u124 124),Z1930,Z1930⟩,⟨(R u113 Z2708 113),Z7321,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z272,(R Z4191 u84 84),Z272,Z272⟩,⟨Z1355,Z5439,Z1355,Z1355⟩,⟨Z2187,(R Z6186 u24 24),Z2187,Z2187⟩,⟨(R u128 Z2875 128),(R Z7636 u24 24),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4663 u60 60) u124 124),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1490 93),Z5553,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R Z6458 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5184 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5680 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),Z6680,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3810,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1180,(R Z5335 u84 84),Z1180,Z1180⟩,⟨Z1972,(R (R Z5827 u103 103) u127 127),Z1972,Z1972⟩,⟨Z2762,(R Z7362 u40 40),Z2762,Z2762⟩⟩,⟨⟨(R u8 Z308 8),(R (R (R Z4303 u60 60) u84 84) u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1390,Z5474,Z1390,Z1390⟩,⟨Z2229,(R Z6248 u24 24),Z2229,Z2229⟩,⟨(R u49 Z2908 49),(R Z7689 u40 40),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z563 u76 76),Z5067,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1507 29),Z5575,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2360 109),(R Z6504 u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z931 u84 84),Z5212,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1761,(R Z5716 u127 127),Z1761,Z1761⟩,⟨(R u113 Z2550 113),(R Z7013 u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3855,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1242,(R Z5364 u84 84),Z1242,Z1242⟩,⟨Z2083,(R (R (R Z5851 u60 60) u124 124) u127 127),Z2083,Z2083⟩,⟨Z2781,Z7515,Z2781,Z2781⟩⟩,⟨⟨(R (R (R (R u8 (R Z378 u4 4) 8) u16 16) u24 24) u40 40),(R Z4467 u127 127),(R (R (R (R u8 (R Z378 u4 4) 8) u16 16) u24 24) u40 40),(R (R (R (R u8 (R Z378 u4 4) 8) u16 16) u24 24) u40 40)⟩,⟨Z1412,Z5494,Z1412,Z1412⟩,⟨(R u12 Z2257 12),Z6350,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2970 u60 60),(R Z7733 u40 40),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5114 u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),(R Z5607 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2398 45),Z6543,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3328⟩,⟨⟨(R Z986 u84 84),Z5242,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1818,(R (R Z5740 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2587 49),(R (R Z7110 u24 24) u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3883,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1322,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1322,Z1322⟩,⟨Z2157,(R Z6054 u24 24),Z2157,Z2157⟩,⟨Z2820,(R Z7576 u24 24),Z2820,Z2820⟩⟩,⟨⟨Z478,Z4595,Z478,Z478⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5523,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2303 45),Z6408,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3016⟩,⟨⟨(R Z748 u16 16),Z5161,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1606,(R (R Z5644 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u80 Z2479 80),(R Z6604 u40 40),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3434⟩,⟨⟨Z1091,(R Z5276 u127 127),Z1091,Z1091⟩,⟨(R u68 Z1857 68),(R (R Z5786 u60 60) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2628,(R Z7176 u24 24),Z2628,Z2628⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1144,Z5301,Z1144,Z1144⟩,⟨(R Z1945 u40 40),Z5812,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2726 113),(R (R Z7335 u24 24) u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z290,(R Z4223 u103 103),Z290,Z290⟩,⟨Z1359,Z5445,Z1359,Z1359⟩,⟨Z2198,Z6200,Z2198,Z2198⟩,⟨Z2879,(R Z7641 u24 24),Z2879,Z2879⟩⟩,⟨⟨Z531,(R (R Z4699 u60 60) u124 124),Z531,Z531⟩,⟨(R u93 Z1494 93),(R Z5560 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),(R Z6466 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5190 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,(R Z5685 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2521 113),(R Z6920 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1186,(R Z5345 u84 84),Z1186,Z1186⟩,⟨Z1976,(R (R (R Z5832 u60 60) u103 103) u124 124),Z1976,Z1976⟩,⟨Z2769,(R Z7489 u24 24),Z2769,Z2769⟩⟩,⟨⟨Z320,Z4330,Z320,Z320⟩,⟨Z1395,Z5479,Z1395,Z1395⟩,⟨Z2236,Z6256,Z2236,Z2236⟩,⟨(R u113 Z2933 113),Z7699,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z575 12),(R Z5082 u84 84),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1527 93),(R Z5583 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2364 109),Z6512,(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u128 Z3306 128)⟩,⟨⟨Z936,Z5216,Z936,Z936⟩,⟨Z1788,(R (R Z5722 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u113 Z2554 113),Z7059,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z5383 u84 84),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u109 Z2115 109),Z5858,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2787,Z7533,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),Z4519,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1418,(R (R Z5500 u60 60) u124 124),Z1418,Z1418⟩,⟨Z2270,Z6360,Z2270,Z2270⟩,⟨Z2982,(R Z7746 u40 40),Z2982,Z2982⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z5124 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1564 29),Z5621,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6560,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3337⟩,⟨⟨Z1004,Z5249,Z1004,Z1004⟩,⟨(R (R Z1840 u4 4) u40 40),(R (R Z5747 u60 60) u124 124),(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨(R u49 Z2591 49),(R Z7116 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3651⟩⟩,⟨⟨⟨Z244,Z3935,Z244,Z244⟩,⟨Z1333,(R Z5413 u84 84),Z1333,Z1333⟩,⟨Z2162,Z6114,Z2162,Z2162⟩,⟨(R (R Z2838 u103 103) u127 127),Z7585,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z495,(R Z4619 u127 127),Z495,Z495⟩,⟨(R u29 Z1472 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2314 109),(R Z6420 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u80 Z758 80),(R Z5166 u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5650 u60 60) u124 124),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2492 49),(R Z6616 u40 40),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3454⟩,⟨⟨(R Z1117 u24 24),Z5280,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u68 Z1862 68),(R Z5791 u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2652 u60 60),(R Z7227 u24 24),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28304 ok28304)
