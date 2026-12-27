import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s36899 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359023) (lf 13154779204) (lf 90117)) (node (lf 237595) (lf 14227767363) (lf 237595) (lf 237595)) (node (lf 499757) (lf 1008901980485435432) (lf 499757) (lf 499757)) (node (lf 1990891) (lf 138001864065092) (lf 1990891) (lf 1990891))) (node (node (lf 1122313) (lf 3539297) (lf 118758262112292) (lf 1122313)) (node (lf 1035923583015338118) (lf 1008885487811231760) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023044231) (lf 8264952088618760306734) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960235) (lf 1152999579059339272) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911371) (lf 774708756306296856) (lf 1071984266475061352) (lf 96217938911371)) (node (lf 105015240155279) (lf 131951596797976) (lf 105015240155279) (lf 105015240155279)) (node (lf 16309215443) (lf 1080981565829988424) (lf 16309215443) (lf 16309215443)) (node (lf 7852679219) (lf 8560226073697495678984) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516339626117) (lf 1597480) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772796967) (lf 783713199668396062) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810587) (lf 1130494776001740822) (lf 1810587) (lf 1810587)) (node (lf 3227907) (lf 972867689397911572) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3473723) (lf 16509747256) (lf 1597579)) (node (lf 990895282651873420) (lf 6641512492847125954576) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575607) (lf 1008911876090232872) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 138004547862584) (lf 6778560549) (lf 6778560549))) (node (node (lf 1006739467) (lf 3342701) (lf 9076843009546522525732) (lf 1006739467)) (node (lf 10920940896786378424328) (lf 85772107743256) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1486246156182241290) (lf 117659421818926) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16175177901) (lf 90169080578056) (lf 16175177901) (lf 16175177901))) (node (node (lf 1225023080250834952) (lf 89620666974236) (lf 135254426697784) (lf 1225023080250834952)) (node (lf 132504104607919) (lf 954848888546983964) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510330671253) (lf 1130485978969063432) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547861) (lf 11812306956) (lf 16443547861) (lf 16443547861))) (node (node (lf 30238650327059) (lf 11677319203) (lf 30238650327059) (lf 30238650327059)) (node (lf 1107986125593821334) (lf 8855211861385427648542) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810645) (lf 2056368) (lf 1810645) (lf 1810645)) (node (lf 3195149) (lf 11812388886) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 130855843250256) (lf 10000343173)) (node (lf 352291) (lf 6641539514444890226704) (lf 352291) (lf 352291)) (node (lf 106115624304816) (lf 783720897994670124) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047274535) (lf 1130531063107223622) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293049483) (lf 3342711) (lf 9002902911963730853926) (lf 95118293049483)) (node (lf 11068532857727317475340) (lf 7084324427007554584600) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040730823) (lf 116560312827956) (lf 16040730823) (lf 16040730823)) (node (lf 62129856946257) (lf 8560027915313891016712) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1543675923) (lf 10469531676) (lf 1044953874094161990) (lf 1543675923)) (node (lf 12282405043) (lf 8264925057125391384604) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881991) (lf 1130533257969762312) (lf 122610110881991) (lf 122610110881991)) (node (lf 1112522164304265398) (lf 91268994875406) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118208171532435) (lf 12080144436) (lf 118208171532435) (lf 118208171532435)) (node (lf 499763) (lf 7896026205547059920926) (lf 499763) (lf 499763)) (node (lf 193520556818524) (lf 16846258284) (lf 193520556818524) (lf 193520556818524)) (node (lf 3375389) (lf 96767090032662) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764852231) (lf 3424597) (lf 17181818990) (lf 4764852231)) (node (lf 1026915284114751620) (lf 6641611572038928285712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115941660810297348) (lf 7896071249239915102252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 1130533264412213352) (lf 15503777959) (lf 15503777959))) (node (node (lf 25839664226315) (lf 89619861667856) (lf 135251742343224) (lf 25839664226315)) (node (lf 8707655931444491223180) (lf 100065759117336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1513271052884049936) (lf 117659958689846) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 132507057856721) (lf 891787497708126216) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46732801155093) (lf 10603749406) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864341) (lf 8855301932278463594524) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441764505) (lf 140754333843470) (lf 119311441764505) (lf 119311441764505)) (node (lf 2056435) (lf 118759068123150) (lf 2056435) (lf 2056435))) (node (node (lf 31337759285257) (lf 12886237248) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466539) (lf 8855392005370522796062) (lf 1466539) (lf 1466539)) (node (lf 1153045214430691536) (lf 140754334023716) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3211559) (lf 14496858148) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 15570698344) (lf 77978150488493595035746308)) (node (lf 1269907) (lf 14362001475) (lf 1269907) (lf 1269907)) (node (lf 12953559197) (lf 98960878764072) (lf 12953559197) (lf 12953559197)) (node (lf 1990819) (lf 138004279984232) (lf 1990819) (lf 1990819))) (node (node (lf 40134926016521) (lf 3260771) (lf 972885282657959972) (lf 40134926016521)) (node (lf 22542605918217) (lf 117657408552976) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 8264961095818015064110) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 7231790284410349322248) (lf 1941613) (lf 1941613))) (node (node (lf 10671480967) (lf 819744752580083736) (lf 140753327489132) (lf 10671480967)) (node (lf 131403384971431) (lf 6641539521041959993372) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 8265105231896812109908) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 1098997065461956616) (lf 16577880275) (lf 16577880275))) (node (node (lf 6641530511650192507012) (lf 810742495423397932) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424767508503) (lf 86866250760222) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056403) (lf 1130517865746268182) (lf 2056403) (lf 2056403)) (node (lf 3326211) (lf 936830091722686484) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3375425) (lf 14497120324) (lf 1089541)) (node (lf 10551960965571011592206) (lf 8264825971336519286800) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292319) (lf 123151745351720) (lf 12819292319) (lf 12819292319)) (node (lf 15638241445) (lf 17181925432) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3342703) (lf 936845490657034278) (lf 11476787339)) (node (lf 11745468587) (lf 7895918115857467949080) (lf 11745468587) (lf 11745468587)) (node (lf 14832771213) (lf 7084369478396991160372) (lf 14832771213) (lf 14832771213)) (node (lf 1648379043718709350) (lf 107761266884616) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 97316511015049) (lf 783715955829489692) (lf 140753326932024) (lf 97316511015049)) (node (lf 132503030833297) (lf 10469310492) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834406036) (lf 747682759421771784) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 129751768203276) (lf 2023543) (lf 2023543))) (node (node (lf 47832446984199) (lf 819754099167117364) (lf 47832446984199) (lf 47832446984199)) (node (lf 31339772813353) (lf 7895990176750040891422) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338135) (lf 13154607172) (lf 6510338135) (lf 6510338135)) (node (lf 3408145) (lf 14496743446) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 15571026024) (lf 11074117765)) (node (lf 1400995) (lf 774698303698042896) (lf 1400995) (lf 1400995)) (node (lf 140750441922736) (lf 7084360466799689891884) (lf 140750441922736) (lf 140750441922736)) (node (lf 7986798663) (lf 1130538759688732742) (lf 7986798663) (lf 7986798663))) (node (node (lf 95117487743109) (lf 3375485) (lf 1062968270456193062) (lf 95117487743109)) (node (lf 130304007577771) (lf 8855211858086892765208) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966907023) (lf 123157382692916) (lf 14966907023) (lf 14966907023)) (node (lf 1657386792662171728) (lf 972868788104249352) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14161191059) (lf 774708756708950046) (lf 1153055658985029712) (lf 14161191059)) (node (lf 16308953267) (lf 810733699665920028) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415255) (lf 140754333794312) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249001705) (lf 14496677902) (lf 17249001705) (lf 17249001705))) (node (node (lf 118209782210711) (lf 963870386754863158) (lf 118209782210711) (lf 118209782210711)) (node (lf 516123) (lf 7822284265248361283614) (lf 516123) (lf 516123)) (node (lf 123710025179345) (lf 16510050422) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490077) (lf 891795194289520662) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79187223900077411688054791) (lf 3424599) (lf 747687701855387684) (lf 79187223900077411688054791)) (node (lf 30239724216359) (lf 810727102596153360) (lf 30239724216359) (lf 30239724216359)) (node (lf 15369543813) (lf 963864884029227052) (lf 15369543813) (lf 15369543813)) (node (lf 13282160193960349040712) (lf 140754334580840) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 25840603750411) (lf 954852740864573456) (lf 118760544796742) (lf 25840603750411)) (node (lf 1433647) (lf 105563317338136) (lf 1433647) (lf 1433647)) (node (lf 1712273) (lf 1080969471201968192) (lf 1712273) (lf 1712273)) (node (lf 132507057660081) (lf 1062924286098341896) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 86321931657363) (lf 95668450738216) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025196665124454420) (lf 10469572636) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101272277) (lf 137998641856532) (lf 15101272277) (lf 15101272277)) (node (lf 208914994659388) (lf 7674521155976508391444) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 1261038683667218440) (lf 116553870278723) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 2056363) (lf 117658348077086) (lf 2056363) (lf 2056363)) (node (lf 876611) (lf 1130511269750145062) (lf 876611) (lf 876611)) (node (lf 3326247) (lf 134151425392676) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 16510222454) (lf 1335429)) (node (lf 10478164980977407000588) (lf 15033172035) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 864795044384964764) (lf 1080962874132037672) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7852597349) (lf 17181925552) (lf 7852597349) (lf 7852597349))) (node (node (lf 84122371432583) (lf 3211625) (lf 8560181053094384680996) (lf 84122371432583)) (node (lf 57727112241161) (lf 5829873772398985314328) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 105564793733166) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584194605) (lf 8559955857719852957704) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187857) (lf 954852741401444376) (lf 1044942872669356088) (lf 1187857)) (node (lf 8781442908838841073806) (lf 7895918118056491204636) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12544308438262509879316) (lf 123159530176596) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852679253) (lf 1153049057083326472) (lf 7852679253) (lf 7852679253))) (node (node (lf 7822230220957683957892) (lf 963864884028997667) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 1080950779504033822) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794717) (lf 140754333909014) (lf 794717) (lf 794717)) (node (lf 3482023) (lf 7674728321559367811092) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 3506497) (lf 114362497499206) (lf 4630585349)) (node (lf 105014031999119) (lf 6346382602065745772560) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441187619047702584) (lf 1080980466318344232) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 1130531062973005892) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957888523) (lf 3178869) (lf 140749300875302) (lf 24740957888523)) (node (lf 15772016811) (lf 783709901133512728) (lf 15772016811) (lf 15772016811)) (node (lf 15906414733) (lf 8265006135112823734324) (lf 15906414733) (lf 15906414733)) (node (lf 16175194343) (lf 127552476479496) (lf 16175194343) (lf 16175194343))) (node (node (lf 114908697043081) (lf 864780749122306076) (lf 1153030369411907652) (lf 114908697043081)) (node (lf 1080961229026328720) (lf 7822194192156302082076) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1761367) (lf 137997836550152) (lf 1761367) (lf 1761367)) (node (lf 13798700558169410289718) (lf 7231862344203410636812) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118207768879251) (lf 954862087988478004) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772715033) (lf 7084360459103108497438) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843423) (lf 13959913552) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 6125057705276382412822) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3162443) (lf 16510550134) (lf 13221798021)) (node (lf 88255274414894044227608610) (lf 79169669365776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 581699) (lf 8855247897879028072492) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 1130537660848177232) (lf 16577798375) (lf 16577798375))) (node (node (lf 11611021453) (lf 3473789) (lf 8707908129171172032550) (lf 11611021453)) (node (lf 97318390243469) (lf 95667712540696) (lf 97318390243469) (lf 97318390243469)) (node (lf 130855843971214) (lf 963870381587365942) (lf 130855843971214) (lf 130855843971214)) (node (lf 141303419363565) (lf 96766150508552) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7748434236364146507923) (lf 864777994370547742) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 8855247889082935050268) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116066455) (lf 140754333827084) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985305) (lf 792723703900438542) (lf 17248985305) (lf 17248985305))) (node (node (lf 7896026205551489900690) (lf 13087719478) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548467) (lf 105563719991326) (lf 1548467) (lf 1548467)) (node (lf 141302345474265) (lf 2097403) (lf 141302345474265) (lf 141302345474265)) (node (lf 3440927) (lf 8560172038198548529174) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 1153012775078117412) (lf 13355786375)) (node (lf 56628540203047) (lf 98965710602256) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 8855392013067104190508) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282160193960348811304) (lf 1130538762373087342) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 96216999387275) (lf 1080953530431176720) (lf 1044949474571255888) (lf 96216999387275)) (node (lf 11142112669538808283150) (lf 10201137176) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16175079633) (lf 116561118134336) (lf 16175079633) (lf 16175079633)) (node (lf 141303419117745) (lf 972885280778911752) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 117108525670547) (lf 105564055535656) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702322458773) (lf 116558702215196) (lf 134702322458773) (lf 134702322458773)) (node (lf 778333) (lf 138003206012948) (lf 778333) (lf 778333)) (node (lf 17248952513) (lf 114359142055956) (lf 17248952513) (lf 17248952513))) (node (node (lf 119307280507017) (lf 1335368) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575925) (lf 94562832187432) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 1044926383417786406) (lf 1925349) (lf 1925349)) (node (lf 3457321) (lf 11140530214) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335431) (lf 3178809) (lf 1769528) (lf 1335431)) (node (lf 121506572181645) (lf 16107724912) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592287) (lf 963870381587218472) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 14496784440) (lf 7315693637) (lf 7315693637))) (node (node (lf 79174032212100) (lf 3342697) (lf 1071975469576732708) (lf 79174032212100)) (node (lf 57728185999369) (lf 7084252369413516525592) (lf 57728185999369) (lf 57728185999369)) (node (lf 12101532530700077023300) (lf 8265096203806836424750) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 132507057873069) (lf 7231799291609604079624) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361882121) (lf 10939990040) (lf 140751447654456) (lf 44531361882121)) (node (lf 106114751783085) (lf 783712100156768284) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510599237829) (lf 131956428636256) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852433461) (lf 8559955859918876213260) (lf 7852433461) (lf 7852433461))) (node (node (lf 47830433718291) (lf 11543085091) (lf 47830433718291) (lf 47830433718291)) (node (lf 135801968320663) (lf 774706002158518302) (lf 135801968320663) (lf 135801968320663)) (node (lf 761885) (lf 11141341222) (lf 761885) (lf 761885)) (node (lf 3211529) (lf 9003056024455457079316) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3195205) (lf 17181491270) (lf 2483200005)) (node (lf 999903581552459918) (lf 8264843985735028801552) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 175926223028280) (lf 1080987063388209192) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892455) (lf 1130538759554515012) (lf 1892455) (lf 1892455))) (node (node (lf 9887652990688889487364) (lf 3342709) (lf 1062940778772758566) (lf 9887652990688889487364)) (node (lf 59926403964941) (lf 1008889885857480728) (lf 59926403964941) (lf 59926403964941)) (node (lf 129756332327052) (lf 1008905279020531764) (lf 129756332327052) (lf 129756332327052)) (node (lf 16040911023) (lf 17180983304) (lf 16040911023) (lf 16040911023))) (node (node (lf 7674638247921714299016) (lf 954870333855924252) (lf 140751985475652) (lf 7674638247921714299016)) (node (lf 1466419) (lf 94568469331996) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 118757658787848) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781975) (lf 6051207674188580175886) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615582834823) (lf 1008913530995081268) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953443865) (lf 8264952079822667284510) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826975) (lf 2056408) (lf 1826975) (lf 1826975)) (node (lf 3277079) (lf 8781388851895389683734) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617319431) (lf 3178833) (lf 17181769832) (lf 2617319431)) (node (lf 125906229502117) (lf 6641602564839673528336) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 8264961094718503436332) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 138004682965102) (lf 16040911047) (lf 16040911047))) (node (node (lf 11611119757) (lf 734170311808974864) (lf 14496956472) (lf 11611119757)) (node (lf 130304812884133) (lf 8855247886883911794712) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192777) (lf 8265096208204882935862) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192074417) (lf 1044931879700856840) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 46731190509587) (lf 963857187447791646) (lf 46731190509587) (lf 46731190509587)) (node (lf 64324987412517) (lf 8264961085922410414108) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076770979996205891734) (lf 1130511268139532302) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140753999134936) (lf 972867688995258382) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1253401) (lf 963875884313002048) (lf 1253401) (lf 1253401)) (node (lf 1564851) (lf 1080950779504295966) (lf 1564851) (lf 1564851)) (node (lf 1013431976714764496) (lf 137999715598372) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178789) (lf 11006312484) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 1062946280089419812) (lf 11208417415)) (node (lf 100617059360903) (lf 864770298124697616) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504384708614) (lf 117659287601196) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131957033582820) (lf 5534662808028219293704) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9731956871) (lf 13087408144) (lf 127557845778536) (lf 9731956871)) (node (lf 97318524510351) (lf 8855401009271242670104) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 123158187999296) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107209818288) (lf 972886380290555912) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 117108525703317) (lf 131952334995496) (lf 117108525703317) (lf 117108525703317)) (node (lf 1098977826827436180) (lf 8855446047466539712540) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12765570287955020955674) (lf 1130537656821645332) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3162371) (lf 134150351650836) (lf 3162371) (lf 3162371))) (node (node (lf 118757524684948) (lf 1008922875703066708) (lf 118757524684948) (lf 118757524684948)) (node (lf 4094074925) (lf 810743593928343592) (lf 4094074925) (lf 4094074925)) (node (lf 1925351) (lf 1130538757541249062) (lf 1925351) (lf 1925351)) (node (lf 3391789) (lf 127554489745446) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 548875) (lf 3408175) (lf 13288996934) (lf 548875)) (node (lf 253979) (lf 14228676692) (lf 253979) (lf 253979)) (node (lf 499741) (lf 11677319208) (lf 499741) (lf 499741)) (node (lf 1925315) (lf 138001998282822) (lf 1925315) (lf 1925315))) (node (node (lf 22541129293831) (lf 3162467) (lf 1044925280483213348) (lf 22541129293831)) (node (lf 1035927981061849222) (lf 9664266256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575395639430) (lf 98967723868206) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726059) (lf 81372987424776) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671480971) (lf 783709902542848024) (lf 1108013063494090856) (lf 10671480971)) (node (lf 131404458762415) (lf 711654505716105244) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134419) (lf 14362001480) (lf 14430134419) (lf 14430134419)) (node (lf 7986896947) (lf 1153035862943596552) (lf 7986896947) (lf 7986896947))) (node (node (lf 117108525670533) (lf 783720904101576748) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508531) (lf 810734797835272222) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827027) (lf 138000521674774) (lf 1827027) (lf 1827027)) (node (lf 3260675) (lf 7305658332095684329492) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3506491) (lf 2097208) (lf 1335443)) (node (lf 8117414155484147122316) (lf 6715299469142098378768) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 12885426216) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 138004682096696) (lf 15906709733) (lf 15906709733))) (node (node (lf 2885787659) (lf 3162479) (lf 1153049058962374692) (lf 2885787659)) (node (lf 1400875) (lf 711652306692849688) (lf 1400875) (lf 1400875)) (node (lf 14832771269) (lf 8855446057362144362542) (lf 14832771269) (lf 14832771269)) (node (lf 15906676909) (lf 91268592222216) (lf 15906676909) (lf 15906676909))) (node (node (lf 79724190736521) (lf 107212853018652) (lf 17181638712) (lf 79724190736521)) (node (lf 132503030849681) (lf 963856087935942684) (lf 132503030849681) (lf 132503030849681)) (node (lf 134704470204565) (lf 10402988040) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547829) (lf 9395699724) (lf 16443547829) (lf 16443547829))) (node (node (lf 47830836371475) (lf 11678277678) (lf 47830836371475) (lf 47830836371475)) (node (lf 1107989974220062870) (lf 94568603549726) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832803997) (lf 1269816) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 10066788374) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3227975) (lf 134154378182736) (lf 11074084997)) (node (lf 417827) (lf 7822131135164449013776) (lf 417827) (lf 417827)) (node (lf 1153027620231151792) (lf 7895990184446622285868) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986864231) (lf 1130533262130511942) (lf 7986864231) (lf 7986864231))) (node (node (lf 10537246859) (lf 3449251) (lf 9076689888258703278118) (lf 10537246859)) (node (lf 11068532865973856059404) (lf 774702703623634968) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14027382927) (lf 8265105214304626065460) (lf 14027382927) (lf 14027382927)) (node (lf 62129856913489) (lf 1153011673687425032) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3422724115) (lf 13087506460) (lf 140751985492038) (lf 3422724115)) (node (lf 12148170899) (lf 8855220867485170778140) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 1130534357481406472) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249001717) (lf 11812323342) (lf 17249001717) (lf 17249001717))) (node (node (lf 118209782145171) (lf 13087703092) (lf 118209782145171) (lf 118209782145171)) (node (lf 499755) (lf 8264961087021922041886) (lf 499755) (lf 499755)) (node (lf 1585320401457348688) (lf 16846274670) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391773) (lf 118759068188694) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617434119) (lf 3539285) (lf 135256305746036) (lf 2617434119)) (node (lf 1026919682161262724) (lf 6715398548333900709904) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11953940565910645915652) (lf 8265006130714777223212) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 1130534363923857512) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 17043571204103) (lf 878296495001272336) (lf 17181311032) (lf 17043571204103)) (node (lf 8707709976289488486540) (lf 7822284261949826400280) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1513271053890756624) (lf 123157516910646) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 132507057856689) (lf 936823494652919816) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 29139004465157) (lf 13087522846) (lf 29139004465157) (lf 29139004465157)) (node (lf 64324987297813) (lf 105563585773596) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272279) (lf 9932333076) (lf 15101272279) (lf 15101272279)) (node (lf 2056427) (lf 1044931880103510030) (lf 2056427) (lf 2056427))) (node (node (lf 10330428896601853558792) (lf 12885450816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466523) (lf 116558836432926) (lf 1466523) (lf 1466523)) (node (lf 843877) (lf 138000521805862) (lf 843877) (lf 843877)) (node (lf 3227943) (lf 127554355527716) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 15839133804) (lf 1106053)) (node (lf 1269899) (lf 14362894422) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 954862082686615592) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 138004548419692) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 40134926082057) (lf 3309923) (lf 8560172045895129923620) (lf 40134926082057)) (node (lf 57727112241189) (lf 8855446040869469945872) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874311) (lf 100067235512366) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584194667) (lf 7305577260705321746440) (lf 7584194667) (lf 7584194667))) (node (node (lf 11745222791) (lf 864780748853870616) (lf 891820483057057848) (lf 11745222791)) (node (lf 131403384938639) (lf 7084261378811794538524) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 8855401042256591503444) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 1108004264716713992) (lf 16309182643) (lf 16309182643))) (node (node (lf 7822122132367603810436) (lf 819749701120606252) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 30239992635415) (lf 954849988058611742) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126021967398977690) (lf 138003206029334) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3350935) (lf 118757188370452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3408193) (lf 127556503011396) (lf 872488965)) (node (lf 10551960982613777399830) (lf 83572547584016) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819226783) (lf 131948912115752) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 1130512371275055172) (lf 16443613413) (lf 16443613413))) (node (node (lf 765696608578928779) (lf 3408241) (lf 118759068319782) (lf 765696608578928779)) (node (lf 11611234443) (lf 8264852997332330070040) (lf 11611234443) (lf 11611234443)) (node (lf 15906513037) (lf 8264961099116549947444) (lf 15906513037) (lf 15906513037)) (node (lf 13503521126143666995246) (lf 108860778528776) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 114908697059465) (lf 810737553593761820) (lf 7674737355146901635140) (lf 114908697059465)) (node (lf 132504104607889) (lf 6420241642551826022428) (lf 132504104607889) (lf 132504104607889)) (node (lf 9002984002601856041108) (lf 1130494775062216712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 65427854778423) (lf 135249326424076) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 84023517546404981246148614) (lf 864790088998453300) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813337) (lf 8264925058224903012382) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338079) (lf 16845930564) (lf 6510338079) (lf 6510338079)) (node (lf 3440913) (lf 127553416003606) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221601413) (lf 3424585) (lf 15839461484) (lf 13221601413)) (node (lf 1466531) (lf 810727101253877776) (lf 1466531) (lf 1466531)) (node (lf 140750441906352) (lf 7822230229749414133804) (lf 140750441906352) (lf 140750441906352)) (node (lf 7986798631) (lf 138003206504528) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731940485) (lf 3391869) (lf 1071975469710950438) (lf 9731940485)) (node (lf 95119232770189) (lf 94568200896536) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040648847) (lf 131953475846196) (lf 16040648847) (lf 16040648847)) (node (lf 1657386792662138960) (lf 8560036922513145774088) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12013723795) (lf 810734798842003486) (lf 1153056758496673872) (lf 12013723795)) (node (lf 16308920467) (lf 7822230220953321111580) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164807) (lf 10403020812) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249001689) (lf 135249460641806) (lf 17249001689) (lf 17249001689))) (node (node (lf 118209782145159) (lf 1008906378532012067) (lf 118209782145159) (lf 118209782145159)) (node (lf 417835) (lf 7896071241543333707806) (lf 417835) (lf 417835)) (node (lf 141302345490649) (lf 16846340214) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522845) (lf 936831191234314262) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 7231871364596804927524) (lf 9597689991)) (node (lf 25841275035655) (lf 7822230214356251344912) (lf 25841275035655) (lf 25841275035655)) (node (lf 125908377182341) (lf 11543314476) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282160193960349040680) (lf 1130537662727225452) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9961376916589078724614) (lf 963859940119330832) (lf 1044943977013116998) (lf 9961376916589078724614)) (node (lf 25841409253391) (lf 954846689523990552) (lf 25841409253391) (lf 25841409253391)) (node (lf 16175079633) (lf 12885491776) (lf 16175079633) (lf 16175079633)) (node (lf 141303419314385) (lf 140746615619592) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 99516071190675) (lf 98966985670696) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593222676) (lf 7896161312436369653788) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564368537) (lf 1130511268542185492) (lf 14564368537) (lf 14564368537)) (node (lf 208914457788476) (lf 90169885884436) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 1261038683667202056) (lf 117653516124227) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 2056347) (lf 8855446048566051340318) (lf 2056347) (lf 2056347)) (node (lf 942147) (lf 1130512369261789222) (lf 942147) (lf 942147)) (node (lf 3375401) (lf 135250937036836) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 2097328) (lf 1597573)) (node (lf 10478164998020038606868) (lf 15033983072) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 12080021544) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 138001863180344) (lf 7047258181) (lf 7047258181))) (node (node (lf 84122371432581) (lf 3228009) (lf 9002902910864219226148) (lf 84122371432581)) (node (lf 31338833158153) (lf 6346382606463792283672) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 954858784151896110) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693613) (lf 9002677715489687502856) (lf 7315693613) (lf 7315693613))) (node (node (lf 9346855575561) (lf 954846689523949592) (lf 1098987168514752568) (lf 9346855575561)) (node (lf 8781505959783715651726) (lf 8264852999531353325596) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311307530437) (lf 131955623329876) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852679221) (lf 78074720927756) (lf 7852679221) (lf 7852679221))) (node (node (lf 7822230220957885309060) (lf 963864889196724268) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 10603528222) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 11007123492) (lf 6510321693) (lf 6510321693)) (node (lf 3514795) (lf 7674737328758622568468) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 3522881) (lf 14497136710) (lf 1409392645)) (node (lf 855771350710796430) (lf 6641530507245635469328) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187619047702584) (lf 14227767336) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547813) (lf 1130533261996294212) (lf 16443547813) (lf 16443547813))) (node (node (lf 15944059559941) (lf 3228021) (lf 891803990382542886) (lf 15944059559941)) (node (lf 1417261) (lf 810731499300388888) (lf 1417261) (lf 1417261)) (node (lf 15906611341) (lf 105565196386356) (lf 15906611341) (lf 15906611341)) (node (lf 132507192058031) (lf 129751499767816) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 114910844559497) (lf 85766739353628) (lf 972891881875308612) (lf 114910844559497)) (node (lf 8855301943827497320592) (lf 7895981168451274506268) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 65426780905495) (lf 1130511267736879112) (lf 65426780905495) (lf 65426780905495)) (node (lf 1684411688424226870) (lf 8560027917512914272268) (lf 1684411688424226870) (lf 1684411688424226870))) (node (node (lf 87421443301511) (lf 954862082686738484) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953542185) (lf 810734799177547806) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101321375) (lf 16846028880) (lf 15101321375) (lf 15101321375)) (node (lf 3326229) (lf 738672806019235862) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7231862348606289805445) (lf 3244363) (lf 2097368) (lf 7231862348606289805445)) (node (lf 88255274378863047984037892) (lf 1008885487810969616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 98967589650476) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 127557845606504) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049477) (lf 3506557) (lf 1153049059096592422) (lf 95118293049477)) (node (lf 130304007577765) (lf 7084360455804573614104) (lf 130304007577765) (lf 130304007577765)) (node (lf 130856783577230) (lf 1080963973643829302) (lf 130856783577230) (lf 130856783577230)) (node (lf 132507192107185) (lf 891809492369981448) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1220629) (lf 86866250719262) (lf 1220629) (lf 1220629)) (node (lf 31339638579221) (lf 98966515908636) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571270) (lf 1130485979371716622) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443580633) (lf 738668407972724750) (lf 16443580633) (lf 16443580633))) (node (node (lf 7896026202252887867526) (lf 105564055601216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548459) (lf 954849988058873886) (lf 1548459) (lf 1548459)) (node (lf 141302345474257) (lf 747687708499165220) (lf 141302345474257) (lf 141302345474257)) (node (lf 3473695) (lf 8560226081394077073430) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 96768029556772) (lf 10134610055)) (node (lf 88859811084653856798556166) (lf 8264961079325340647440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687883271) (lf 116559775957036) (lf 56630687883271) (lf 56630687883271)) (node (lf 13282160193960214593576) (lf 140754334629998) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9731956875) (lf 9663963152) (lf 1062963873080770640) (lf 9731956875)) (node (lf 11142328850567594852390) (lf 8265096191712208519192) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15101206673) (lf 8265105220901695832128) (lf 15101206673) (lf 15101206673)) (node (lf 9445818464107210014928) (lf 8560172030501967134728) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 117110136283283) (lf 10939334696) (lf 117110136283283) (lf 117110136283283)) (node (lf 846776247694688404) (lf 8265105201110486532124) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 761883) (lf 1130531059751780372) (lf 761883) (lf 761883)) (node (lf 17248821441) (lf 14496727060) (lf 17248821441) (lf 17248821441))) (node (node (lf 119307280490633) (lf 589891) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575917) (lf 963864884028997672) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 1130531060959739942) (lf 1990885) (lf 1990885)) (node (lf 3309867) (lf 108862791794726) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597575) (lf 3211577) (lf 15570108472) (lf 1597575)) (node (lf 846763051944411276) (lf 5756068777307456864272) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309039) (lf 1008906378532012072) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 16846094392) (lf 7315693605) (lf 7315693605))) (node (node (lf 83572078723204) (lf 3178861) (lf 1098997067341004836) (lf 83572078723204)) (node (lf 10920724715757726105608) (lf 702645109585575960) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12101424440460528091144) (lf 116559910174766) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906726061) (lf 7305586267904576503816) (lf 15906726061) (lf 15906726061))) (node (node (lf 1224988445433233416) (lf 10201096216) (lf 129756868476984) (lf 1224988445433233416)) (node (lf 97318524526737) (lf 810733698323644444) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510599237781) (lf 1130480481410842632) (lf 121510599237781) (lf 121510599237781)) (node (lf 13724904574675183108148) (lf 6051207673089068548108) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 30238650343447) (lf 11544059948) (lf 30238650343447) (lf 30238650343447)) (node (lf 855784546461073558) (lf 7822194193255813709854) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305045) (lf 16845684774) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 1153051256911921172) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 14497218640) (lf 4630683653)) (node (lf 8191210140077751713934) (lf 8855139796094808195088) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223011896) (lf 15033172008) (lf 175926223011896) (lf 175926223011896)) (node (lf 7449944167) (lf 140754334285892) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321394720907) (lf 3211639) (lf 140748628885542) (lf 86321394720907)) (node (lf 59926403915789) (lf 1080947480969150488) (lf 59926403915789) (lf 59926403915789)) (node (lf 129757137731724) (lf 1080962874132201524) (lf 129757137731724) (lf 129757137731724)) (node (lf 1080995317913796782) (lf 6125057697579801018376) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 936845489248256140) (lf 1080949679992627228) (lf 1153049061109858372) (lf 936845489248256140)) (node (lf 3691421747) (lf 6641611578635998052380) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 138003205914632) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781943) (lf 675618013189423118) (lf 16577781943) (lf 16577781943))) (node (node (lf 118207768879239) (lf 1080962877555081268) (lf 118207768879239) (lf 118207768879239)) (node (lf 11511025036863824265240) (lf 8855247890182446678046) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1843297) (lf 15570526312) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 9076536757075279380502) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4764803079) (lf 3211601) (lf 135255768875116) (lf 4764803079)) (node (lf 125906229436549) (lf 7084324422609508073488) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 100067101294636) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 138005085618292) (lf 16040911015) (lf 16040911015))) (node (node (lf 6346382602072256233604) (lf 684626312694005776) (lf 127555160834104) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 98966247473176) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 116560447045686) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363537) (lf 1107982274484158472) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 15944596496389) (lf 1080950779504255006) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987412501) (lf 100066027552796) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798002144061472918) (lf 1130512367651176462) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135256306680024) (lf 8560027918612425900046) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 13745439023113) (lf 1008911880586788928) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564843) (lf 10603790366) (lf 1564843) (lf 1564843)) (node (lf 1153045214564942040) (lf 1130512369127571492) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195173) (lf 107763145932836) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 1107982276363206692) (lf 13355901063)) (node (lf 127005875364007) (lf 7822284257551779889168) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503909063) (lf 8855446056262632734764) (lf 15503909063) (lf 15503909063)) (node (lf 7449976939) (lf 78074452492296) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938927759) (lf 734172511369134104) (lf 135254427172982) (lf 96217938927759)) (node (lf 105015240155303) (lf 117657945423896) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430150867) (lf 131954281152576) (lf 14430150867) (lf 14430150867)) (node (lf 9445818464106941382832) (lf 8560181037701221892104) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 99516071190661) (lf 131954482479144) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 123155772080156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827037) (lf 140754333892628) (lf 1827037) (lf 1827037)) (node (lf 3187075) (lf 135249863294996) (lf 3187075) (lf 3187075))) (node (node (lf 972861642219094152) (lf 1008922877850550356) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074909) (lf 819750793317302312) (lf 4094074909) (lf 4094074909)) (node (lf 1990887) (lf 140754334040102) (lf 1990887) (lf 1990887)) (node (lf 3440941) (lf 135251071254566) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 286739) (lf 3457327) (lf 13960085584) (lf 286739)) (node (lf 1286299) (lf 1080981565829988419) (lf 1286299) (lf 1286299)) (node (lf 12953559221) (lf 819754091852234792) (lf 12953559221) (lf 12953559221)) (node (lf 1925283) (lf 138002669371472) (lf 1925283) (lf 1925283))) (node (node (lf 22541666230281) (lf 3195235) (lf 140748494667812) (lf 22541666230281)) (node (lf 8486322024707295297670) (lf 8265096187314162008080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453701) (lf 7822239238048180518958) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943787) (lf 6051198663690790535176) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 810737553325326360) (lf 140753059053672) (lf 11745222795)) (node (lf 131403519221903) (lf 6346391615862070296604) (lf 131403519221903) (lf 131403519221903)) (node (lf 16309182611) (lf 15033172040) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 1044953869933412360) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136348821) (lf 810742494416699427) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772698647) (lf 819741997224230942) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056415) (lf 1130511268676403222) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 972868788909555732) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3522875) (lf 108864805060676) (lf 1597587)) (node (lf 1302559) (lf 7084234350616960499728) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 116553870278696) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 138005084799032) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033271307) (lf 3211631) (lf 96768163774502) (lf 5033271307)) (node (lf 3154485291) (lf 6715326495137909162008) (lf 3154485291) (lf 3154485291)) (node (lf 15906513093) (lf 123156980039726) (lf 15906513093) (lf 15906513093)) (node (lf 1080994218402152620) (lf 11812274184) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 97316511015053) (lf 774708756574732316) (lf 1062977062656868408) (lf 97316511015053)) (node (lf 106114751766673) (lf 1008892084880736284) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834406084) (lf 16845438984) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443416757) (lf 114358605185036) (lf 16443416757) (lf 16443416757))) (node (node (lf 47830836371463) (lf 11677491246) (lf 47830836371463) (lf 47830836371463)) (node (lf 9076653868811560468630) (lf 783713201413275678) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810589) (lf 2056248) (lf 1810589) (lf 1810589)) (node (lf 3211535) (lf 108861718052886) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 135253889826896) (lf 13221568645)) (node (lf 1351843) (lf 8264852992934283558928) (lf 1351843) (lf 1351843)) (node (lf 140750441922748) (lf 8264925065921484406828) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449927751) (lf 1130534361642156102) (lf 7449927751) (lf 7449927751))) (node (node (lf 11610988683) (lf 3187075) (lf 1153035864956862502) (lf 11610988683)) (node (lf 11068532865973856010252) (lf 7822194189957278826520) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16040845521) (lf 8855401024664405458996) (lf 16040845521) (lf 16040845521)) (node (lf 62129722695761) (lf 792724803009429512) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3422740499) (lf 89620801191966) (lf 1153049061244076102) (lf 3422740499)) (node (lf 16308936883) (lf 95667980976156) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415303) (lf 1130537656016338952) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896681) (lf 9529917454) (lf 16577896681) (lf 16577896681))) (node (node (lf 100615985488007) (lf 864791188510081078) (lf 100615985488007) (lf 100615985488007)) (node (lf 516147) (lf 100066161770526) (lf 516147) (lf 516147)) (node (lf 193520556818512) (lf 16375513115) (lf 193520556818512) (lf 193520556818512)) (node (lf 3440925) (lf 1044931880640380950) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764917767) (lf 3359063) (lf 17181868148) (lf 4764917767)) (node (lf 8412526040113556504708) (lf 8264925050528321617936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369674949) (lf 8855301941074556616748) (lf 15369674949) (lf 15369674949)) (node (lf 1908841) (lf 1130537662458789992) (lf 1908841) (lf 1908841))) (node (node (lf 25839664226311) (lf 810737552788455440) (lf 936856486444400708) (lf 25839664226311)) (node (lf 8707709974640019669132) (lf 8265006119719660945432) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1843409) (lf 131953610063926) (lf 1843409) (lf 1843409)) (node (lf 141303419347153) (lf 118756383064072) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 46732801187861) (lf 94568939094056) (lf 46732801187861) (lf 46732801187861)) (node (lf 93089501971846011145191444) (lf 954848888547246108) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123709622509721) (lf 16845537300) (lf 123709622509721) (lf 123709622509721)) (node (lf 208914994790492) (lf 140747018272782) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1261021641035644936) (lf 13087801408) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 2056371) (lf 8265105202209998159902) (lf 2056371) (lf 2056371)) (node (lf 942181) (lf 91269867438118) (lf 942181) (lf 942181)) (node (lf 3260711) (lf 129753378816036) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 15973351534) (lf 1138821)) (node (lf 1286173) (lf 15033172003) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 963869282075574312) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 138004682637422) (lf 1876069) (lf 1876069))) (node (node (lf 79791760605864921497911300) (lf 3342691) (lf 8781532974780047196196) (lf 79791760605864921497911300)) (node (lf 31338833174537) (lf 123154966773776) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453641) (lf 864786790799114286) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742765) (lf 7674512142180183867400) (lf 7315742765) (lf 7315742765))) (node (node (lf 11745353871) (lf 89620398800920) (lf 936856480001851448) (lf 11745353871)) (node (lf 7010555477762724118670) (lf 711654507863588892) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308438262509879364) (lf 117661971955796) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9224480056519836713138) (lf 140751984984072) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230220957885309074) (lf 107213927022636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424633159703) (lf 963857187447570462) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 1130531059885998102) (lf 1810525) (lf 1810525)) (node (lf 3416479) (lf 1098959680723943444) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 135253084520516) (lf 1409359877)) (node (lf 10551960982613777399822) (lf 5829873768000938803216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 864796144030826654) (lf 589864) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15906676933) (lf 1130517868833275972) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 3457393) (lf 1044931881714122790) (lf 1155085)) (node (lf 15772000427) (lf 8855148807692109463576) (lf 15772000427) (lf 15772000427)) (node (lf 15906611397) (lf 100067638165556) (lf 15906611397) (lf 15906611397)) (node (lf 16175194347) (lf 114358336749576) (lf 16175194347) (lf 16175194347))) (node (node (lf 114910844559503) (lf 819744752848519196) (lf 972886384317087812) (lf 114910844559503)) (node (lf 864788446912544912) (lf 6641602571436743295004) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002017000365523092) (lf 138000521560072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1684411689229664310) (lf 17181016076) (lf 1684411689229664310) (lf 1684411689229664310))) (node (node (lf 87421443301523) (lf 98966985834548) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953558569) (lf 8855220868584682405918) (lf 35737953558569) (lf 35737953558569)) (node (lf 6376054815) (lf 13288824902) (lf 6376054815) (lf 6376054815)) (node (lf 3457297) (lf 135249997512726) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 15973679214) (lf 11074183301)) (node (lf 1351717) (lf 819734300642836496) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 7896017206044386557996) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 1130531063778312272) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293082253) (lf 3416479) (lf 1098997067475222566) (lf 95118293082253)) (node (lf 130303739125925) (lf 783709902878392344) (lf 130303739125925) (lf 130303739125925)) (node (lf 130856783577286) (lf 8265006136212335362102) (lf 130856783577286) (lf 130856783577286)) (node (lf 1657386792527921232) (lf 8707610875103090622472) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 14161207443) (lf 819744752982736926) (lf 1108019663248212084) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 7896017197248293535772) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 138000521592844) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577798361) (lf 17181032462) (lf 16577798361) (lf 16577798361))) (node (node (lf 6715326495144419672198) (lf 12215148598) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11584834534455200006170) (lf 8265006123018195828766) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 141302345490641) (lf 2097179) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359007) (lf 140747555143702) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 972868789983297572) (lf 10134560903)) (node (lf 56628003282983) (lf 8264952072126085890064) (lf 56628003282983) (lf 56628003282983)) (node (lf 1026937276495052932) (lf 7896161321232462676012) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807456308923179341512744) (lf 140754334613612) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9961448974183116652550) (lf 1008895936393117712) (lf 1107994371796418630) (lf 9961448974183116652550)) (node (lf 61026049810471) (lf 963853888912949272) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101206673) (lf 8265096213702441074752) (lf 15101206673) (lf 15101206673)) (node (lf 141303419314353) (lf 7305793433487435923464) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 117108257235091) (lf 100066497314856) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517816152213) (lf 8265096193911231774748) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272217) (lf 1130512368053829652) (lf 15101272217) (lf 15101272217)) (node (lf 1711431637323710524) (lf 11812372500) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 84122774184073) (lf 131954482479176) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150015983770) (lf 123155906297886) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 106994141370981130044981282) (lf 1130517866820010022) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408169) (lf 17181212708) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 13288128568) (lf 1138823)) (node (lf 10478164998020038606860) (lf 16107462768) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592311) (lf 864791188308672552) (lf 4362592311) (lf 4362592311)) (node (lf 7047258149) (lf 138001997414456) (lf 7047258149) (lf 7047258149))) (node (node (lf 684626317392527492) (lf 3260777) (lf 9076689887159191650340) (lf 684626317392527492)) (node (lf 57728185999397) (lf 6641530511643681980440) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 963865983540854830) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429734148749317144620) (lf 1153002877594271752) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 44531361898509) (lf 1080947480969371672) (lf 1107994367903711288) (lf 44531361898509)) (node (lf 8781505959783715618958) (lf 8855148809891132719132) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311307530389) (lf 123159664394326) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852564565) (lf 81373255860236) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237015) (lf 1008900885470511148) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 6641602572536254922782) (lf 100617327796375) (lf 100617327796375)) (node (lf 761941) (lf 16845668388) (lf 761941) (lf 761941)) (node (lf 3547567) (lf 8560181044298291658772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3547567) (lf 127556637229126) (lf 2483134469)) (node (lf 999886538786652302) (lf 7084252365015470014480) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187619047702584) (lf 1080981565829988392) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15369543845) (lf 1130534361507938372) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957921293) (lf 3277173) (lf 118758396330022) (lf 24740957921293)) (node (lf 24741897609229) (lf 819738698689347608) (lf 24741897609229) (lf 24741897609229)) (node (lf 129757137731780) (lf 954862082686779444) (lf 129757137731780) (lf 129757137731780)) (node (lf 16175194287) (lf 134149546344456) (lf 16175194287) (lf 16175194287))) (node (node (lf 792713258540826760) (lf 107212853280796) (lf 8560226106682844512324) (lf 792713258540826760)) (node (lf 1080969475564880016) (lf 8264916049926136627228) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12618104422856248672326) (lf 1130512367248523272) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577880279) (lf 972868788372684812) (lf 16577880279) (lf 16577880279))) (node (node (lf 100615985504407) (lf 963869282075697204) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953542169) (lf 7822230222052832739358) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827031) (lf 1769499) (lf 1827031) (lf 1827031)) (node (lf 3162391) (lf 7231862349700968775702) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1105927) (lf 3293515) (lf 129757942218856) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 9664004112) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 7084369473998944649260) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 138004280311912) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537246853) (lf 3539325) (lf 108863462883384) (lf 10537246853)) (node (lf 130304812916909) (lf 810731500642664472) (lf 130304812916909) (lf 130304812916909)) (node (lf 130856783495310) (lf 12214403126) (lf 130856783495310) (lf 130856783495310)) (node (lf 141303419363561) (lf 936845488643768328) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 15944596496403) (lf 86866250981406) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325255864371) (lf 7084369465202851627036) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191327264458147414166) (lf 10403037198) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248887001) (lf 7231862345302922264590) (lf 17248887001) (lf 17248887001))) (node (node (lf 7896026205551489900678) (lf 954868685058244672) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548443) (lf 963857187447832606) (lf 1548443) (lf 1548443)) (node (lf 141302345441489) (lf 138000521789476) (lf 141302345441489) (lf 141302345441489)) (node (lf 3490079) (lf 91270471270436) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 891809494249029668) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 8855256889685120040976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736542807803314182) (lf 8265105209906579554348) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175145191) (lf 5460866824533992112136) (lf 16175145191) (lf 16175145191))) (node (node (lf 87420906365063) (lf 10939924496) (lf 1071971072335528016) (lf 87420906365063)) (node (lf 11142328850567594852366) (lf 116558433779736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16174948497) (lf 8855401031261475225664) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464107210014896) (lf 1153029265873731592) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 86321931657349) (lf 116559171977256) (lf 86321931657349) (lf 86321931657349)) (node (lf 1098981675319574692) (lf 8855401011470265925660) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778323) (lf 1130533258775068692) (lf 778323) (lf 778323)) (node (lf 141303419248833) (lf 127553281785876) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 84122707067016) (lf 1597512) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362575901) (lf 1008900880973791272) (lf 4362575901) (lf 4362575901)) (node (lf 1876163) (lf 1130533259983028262) (lf 1876163) (lf 1876163)) (node (lf 3326251) (lf 114360350015526) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 15838576696) (lf 1204363)) (node (lf 990878240020267148) (lf 5829855753602429288464) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309023) (lf 105557948629032) (lf 4228309023) (lf 4228309023)) (node (lf 7852564549) (lf 127553751547960) (lf 7852564549) (lf 7852564549))) (node (node (lf 83572548509830) (lf 3195245) (lf 1108004266595762212) (lf 83572548509830)) (node (lf 10920940896786378440740) (lf 8264843990133075312664) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12101532530700077023240) (lf 8265105211006091182126) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16175177957) (lf 7674521149379438624776) (lf 16175177957) (lf 16175177957))) (node (node (lf 1225023080250851340) (lf 13087473688) (lf 130856380121144) (lf 1225023080250851340)) (node (lf 132503030849709) (lf 864776894657396764) (lf 132503030849709) (lf 132503030849709)) (node (lf 134704738771141) (lf 1130481580922486792) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662549) (lf 90169349013516) (lf 16443662549) (lf 16443662549))) (node (node (lf 47830836387863) (lf 11543273516) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989974220161190) (lf 7895981169550786134046) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843421) (lf 1441819) (lf 1843421) (lf 1843421)) (node (lf 3326217) (lf 90170020102166) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 127557308317776) (lf 4630814725)) (node (lf 303139) (lf 85771570872336) (lf 303139) (lf 303139)) (node (lf 141300197744817) (lf 16107044904) (lf 141300197744817) (lf 141300197744817)) (node (lf 7986815079) (lf 1130517868967493702) (lf 7986815079) (lf 7986815079))) (node (node (lf 95117487743115) (lf 3252619) (lf 7305793449980110340134) (lf 95117487743115)) (node (lf 11068316684945203691532) (lf 10200875032) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 129757137633420) (lf 12080185396) (lf 129757137633420) (lf 129757137633420)) (node (lf 1974385) (lf 738665109437841416) (lf 1974385) (lf 1974385))) (node (node (lf 936845489248256136) (lf 1080971123422527516) (lf 972891882009526342) (lf 936845489248256136)) (node (lf 7717953587) (lf 7084333436405832597532) (lf 7717953587) (lf 7717953587)) (node (lf 135804250415315) (lf 1044920334828765192) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577650871) (lf 8559964868217642598414) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782161559) (lf 12080021539) (lf 118209782161559) (lf 118209782161559)) (node (lf 11511056563710483300376) (lf 98966650126366) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1585320401457348688) (lf 16846225512) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408153) (lf 792724803948953622) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543626759) (lf 3244369) (lf 17181802604) (lf 1543626759)) (node (lf 810742502000967812) (lf 8264916043329066860560) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 864785691287486508) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 138005219836022) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 734172510832263184) (lf 129754184122424) (lf 1171471)) (node (lf 6936768500368374268044) (lf 7084369463003828371480) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843385361) (lf 8265105215404137693238) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363505) (lf 140749300629512) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 29139004497941) (lf 10603487262) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638464533) (lf 7822284264148849655836) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 138003205963790) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753999036632) (lf 1153012773601722382) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 31337759301653) (lf 1008913531800387648) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564827) (lf 7896161313535881281566) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942032) (lf 138003206144036) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227941) (lf 108862657576996) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 140749300858916) (lf 13356032135)) (node (lf 819750800901554310) (lf 8855301925681393827856) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430036103) (lf 123156845821996) (lf 14430036103) (lf 14430036103)) (node (lf 7315742795) (lf 6051171642093026263048) (lf 7315742795) (lf 7315742795))) (node (node (lf 10671497359) (lf 702645109250031640) (lf 17181638832) (lf 10671497359)) (node (lf 97318524477583) (lf 8855446045267516456984) (lf 97318524477583) (lf 97318524477583)) (node (lf 16309199059) (lf 1080980466318344264) (lf 16309199059) (lf 16309199059)) (node (lf 9445818463007429755056) (lf 1153030365385375752) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 117108257235077) (lf 327715) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098981675319459988) (lf 131951865233436) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810643) (lf 10403102742) (lf 1810643) (lf 1810643)) (node (lf 3195139) (lf 17181081620) (lf 3195139) (lf 3195139))) (node (node (lf 118757524684936) (lf 1080980466318344259) (lf 118757524684936) (lf 118757524684936)) (node (lf 499765) (lf 864786790262095912) (lf 499765) (lf 499765)) (node (lf 1892547) (lf 11812429880) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 17181229094) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 548883) (lf 3162419) (lf 1769648) (lf 548883)) (node (lf 1302683) (lf 14362632278) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 864790088797028392) (lf 12953559213) (lf 12953559213)) (node (lf 1990851) (lf 16846094512) (lf 1990851) (lf 1990851))) (node (node (lf 40133852274697) (lf 3228003) (lf 7305793448880598712356) (lf 40133852274697)) (node (lf 31338833174565) (lf 116557896908816) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259987013) (lf 7896026214343152943150) (lf 57729259987013) (lf 57729259987013)) (node (lf 1126030764565946538) (lf 666607515399782408) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 96217938911367) (lf 810731500307120152) (lf 1071986465498316908) (lf 96217938911367)) (node (lf 96218744414351) (lf 6420178592157042720796) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929188018558074372242) (lf 16107044936) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662515) (lf 1062968268442927112) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283269) (lf 810742501865848876) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424767508519) (lf 864777994169024542) (lf 65424767508519) (lf 65424767508519)) (node (lf 1826971) (lf 1130512368188047382) (lf 1826971) (lf 1826971)) (node (lf 3318163) (lf 891794094777892884) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 114362363281476) (lf 7158066364012550996100)) (node (lf 10551816850382935736334) (lf 7822104113566684741648) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819292335) (lf 117653516124200) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 138005219033144) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 3285391) (lf 891809494383247398) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 7084261376612771282968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027366541) (lf 131953073193006) (lf 14027366541) (lf 14027366541)) (node (lf 1957999) (lf 9127264264) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059469) (lf 878296495806578716) (lf 140753058463800) (lf 114908697059469)) (node (lf 132504104607917) (lf 1080949679992406044) (lf 132504104607917) (lf 132504104607917)) (node (lf 8117540287063797563540) (lf 1130493675550572552) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1103514964915290292) (lf 127552744914956) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 47832447049751) (lf 13087653934) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558581) (lf 7822203200455068467230) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826911) (lf 13153894427) (lf 1826911) (lf 1826911)) (node (lf 3244303) (lf 114359276273686) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 17181573200) (lf 10000375941)) (node (lf 1368227) (lf 86871082516496) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151792) (lf 95669054717996) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449927719) (lf 1130537660177088582) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321394720901) (lf 3219847) (lf 1044953871946678310) (lf 86321394720901)) (node (lf 97318390292645) (lf 8264916047727113371672) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730767) (lf 117659824472116) (lf 16040730767) (lf 16040730767)) (node (lf 1657386792662171752) (lf 747672308692598792) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10134659219) (lf 86865915215902) (lf 1044953874765250640) (lf 10134659219)) (node (lf 12282388627) (lf 7084360458003596869660) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 1130538755527983112) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896665) (lf 114358739402766) (lf 16577896665) (lf 16577896665))) (node (node (lf 118208171532423) (lf 954863182198366262) (lf 118208171532423) (lf 118208171532423)) (node (lf 516139) (lf 864777994706092062) (lf 516139) (lf 516139)) (node (lf 193520556802128) (lf 16846323828) (lf 193520556802128) (lf 193520556802128)) (node (lf 3473693) (lf 1107982275423682582) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3408215) (lf 17181884534) (lf 4765048839)) (node (lf 1368103) (lf 95667175669776) (lf 1368103) (lf 1368103)) (node (lf 14295801989) (lf 105564659515436) (lf 14295801989) (lf 14295801989)) (node (lf 62129453998121) (lf 1130538761970434152) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 25840603766799) (lf 89619861930000) (lf 118760410579012) (lf 25840603766799)) (node (lf 8707709976289488437388) (lf 8855301930079440338968) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1974481) (lf 1008911876090298432) (lf 1974481) (lf 1974481)) (node (lf 141303419347121) (lf 1044909887320424456) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 83418980840614172431630340) (lf 107213926793256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 963856087936204828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564384921) (lf 1130493676355878932) (lf 14564384921) (lf 14564384921)) (node (lf 208914994790460) (lf 1153049057485979662) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1261038683667218452) (lf 116559171977288) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1400987) (lf 8855401012569777553438) (lf 1400987) (lf 1400987)) (node (lf 942183) (lf 137999849816102) (lf 942183) (lf 942183)) (node (lf 3309863) (lf 130852890460196) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 16376004724) (lf 1204357)) (node (lf 10478020865789331144716) (lf 15033720928) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12684992669) (lf 1008905279020367912) (lf 12684992669) (lf 12684992669)) (node (lf 7315726437) (lf 138005085290612) (lf 7315726437) (lf 7315726437))) (node (node (lf 79791760605869319544422404) (lf 3178857) (lf 9076680879959936892964) (lf 79791760605869319544422404)) (node (lf 57728185999399) (lf 131951059927056) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259986953) (lf 8265006131814288850990) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584194661) (lf 972858892499451912) (lf 7584194661) (lf 7584194661))) (node (node (lf 6420178585566483398790) (lf 83567716098072) (lf 118760409694264) (lf 6420178585566483398790)) (node (lf 8781505959783715651750) (lf 7822131141761518780444) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544200348022960848916) (lf 8855446078252865290324) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007157) (lf 8707908112678497615880) (lf 2007157) (lf 2007157))) (node (node (lf 7822230218758660702340) (lf 954857689941966892) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93694038668630720082395158) (lf 1008893184392364062) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321749) (lf 140747554906134) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 7305793440084505690132) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 3473729) (lf 17181474884) (lf 2483101701)) (node (lf 86441664369572064459407374) (lf 702640709391581200) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 1008922871206674472) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 138003206406212) (lf 15906676901) (lf 15906676901))) (node (node (lf 15944059559947) (lf 3482023) (lf 1107982276497424422) (lf 15944059559947)) (node (lf 11745452171) (lf 86871619387416) (lf 11745452171) (lf 11745452171)) (node (lf 14832672909) (lf 7822284277342989189172) (lf 14832672909) (lf 14832672909)) (node (lf 132507192090799) (lf 14496628744) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 97316510998665) (lf 819740898585133084) (lf 8560181070686570725444) (lf 97316510998665)) (node (lf 1080969475564880044) (lf 7084324429206577840156) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9003002018649834291348) (lf 85221278416904) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1684411689229533238) (lf 738667308461096972) (lf 1684411689229533238) (lf 1684411689229533238))) (node (node (lf 100615582834835) (lf 107214463893556) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558553) (lf 95668115193886) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101321431) (lf 16845946950) (lf 15101321431) (lf 15101321431)) (node (lf 3522833) (lf 17181098006) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3539273) (lf 16376332404) (lf 13221666949)) (node (lf 29140078370853) (lf 864770297587630096) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 8264952087519248678956) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 1130533262801600592) (lf 16040927463) (lf 16040927463))) (node (node (lf 10537279629) (lf 3441021) (lf 1108004266729979942) (lf 10537279629)) (node (lf 103915728511141) (lf 8264925054926368129048) (lf 103915728511141) (lf 103915728511141)) (node (lf 122059750949006) (lf 105565330604086) (lf 122059750949006) (lf 122059750949006)) (node (lf 132507192107241) (lf 1153012773199069192) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161436819) (lf 864780749256523806) (lf 1153055660864077932) (lf 14161436819)) (node (lf 1482805) (lf 8264952078723155656732) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 1130531059214909452) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248985321) (lf 6125057700878335901710) (lf 17248985321) (lf 17248985321))) (node (node (lf 7895918115861830975622) (lf 12214362166) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564861) (lf 8855301933377975222302) (lf 1564861) (lf 1564861)) (node (lf 123709890961617) (lf 2097307) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408159) (lf 7674728322658879438870) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208302727) (lf 3440987) (lf 8560036937906308562980) (lf 11208302727)) (node (lf 30239724199943) (lf 8855247882485865283600) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630279) (lf 8265096202707324796972) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 1130537662861443182) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 87420906365067) (lf 1008913528579162128) (lf 118761215885392) (lf 87420906365067)) (node (lf 61026049777679) (lf 1080947480969412632) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948497) (lf 8855392024062220468288) (lf 16174948497) (lf 16174948497)) (node (lf 132506789224625) (lf 7674728314962298044424) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 99516339626131) (lf 107214597963816) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915996881045) (lf 8855392004271011168284) (lf 103915996881045) (lf 103915996881045)) (node (lf 1008925627905638552) (lf 1130517865612050452) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 17248952545) (lf 9932570644) (lf 17248952545) (lf 17248952545))) (node (node (lf 119307280507029) (lf 589859) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548349) (lf 131951999451166) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 138003206160422) (lf 1892581) (lf 1892581)) (node (lf 3424553) (lf 11812519974) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204359) (lf 3473719) (lf 13959299128) (lf 1204359)) (node (lf 85837127663780156267462668) (lf 16107044931) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592303) (lf 100060390408232) (lf 4362592303) (lf 4362592303)) (node (lf 7852630117) (lf 138002668585016) (lf 7852630117) (lf 7852630117))) (node (node (lf 684626317392527492) (lf 3309929) (lf 1044953871812460580) (lf 684626317392527492)) (node (lf 57727112224777) (lf 6715317487938654404632) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 11677532206) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175177963) (lf 82472499068936) (lf 16175177963) (lf 16175177963))) (node (node (lf 44531361898505) (lf 10200834072) (lf 1044949469739221048) (lf 44531361898505)) (node (lf 8781505959233624260750) (lf 86871887822876) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 131955757547606) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852564533) (lf 666609714423037964) (lf 7852564533) (lf 7852564533))) (node (node (lf 17044108140563) (lf 1008913530458210348) (lf 17044108140563) (lf 17044108140563)) (node (lf 105015642742935) (lf 7084324430306089467934) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820701) (lf 11140382747) (lf 6241820701) (lf 6241820701)) (node (lf 3522823) (lf 8560226080294565445652) (lf 3522823) (lf 3522823)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 135253218738246) (lf 4630618117)) (node (lf 999903581552459926) (lf 7822122127965194256400) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 175926223028284) (lf 14362001448) (lf 175926223028284) (lf 175926223028284)) (node (lf 9003074085041038983332) (lf 1130537660042870852) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957888517) (lf 3309941) (lf 1044926379994841126) (lf 24740957888517)) (node (lf 59926403964965) (lf 864774695634141208) (lf 59926403964965) (lf 59926403964965)) (node (lf 120960239304844) (lf 963869282075738164) (lf 120960239304844) (lf 120960239304844)) (node (lf 16040943791) (lf 135249057988616) (lf 16040943791) (lf 16040943791))) (node (node (lf 936828446616682632) (lf 954852741669879836) (lf 1044953873959944260) (lf 936828446616682632)) (node (lf 1080969475564863632) (lf 8855211860285916020764) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12617996332616565440534) (lf 1130517864806744072) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577880247) (lf 82472901722126) (lf 16577880247) (lf 16577880247))) (node (node (lf 118208171548823) (lf 1008905283517022260) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339638497305) (lf 7896017198347805163550) (lf 31339638497305) (lf 31339638497305)) (node (lf 14967038111) (lf 1769627) (lf 14967038111) (lf 14967038111)) (node (lf 3211543) (lf 8560027923010472411158) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1543577607) (lf 3342667) (lf 135255500439656) (lf 1543577607)) (node (lf 99517413499013) (lf 6420241635954756255760) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 7896026213243641315372) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 138004548747372) (lf 16577847527) (lf 16577847527))) (node (node (lf 11610988677) (lf 3383707) (lf 114361021104184) (lf 11610988677)) (node (lf 130304007577741) (lf 8264952076524132401176) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 7896161326730020814902) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 118759068073992) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 29139004465171) (lf 954849988058832926) (lf 29139004465171) (lf 29139004465171)) (node (lf 29140480991253) (lf 7896026204447548293148) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571222) (lf 16845488142) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140753999134952) (lf 7305649321597894688782) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 7896026205551422750854) (lf 954868679756505152) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056381) (lf 1008893184392626206) (lf 2056381) (lf 2056381)) (node (lf 9445746397716005191888) (lf 90170355810340) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522847) (lf 11812503588) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 118759068303396) (lf 13355835527)) (node (lf 88859811120685952352403462) (lf 100065222246416) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 8855401020266358947884) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145189) (lf 76974940848136) (lf 16175145189) (lf 16175145189))) (node (node (lf 96216999387271) (lf 9664225296) (lf 140751448440912) (lf 96216999387271)) (node (lf 97318524510375) (lf 8265105198911463276568) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 117660629778496) (lf 1728595) (lf 1728595)) (node (lf 8892402629997261095088) (lf 7674737322161552801800) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 99516339658901) (lf 123156241842216) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098981675319574676) (lf 117658213859356) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 778267) (lf 1130534358286712852) (lf 778267) (lf 778267)) (node (lf 141303352131776) (lf 129752305074196) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 972861642219094152) (lf 963886874261880899) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 532541) (lf 11543085096) (lf 532541) (lf 532541)) (node (lf 1876131) (lf 1130534359494672422) (lf 1876131) (lf 1876131)) (node (lf 3375405) (lf 14496874534) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335435) (lf 3391803) (lf 15972810808) (lf 1335435)) (node (lf 990895282651873428) (lf 6420151563962208682000) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228243487) (lf 954868679756480552) (lf 4228243487) (lf 4228243487)) (node (lf 7852564517) (lf 138004279394360) (lf 7852564517) (lf 7852564517))) (node (node (lf 83572548509828) (lf 3244397) (lf 8781695104366632828964) (lf 83572548509828)) (node (lf 10920940896786378440712) (lf 8855139800492854706200) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12101532530700077006856) (lf 8855401021365870575662) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 132507057823917) (lf 8559964864919107715080) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1225023080250851336) (lf 711654507528044572) (lf 134154915053624) (lf 1225023080250851336)) (node (lf 106114751783057) (lf 85766739132444) (lf 106114751783057) (lf 106114751783057)) (node (lf 119311307415701) (lf 1130484879457419272) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662517) (lf 91268860657676) (lf 16443662517) (lf 16443662517))) (node (node (lf 47832447000599) (lf 1008901984982138926) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974220161174) (lf 8264916051025648255006) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101304989) (lf 1441947) (lf 15101304989) (lf 15101304989)) (node (lf 3178765) (lf 91269531746326) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 129756331606096) (lf 9463472261)) (node (lf 319523) (lf 711647908646338576) (lf 319523) (lf 319523)) (node (lf 141300197728433) (lf 6641611587432091074604) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047274567) (lf 138003206422598) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731940491) (lf 3277175) (lf 972885282792177702) (lf 9731940491)) (node (lf 11068532865973856059428) (lf 6641602569237720039448) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14966988999) (lf 8265096207105371308084) (lf 14966988999) (lf 14966988999)) (node (lf 62129856946281) (lf 972867688592605192) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 936845489248239752) (lf 10940022812) (lf 8560226107782356140102) (lf 936845489248239752)) (node (lf 92487031301390908245950482) (lf 7895990175650529263644) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748119) (lf 1130531058946473992) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805995245751) (lf 90169483231246) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615985488019) (lf 12080930868) (lf 100615985488019) (lf 100615985488019)) (node (lf 516157) (lf 819741998432305182) (lf 516157) (lf 516157)) (node (lf 1585320401457348688) (lf 15838961772) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3424537) (lf 7305658333195195957270) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 135255903092846) (lf 2617368583)) (node (lf 1026919682631049378) (lf 94567664025616) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11953940559313576148996) (lf 7822284272944942678060) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 17181925592) (lf 16577781927) (lf 16577781927))) (node (node (lf 17043571204107) (lf 711647910458277904) (lf 130853695766584) (lf 17043571204107)) (node (lf 8707709976289488486564) (lf 8264961083723387158552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192721) (lf 8855401025763917086774) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419347177) (lf 882780298319167496) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46731190542357) (lf 10940039198) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325255864357) (lf 8265006121918684200988) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564384981) (lf 1130533258372415502) (lf 14564384981) (lf 14564384981)) (node (lf 140753864818904) (lf 96766553161742) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 31337759301641) (lf 12885426211) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056383) (lf 8265096195010743402526) (lf 2056383) (lf 2056383)) (node (lf 1153045214564909264) (lf 1130537657895387172) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162407) (lf 114360215797796) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 891802890870915108) (lf 7305658333200028598407)) (node (lf 1035927981531652258) (lf 105562780467216) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15503777927) (lf 131952938975276) (lf 15503777927) (lf 15503777927)) (node (lf 7315742763) (lf 792711608869699592) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745239183) (lf 89620398538776) (lf 1062977067220303976) (lf 11745239183)) (node (lf 131403519221927) (lf 123155503644696) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916691) (lf 14227767368) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 972891877848776712) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136316053) (lf 1335336) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 774706000279437342) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 16845553686) (lf 2056413) (lf 2056413)) (node (lf 3219847) (lf 7305649324896429572116) (lf 3219847) (lf 3219847))) (node (node (lf 118757524668552) (lf 14228414548) (lf 118757524668552) (lf 118757524668552)) (node (lf 4094009373) (lf 954858784151683112) (lf 4094009373) (lf 4094009373)) (node (lf 1892515) (lf 16845766712) (lf 1892515) (lf 1892515)) (node (lf 3506477) (lf 1441848) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p36899 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4966325925888db115c23647338f861f3a397c2b107d9179e39985e70e5d11b6027846ca57308fc3268274a56f209c4249252a56b0bfc8ff4897912e19ba44cc8990fd14a661c2836110324a62959c51f0315150e30086ba8a7f150c29f858aa56319bc91ed22f111d156e22c923c8ab315642c1855aa55f1584956c4fb0aad4aae318851d247d45e622b91789133209c44c866aa55319242998476a54f49f402d8897011e1e6e439879aa54b07c4951c06d01350e8e32e807109050e861d083d90745486e11e921aa53308fc94c52a1847e0e1c14782751c4a19c23d3c8bd0f4d4a7e30385fb0a8e120a94ec00f0016073294dc00b039d4a66320806304e91ee645387b886fb13b490e437986fa0f441bc51c380fa470a94bc4eb252b16c42ee4c4987ee100462441d5a03207847b941d183aa005c0e85293a5264a547f1829320354a5614b82991fb14a4e7588ea7052a3a82948d0651fda0d8c7be528f9d063ad41b18ea0a51b0914024825ca51710642d5844aa5130edc1d483b315b94a1e7b9901903ba3ea2942c14703114a0e00e80c323014a06161927f91a21ff645787fca4fb18fc337527b854a0bd293cc63504c9145e28b858aa4ef029c06d52758206009a939c427073549c60a381cea4df17bc2f886baa4db209c44c477b8c5a46d2129c77b111d00d611e80350576094a935c147031d49a60c28376a4cf029c08750f58b6a162a879d0f321ea1afc8785239879a48e4464519d840e46742c5526382e2498a142c2470cbe0a12932c57b099917862d884cc8bbf17842bd85de904b0f3441a8824902b230c40a52638b4610ea11cc42b047108861028220a4c3108c35d525f8b66176292ec4fd0e19496e12482ab004d49661c38274a4af108c220477b8ef620fc23a52558032182a929c64d08eb114423a430386061aea928c45100ce11da45ac8a71169493e1a083eca49b07c4906524b848e196c3055249829a14fc28352478b62133a922c65b00de0a023edc513247d1e663ed88c70f3138968bb888e9af338941ae8d78a4871434920c8cf10c3230c430523f88ae48f6022846ca477182c3b087090b1548e646b881c9197105c219478d91961e3491bc8770b8148d61fa8434a4670fdc3b352318b221d9222fc44f08bd48be462883ea45b3f5c804828b1fdd48ae2c084b6a4530e1c60b522780da025a912c071099d488e1fe8766a443113c309849108bd487e16483eca43b16c42ec521b86ba185401c8254a43308fc031838504e620661dd87df118a2062054c2a90152043a90bc147031548560db85b7047545ee214917a8897112c2e05213840610740cd822aa3e3105c8f8521187ee16442d4920f8b86112e21b844990fa21fc4184237840e08da0c9c78f0fa106360c6800f0325027e22583cf0891027604f800b01394836036809c8eff140c26185548efb00243bf877ca4170c648d5520990f21efe46187bea40f18a433c52058c2a094a901c247050148061238661050147fe1238655050147f60548307021d47ee2d084baa3f31c943ad51f788b2194c24151f586820e728f9c04f031d47c61fb843690371ecc40d51ef918a223a13ec24704f947b622b846ca3d7115c1228051004d22de2d0858a9147231445147878f0e22da8f4c8910f67231c3ed478b8f161eca8f3c0270157082c05551e585f60bdc1f651d78b3a139425b47958fae170c3ca88808f9b475c3e651e38cbe0a0a8f0c2470509477e0a581cca3bb051c0e6515b8b3e456a8edc10d06254766207821ea3af235c43a51d5830605c401351d382da05f4013421f8b46087a8e8c5a10a4d473e26384cb2061473643485c2a39740147a184c3200508e62dc8207021a08e28dec2052379472612386610509471e20484468f4722f43d151bb840a46ea41dc16710761ec645387b0913f22f444f48118f2a20428e2c8c71071470e3308282a38321d4432c8d710c946fe3e188768ff323343fc4869a2d221da3c7c78f10d146f62d291bb881208828dcc407234945762d2915ca36f20e44638890a36b1a0435251b3901e230c46751b185520c3a8d7c79311a546b60568689234922ae46586910f1a22ac36648ad830e119c29747918f2222b28c9c3ff232546ae2038440a353035411051a78492092c1f651a585520b8a8d1c28b1fd50e4e20a8392a34320ac3e1c8cd0f85467e8c38432a33b053411b480d919a20328cdc45b0b1514e627c8538a333035c12b82e4a2d745ac366519782a61c3c29451958d220b0a8c9c59923231a443b5518f86824636154840b07d9462e1008599042546260a981e6a30f45a44155185881a05dc21d5183866a0b8a8c0c221043a10340c7517f84d23fba1c9c33b072545f62cc8768a2f7081c0da8236a2f318c42365177918a1f7a8bac0e71e8545ce21988338f2a20ca441c77b110617b2402c8af1009200646b8800a2e3051c013516f840e08e28b6c4fb0a5145ae4559169919a232a8b3c203083210dc11691659052458e46b87cc8fab21fc3ea5161815a0b8a8afc4050881457610280d922b7103c1105159882e455e1fa8201086e02d441882150f271e4c3e45155840202d410a811d0f531f0c46687a8843f08140bc821e8877081410f443988760efc21c51538402164c1fa82128b8f080c2d58419045517162e385710b8945461d784150871) (ReplayFast.packedGroup 6 0x3d6c3eb8f4e8ce70e843398fd91fc61f5c7ea495381d6254c7db4fbb9f7642467ee84851fb53eee03891f71fb612447f14fb78f4e1e027d8cfb709223ed260bc2ff24891f5e1c2828f182d19ce7db8fb31f6a3eec7d8861300be22322bcc7d70af119c698f86730c4e4c947f081f325563f7c84884d110fa04ec3384673a63e422c98e8fe103e64aac2688f9d1fbe42440ec8671012204ec8d48fe31ed63f647f492991fa919c61bc8a691fb23dac1b08fe88bc719cc2f18670a65716cc11a532980be08fc7b58f1d1f3a050401980a10ef94816902813aa3873f547ec91c3070a3e728e1d1c3051e3f8a8e1d1c31fb94c9e31684ba8a47148c8bc531d808a01c498e532580e247da98fc045263e189c8f6856b1fc14c8e313932190fa134298fcfdf263e01c497f531f9fbe4bfc022931da116120c1d185ef23da15ac0fc85230eb54c6e2dc8234a6330e141c38fbaa5a74b4c22f4f578d9e19e27aacf57090a3d52986c779106d424679f81151e39422e986800f00da235c0f88fe08fc71f8c13b4f33a116424424890869e633ccc2488f30a62f458c11553158cb2120a989cf5b09163d5a988cf5b09223d52835d06f092241aa987c75f0e0a1d72845c48b090a422a986d2a51fc1334e6698aef075632ea985c583099d4bfe7f1848b1fb94bf605d8026a5eb1dcc04f52d98eea027a954c5b322dd4a9e2cf821ca54316742ee52598b62134a902c4d123530bfc8cac65b240546063b8809ea2ab1ec400448d7839e074c466c429118f16e48b748c58e9e027a461c661090522fe2c985c0917b190495048af891e4a9a456c2052301229e1ff9154911b190492c488b88024652444c07525fd221e01f92fc90ff01ac97a487d8c9e4b72325c3870c9521ce02c92d890e31144954486f8dba0c0a11ec23d240921b62d088ac8427080410942278406089a116c203045920d62d291a884a308f41284255847a095210ac2010429085e1008216841f0804107421184020842231c44f08c50e4e1d38392845f080c117422b840608aa114c203045109de11f827684e708fc139447988a211e2034c83500d11f5e41a87d68f9720d43e547af906a1eba413c87f10f91e0e41387828f13209c3c4480790e6201a3c2c8730f09211e4398846909b22bc42647f1915e1fc23d6c8af0f59212e461884a901f230c40747ef91861fba410c8cd10411fce46687f29047235c411481391ae204a3cbc8a70f2d21ae45388be903f22f440f485d917a21723d0c8c70f4120264628808867f231419f4779918a1de22f6c88d0bd9215e44585ec90ab22242f64853910e17b22bcc8710af121464378578904721ac2bc482190da15e2250c8570941207e42984a090132144250480790aa12821e6c82307991fd641083cc8fe7207c1e6433f900e0cfa3cbc809067d0a9e3f982a68f071fd415340698f2e01a2004c78300111e063c080088ef31de400447858f0a00223c4c78900114c2630086a4a577081495d52bd80c24af2983c59f24bd4a7e03d929ea573019c95c43a388b20e8a93cc24524f149161239244a4bb1d8492e40358c3600d2924c45b2491494e0339252a42b081c90a521b852a486a905c42324154c1632a9206a3fb01d48fe515b840a456a0a8c20902a11c363b0870c84ff091c13f421b840a086a10ec2050439088e102822284cb09141324263848a098a12fc24504bd098612282608d0f1d8c343448388b2120a1a6c24b0699141e22d850684bb091412e4235840e08d211dc207047508ce1038232a2fb100c8be51e380f2478a460c65d1181472603e91c8a6070f841ed839c8503009c2fe8280a41b04a49065301835a009a97fc12901314bf60978094a5f719943ad42758c8208fc712827485cf01bc12382fd05010b8617083d305cd4be635a86f6a5ef054c0fc52f582520252979c6bf0cd14bc639e8556a5df062400e80daa59303fc09d51ef8af6133a23bc63f08ee47bc93e518f884e463a41fc04501351f263e483cd10fe208a3f4c8270fd11f7e14792c888ef08fc22887df107e09d423b837f0a62074a976c1f300824ba2975c0452549094e31f8252a5330a3c94c52e980de026a92cc28f24b23896712866ea3c7091c1cc91e2a47b48f433652e7871214cc66852e58b721332941c5a525054b8e43b885f919a217a290d1a10861145e290851688c3113c23052e1847e09d2964c23f0c824b2295fc63f08e949b608280268f3b1e74936866c8a9f153c95f45158a2a162a96fc4c90b15230622c807b0aa2120a45dc5a10a51192e14680590c95221639e883c8f770dfc41e46438c8619ec39888bb1182231c41388850f7617b400281aaa5bb1b6433c52d983c20d8496c489d918e227295ad2b509a14b6e30e850b0e354b66146838710324962966c1f325994b5e313846d8a3e11b240ec8d7103a0f3296ac40b06f54b4e2f18474a56f07cc0208096a387019c95b92b8907b091c8e1464b8c96496437f8731107a1fa2968c73d074114be0f6809a8a5714ac2be852ea56f4adc3f452cf880e0b72966c04101354b2e39e8558a577168c10e48399072231c03392ba8f6b23143da52c9870a09d2963c2e90d55496611f9258a58b19ec34a52c38bfa4b062ff8026895f12bc2c552bf8a96162a95ec64508e920f641388c08507091c14147878f0e20f295dc84124a5)) (q (ReplayFast.packedGroup 6 0x4ffe23784d4a7fb0c7c8af53fb854a0b0a9fcc59f27c94fde40787faa7eb13bc09e53f386764fc638c8366a7df13bc35a80ff09a54fb64308510a4e709e493953eb8f0a215a34cc69f0d32182a9f4c70f22f94f9e1d988caa7cb1dbc94b53e38ada4f863b785df89d6177a9efc42108814f762cd93db8ad20df29ecc3fd0e321da29d9c40f019a086c0b481750122009c92d93b3025202aa9ebc4ed0bb94bde0ca92f6a7a713cc2ce85d8819303249e953d5876610ca9e9c0bd004d4f4607980aaa79f0d041bb53cd896e4f2e31691eca79310cc9e3d1870ed54f162cd837ca78705fc294436787fa0d9c3b453c1902a1f429dfc65b04fd4ef62cf843aa77716c427585d8a76f103c9db53b989fe0542431c27901ee0c32408c86310220daa9dbc59f26e14ece066821b27660b8a9dad3b105b94ece16e8175276318bc13153af880616649d6c6890ed54eae0bb8376a70b101c18c9384a75313ec2aa53a78e1e0dda9d2c32723014e8e27685dea74313b494a539f8aca48729cec17f06ed4e6e03a8026a73316c42ed5231a2d248c29cbc6a101a20b8a9cac5b322f54e4e348919324fe0afa9bdc42b26f54e460ae821286cf46cc1b3538f87c20b7a9c6c18508754e2e430850ca71316bc2b185daa70f0c7c9c2c423088d4e0e2118312a7030adc3f9537f867620729bec165042d4de62b49378a6f703ec95453798b36176a9bbc0fb06254dd632a827ea6e71ef40f15371819a08823dec7c30f794dbe026825ca6db18a412f536b84be09742f7800b24054da62cf8220a6cf1084222536583da49c29b1c62926c3010c13043bb8c3e0d7c1dd4219808e064410282190b1545c60399170832f142c0cb4fbb80ea3eea9afc6410cdd4d7640e87f705851b5e36b8678a6b701241305359903a23243b353578c66097a9aac43d07d94d4e31386788a8318d42a053518b6e45ba383c70706994c4631a805126214d3e026863306e2098a9a6c02d03c222ba44bc42122bd1e762a388c28a8301448f6408d805618ec08c86c30f3a023229dc5410a76162a3cdc79b112d3f9e1778fe6908718ec4214523809e148a30fc35f0c3d4d2e46a876c8c3f187c12a53498c42117a9a3c6530cf1206e1a0839e8777206c1dd47798ef21e7c05c534583e2489a55ac38515694d0e02192a4a683018c1c292e0a67f121c0328670a67b18cc1315323807a121c9918254a36f46dc448533b8682109c1cf53398af6155a99bc5ef04c14cd620591a4a667034425c533183620542997c1af24b54ca63148260a6471ecc448927ca64313ec87a47a78f4e19b2989c1ed01290ef61ae921b10360ef2988c2832406098c8c78260a61b18d413152ff87b60b8a969c6ef0cf14ad631a8260a5630b44130523d80860972902c5b509a5470e0378094a36f1ecc12a519580e20262850c5b9046d427e0228098a12301ac04a508f82ee4236206908b8b4a10ea835c66d1122471422f460d8c8218327f3c641052209ca7eec6a10ded3f6e93284b69f770c2c8ca451b88520e7a28ac51b0a293ee6210844289c300dc27047f58ffa1fd242dc5c1104221da270c4e110b621648e2922f25a53ede0a391f29f6b0d041b948958cbe480a398c73110d622527d8c2b10c153e762c184d29ed705440134f55912219a27a8c587099d3d3e8db86689127224c42e84e09e7310942234f338b4a4cb2798c2e906613c6e3e19152977f0f4c1104aed8c1e1b1433447df80c61f7a4a9c5bb0eed210e23a86c324791e9e447922f24a519c631f84750c264ac2306c6130cdd17c62ce84b481db03b40378671013a026c01f88c3240911860b981508747184433740ed9e7e03b47eb41978c3a1182076cfd5211619c41d18197264a3f74030809d025e044432692531082210c42491c50f4e1fa4076860d09a24c6c327887d0db217c43f3837f04ee0ba435d47e78fce2f540cd8cd08fcf067c0ce8bbe8c1b2bb42998feb0e9a3f82076cf1b014203b41778fb910fa18343138fb5033300dc22f41979e7e0e8c0cb87e721163e720cbc3a30ce2422c7ef8071262a027404d81110052011401f804126363e7402e8f31032e2f544aa819912a6028478e419780ba3f8c7ea8197033a3c747ed823f13d6028479c4f3180ba243c7ea8f1d1fce4ca405082ef0f4a03b21d1c3a31fbe19c479893251eaa189c9908f509e634c4c7b59310874719c41d1806f11863cc4037809b007e027495a813a9e630e8c03788c30ce23f7c41f8f328fc73edc07643a38fc60e8c7eb8fdf264642423f1cf4f074719c48458fdf00e20e8c8fb9315090618e47d8805d01360274022803f022241ac79880a11f760bbc84680ed071a1e9c3f1508da14212448474fbba13e12448464fb1907e3ec27b5c04500e2026a338cfe103e64bfc7dd86712116470c7ee875306f23e747b58fe9261a0d847ec530d996e14cc3a68feaa38700fc8e1930d24414cb6204843aa63f109411947e79fb23f541c287e6908f10a411947e79fb23f8c7ea828f0c82017c97087e7108e494c7ee531d8686054297fc67125fe4c360978fd6a5ff01c4922c03f01313eee7ef931f1f753d6e7ad8316a44301bc04c4f5b87c20e6a7a7d2ff1fbd1f5e1a381508ce7169410e46719fbe19c48458fbb0ce61f5a79cd30d24411f5e8f784b68ce701c41d191f711860e843398f391ea6) (q (ReplayFast.packedGroup 6 0x544639b873b0c15543e35686b10c15146e1a0851aaa1b1654688550b881a10eaa84c40b063a096415482de8d670ac434346af8d5e1acc30554af875e10c29c9c40327254ecea7993b289c31214270549d891652729e4c641295d4c8e1fb93c89087122c42146218c424c8a338c4870ce14a0e0069282a9fb1c94a7e55078b5214e2979c63b25e518f6308863c88eb016c23a524187fa4902a20c503288152062d69480a75710349d5539187f64e429cbc329272d3f9e02c8fe6867f090c19f479784861e5a153c241054d1e0e1208782903f114c40f44a188a61282403c453100d20262298808a533077494c54f98b6253e2a71c56b29c5537e20194dea9bb1674a6e550580e249129a4c03d2691524e03d9492a7b316549ec53538ca64d4a0cbc03b032d4d960369364a6e3103c9b8538d8b464e323cec07b0f3921c60328870a447467c9114835840a20d2a81c409043d53d62dc94f4a56b014495a48c380fa230a93cc05124f154062129462a9ff10ec11080a723a953f61a09268a74f100c2cc87c322d2084c9d3917ca9f716540af8403042553e627284d2a9af1674a6b54f787e610c2318c5a50c6153d6215810d04754c9e99384b6a7370d0c9cd54f3819a506aa78c0cf287d53be2d488be908f072442354ed8b3a13942eb54eb875a10e28aac0a100664552a74c5ad033a08aaa73c5b929cb03f48b754e38af6160c9e1c725278553860da842907354e6e1878313014e4e6a9c7c40b271e0dd2a6fc5990429537627284baa9b70854a6cc7cb11aa1daaa6bc4eb0bad5336a6684d2a9ab013c28b93caa9a7169411054d188060852a67c4e7097553369338077099912b6256858aa99318aca4a48af805e185445752f38c1e4bcaa62c5a1264152de036814703da074a96dc07b11824b6aa4ec0671085523e03d92db8a8e523a959c38504e9495603b949c9ca7006c92a4e1d9c3a28840af8a329c3b05940b08a1a8dc31b84a524e198fb21ed40d54dd78c26117a6e9d1cd0ed534e6434876a9a5f34bc6cf42db80920b6a697cdbf1a5e34e4a618dd30c460b4c37194b9298934e6a608dd71a71379602894b69a5f34bc6df4d3d80ea5322697d4c11bae348c72982991c3134a66f28d3d1a520a3c6974df1809e4aca3c3c78725b5375ea608d231bae18bca5b82d3009a097c1ea83e306ee1d4c6ddcda3053236ea6f2cdf11c39375ea6694c31ba7375c149828d1ba5375e6f282891bad53366c982971b75387670e82911bc937c614c828d1be1532e0de81f8a9871b8ca6154c98416081c17e810ea98f0bf426a42db8c5e0b6c13054c38caa5292a60d4c32982366432a8d9f298b1b8ca5254c19b460a1ca6054c39b4636ec14a94c19b2652f46cf54bf8252367aa5ec043296d528e104820b294552ee6cc828b1b7552e62fc86a4a96f0b4ca0c54b58c524b4aa59c87d09a91e663cc921a88eb122423a5245826249122c3c5870416081c0878305099952c610285810416036c02584b4a95f183c148866ca95b367c3738dcea9571664201876aa953459421a520180fa4802046c4970c2a0a5c04654a78ffa20ba959c209040a4aca7abc6230c9e3d5a8aad15502cd52963118678a94717d42fb8026a9431164266549b837a526a920c1612481527e104820b08ae0114013549d87ce0f741058207021e132c18746cf8c461a0436786a4a9371cf41cf54998da21a92a4bc04f25095256340924aa92708241038547039d18f631e866ea587082410592c2a9231b8433c4c05870e3012a47c20907ba0f8c103839d03ad523635f866aa91716ac1e154898a8a0e7a140c2470501521e22c84d4a90b082c10384e9021d520e20c8434a903067411453118cc201f4988547f8d2e1a7430553c98b224f22a3ec5b70e7a07242ab547b902a20b2a3cc7630b1551de1248247061951d61eb8220a8e7164c9c854718382071c013546f88ae12d2a36c085024151ae21485b7039208daa34c5a919ed519e21481b5046551962db81b70469518e2db81b7046d518621481c50465517e2c9913ea8bb18c425a545b8b2644fca2cd1bf0b81515e2c9913f237e170a08ec5c5023a51563d78880a8a7022409046318c62148c8f6945181aa088a1e1c22d058b1f342e042c1858a0f0c160544f8b6a1352a26c4e709a544fe1ff80b5042944d62d58bd09e0344d47808489227d512e02793caa483165438c876d2482511aa24c5af0ac61762a23c4f90a2151160bb8378a3670fcc9fd436ba3660daaa21c4e9096d0c562da847d09a90c4618a83db062151062da81b10ace155aa1fc1792575506e206941aa87b03fc35a8323062550ee03b8482a873033c10e543790020bc2a1ac3730e464d6aa19c63304c150c632f827ea85f140c0a8542d88fa133a9ccc773273150ae0208098a8531014222542780ea09f2a12c2a504d20bcaa11c83d09a1508646088c307394fb69f688cea83f108c18f8440a83b02b415e541b82ee086aa0cc62f04c14e9e0a993a6a7fb108c9fe45438bf6150a9aec2a526b91c263848506a82f20743fb82bea743167c9d0541580f209f29fbc3f906760ea4127836527ee0b12a09d07d22125046317825ea81f09a4178540d88124d9aa05c77126cd5026274813aa80f10242225405854a232446888010ffa1e4417982bf05161b1aa01c0cf237950062118321088d) (ReplayFast.packedGroup 6 0x591e0378894ac8b01bc141562784fa509c03c8232ac27584c77550b1885e589a76ec08504d23b74aa590b0a3b70c7415491daa31b10ac8c655098d3e54228edc42b23b5590e39e81c9073d59060ca8236aa87168caa15635a77e58d2b1fd3bf2392509ca27563d801609f2b1dc0d92c73169425d5637a862472413e80790ab158d68e4942709a158ce761828b1e21586e1a095ed231e1d84b0d54af882a52bab18c891113a1a52576c60f02222bb433580892c5558be0208372ac5b58b41dc83af183558b656f83ad157158ae04e8ea6ac530d0c0a38372ac4f028c0888aff1876589c04e83b91d4d589e57f80871a0958961fb8768ac47027475c56218ace1d7a8edc6b523b5587e1ec83432c3b49d48b7561b8682463c21387632a3558662da88c2ac2f4ad41bc56158e4a05fc1bc55178816545c1b95613aa9642eab08c1ad24e9583e35082e0a94f150425e51b3a94e46cab06c7cf2b6d582e1268374ac1332641348cd8aae7039cab9560789ce571aad6c2692b59581660080e7171d580e035807303ed5806024821a8f07075c0fd40a381461e0c08883370f0657963bb9012aa6754cc68c4783abca05dc20680a30f060d04a19d3ab06e618cc2d2935b04451e0e3c180a32bca283c50986b509ce50ca9cdc3d907c24e6aa19c177081a169411180d528660f641f0834324da134441e8316abeb16e435a95f4abff1504afec57d097957e61268378abcb028c3c183f72bf257943e1882b086e1064ace8becabf720ac21b55f99876338caf291a129d557d6086944cabd3092cabb55dd836e53d2a8acda11169028e20587830146577468c8d0509ba1ddc154840b16f61664aa48ce31876199c0449514aa93373c6e8918eaa2b0fdca7583ad105620bcaa491692759544e8d794dea83b15ec25d40a3abd21af43c18b7b05d2028c20c841517da567467140a387ee028a45acd9f231d1e0e08887830eee507445a5183a2d21f0c2058599274e537c3b583e12305507620595dd194a47c441587c307ee5454a8947838f0657d41a0941cabef01d4901541d87ee329463e91f1054a20ac3e187f92bca10340bb941cabeb57a465295150f0557ce2b383a12be3480496555ef8ec60ab41f655ed881609643918374aa2b105c205834107ee10dca8a882aaae7080c8b188012ae62072af5c5b528991e0e847955f0f060fdc21b882b0f86579663e952116f51e0eaf287832bd305dc20595daabcb102caee95e4a5f71ca497d55c581ce2fb2980c1b326011e0eaaf86bd07ee2d04051c4370b32102c159882b2b8a1f0c8b494df22fa1dac05186170f0557961fb91f110561f0ca89d51323e220bc3f8882b22d20fdcabc8379049a5792af1c5b92bc5579e0358098abcb338c6828c3b075a09a4044829aabc749d426955e1988a547c5a055df8d220a9415f4beb97d6328aaeec1772bb7036410d5183815a1a248c155d99626039c5a055d7ab3e462aaeac40b07da0dcc12b925aaba709643918378a83b0dcc2d2824d283a088aae8cb9f2a422c4aae7cc452a422d02ae6c1ad277149d60849274ab97069c2d695c98862459411555c7815a47ea450c5990ed51e0e33f878311421a52ae2c82b105208049d395c386722072ae0c41f045956fe8b4876aa4db042c93655bd8b32100cad88212820f1c8c3ad4101820e0402addc25702f60de2a28c18128a156e61d882691ebf3d7ca1390a4ab6f039c20f953eab6b3d14a138ff0ab6709a47f855b1a35e45f2ad7c7fd0f8d56b60738bc2ab571bfc3c355a985ca1b9c16e55a788161a7c12c82e4ab4b4e9c3e755a3882e47c41529437105156860b78181004d567e8d08436ab3b06d4a7a559ba2ca10daa19c40d275605dc111837301aa50caaccc379256a14aa934c40d24d1565e8b2822cab2b105c20c8baaab2751c411b4beb81ce2faaac8c0ad29bd563e03c9202ab1b021461c558ba0c2416435f905cab130f841e983e71f61561e57b81a7155556161f083d306e904060808026ab0705ac013558195be33740ce8bc2aaff0d1438647878f0e065aabec37506ee55ee0268260932f26544cb860aaaf31c3c392876922fa16545b655778686009aabac7230ead55ce178838b044d5366200859929b25482ab8c16f004d55be1879563062555b62c094b1097555ae81e8fdf05163fd27d8d1a71f620fb2ab4c419082a2f0aab3c049265155960249276aabf105caaf556380ea0a0aab0d1a10871557e20a8c88aabb0464790555b868a0fb2aacc1a7044d555ea8b837a8fbb227c3ee555587da469c156860a800f001c0b3555384b20b82aa8d4a924251aa633d888f11461aa295ec88f245e4af2aa7c5a5208e12ac110554d9d4a3fbcaa5c06f04f955263d687f102420a84056824d05c9551e1e582f2916b0ccc80948558e3622d442a55458d22402a8c8c5952321550e0c28222a9ff168ca7f5541882a467aa9fc5ad045954f620c822caa77103c06c82e2aa730cd4809553781ba45baa9ac0e70336089aa99d51f16f554c621483ecaa5f0ab4343552d80924ac29c6c40d271954ae0d395298b5a08aaa93c40b030a0364111552582fe14aaa91c19504ce4b4468a55218b3244faa8fd1930b3246bc89f551d877210e2a8dc60b2a2209ec1ce55198d224172a8bc3e105c954569d38b7aaa27054c8c58b7aaa1b1c3c392950d0ed1)))) (q (q (ReplayFast.packedGroup 6 0x33e2b10c3390682207420d8cccabc30db4b109681194757846515621880a5a241b6877126ce11141ec83752afa17cc2f786292aea58843a0569fa30e10da673cce715c95a767918f452d37499c0059276ad330cccaf25697a30e45f2b48d2752d215a56212916ead27168425a56918b725134b47c7230e3e543ab46c5b928995a2ea3f847b09995a26b43870f2b622deab43c36d18f95a1620d8ce2ad0716e48bd5573aae6338ab40c36d2cff31f45bd82a5016a54843e387fd11163462b3ec6910ecd56c6ad89520acf756bc15e534b8f964d2a3d4c0b50f513b2e1a095271d020e7a763c41f17d93aee7638ebb052a3b2ab31d663203656d41488ea6acf316242bf8526abb31f1c3fe82c0aba3576407395d1173e100c3e380b5054a1ff415e5677acc63a9c7f882912035217e0ff81f50ace075a288c85f0a2159d632f87568f7b1ef40f5566d8b2e59b2b04d609185d59ce0d9931aace3140c2ae566f8b2e0fd4b36c15f042559ae1458ff0accb0934b3256698d720a0c1865667837249cab2ec4250889594e32d86baac9f0f6422250b184d256d2694c01504f90db6858836d1a52108c67c56338e4a47b2afbc19d1d2d39fe201918a9a5342c467c836d084257dc69484252a9639fa37cc4e70df158be28087350e3e55fab13c6992c0b1a1c30555f786da108461d8ce31a52027c7ff8fef070e0a3c8088749201134a61b68425084210f461d95f704fe509caa586551a5157de1b6842119c60db461d843d1ffa09a465255d584d23ff21b6c36d2cb557167fe8387204556b618e8776aa9b159c2ac4ef7890e3bda1b6d20b06d9549e1a0839aa86309a4762532f8b724b0e11b807322dd479e205818101a6086a8e1c0951eca010410d517fa4ea08ca7b1cd2d1bfe0a647044e7f84ce09fca138655194a30ecae28e7f1ebe0a647b14f67ac5201b40e64de39bfe378c1468d2c815302a493382e29e6f09a41d890a486db42c41b68f370816110464789dd022230846d08fff1b3e3d9c1a083ed22fe0e7c32f920300ea51847a180e7179945fe7ff8f67068201e4901865520120a5414c8fd71d4a095c997962e9ecf099c13f954d0caa0a648044f378816110479b8c8e9ecb00fc04b4f37881611044ee8111184245fc6d08fff1b3e3fbc666828d06820e6c752806d2c5e06bcaea4e79ac663b3a5f5c5b50999221e2d1952686db39e4b2d888706da30ec193840b088a0d0420595ed17d60e7c32f87370e92480c0378e532bde36ec6914beb8682091c205811100f247fc8d492031e6e3d948e1929304ae0b1c16992c307da3d9c6e08dbd1b861afc5f54f658bfa0d040d791e71eca4a4a8f3c40b03da0dcc7b2c25705a20b1c8f34f3780f247fc69e91fd021e0fb40068da51b7a0a6404c8d249cf3221c1b68c3b02220d0473c96529d03197cafb4e79840e0d0420581b5038a58bc8ff9293058e0fb46928da5053236f2694cca52b8a34a21b6c88704ce50c4a13827d00f23a0479b827f0caa552c2059293058e552c13f8655252609f403c94272862099c1b68e79159e322404283b11d4d39e667195c51cf23d94ada436d822207d41b68ca52b8a3d9eb278d5707d93cdeb028c1b2b6a3cdc7b2c3891e953a06b1388869a533a047b382991ec9221eb2d88872b5a30ec205844506820e7439e839b08161d243a1965d06ee4d94694562b80d658ac04a566582a60dcab30c06b013258ae006810eab5b221cad68c3b19c60444b158acf17560214913c3b103363e8c753929d244d58aeb328ff107622bfaad6c8872b5a596a3d4d4df0f52046aad6d429187656b42b3962b03f232942058ce32cca3fc46cd8d991f3e0e247fd87492cc23fe2b15cc3b2b5a04440dd962b194a59961348ce2ac57102c7f88d992c565994b35562bac560262ad6cca519c656b41348d98ab5b102cad68ce304d23fc46cd8f9f07123fec3a4874b1ff207e4b30c2952cc23f52ad6c40b2cce59a40b5936503ae01ccad6966b9d460b1c1f68d25051a366ab34c40b06ee0dcc3a782c707da366c6d2828f1b79599e1a181d700da01ccb3295ad9fe256b47a25665acc61d540ff836d1d473a8c149828d1fa93a8e75182871d41598eb31828f051a3ac2b31cff905323a8a443d65b040e221c20584452cbb102c1a095ef073a57b43a18375048a284ca884887acb6221c61d8ce3194a102c10382691b36469ca14962b14265842b15cff126e7095cb2e95ba910f04444438acf1802322404283b12c553cf620193732315221eb2d840b110e111461d8f3d15be02147518ea7051e3ac43aa8eae9e7b3cf457f5661858e597e1b683ecaca3137408f4f3d810a5942443c2072cb6102c0888f3d088a4284b17806d07ca0d0c04a888703a6095c020821b06f21c3cb2f8adf16b245f4469879329f6531466c565f84d23fc4b2ecfd5052a55e63a78ff89e7b102c0888ab9214201b404a888704ae010410d8379164a100c3929579185e234c3c994fa9e77159cb1b4e799cf23cec14c8f3cacb742c467c562f881601b4b178094acb306d4b2994e0acaf42ec767829320e158462dc82372c2245bab2ac2951fa9594e1cf865f240601d411951c38816470cb17c2572c5d594613483b11d8d593e69e8d54ac9b159c0fe4ce7810e339a8c1c4032305592e03c91a8abab102c1f695d502f6496ab24c0730151) (ReplayFast.packedGroup 6 0xafa80fc00b03153c1e1bb804d06e92bb6010801301b5083e01f92208147083c11c80a28c63168425e436dad22010c1b940a3acb6407c20280a3041e109c222889706420d041b68aed040a1cbc318968715fe470ca93839d0e7a1d2c3a1837726ca30ec68c80850d223c1a8e1c205022209e48f291c31b823494348958ca03f1014051834106da2bb47b3c17728652bb6051820f2c16225a451d1a129ed028e5f68f6701460db408895311ffe0cdc1b68f67014654c47ff9227041e0ba435e953120461b7437886e70dda407c80b901d20361a3431d8aed111e228c3555531ac5a3334a988ae49ecf2fb4671836d0146083c20284230882489c1908c3b15fe34640cd83b1010a1a447d18ea7203a52f47b356b187623e8a913d22718b1582e190836d2a65489e0888ac717ea582c91340a3a11e028cb58820f06da457c1909532ad63083c21180a3814633e2b57c6b528995a9e1478ece8c635a9c31856ad855e030c05556ab882a10c2a36c7ad28d95636ac68afcaa6754cc63e56a98cce13743664be5833e066c5f25423a8460c42b53c62b0d49096e0c0825b06f159d633a9674ad4b0abc05556a38492091c18756a1a4fe1d9a9e0d3c1071d5a461b9961304c15a2e31786a4ad130d04391871f2a351cbe3b1872ead031adc35c860aacff590c93b567b838a06fc0135621ac4201e418655c3883a570ab34c5a122d9556e3b0955aac87011c0248378ac4359a418942559e3e3c9c73b8f1d1e4a3ca4017861504aa125c3d98891279158767b2803f002a036ab05cac7010a2fd28d9d1b32a4551462d2840d28a157463e1913eaae3140c2c555358b72466cb0e552387e610daa86c26707354fae3e889dd8f7e079a161d38d081a08142d2908f106a4a0cab8950a841f083c16193eb13ba1ddc212840d088204441b6833093bb32949f582c3041e0db4b4384012c4233e45078a13014647c42d2882b22d254342dc95232a6a2774a858237258605bc0e9553595fe0f64214926919c615bc1d7901893bb10a41a0840d0b7208dc8b781bf13ba54d41ba82450b4a139c93a946f0da25282ad1c4292c8527769c6870f13ba47c441591690ed216342ca950b13f227ec0c0969093bb10344ee89db106a5a42ab9c2050b4a466a934c72524d150d639285a328694d6eb09935b06e5548eb1785b709ce548c368968aaa47139c2db85a5299e12d406a80c328e2585c0b7927504694fae161820f081a0db4a91877718fa329476384012ae60d0421094fd17da346468886910b2a1dac46488d122c61ff49f595df0e1e582aab9c20f054a3b1c206840117da3464ab986910fee23249fd876b015a1654aa18d10aa47083c1b6967b2b2a31f4b3f8ca5054a0d041f98437105645a43fc882922c6574407395b72b46548c11355d1a71a10345ef85950b4a1da4110870f015a5742b3fd59507e610dc4148ca5054a55cc5f6567b99f258863b882c2ac3f1b74a66561386e618cc1bb560988520e72b00c5b92c3d54d620681812c020de2a98c3b11841527603d81d2a86f49fc3b64ce7868254c2161c36d058604446735435830a45b29f5c40101ce0a9411682271a3215c40ca86912a4e1db4133943711910b0e04f811106da0b0c1984ecb8c1e52723eac7d5079918c61ba862f2af90b0e10782c30c622bfc765820f081a59741b68445171e2eac1ec84212afa2f0c2f78269076209fc7f84ecb841e10342228ca5041e1034b2e8ec72d0e0a94161863115fe0f6421083752a6a09343e784010ff2578415e473b8fa21efc0f14705a56a12e2318d3ab07b250a2161d3eb0d12083c652840d2cba5a1c15287050802169439d88d10ffa0b0c05684e72a8618c425b473b8e1e1db42ca872517bd1c16107840d2cba1c3c65293eb0d125a1c1b6943515fe584c056954301ce0a94763862b2c120d0421084430da61ba476587d3100a0bc4133839d2a4e1c1439e873b0b4a1a5c1118e5324e13b2e07395b7044e34540ca8ecb2409582607382a51d8e54d43e787d3080245a4402876d05e21654b04561381ce0a94763840105861fdc3fe916311a208b42b8876caa6b54d467153eb841e16949f55435881a05dca0d942907b250d2af0c0ad23794fae392840d09ce517286fd0d721be1b0c86d420f841e2dea673c32d2025328e31791b4841f16641078ca522b25a1a463c68904e3139c8fd420f84025a241b695e11946323c6318403016a0a94a90820f2c42584c1e7827101ba039c4638bcc84e31f1c3d68ce7023509be138826f27d5598e03981cc841f0ffc3e087f7041e573eae782bcac270ffc1ba8377049a054cb09564f82e60ddaafcc2a505795746b0582bc9e830dd420d95c299470db4af08ca31e8259fa8b6c55f22d93d0665184052d123d0421295d106820dd41bb824d02a657e41ff80b5054a584eb3d820eabf30db45638bf50806462c04287c50f7e07940ca8ecb046557463b8840519465a2410084032ba202d415295210f821f1c3fe82bd049a0dd419c9685103957461b68ac717ea316404283b104d2584aae7c1532bf13d063b884052d120db4088844526ce0f64671837506ee30ecabe8269049a01342f786772ba209fcb3190911e81328e1b68ca3080a1dc4b27877106da573c3e287bf159e1014b44837702a611149b3842519122eac600819b076202140f155e1abc2)) (q (ReplayFast.packedGroup 6 0x39ec8378f2502263ab2837c115022e39da7a3c0711e27010c04c47cd8f9a08aa73dcf471e26046473d4f439e86563480250698b560b141154ec18086579a45ecfa91fee018c45e4ebb9d8241bc834828b052e3aea837cec105320a3c75d50699d7a0a448344ec19d8241bc14382931d7541be85b82891dcd3b06841906f051a3b02bafc17b02d649d284bd0972ebe0a2c14b8ec8aebf3afc148906ca12f425c7828289218d555e205804b009e555aaaed1ed097142b6802955d1d493b4676890a5215a0a647624ed1aebe3b641478ed0aebf0a4414690daaebb120c2fd8506aeb70d0c0b58150aeb30a1c7eb48bda07640a47fb90192092414424888bcaaef469cabb83ecaeaf461c21c57558d42139cb1d569f87ee5a7cb1254d3819e534aba9c5c30f9a08b22bbc41707e60a94a91857708955d4620f948a8aef20a42bb881c878716ac20c83c2a8630224a18574f904e1712ba6c08709b6126a29ac5a90a695d1e07e9464ae27005c005819085d7107c10182eaad0f1c74b43570b81a213a48fd56ed8852539aa06c41917d94e1e20f94e8a38f3324b7684090542346454694e517da4e1c1018ca5083e50348e38c3b194a338c19d8c7d049e0fe4152974697af2aac0458bd6a38f0334192821b238e0f6c16e82e3009a4ec2b76ccc9013e5c4cb8594e52e4e0c9418f96ed1a3230ec5bd8c7d194a338c1fd824f054a0cecba3c691282d5c4e664970b29ca5c9c8119367013e0fbc203831f1a322dec61d8c7d194a093c15285990d223b1caef97470ffa0d544689712ae974ad4a08928d097141f6127907cae93093c9c9c2a527255c2e1508a8c9143100c3e1916929be2284056970aae8f0fec2cc8691103a505c464835f2e2553962dc842529c90bae8b18813103a089c175838ead6b1664b5a9192ae8b06e413c83a0ae874a349b7821aab031a449204be597ca56028b3c3f722cd394ea868e530c15598e93c82650c5e12d2ac3d73d2cc52f965f29586ad735ae460d8c0f074e3082ba0c0d302ea086ab9fc71902ca3a4ab9ec01d002e043a729ce530042043aa60d4c105c951b6a3687c6a6fb0fec2cb937cae5f09f4aa5807903e95c9e100820316255ba62d281752e4d5b9e1fb83a727b2461c46556418b725902ac9c7252739504e0dd806b03f94d662db9592a1630f649ad4f39807e07d21a9c2012dce0d4c10b42a19e722fb48588cf9083230ec0518cc907660fc4218882922c620ac8b4811105424f645bd8d1126b205e4a0995db881e576a9accdcf17da33e420c8aff29d24d6468a55d983365ba2858d5d922ba42c2aecc0a3199230ec63e824f2e5e5784858cb7b1e722fb468c8c3b01463324aec8c7d080e30ec0518cc9270a4d9c6528ce301ce0ea485855d9849e576279ccf3922ba30ecb9e8b7b0543028c6648cf907660fc468c8439105620bc3e191690fe2462c682866701120a82b9ec4251e7254ce20384449e73028c0888f3928270cdc6648c3b18fa093ca098d189e7354cc0888f3904720cc2aecc6912bb1477e03c91deae7709a4aa58ffcae731094850570382ba5c0ab9bc3a92b655cd62db92acae67504494692790c615cc61278feca6b33744a6242b587f20ad41af835126b1504e3489412ae5f3cb49468fec8e771cec115572d8e7a073ab95c24f1fad5ca64149522ae4f035410e5725839253d203fc1c708fa01fab91c3f70ed55c86280858aae3f1cd42808552ae3b168c9905673a4ea59cc013523b8cba48eab8dc161288d5c6620e8ce2ae2f0a941fc87f29e73102479c57158d4254eab89c3fd0ed91d9e3b397118ff21fcc1ac82beadf346d434096f8aa6b16e410291a70b4a20d48ce9534a8f70ed4ab0939087230cec20a96ab28f60e42b87c3b51edd5c368b296aaad8b3f648c5d6c52315543600f8019021d0bc61e583392a1a0bc2b85c68905c14dfe20d937eae130d241ce57078af6134ab82c74b0ea21c321b3c7190b2a05841b356eba31645f40a996eaae0705845b65701ad8646bc9ec56ff876a14849c84fdd89ce3f728b9d6c922e55bf6b64882aadf7109422056f98bde1aeab7bc347073d5bd620a8ce2ade7059478a56f18b5a3452b77c6530c151fd61e7916e86a70d741a987f505795b9e1fc96e6addb5a14652435786ae0af2adfd1f122ce20ac2b895beadd71c3c8b656e9883a204c8b1838f044e099c06e830c93bb27743e252ef808e4bbab64c4032d91231e05688c6adcf1f043e3881d0ffa5b961e5835105795b8e04381e4adc3055c0b18788adbf106421b56dd85ba5b6e31796d2adb30e5418656d78c52098ab6ac71d24b95b4e0218262ada3135c25d55f38e7a06f4af956cf8c520b82b66c1c528415b2e0de85b5255d5b263e1916923160d848be46f98d6a1be2b63c6552ac55b161b1917c8e431c843af56c387f6165c0b282129147228ca9053f18b3205949f851ad880616643e1916923595b060208188aa571074a9551ada9be46b43b556bf835a0d32aecc0b52bb25482b5ec7c304255aee028930c901f1f144078364ad735ae465583b319995ae61d483ad19615ade1d990e2ad6b234c3c99390ad67003c00b8094ad0f1c84305566b875242ea9a5c59908064d2ca6f565bacd6406ab16d5110e96582e22d84570a493d2681d8eaf022e3d22ac6c1171d4950ce15d900aa44f057c74151c387e6) (q (ReplayFast.packedGroup 6 0x5d42bc5c5ab148d28be2d592368feb224c12a85bb2f1e1fd49c684e7240a15ba3fac7f50ee25e2c12a84e709a23d0c90288c31da216445175793883253a2bc8c07924e15e3e44987712f161fd412a856709ce1344b8388c3230a3b442c88f43145d45869d394df07c2458291ac41924695e3646184d0ab83039cae0578b8eaa224abc3c58509a55dfe2da8554ad9b160c26a568f80f6120aabfc0150016036a3e6c7cd0b853d26330860a9127139c12a86bd1e923abc81d9049092e224a7a4c6ed200d224e7a48eaf203240ec82482991126178aa2ed20509053d868f185528feb09542dc87f50816517436d86b52d9a55fc3a8856b0abe3d84267557fad9a51743fa86db0b7209542dd84cf0dba102c3688bfd08b25a3c9c7957f04b25dfca87962f0add55fe2058bfd271e0ddc12c957eaeff07bc98d56cd84aa517436d85b9099e517436a86dd04aa1fd420586d117fa16e422c968f2efd3d86a378f612d9a0ddc1ec83432f0d4af695e92f2af131c8c12c8636ac4f182c1569626ad9b0d0421496cd2a4d59fe1fa920e97e33bc45f88f048feb16e412a87f52cfe517436d84cf0abe16e498a807b04695e1ea4e82329ec33d8403d931aacff1fd42dc825528ba1b5436d91f9099e16e4b3f57838bde120a7b0c17f02e6235c98d47f58b7209543fa86e50da2134a3fac2550b723d843fa577f8eb659fe46082349ecf0ffc1094f61ad2a294611c832c8feb139c3b8825514a21fd437b92f90d6258b4768859114aa308c6018b2922b22fda3fac5b90fea59fa528c5b904aa16ec2068a5122de4c6c1ec8f670ade151c2674a5184aa16e4206967f0dee1ac497c962d1da243bc87c8ed71ec2125c08b8a50acff19dc3a786d52afa521c1a29604ac9f0f641e78374ac5b4efca309202aaff0d14a87546fa392211c461545d84aa5a32a19c5c52737112421c525d8292062a8e5c57d09692ff6122945c84ab095436e84618db61b54bc142cba8663f5a12ac4e704aa118416586a12a120aa418e8725266a4be49c780d70cea1d2412285a128de589c9cd925c8597118435091cb04aa1c9423082cb0dda1684b4994cf299a0b4493384c906f24a4c03a851f17f90b2e23082550e4a472ca86840b0dee02a49c786750cee1d2400d807724ca533ca6682cb0b0655fcb1352c188b21a5e2c284cc88c3139c12a8725271a59fc23086e704e1118612a872523964b040858105271a59fc2d084b7264e12ec22b84670d2e57a4b1690070ad6157c28f851303a20de423091eaac5b109cb51962d24ba546ab00c3cf2af94b063b8832d04aa1c948e5938d2cfe00342d084b70976401c28f941906f1495e2029256a397095406e85b90e4a4b04b0084572942135c37886eb23955806205964f06ea0de412581872c01593e20581090206091412b92752bd2593a960c4e704aa1c949c6967f0212040c2dc82072942168425b9327099a119c96095e907ae55f2aa1c40d2a855de627f8460a12f021c0f44ce7840e339a12ac0dd04aa5dfc37386ed0de20c7484b85912eca5dae9499766aaaf062c1bc5097aefe1bc42dc94a10212040c12a86e72aae1d44bb29096aaaf5dfc37885b904aa0c7437686e70d7a0d3cbb284cd24022e1a84bc40b2aae57a41ba4b87a12e2e1abb2c54105a212e2aabc0d72aae12e2ab2d26528dd5576ad0843aa2830fd410a48bd917a44dc2449140a8bb092416f543b917a3bc45f8c4871df122f624784952259095612a88bd0dce1bb4378956517e251742b3875106f259fc0bd84b9299e47b493285ef287551760ff81fd02f649dc25c94cf0a464994460875a97e310342d2945d288922f627382550ee2037445e86890dbe2fc48478591200e1d44b3f90ad2ec92fc62dc810d02125284266917b23925de245ec6f72aca19dc3a7944506f259fc0bd955c84ab1dc435e84e72efe1b9c3769787065a042c082830105fa1accab2967701ba0d3c2dd88bd08ae2e1c2b7874b0ea214c41bc804f2ec61644b3f8a2f04aa2fc47fa8ead20864114325901697e3136c08c8bf10f522c7a5c3d03b1d5e412424b976a917b037499884b90b222bb4b3f9277170e5a243a88743253a22f2ab2c5412662559425c5787821a0cb2bc2c54109715dfe273977f2f07401475290091ffe125cbc0c29918595dfe3aa9006aef33b448028ea52012125c4b98a5105865de28e5cfff1d4a400480491cb05325df602d8670ac0b19d433b874f0dbe55f412583e12c0928fe2818a3eaef715041bc577989b62c7ca6c8bf0aeef509c44a881aaeeb18943148374aee71b7c25a97718c4e47b2bb7c5912ed15db64348768aed74124757904b1fee3f8430793c9005e46dabb4c3f70895555e0289556aecf300cba88b92aecb291c1e18a7eaec71034af4837706ea0914ad053318b4a12d2765c19520d12ff681d904d1fee412c8248ecb206508a62d5879504512e1e4a283c312e12e06065802688c30d0c2304577a6620f142bb83c3083e2ff22bbcb7f170e15dc5c05331a9162dfc5c391b317014b062d094c5096e4b7c241846709fe4b02527c62f26c128fe1a19330858b16ac1628228945f28fc5278a2f07ea4a2ab2dd65b1fb15d8695a852706e21492006c00d0016043aac6c40b06ed55562059554ab0706c40fc50b7835e07d2841c38d1f5141be020958301353c960bd80529cf7) (ReplayFast.packedGroup 6 0x9c06493d09a43392c0998e068cbb4b341bb4633afba124424a845d07be0f9431980491a6e5f6c728804300e24a949668d891ade522470b92991bd90126319862f0c26113c1ef83e50986012402a807b00fa01c46908d2b1a7635046a28d1d0c8213046a1867b05de54146a3839b0cb9541611f86ff071a17b413bc7e904ed0126317845d0afe541402484bcaa0b17bc261862f0906349422c83e907ae09147a39505013604cc05582e3004e28fc12e57dd9b7a35de12286291aed19763b0865d2fb9522641e94891185357e2618d5e8f0f1bfc3c34f498ec61d8422c8f489ce3152473856ef8a82147cbc7568b9c1612947024e718ec2197c1cc87409cdf121c0cb4e6b8c1e184473584a51ca1390e25282e29aef1d8c3b084592ddd35d6374968a90e75f5422e86bd2d1635d46f58e430d7e391432b8e490a825f8428f851d1ada21cc7234d75afaa18d422b876307d616142bf8245247619646ba8e710d7e416a6bad7d50cb211746ba8df70a825f84236851d1aee21cc7374d7588ba1afc3618df50a82395c236851d1aea21cc7354253891e01641294df59bda37a42528df4ad171d8cb4557e19c7e38bc72c86592fa95f7e3b186bd0d7e3504b45c2d32d155f762a287409c57123c24a8e2aa91b183ca4657db9c5e1244725446d8c6a11b2becc7390aa538f671e848b092238aa71ece3d090e38b2bebce3f090e38babeac7630ec2091422b86350c155f4e31f86411bd55f467208e31091234fabe7c6130c2238da789c06f1e255f363b89400af97184c243927caf93102410d447980ca14cc23c57c78c9e1b5433c478786c21e1abe2c6c10cf60aec34a56d987c25b624eec15f13ba59b294bc59d252d5f0e20397c1864e111abddc4df01ce5eeabdfc4190b56483abdec4010d22374abddc5ab0b225d4abdcc5ab1ba55ede4188827117d595e0af8e7f257346fca7751438a5613ec29785250af64ea2297c06d008214ba786cf0d2285206640c92b8a273595c14682871d853c36786848922715ed616892b4a4a30b44ab3464d8c9a4942bd9c37f2c8919163228882af633f647f882891d4d5ebe2ca87192d3d575e1fb95d6af5b567c8a957ab817e4f42bd4c7c31cfd5e9e3a4874d20a55e963a4874d224546868d08e7eaf47054c29557a1acba027c2038330af3f5c4ca15579dabce1352bcdce7f16d15e662d08524a88f01bc901501f802e407a971d64f285116fe2c785a9288e4b8c2df5359884a4d62911c3f10d22488abcbc19b083a41a2bcac5990b7a21a48be47339cfe1ccc1155777a7221ccca74539d86824e72bb9c3f70d224f1ca91576bae96093c7ef53eda7b21c649f6576787f6084ab52c07523fd5176a2e84d084bf097412f800b0bde0a0ab21c833087122be14b88aea50708149415559883a5562107c12f041d5736204965ca9fb05b4ae65473881a53f2a10c3fb28e51ade08296a48d671adc359447780ce11da6e9c5911ba54ac603d9420a00b1034ad095e906f509561fa90048423095427782110652034409f4b8781fa04f2108c2110dba1ad436a825509de04f406e80fd256115de2a3968e842315dc12a8211024a03f406e83230dda1b9c27794cf0972163495a976a84230954277857706461bb437382110d7a134490097070b760d3c25a9205256a590c2b78b86ac8748041a7872506f25e545c35605882e105464545778aee401ab00c3750a460dca9fac4010ed115de3b896010dbe09549fa80ff01fa13bc34480dd027e02b416d92930b2215dab00c25509de1d5437b54e387fe0852958cfbb1da24ac23c1c5ab172508463c182111f76095436e86b50daa3b4407e80dd25631644bb3478384221b749fa421184aa1e0c108812501fa037419483230dda1b9c2778591299e12e493292b524023aecbb3421184aa1e0c19483230dda1b9c27786bd069e1344b839201042212d495a8b86842309542779707230a1e0c19184d124020ca437686e70ee21d442c8944d299e12d42d385b9015a4ad41bc8ebb02a6170443b87c304222d8c58190a987ee4a2a3c1c25521521e0a69ccd390b8142a627780d10d42224e25c82e12e1615023c1c25509de538c36f87550cea19dc3a4874f2c0203f407f80f92406224c9588782912719d412a80ff01f2480c33b86df09de16d4b1794a12c0a0f4c1ea83d70d0e5314305801123da09147ff8ea3112625ca3c1c75523ee1e0c93290a92ee55806b838f9d027212d49e180cb23d9538e3b8825509de1bdc34493f501ba03f407f80f901e6538c09f81ff015a032c2c8816b05023b442bb54e381f203fc07e80dd0d121d4409f80ad05b616442bb83792c9e3b440f79776a7eb4fd412a54458ace120a958c3412c0247d23c1c00f02f61e0a854d4e3099940162908214947f05ac51f4ed59daa0a2485448939d4a401424990008feb16ac2d48be884ab16ec12a889308c21b7437386f12e0e1fd43a894cf096a4814b21856f2f2a11949588378963316442e047f58ee2095423086dd0de25c1c26886ed0dce224c3fa87510ad6159c461944d299e12d42d380ad0a8251141bc8ebb0b22054c2e0887711021f0c4198211163a47c458c47f584aa118436e86f12e0e13443738893063a1d442b585670fea533c25a957f2c865e0c8f647f5ae0e4612230c4610fe95e5628f9692af1f14741bb575181ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1624237855d19a214cc6c08c171b05220e22f87290f4611bc001858507be0f942c48e551cc6387c44193431b1a15741cf92e69107387c39483df07ca34fc4418df3170b0e741469228949b37a44468e1290e7184c0018e1b149a5f2c447922f111a37bc7dd8872911b019c4464a4d851e381c40c8dee910720647044873800621c495f805b00c2357468e93431aa520663b182ff2ca511fe40c8d408053117c3d18e691ce638ec708861300061d8c01485ef0d76131c17f8d611bf601844468e288053184c00180291bae20dc8e2922f112221c493e8d9108fe592c6fd447f851e38a2014c029006e09841688d5088bf22cc22f847f0d7e38446ba8e6c88ff1e8c22f87290eae22cc22f864900064d3c71d8d7b0c2600ec439445f88fe220c23f87290f461d6c23f80031166395c9798891238a38bc309934f1ae200ec22f447f9166000c2ea877708fe341c35f8dc091671e8c6de447f87ae0f7c23f48a99aea370244ec1330139220e6ba8e0690e73d3c22f47a38f4621cc040800311064c146f18c2c91071bac70847a38f4635d46d048199aea34b23d1c7a30c5211bc2c293630dae1aac76084d48d570fa41eb86aa8f473524015c7551a75000e3d180032d76150440c92d71b71000e01580031b5e34942448daa8daf193c36b487385b615fc6ba925109790b6e2bf84b705b612d240cc3d707ca1c941bb47a38f4636f23f4ce2b1a6a121c69947a3800600ac32ecdaf091e349223fcd75088111b637284468057000c1f483d7008600ac23696d704ba5aec131933d0c5e11fc7208e471c7a5f5c32e809d0d5704c409982e28cbb01bcbe9806d1b0e37ac0358d5b0b0a0f7c1f281d9012207cc70a865d1ad911fe23696bb00865b5c23f8dab090e382223fc00308da5aec02196d708fe4cf4015806b00da01bc09986ab090e36f2355c09d03b216141ef83e51c6237a46ac8d851c6e5f4cbeb81f31c2635ac32ec3610f4511b6015806b0b0a000c23684ce88ff38f423f446d80060fa41eb865d013a04c40998daf08da121c6d58e4325691976015806b0b0a006c00187630ec2091435587e91c8218a432e860a8fd300ac03680031b0e01bc6f5806b1ab602440ec834f0b0a0f7c1f297d31c2a1e8e11d828f070a0e6c5268b8501ce4862355c02b03b20d3c036806f08da121c3d188190fd20f5c1f28d8b0d56361240cc3d707ca37bc6f486ab83e61aaa3f4c385051e20623d1c3d707ca386c0f98e130d574aac1bb446d88da1aac6de47318b0a1352355c02b00d6000c2c28629296511b6015806b0b0a000c2368dbd0cbb193c26a446d8056006c3b18761048a182c3148e088057010c00183e907ae026401584570bea17f4130826308da491409982e30cba5f5ca488e548cbb0f5c1f2865d0ea636f435584871b5d1aae22b8daa88db0f5c1f2846d1c7a19743a985e99c8211fe71884851c9900ae021809907d20f5c1f2847f0bd21cc4355802b2d751cc61f48043013211fc2f4801d00060f5c1f2824508da4b3439880c926b60972398c04307d2026423f85e90afe12da2f4d245025602aa23fc04301320f942c48245004e11fc2f48e068d57010c04d80030afe162423696bb278615022f4c57f0d5511b67178e3f090a392a001c57f000617a47a3846d0d5752f42f5c133025e12ea23fd2a5259a0542236c47f1b56000c2f4807107ae0f94b5d8e0700574aac32e400388fe35dc2f58e310a8200ac6f280071cc2000c30b8e650a3a3952015cd771c11001e2bf8de52f6a12ea001c5eb1aee39542f58d7708fe38c431a84a71a9e00acbea86591cc61294730867b256a09147a48df3047e161422c857f0ec60fac91d8e670a82142431c96bb069e0acc236851d1ae6399437f871b116222e400188830f16021c0034003916222cc44187a3000602e22f5c47f092e17ac31982990522384c12286351e92379a319c3d707ca091431992b50c6a5aecbea854105663d2431c86590d561cc472c846d2f1d1cc6bea8639048a18d47a4846f0e6219aca46968b1bca21cc7104731a56a0acc448888f113a45dc7f387310cf61afc34a47318e62393c6f28e048e6312946af46ab9bea37dc33d86bf2c625232319ce2d1c5e18cc71b87e91bd220f4461837f098214c42a28e351c7218ec35586ff0e611fa632084c11c6a1aac44791771fce130c6ac46aba91a38cc6ba8e008bd711fc2f58e2f2f9e18ce3a88e3a8bd75aec2a087251cd517a623f8d771a7e34ccb5d85410bd218443928d448bd311fc69997d50cb2350c2a085092d760d3c95a82b31aee34fc3f485e90bd618cc69b86c31a7614746a2871b1166227c34a86aa8c6711fc69997d50cb2350c12286351e9234ac31c92b51aee34fc1f483d7094a129c31982e3113a5f7c4488d890cd51fa6122847f1a6618d47a48d2b2faa19646a1858508b215fc3b183eb2476351c11f85410a125f5431c96bb069e34ec28e8d450dfe1c6c45888830cf61aae6a08de51a5918cebea86591a864ad41598d771a7e0fa41eb84a5094e0b8c6a097df258911fe22c87630ec20914319860b08fe09143b0876308b218cc30586590c723d24bee8491092a348469b8d2b1a86130c68e82ef00be34b4bef8d751a8219ec35588a90fd209cc6c4c28f1a6135be3788d489a43091422c83e907ca16240218f4704c2348495292cd02a2) (ReplayFast.packedGroup 6 0x6c2e880990bfa17d422b86790dd617d42fe86430cf11bae37581290db25172375d0ef090a439a36bd049090e40a2321c0130036190c2e846498c9244cc24391468c93122c24291368c8713bc04c44798c9211e22e8c45708b2190c45e85fd0bea19e422c84570ba2190c45e86eb1e19190e2e886430f9a1bac36b47cd88b2115c78646d788b2115c5f84697ac9e47d2321c45708b250ec78285f50bfa19e22e8c45908ae17447788ef9090a3bfa2e8c45908ae174424684932259174622c84572266122489e444d8b5610743e64305885645ba098c0370262113427285d10609174e272921c860b04c449a859f0c0617f422c845b0b62162c34b84cf0d760c146d045d1826200dc9f2859f126917362d894a088c716c42c5444d840a24d2098c459026100de22c89f5006e04c60988463089a36dc6d684850b91118e22c8daf090e12140958dbc889b1134098845b08c617342e585d10b15173622c8d3702561382231c45b0b9a174c2c5444d9a661724829413188ae36ac8178da9115240a201bc9f508b2006c00984571a7604ac01b9025204e40ac2478ea9013204cc800403793ea34ec095801b089a1224243903d20923ac480d8037015a04c4a6f92b70f861f2c7ba887711aa17148be8361110500de4fa844d090e34ec095904909123ac480d801b00263c9c01b8643256e4d1404b8f751f5607640a0846310ee171444188ef2e02265c4fd446390e25b2441d84628c8727d422684871a7604ac274903c88c745a4438917d0c3a118a226c9f508b234ec818812b206a125475584590036004c04c8133200504ae2fe85f508b204ac81889b9207104ae69f85fd0bea113400d80130912350482390531d725e9c3a9906720ca408c30e86ff0dae524404c809b254a418482e812b03b23ebc7a6805d071214cc3214d418bfa17d43aa89b9207534fe2fe85f508ae40bc4dc90269a7727d422c84571a6634d43aa90291a6f12148194d3588b2115c69a9025091640aa69ac485092240d2699c45908ae40bc24290389a57125477b49b98dd619e24cbc9b90b42180c2fe85f50c0e115c69584bd0e1e56c43a889970d420a82695c45708b6168429684bd02a61a24439c8731cfd348633380890d96047c35380dd290d347612082430fe5346e20f97ba99a31014be64b85a3e227922e4c5c91b6236cc454904696430c7c44b4ab3880a29361a093a69373115c22d91d10b9e1684b0548b382a639fa454c5d10b96466a452c7c510c2143a223c405088d223643e85c0910723bc05189b890fb16a45054873a35e52aa438c7c322d239fc285917c8b9f1c3c0a995bc8b9317546e785d50b92173c6e8919a907302b440cd51329551e8e28584628e8f43ec2998fc28d071a0434183128d5705840ae8b208cd3302c58d815f1565197e20494008c9b100434885910ed5162620494fe833318640cc44e1a09240ec245903288ff15ac29544758b3617621d1d009052a3ffa16dd0f1052a435a014c48510724d22003c62710f9000e0038db300525aec001863500a258ca001c0290a8200a4b5d83d707ca0ddc0bf82db2faa4ad400183e9094a129c17183a31caa11d48fc8029256a12941f483d7094e0b8c44e80032f02352437880292faa197c32b80031a5611fc6a1828f0d7e30aa23ac3d707ca0ddc0bf889d1caa34c471091f90ebe195c32f86f11c46379c35f829118550e8e01496bb07ae0f941bb817f256a12941f484a705c6227416d97d50006386c69d8c2d0caa0a346f742db80525aec1eb83e52ddd0126201919f2955001e01484d7000e3682014c02909ae0b6a014c0291b660e8c344804908ea162472084e11a7d16263148d771a6a4d8c36b86ab0b12391223ac0491b6600a423a8e410052000c32694b51c05193670a83df07ca194432a8e49170a37aa23acd771b7a012602484751b6518ce036931288eb00a46d784c11b8501266d98665000619340248f63185901266d984750c9a18ec1d186bf0c1e000c0248669238a369414c86330062375a334c63b0d7e19ec30780031122229433693c9053219a46f340498746183c0018f551a660e8c3078003238a066468d80492a5919a696392008c9b00a42708e030266162602186a70b0a5e72270c2751b4111d60148dae88bf22448e28dd6874722a46d0427582663d1a030c061022a1382014c2db000600a42c488b308be38bc70d8e5d04ea0a641478d3b1bde381c32f8d75182e0b9c72b8e59257a357213ace1b1cba184431f83a31122223c8e29177245e39bc23a8d711a7609d46f791e3267e362a13ac0670fbe09d43268d8b06fe14c4a5b405b80b64afa22fc8b30052000c6e88c2d0e96389c14c828f1a8e117c6fc4589805216243348dc688eb18fc23a4669805219a2016c05b005a078404746698e8e372a2c4ce5d1cb61d0c72f445f9e2604cc6d042539072065a014cdb91166094c01487a30b12184c35e86490006206414c8669111e48bc438845f1ade3d8a40cce290de237fa2c4c0031859117e9a18d7e84a738ec01486f11c0100a6001845f0052220c1298e2f1c6a1d44be78a4d10323802129c8830052117c00183d707be16246e188730baa1ddc2208819111a379c698829104a65f2a446c613111a366a2c4cdc30c261ca41ef83e510e64d0c1cf8da500064d0c4468589071235fa2c4c7290b0a)) (q (ReplayFast.packedGroup 6 0x250e00183e907ae0b7425888488da31b44b7c49398006365249ac0410c6523e6009859f0b62040c47c83df07ae08dc41a9171087523e600984e50b3e08142d8858b11f2035493a891d829246741e7843a91f3167c10284bb096e535495348ef88320fd42c9959f042922361da8d8290fb12eca6a84b690e3137c907460787c20f4c1b945fd80a24ad499a930c8ba3093c16045c9802602fc5c044618026031c97e44598d5619a2098c0130c5e5252093c00f2535006e1f893d480271724009896313ea17442b38a0b0262284c30384190ad6280c2c79069034e27444d38881106621dc8b489351385004e0098d590b91004e6f488f908b216e426684d70b9245ec11c8871002624e443e86072c0a59fc4a1401391de17240988a1310e2006c2c8888d10ee45a44fa85fd0eee1d443aa8d3513861bc40988a130b92004c8c2941b275615ec1ec916f046e049c9a2846091070aa444145cd81f6519a2e4c91d1426174c2e4891d142623e42e6498189be50ca48ec607123a16444d38881106610e41dc898093cb1ca4a8349a791f211642e085c50b4e135c266498d89be17124b3cf1b10ed24f6154831b0625249e1f883b50869220e21593768ce316dc1824607803627922e6c4d70b9917f66998d368037269c8ae801a8beb108440d445788460c648d842659ff6417c1778f4a82571094be1403d819a0b7201bc19b0899006e00d89a680430ffcb36401b8262008400d803d2ae627d42da856f0ba1006e22b877108ae500c2d1938d040a00dc00d8021002602542fa8265007a466c2d3812b09ae04c449e8a1288b739e4144829721a5115e09584d7124d0a060438120806f1d5422b845b0e9e1492012d5d110ed00864b380130bea098401b812b2a02009400d8013004208e42dc828122f626342fe86070e82116422b8883206e40b47fd902100ce0a1c338905711de26be3aa9066931b3f644c0897b81323a8a441c01b0026260444180992f61220e44185fd0bea0a547fc92d31fdd259e4d380130bea098401b812b09ae04c450985fd131a259c33c801b00260264949496792ce25ec3c197bc931b04ac00985f504c2540c303908f0e4e135c3b8898d1fda34dc811835f135d263683286f1201d24f694989672f7a25ea493cd3713e900de01b801b004a004c010831f05020cac09581330bea09842fe89810cf23aea471c6790ead1fa689c90228dd303fc1884037806e27d2301d1cd0c9900de2fa85fd0c0619e4a01893d006e199c804460389de04ae09586030bea115c69088f908b24992095c8f908b25594471812b0d1204c450985910fd2234c41386e90656367c01e84b32336169c2e048e391f2116422b8fda8fd31daca558401124d1ba609588f908b2004c22b802101b63f6a095c03d2ae6169c22b93310d1235744fa813114261ba426d812b1a691ba647184010b2234e230cc40927bd00f601e88ee88db000c6ee403d8b0a15fc01e8755170900f66fb83d707be180c2fa86e9007a11b4352403d8dd237ec6fb857f08b2006c0098457097a049c7058df908ae380422c8e091c06186400188f9003618fc6ea8e0d007a1afc8358297248a34b2374cdfb1bee15fc22b812d0fd21ba425e898d15d91ba630185f50dd21a924c6c57f237612ac6e047e99bf637dc09684570afe1a2425e8aed07ae006c3f492b708751fa622b8df708b21fa44c6869109ce27b26fdc58511f2521a6fcc0990fd137de47c92c090930fa44244df58916125c7764df381a212da6f6ced51fbd37ae3b785dc9bd304c45094de78b2a13e40b093ec9bc704a40764dd78ada174a6e1c7710cbd36de07d88469b6752a4bc94db1880a3ee24e1c9c327b2280a69dcbf1284123e669d88f908ae269c6d893310da21b4c87b49239dea248c77e4db189ce23e2182c0fb060936b63e194e29abb115c6ae4d918832548a491c4871e2100de01b89229b1b105c21b4d218d4a12d250cc7c32b2123e630188f90bea115c4d393311b1a1a92424c00305bd09de13b884891f3139447c47e98fd25f4247cc4e9098a135c50985c510f61eb43c888f913ea286469089809b1b115c2d280d9096d362e204941e9abb16946ae4d89881211026c3c41907ea10da6c2c3a707e25c34a954d83af264594a414d818b52112a69acd3508b2115c8139031090e40f26bdc5912f2d35de2c983f52f7d35d62c883f72f7d34de22b8d37205d24f601b893c9273164c2c789389ae7123c77747bdacda057c3de4449889210d26b8c41f2eed35be392856b2a4921c622c845b0ace16dc4384d6b849e41ca6b0c08b03d5357e38c8f789abb033c25b4d5b8e323fa26acc56b11dd354e274813e9aa3169406782229a9f10149e74d498b4a50e26a3c4891d6135161fe919f27b1350e13480851d9d35061a08d3f88420e6a69bc459207204ac243905897e346fc2e24b859ba2373c8cd49fb9d465ec24dcc4b705ae1a924d3c0371285265e43b916927b125be1d98438926b10bc01b89430682004c102840d02ee5a441b98003231e2e144d348ef8ba227d22e9c59d0ba5220e1438882917b0c648dc47478e8e43a2454c42526a1220e1c3896e90e306dc2aa483b87b611023e6c32b2301176e2cf85da8dd715ec21d46498c765232321c4912279174622c90330026006c2e8809908ae190c324813321f2121c87346438026) (q (ReplayFast.packedGroup 6 0xd7c7494e7191ca24ac04392269cdf39bc7388f9309263e3a738c489091a3e42737ce8b1d1212147464e6d837a4b42731ce631cc226fa731c9191cc6008c0088e61031224fc0ae8f6e9cd70fecb7f4e69884a0732733c247048a3aec4904e6591aa20cc4934e639cc60ea41d588fe9cc7398448283b112d539860088023049609141ba83730e4a062a72fc0db1e453976008801f2116036a72dc95f0b8e283a72cc8290ae24c5a727c35f2b6118ce319897e92f725a4088950d22ea2512319ce4f0222091c008824b048a007c72c80db040a1694725897b08421024996839b234e18cc7518da49c97392c7ff497b866e00441238019048a25ec12382452cb61bb48114e59848e091478e8f1f050e3c8a727ce4f12fd395eb96839c9cab0aec7eb4e4f9c9a393a6adc24f1ab5393e0888e4f133618142fb8247048a3f64b2d82bb203a1b8c3524e51a95a55b2727c2471fde09147eb801100320a2404c8ea49c9b04440088019048a091c4bd4e4b848e0914bac8fee9c93259405a89209c8f23ec05a89009c8b109c1548313040a103c1f68347069204c406080d3004d390e7218e9d1f9607847b44e439c863a340ef8f889c8707740ed8ee29c83047ca2a85c29c7f028c54048b586265a8c08048af868222d43b08003109222bc1ba4e3d868249ca71dc595104137662d98dd89c731064acd95c09c6f10ac9544e3589d212ea719c4db0b8938c60ce90689c5f03f498d4e2d885603ec1194e2b8a1e054ca854e29a8aa047a2eec5b109ca1772713d16f2586269a6dcc5a91bd1007600e80171b7138961fb93c7086d388e2c78e218f1a4f62098c2a90261387e154893d063604c618691a502620b7270dc7c322d25baa70bc1532f51385629494970a49384e1f885992dfd384620c8e0fa7d608aa16cc7c322d239fc8cb8768859b0b3416c83ec9c1b0e241c290ae9c173f1c1c38fbc91db0a8447642d585aa1a92704c73d037a5532703c0a7008e004a702d16f1c070f3c110488f8bf20d042fd85ef111d380695a8a4f097137ee1bc92b50c6137e6ab0913e8d031a0432c85e89bef12e493c8fde9bdf0fdcb6f4de98b1e17026eece7f22aa537a12ac59904aa377402448f989ca4c1c10285b10b3a158c2b6802b11f2162c95484cf26360534214949c9bbf537ca558ddd815a376e34494dc87cb0f941eb800306e61c9a6ecc59d27ad37560d781b90b91004e00991708b13004c2c44dc780264d626dec0132ab936e600997629b5f004c8024dab802655526cac0132c4d35fe00995e89af3004cbaf4d6d802655da6b4c01320dd359e00995a09acb004cb434d5d802659ea6acc0132ce5353600993009a73004cb444d3180265a02161c013058534b600995e29a43004ca874d1f802645fa602c0132c212f4e009926c970b004c93a410180260402509c0131f61282e00995889407004cb0d49a7802653fa457c01329911a660098698911f004ca8d46af80261aba41fc0132a211e6e00994708e63004c8e9465d802651fa322c01323a9032600980c88c7b004c9d946278026496a305c013249517a6009860a804f004c01345d588a21912047c64100b21854149802f0baa4b842f4808f075646dc9af45e98c2a1e6a2eac6410c2a0a4c71241ef80e2120ca62855a80b7051c0f78547293a01ec93884290f3a47d428f81ef1f6d00ae0158db91ba21d4400183e507ae0dd41ef874b073a366c6ca8da51b96189c1c38cac8057368469c8db91a420f7c1f2802b00de305c602873103e24832015c5e90baa37440158db91a421d440018a0b0cca18f4738929300b518f600183e507ae0dcc0fa8d7f15aa34940ed8d6480b7000c02d8e151bb6391c7248d6d170a18f202dc9a7000649f4448888f0f6648bc02d8d271a62486c68f45e99ba236e400183d707ca4bb42f486218ea20dd22f4cdd1005636e469c85e90ea234843328003252636bc6ca8dab0c4e18822f4cd2107be0f94027851f23da17bc2f491f3002e051c8f0874b073d17a600181d91b5e36544578d248bab34e40158db91a4219942ea865d07be0f940378c0503e24bac44e85e88bab284c0378dd1005636e46908665140617542b6883f0bd1280e1eb83df0882000c6dc8dd10ea22f4c509806f1a7200ac6dc8d210cca0f7c1f28a030bd24bac6024a039ba236e43a8800307ca0f5c1ba800307d20f5c6e887770dca0b7c03792451406314a509cdd1005636e4690866500060f5c1f28f630ea20dd45098d2c9a7336e469085851b420bfca634d3780264bac0228f6a9a6b13e4699c59527d934b6015865d181134861f283df0cc215dca444c05912a0e7c13e4bd38c4e36525c2d1e924352e061d396aa95db0c6c04c402b9ba236f43a7802b1272189e5768da488db579c076402b9b7a37446d086ed00561d243aa874f0c4e0f9400183d706ea11b41f283df073a386c6f78b851cb9189e2bf8655041e530c33c8627097900ae6de8dd1170200aa5c2c28718092e066de8dd1000636545c082931b492e063a7875500060f941eb83751c36371c1af8c1295db0d7c6e34a13800637fc6ea835f1c1d282e0018a0b1bb2377c1b08d66941735e41af83631ad1280e0018dd51a9a0aec70549f596d232f4b808cfe93db5c045e949d18caa59124e1c1292bcd269e00186150c22377a2f4ce3d0bd1258e03785ef2405) (ReplayFast.packedGroup 6 0x25d41d98f6f076609147ec83b306c65d5c4c7437b8bee182439380230022064412a893f136e27e438c816512ee0ecc7c6425584aa158c21788e506f63984205899b127e09542eb842f11ca1dbc2ec84151d4607244e645d78b5e167450785d7142a13cca8f88f492575d5c8c948eb8b320fd421b88eb2d3d0dee12a893f085e23944959463079e0dea495c24704aa39b42b2893f27c210bc472892b0bb1356e205837a9a7f1064bb949ff9c9223824b9c24b048a4b52475c70f1056385c1bc425584aa23ac48c83b912fd23ae12a842f11ca24fc2b688eb272a3a8c9f085d891d727341d6897e8bb3166450a97730bb20dea451c0fd09da49622e7c4f31ded0dee125824506ea173c1b94255927e09541bd45d98816266a12ac3f50bb23a8c503895f0b5a095445181952b91228e122842f11ca0fd412395272c9e1c3c4b945d9a72a09564e6841504a90dee21788e5127e17fc12380110032008c304824b003e0dec3a08e61079e102c1cd81cf1336228c05a85d911e9228e2ec8e5e86f710bc47288eb127e228c205842f11ca246450389cd12fe067c1bd8f3d011627c21bdc24b048a054c0af837b0e4a27fa451c8eb127e0fd450388a31a7e3a8c48c8db312bd228e4e6899b11ea10544514d3f885e176447248eb848e23ac1d045d98b660044011824509e616746ec85d90ad21d44aab4a0f8ede535a4f3c3f72a821da24eed5c520cd0b2e1658f291377395479043679d120f141b349b186760d9a4d6c5ab2425263e2c8962492e75a5c21a452187ea1484b37493783362772495c419082a2532486cddf105523ee1238249085623ea47fc5912d3d23c630285f7293123164788425084223fc1e7824b048a0dd41b9890d118a091c4888743013d24360a9870f0032008c0e6890d02ee027c3a795bd1ccd2446488892b1c163f02495c38d1c1a4292488d0e11c1a3f1a486c019004607b40e648c591e223fc210896d079e091c125824506ea231491648ff91fe027a482c5ab2b8123fe478842512be266c47f89bf04061dc447884230842104c20089cd142a268c19d864d12030a9491c48ff8d56283a478cda1133623c404f8771048a091c91685ff0bee19e2478c8f1013e1a443b8897891e3367c47891a691f703ec18648f19c961024202896512d6248430285f7048a4604352901d1fca0b2c1af934a8eeb1dd494b48e78d22265246ec2490496101c46ccd9f07d917762ce85dc8d5723943b988d92742239446c88e71bae17dc304824511ba1c9c3558905120224446ad88fe91bb1dcc2b493a28d57008c00881890bee182439386ab121a17dc00880190116026c8f689728d5717dc304872712ea25ac3558d5e91b3239c4728dd70bee004400c80230c1223c42048189125615a43938097121a47b44b988d9010e237246cc011003e036c0118189120a236447d8e472de62442495c8e50ee624ac2d994ec925723946eb8d3f11ce004400f88e511e2102406d80231bae062400c8245039a4a1c48288d91c8e3c7478a835d1e4523c647287731bae004412480190046092c9b388f11256062449b857f0b020fb421281cd250e398a49bc8f127322392495c8e50ee639c2478cdd70022008c2b4892b031e4ef2473c8e50ee639c44728773080e4d9c2ff860911ce23c4495859d27121d042ff85f70cf21d72495c0231bae00440c488e50ee617dc00c8609048a15a4393890d23da025c4b989ad11e923c620383270d422ff2473c8e5080e0924122832501a20b72472cdd70022008c47288f1031e35246eb88e51256239c46c48e98b3e4f6a472cdd70bee00440118609031223c43938e7311ca3a144d848e591ca05840ae893691cb3de438c89fe91bb239446e88e902ba357a478c92b27ba23d2475c2470032008c12581cf2c12074a473c59f0022008c6eb85d30ad2063c21d840f0ac623ac47388e5130e26ea473c0190bfe120c2fb801123da352447888e9012e239c0b084f11cdd261e3b793a091d723ac4c3898f1bce264a475c6911a922394474924111d524ae49585f70022375c9f0856923da008c0c786090e4e044400c80970ede09144868973135b021c948890492e709147548e83251e3ad428589b0921b0044011818f0bee1824393890d135a279c0b08d5e925724ac0888dd7048e004400c82450ba61d5404b8ebb12e225ac4b988ff076a021c753492b925639c62d8859f271208146eb8011004618249bc818f0a0e10ec1eb858a92573bf4088892b1daa008c6eb8011031239cc77f89fe9257008c6eb8011031217fc2fb80190c1215a42b187271ce6120c04b91ed13fe24ac7388f790e3226b277fc92b1ee539ce6eb8e7312213bf62ff85f70cf204446eb80110032025477cc247048a3aea77bc59d09753bd62ff85f7048e09147f68ffd0516416496990129ddf3fb48118e8786ba3a1a776c7c322d25b24b624ed58b624de2492c69112493b3e2d793d29caf15b42ce837c854f19fc1534d3f848e0064011824b0842395c69f4e639cc624226efc7c322d2377a760c0ed03f534fe123824b1a7d3a8e20c895e874b0cec9f841c9848e092c21481c90e7a0e92749c4191d1339949ec4e8786be56f2742c93f2e0226fa739c9052e0223ea495c15f02c224aa708c5ad033a3842738c2451ce20584739808711c139ce7458e891d0a121c74887531d0e)))) (q (q (ReplayFast.packedGroup 6 0x18447f58ea320c5015e01c9037204241444d790571ef6382c9758eb6807308f48109051135e415c7bd8dc91b9600e47f58de10a823fec28e85190a260a3c831861125323eb42bb865925be22dc82f82651e9612fc02f904504e61b0c44c4039a0a208f48109011135e415c7bd80390c2a486c14a87b31122015c75b80452556418c33580591f5a4a640ee8ffb07761984bd94059a68a15dc0998659208a1b0c82f4057847a40844d7905700ae3fec02c808e80af40847bd81e1135e415c90d87d90f6a41443ce88c31f5a14c402b81410f7606aa11ed02120a240444d790571ef6372431f86410c7640dc7fd905f1bc21e744618c1705fe3fac7d685311d6e472490d805703b605041bf8e1880b326bc82b8059091e125c81b9045094a416c11e82bb1d6908f64d7905705163dec01c8267047a1f648bb82730982130c1324ec18c8218ec7fd905f00fa46a275ac4a71e553a8e28e8540935f26bc8284e898e4a1d62742c06b0252427a739c4c1208939c6260905e9cdf13f445b4721af4e1c82736c3b11ac1399e3ac97a70ebd380e11a82330af6380a72cd1ed0946144c2c541d3801e002c0e94e4582820e240ee81aa9c3f010c97447dd8c9e18a496e461b8c3600d43ee97c4915f1004bab876a90931064a918e592ee50c36213831b28ee0aa418682791092391449e88af1c3e4dec42394671cc7304c5948c3b186e2af4730d2b92841387e213831b28ee0aa418682791c3e21246cf83ed080e308c5c98427063651dc154830d04f221247228b290b321064213831b28ee0aa418682791c3e24f44578c132e0239ac6198abd293615ac61b8e61278a30ea730c5ad0ad61064213831b28ee0aa418682791c3e21246cf83ed07de383473092f7045539862cc92b90425397e1708e5bad7612e216dc2db1fbd212618d88490ec6109c49e82a9061a1d84351860a9c3f109c1e883470692032470f48af881622ba723c3f50895385e39e96ca9c1b0fdcacd4e0b85324d321c8c3f10721277603189dc87cb1d841f242cd80060b32446c3f11119378600193109b7b1014b2e47a3840e463201dc03b0f4534ae2488d2a9b2b0f64b6c48ed9f7623b2128c32904a10076007801c9adf10848fa46bf87b61afa69cc6292da521261eb88489a4f1a6ca974c2b8006349a505c0031bc10f161fc9710856b0aec15a435387fe0d4a137c23f04dd0bc61e282f087230e9c1c849e187f6462a4eec28f256527262138d38929b105c8d94909881a36f2476c65b2c591f966908d948e5b0b4cbb243c187825b92386c4012bbd1c0e2b593c280ff042403f46bf87d2282a323c4e9298a3d44105820908fa172401384672455179627492048a930d24386444989b6137c615438b8b6a5aba181c2a92e290bb6b0a92b51add0b5622485c084a30344b07423181a20b8201ec40f007902361238ffd048a3fb417790131e9a0ca40948125025a3ae4796904705120164046896520b20aec371905c828b105c21782e90d7a051411894e7049237446e7824b07da404c1228fed085e17fc2fb8609066636ac20786ab137e24fc4c988ec84631af46e78dd10c0a17fc124824b028a0fb411886bb20c108c61238ffd0c0a17dc00c801f0d7a0bbc8098f4d021e04b482386c105aa41720a2c9e1048e3ff418181d705de3d3417682e91b9a104c1fb8e0b23e220a44159163103a45a40a28faf044e08c44af414587ee0c0c1238ffd0c8e09147f680630716051497087e10fca1ecc435854920ce1afc1a887970bca1c04b3e82508a931c0c39641d793c2075c70682471ffa109c48490670a923ebc35f838513991afe18186a708260f3cbd290592b161b0c35f954f009224fa2a4c54920a52426123872913ba109c4e641d7848e3ff42ff801900461824706842b084e075c3a08faf20ce0e344e4894d033a14cc4849053288a40e2706c9691c1709147f682471ffa0c0c2098ef5050e411c80986c1065e01248ae893e86070c0c83083031c1610f48064e0b86060f3c3bb86ab048a092c1ba875120990c0e1e7824b048a382c18187770d5618842e94e0b8c0a17fc9304303a02618142ff83029b674c542674a07a3463fea08ac3f5083216ac6bb8437022a565a46ec423063223724dcc3f52f5924b649680b5131521be289924885af0f3c124824505ae034417242d79b6610f416b84d709da04cc8ae8d5f12e225144908d7712ed0b5e16b8a070c0a17fc43783df07ba17dc2689707026e07bc4dc4db385ae281c30285ff10de36cc0998d5f12fd36ce98d85ff003204dc2688483002200640db809a940f10f420983cf025204945034d9b84aa1dda503c249048a0b948ae8a07127d357e123824513f5281e3448599048e091471289fb12e1264e20185912f5a0d8cb4f4975848e09241258d991ffa366c9aa4919880610dc418882729de264a2ecc965080616441248245080e25a418c82dd17fa02b434494da839324fc2c989bf28f6091c0e48e6d123107260e4893f137e0dec12a83f51d4624642b585d9086a0ecc4bf45d992be1fd4751859307ea0914414882b1062458c3e19169104e396c11691532316170c0ca80dd02a6135c76041c9937e24fc2ec81c91232508495c8a068baf21dca77437b927e0dec2eb89be91cb0fd420c85ab2f6e10da2ebc023002206442eb45d9848e092ca7045d7ae02) (q (ReplayFast.packedGroup 6 0x9141028dbf124a1a4447389751b2609942ec42f984e60be48d387731b9d0be63b98dd085cf089413988f50c0a17fc2fb86091ca60b9c0738d551aae469a173c24704920914173899f0b22137c2d585c32f7a21dc43d898322d21eb44b489fb0102048405682e50d1252ac8ae892885cf18142ff86bb29f109ce30485f70c0a10942ff84231ca6108421e88f5048e27344af89a312fe039c1348f5c84cb0a1c6d14261881a05dc72e941a841f16cc2788dea83e71a24a6741ab8b2238920ccc1df1d5d061e2da81872d5d065e27d855f255a22142aa4187832e0c7419186b505fa041408581870056004412281990dde1bb43718099298a364c6cc94b11a460a240f9419980220914a6282051b26036ca5d89ff1a95061e0f681870e3a06646b2418783da061c30081998cba1aca0c3c105021606ac0cb830105f20c74190855f03da13ec2da81990e7a4ab40e180272cd2013c0c38525082215fc2c083ed06921d6c33b85e8839b4ad4026852a8333157c0cb8239020a042c18e81ed0b6a073495687350bd2083c31a852b009a06649b7420f8abe4ab427d88bb00565e9c10786370dce1c82107c51708d6528a0e6c4fb0abe073445d41f3a0c23cb47f6905d0c36411a0e6c73123b9065e35a81ed0b6a07cc0cb80ff0399065e27d855f0622083c41e81972751083e2af873d084e4ab41898d9507a60f9c1f4826483db13ec2af85b508f65f620e6c10b020a07cc0e6820f0e62157c0f681f903fe154402291430e86404a107c1cd0abe1ad427d85b5255a154cb6581970986083c130426585625b545098d650cee1d6a107c3df07d255ba0e6c02b041e0c1c2da855f039a1cf4956839509f6154c261847b084e07cc11e918104e6099446c4273adaa236433b85e90fca1acc20886df1d11099697c875b23f218ac38e87e50821083e2af84fb039a1cf42da8553084e1ad4187925507d253120e6c6b50b6a083c0e683df07d20c3a0e6c5b5041e042c06e81f30abe099c11c84fb04ca135c261809d2e3e5f649d48195039a08242c5858d04e61b8433b86b30bd109ce7688c3b04522e4a133c59b2775099635a85b5041e09862da94c524aa133211ec2052e39083e27d855f107a5f64ab141f38d6a5a8c1ee83df298907b63989583004d06ae2d1864522d90666bbc8bd2832f20f47b0417f8cce022424f408f872e0e541f64061848a009c1578627266e480a02bc05d01421f8a016c02d205a26bc82b8031090e124424a9037208a3adc82880612022015c13a8a0680c326bc82b802d205a00c424a8eb709224114243903700c23fac13a901080c34084018802d205a26bc82b8491208a121c81b806120a2125475b808f03e207cc7d68f7b24361f648bb93411ff6015c808408fa04200c4016902d135e415c2489045090e40dc03084951d6e01c4828901100ae04cc7fd92b7012e3dec007921b0fb245dc9a08fad0a8e130c46b40358dd608da018c0351d6e00c44d7905705324082018c02d205a26bc82b8613011e40dc018866f1d824042018c02d205a00d475b8031135e117c82b408f805a40b401a8eb7135e5df482b4061935e415c31d8e70806b414401a8ffb00de4b347bd8061011e40dc4d79057005a40b4be58891238a065c831875120cd01864d7905700c23fac14a902080c3023c81b80351ff640447898043135e415c016902d182e083c444813320be3cac7a590450d860182047d011006a3fec02b905080b70d1ca174059808214bc01381490aad015e10792010d6e0bec41e837f0cc20b9c7a588c30a6201bc12389af20ae4bb42a38f7b1f5a050402e9021291207741a381ab004e1edc02187b324363faa01ac9af20ae00d41479020806b00d47f5805720b652f48084057806a3fac4d790570c8200b4816861300ae19b444891c503323cac02c90371e8e04bc8084059805a40b44d790570c82184c3d38057806a3fac02189af20ae00b481686c52022411413a8133113a40dc04c8057238a066479582d12afe423c12e405780ce210495f4035935e415c1458035112200b4306902c807334e49b18629048a4c9432986792c5e1f9201ad1c5005a4d24816402f8ca65314b47402d805a00bc82b92d720a100be016804f0a46418c3088039204200d475b80571fd600bc30f87b3112201649e5905b0c92417c04785e324fa1b1402d408f891e125c02dce73206d0166016851f20a1015e01685230cca150428f875a806b414401a92ed005900d6016852320c640843088ffb00b2147c2a08feb006a27740478fad1d6e07b402b4035805a016428f85411fd63fec81080390a46418c01a8eb7091e00bc81b861f00b61f647d691770fbd00d67fd802d00b2147c2a08feb2022013c9e5905b204200e40f980571f5a1f7c3f087b3006a3cac097809c80af013c8f685f7028e01b402b802680b3199401685230eb5015e0279283242d00e6810802d009e0a6414a828f1d6e3fac7fd8e1f0c6a15040bf8262805b26bc82b901120a240840168299052a0a3c75b8feb1ff601149558e1f0c6a1504130826300de0b3c576939d2a9500b601c903700ae3eb40328059204240444d790571ef600b48318e0b25323adc7fd8045182e488482f813310864112016c039206e408482889af20ae3dec955851d1d6e1504247802d0f323faa02bc05700b341444d790570c2a) (ReplayFast.packedGroup 6 0x1a943bb95188c1b33ac32786530c22135c32786531a0a134406e80ff01fa325c5ed841f0b561832308c5b109ca1332306ce0d045909de06892651c69019e033827724a50d8e1b1860d15360594575460d82ba05845b2436396922b540af8cb480b30d8cad5401180220162304c0110c8d18160088e068bff00446ea45f780221a022f5c011111d17a60088e268bc7004447c45d9802234da230c01108c1172600885c8802700440094589802216222bfc0111b8d154600889088a3300446d744bf80221f92252c0111af1127e0088d6888d700446b3445f8022359222dc0111ab910b60088d58882300446a643e9802227221f3c0111a610b0e00882c2877700446964397802234821c0c0111a3d0dee0088c04862700445e9430f80222e12080c01102010c1e0088a02860300444d342ff80221a6216bc0110d5d0ade008883e84e70044a4f425580221e6a125c0110e610926008865c848f004432240c980220322122c0110c79009e00885e88033009c008c0191c9600420e4c21b043a0f3c06dc57b046d008e26c97bc80230064125827305fe25c416b88e11b4200444908255060225dc20a841712da25a431987a30391004600c82ff12e20b5c4708da10022104c20a80db060d0046008915d12c9004617f897107ee10dc4148019048a3f5c8098d9d04e6004412480230566091c40e82a5056e25a4805842b11e222d2123c2d711c218cc4b68019048e3fbc1c08ffe85af0bfc4b882730032092412288fb05ae25a420b830f124200f44b282a52a463674415916929a6033c20689bb0ece25aa187c2ff12e209cc00c88fb12d2105c180c20d05fe25c400c82450b320954180897712ca548c7eb81ab10560aec6d642d78032092412283f307ea259401e892084e7251400c8249048a0b5c4bb8591215225c44628273080e02b416f86891032368449088dd019a25ec47043078c6625b2180c3f70032091471284370d1220ac5fe88a1081e248216bc0190c0a17dc16b897905fe25c412a915d12ca1a94aa242ff8032092412288c504e6101c8ae82df015a2484344881885af006416b92d912e10b5e9fc825484e700641248245259e231204ac42d1ad9023620694d28033025417f8273011a00644b84145819e16942dc80fd1c0900664bc80190c0a17dc0a2896906360b5a17fc09504e6023400c86050bee0c944bc82d792ca1a94a8c409584e6023400c809505fe0c6c4b88969082e0c0434482d712e224842cc8e2486030344124824505f65c2c172840b06f50bfe04a8273011a006430285f70d4a0bec6cd897085f713a40679638812b09cc04680190c0a17dc18f8325087e10f4a01897912ca25a4352809512421a4420082a51c6a52ac056928085af092c122877705ae167c1be840d0c410b5e355877684e7023400c86050bee09cc6af812f05ae0c9421f843d0d4a025471a42d78032357c09782d705f60bfa16bc08d04e6357c16b82ff8032357c0468273025e18142fb86a529ba1dda16bc019025204cc30285ff0bee182412582d706361aec3bb97871b561aaa17dc249048a0f54a604273811a17fc2fb8679048e0914130cfed20b20a2c7fe408d80320c8c4d1826112fe006412382451ffa3fb4046828b20c21b6482c426184c2006427786dd0dce5c1c2f586ed1df225fa130c26112fd099622d8e7920e20a448514261803204a412382450fd21bb475d41d78b5e158c507418b8b72134a06dc205081e469a04ac57f0b02469a014c4df2f7900660eb80190ee200a44bf401f86761fca00cc01f04e6075c1238011003209147fe8fed12e21fa477a828b20b21b643719195213e499425a401f8316164413981d7048a0fdc7f6801f063a457449f809512d2105cb4f89932f5a1c3c4df815312e502561398029848a3fb41238ffd002200643f48ef5208e465484f9039005240ba00fc18b07ee164413988f50c660cb400f8095082a10dc71280db105502561228fed048e004400c896d1316093c3f489a904c2025206dc689048e3ff41fb8245133609941c09022803f18cc12380110032091400f893f01b63cb408a8e49125a02d44a487e9082a246421594630129062e139818b11ea0bec4ca80a3136e25dc122973085f7062c4ed827303ae23d418e899f082e028c4db83f712ee0ecc218882b22d21f0c1238011003209147f687e91a8a278404a89f923b224fa139c18b03ae091c0088019048a1bb4139897701323aea173d163120909ce0eb86f10dce1b7437686bd048e0914139903d207e41047fa8fdf2ad6190430a86a90cd509ce47a84db13e1062e0c5825527f2075a0c5c27311ea0bec0c5894f1216004400c80230ac6025c4e989d9039e021cafb418b8316167c0eb85b305ce37aa17dd3e103ad062e13981d711ea24c448580110032008c9f0809713a615a4043818b244e2752173c4eb03ad09ce9f181d783ae2852132cdcd1fda4e0482e41d784ca09cc0eb82e70eee1aac12a8d5b12610be6924858a83af09cc13288f505ce177415084df208e3bd44b882451ba2373c2ff85f70c12092c49f814503ae36ac77789be85cf4574139c33704cb09942038011003e102406d843f11ea408c7968e4d1c91099613982650056469a132c265040e257a132c2730c0a17dc17382e906321a9417c8265234e25d449c8dc11b4a1a44143896484cb))) (q (ReplayFast.packedGroup 6 0x1d498f895711be4e344a58b1910f21efc31b894680eb065403a85892e72255a03ac195002e01dc03a86df031e35044e346df889e1144812851f20651b6635b845108aa16a429b878f10f22c6235cc4ff061d1ade02c8a108d67091c95d46ab8eee0a82293c0f50a4d179e15285e68bd3102421285e88d5301c4bc1855a8adf01642b78db48cf71dc46de466f884a036c99646418c82258402c8a110b52165422a84510d0219bc6dc89c10e5221d44328537032a067c28d89ce8cdf11542288535238236e202cc5dd0ee601644f1466d8b3e4a52335c4f324bd18e62b185d28bb71dcc2ed452781de091c6a4449ba64213ec1058209093606ec23e93a88937092c00c84670a4d064e233801880b3016472b80590936246c31c859d09e65124504819312c118e62d984f30a9a1aa44a0454d8ad211d224dc45509363524a698153081a241c2a685691a66244a2a6c49b0b3e0444335449b91d2167c2769449093627dca698193079e539c4ab449b828a167c276944929a610342ca849b03261a044a5449b92b23a4c4da405980b21dbc94b40598ba6375c48d854d00b225540c9856313d5016647b866f0b62375c26e8087093619b442780ad0f5e047c06e84e523ae016431c8eac8a9b19bc47b8dd70ba615342ce82070b6200ac2c585e30ad219ec26e86ab11fa240c357c3f5082e243421b467b8cf627a2355c4e50b3a021c33680ad23ae4c9c3ed8eac8d531944500454d8b3a081c2d894f5021a53e402c86b92d1e1534015858a8d3353e498a80588cdf375c48a869912b6174c2b485e30cdd1a662e9856303262812340c44f08aa4f6438c92428cf724cc328890e8937113c2288087093519be49d89150ca227f2336c087089e1144090849b10961eaa335c37d11b518e60228071012d064e2d6863903265e4a330c169085919761d785208ca3113c22a859702be2294b3746498682568a323c599089e11540af88a529f519062d6820308aa114c71d86408c8b01c400c464190ce18e231fc689117918f69c588508c731154228819d0a6d18de04283b703d518ce202924e8c430d04b0982b71035187e3879169131d186e8938f11051a434a30ac615227612248a24615892a123c898460d9a222decb808cc88bcf106ca0745d58b460814015932088af114c22a8820871b139492343898806374a1c3d3d91a66234c2ba88271bd10e1603b91f685df593ca9342cf88c22efc05542778b66116c11b42538b562f8a009c5b90b4a0c3c12983df07ae08dc009843a84a7081448e858a80cf2fc4a7d405989ca133a018ce3f1971001661686510caa193c32985ef0c721d543a7805908a200c41c285e7000a42d48908f8b223a08fc37f8253221e019c1c4845680cf5aec6f28541069e446c28486170cf62152002c7550e9e179c32886550c9e194c2f780672196433c7c286ff0f0e0d8485f827724a25aec95a8de50a823cd416790c90a1200cc9e786170cf61c6c66a88b111720ec42ea878b000a059a13bd06d05260e2476440678eaa1d3c2f386510c9e18e4143838d08ae42747c082770f0e0e1c8448e851eb20bbc033438d851a1d543a785e70ca218347858e8f0f0e0e1c778838d19a918363a787550caa193c69c936300860b1c16789c3279e0ddc66a83d904d20eb430a8317191a01b419280988bcf194432a90cd223e4534143828d070e426c2f38f08871b5aec1c692b48bcf335469c9363071b0b3c9e743899d0a01148f696cd11750e163aa8655215600c43a78c2d0ca21954327838521c20a1c146907b1db634e49b1840b06ee4f3c1ec8cd5088246c413483ad19190e163aa90d900621d3c3aa8c2d050e0a341c38cd51dae41dc69c936306825632026c84510d6179a018c755185a194432a8031070a01341c4828d070e33541d0852f1dad0e260188ffe809b0e140188c2d0ca243843288655051a013476d438580621d5432a90aa809b14bc1d0891119a900c661686510caa17bc026957b070a0e2429783a119aa1834018838d1f451836143931888af115c77282892101115e143828d1d7d0e162f7804d2af60e141c4cc2d0caa27ea1c2c6510caa14bc1d08cd500623fc41c48f9e84ef44741439098809b054c3aa8c2d0cea1954327804d070a09dc675877717b637bc41884570f265e6a22bc31b0ca200b432a915b05a2034c4fd8099126a0274ba28cd521063fda13bc67504ee0cd21c2c4570ee60c9464b8d0517b6346c541404d8b720e1411b916f028e0c3c2978655185a01344fd45f987524fca1c2c64f0cea10f4215833511461dda02cc6550ca63fcc02c8c2d0ca640541468eaa80b330b432886550ca617e430680590742335480a83851f49185618b81f9250e2b3202cc74f0a5e01b402c837926c649441638257081602641bb81290c2702ac6bf405980da14bc3a786510c9e194c69c861300b20a1c84a90931efe1e1c8434059a22644547c3907f00b2442a306cc2d0ca6193c32a86510e9e17e485990c121861834297806d1f061e1c85e86139d0a427c09984d08c1b194c3288655218642cc7df83a1071233522fcc74f0ca2195432990d5214e43b4143838720ea335469c936307420d04205852f06ed09de675860d0cea195432786530bf217bc3328613192e47c441787910d9a1a2434884e904ee31aa309c0ff0622134418d84ed18d6) (q (ReplayFast.packedGroup 6 0xac28b48438c0a33da080c1012d59210643b88812d92590a41ecca123e220c43238d16900b105c73546059a2a181411c865e8fcb46f441a92630186116c32046058cbe2bec54487e50c0a20148ae883d107f137c26d8d00907b2ddc69d8cc6900b1814379c407084a1dc4be04605951210943798c79100a1024302480596ee547c68b46f3884a1dc43798a890fca32845bb8c79198e100ca9080b5054a1f1c3fe82bd049e30da3f2c7db084a1f94161d32f05851f962028b770fca171443b887b0f8645a49d387f129be39fca558341015a054c3449517049a328461b8ce1076209a4042829a888f1dc422347e598f230dca9080b528d9111e19384468cbf197c68a47e3875e554232fca8917d2197c6ba87db89b6340a32fc65f19ed1f4e1fb87d2822b045447747d3994238e467b465f9a2a1f4c32f8651241616ac5448c790052345a32fca890fa616443fa865f17ce1f6c26f840722ba0c642e18b110fc346b443b465f8ee24e1432f87e08fa72a243e987de853f1fc414f47df8fbe2fa23e9cafb15121f4c3f287e308121dc49b381d11f5e066c6438c1901ce02147a68eb9106a21fa3e9ca890fca1f4c3f147e58fc610245548ba9171a02143b893671d725cec5e047e395f6460419387e119422ddc61b8c7901ce02143d447e18fea2c44a2d8b9c8693036445e42cda34a0b74098834905991f7e6508d1b1a2d1f4ebaa840919422a2448287d3100a039c2288c7919c2179c61b47db973a00a45f347d9a84e09f403c931e8f775ab400c47b7849e0ea484247b58e521ece2fa97911add09de8c9918729ed029e2cf93690876011c2148277014e4aa23d7c1d11f411eae00785068f4f1dcc2ee47a3ae9e234a3cdc03301711e662b48a0e8f1f030c20846f388123744a9a4385870a1bca3bcc05d01d209763e180590806166473f8215028200cc3bc41cd84ba4d5c0e646b787a63ee2328c3212301115e18c925688ab1dcc9b34453864e11463b88fb884cf15a4133405988ae016422a89e307ea114435b8453140208e42af89a5082e5eb40a984fb08aa278c35b88ff0e1e22ea229c453142e11442dc805908aa278c1fa86b70b261424328891b2bba06dc2b39747134a23dc20b9157086e5eb44ce882b02a6059427386a10f86270410a962f015a574c0fd94cf097212fc2be855b2fb1114e02c845513c60fd422886b708a62804328891b08ae5774ba389a511ee105c21b87879062191e413898c88a311444b0445588aa11444b0950108af1e1c02c84570d6d115622980591236191c50044538d6e01642c9845508a6080442d845112c21e1c103844e88af164c100845710ee22fa3c5c68923f51e1e35b85a914111d9e3928d4e8e6b1ce439a80268ca3194402c4743815a1cc63448e348e4316e407e84e909a50eee1cb83ba8e371cf42fa46ff87ea572a2b0c5610937168424d43c9884a16dc1e488a88ddf103c06682228ddb16dc12a823a8dd73994b9146e388fa1b8606180d500311b6634888ae859f352406785a52dd205a416746b988121094302c8350b72004c8b745e98d1206aa0fbc0a703ee580c01f80188af305dc51f941b08c206ec04881f68a1b16dc27d85a3040a45bc1ef858a8027040c009444f805653121e4c605046d01d60db856702ee07e202cc075141201645088941089e23dc1e4814512c1113e22794351382157c27d85a500b228442c882050a1a278c1e489610b6e51f44e78415074e279c4c093230e1e285c344852504e200ac257450d88a225842db85e888a301641e48a10889f169402c8a110b22113c22a8a010a1a1c644e0845113c615e446788611c5515e62bc87710d7115e602c8a110b2215e435cc6b9142d1146a28840d00b228441e48961211e246c281845129a623da281c503038205bc98e445180b228441e48961089e114436c882f109a5d344f946d9a3e245444d289cf0202211a2bcc05914221154229940319a223dcae689a512c2080c2d585791209143650080591422164422784550a1a218446786d88d730164508864d0d711b6602c8a110b224fd435cd15d1339064ea628609041608246d480f903250f262d583c880eb01d44a04681835e06e4230466f843e380a167c221079e087c11981b3059e104210fc0f5043d18f6a3380db043f03bc00c407580ea1adc2d4821f0793080c35c421f8c7a540c35b85a9043e25441fb83c8843f05e410f96e90cdd18f635b85a90db218f44ab908f2dd226cc1fe83c90dbe275a1e4c59108aa114c42d83c9089518f635b86d90b52457484796e90d02113c370863d0e32369c8bc8dc48dc326ac36f894a8d03164422a845316321a0442d888113120f2441995228dbf10941bd46d98d6e080c2d486b988a611542c8885a8cdf50fc1e880c329fa104400c83cf0ad6580c119464188560404119463d889e115422985950e3218f203ac075123515be06d84290b4608cc0df8461059e1aca06dc0f528c101d636c819d00ea247c0cf892f0852590203ac5310d6e16a436c8641033a067c03a866f089e1154229859107ee216c06d856f1b4e36d40ee851f1ac519be0ca8951138a10a485045898d7222da06dc45508a60b541e4885a80eb10240ce819500ea10ec2d1866f12ad01d60ca819d01b6500c03a40db8812060c02389570442109406d407582a606540ce819f0b52) (ReplayFast.packedGroup 6 0x2b6a487d3d915e9242e23d87390ab124261d783b51959241e0b0838692071714a2a81208c2b185449148ff89f6117c39a84652f31238e31380aa8e0f00ac1f6834d0e0e17cc2fd88e291fb1404b82855691f706f499d48f9a7b223de46a88331bdd23761f88b8081a706ec46e40c18182034a47ad3d909be4732478c4db208d0bfe17f84bf0cee5e22477c9970b85239e134838e91c309a4b35470389f6168438148df88fa156246ec1b10031236e0d8816903f123661d589b0885b518c1ec9465036e040c2168661285d235e2b388cf83fa07e402095e68f2b16ac3ca8904918b005c005818e9173005c24143578ff20fc420b82a506ae5c5a069c0d30031213e042883f876e07a23edc3f72d92520a01ac1ad02d200d23ebc771280d176e2b685da842b0fec10a478f8be64c22095c6892bf901660958dd700b104ae3c7842f02551f4e0be81f88f1f345409583f7151216443c787f50d321f6c907478f84721e3a3d4c6410b0605a43eb478f9a2a04ac1fb805915121644450878f11321fd490787d309b62f523c7ca890f1e213c009883e8f1f45744278b770f521e3c5bb48b1881e5d02450c7772a7120fe5bb859122ae31e23d4c3f7086e20ac3e194df015a06ac34482711a1a5c04663478f83561a241fb843710565eb40a988ff0e1e102c3e194df015a574cadd93a706860d14a678397061e139cb8347278dc246f2133c0c10afa10b42088150825704ac67b86511a2a0164544826704721c9c41f878e8f33201c42b478f8b221fd42e188770f861e3ca908c788f1f2dd40148b328e4f099ca81908f0fea20fc2c885c310ee45a4393864d1a2d1c9e63693d91899099e2c88423080e0c64b7d8d890fea2ddc8d68877107e170a095c267025633da173c7c322c104ae68a8059151204ac393878f0fea0b9c621945709b63252173c5910f32136c173479997aa24143e787c328be31a2173c5c328ae21d41738b9c8f1f16443b884070d420c9c22187f507b60b8c05694df0f821f0c8b188770b86136c5ea8905192d1c9e2c8878f0e4e2c4459f85ab120a458c43a85c309b62d9a393c7712a0610248de9367211e4a347f6879904fe17ec2f787272ce91e668118ffd050e30da3c7d15d16ed04ae54484250ee259741e896590cf6573409590230f1e16e4273916f208e58d406e84db1ffa309c14687990f52310a3ccc269051a1ea462b478f96ae2d341d48b22802716e4b7485a500264c6c3c78e048c43102c1038341036a10a4a3395ef094a1882133ccf70f32099c5444867ad7612f23efc2992d4d1e6668a8059084a2a242dc968306f645bcb748b770fbe1e64bd047df884a16e48b780dd0b225bec2038c79107e229a3ccc0590662509c3cc8c9f19be30d41348ff107524dcc66247999942338461b82691fe20ea46818cc70cce55e4add4385884a04141bd42678fbe3452082c17501a65f2202ccafb1512210c433826718f21a64a91882b0f8654845bb857310860164433826718f216c454486992a4620ac8b481051a2e1e641c28d0d0d1222821c2c4e50b625abc35a876f070a1842082c6992a4620bc3c8882b22d21a44bb992330b2a1c3c6868569020a1a9c36484dd1a050416272861129f201dc0828247117614ac233860491431654b9148678ae6210c8ae8b771bbe20ac43384388d3310645f442678472016642185731162016465088a123e21abc414880118f20a942d8841709e21674133869900562ddc4448205015a53342c5894d0d4e1a2417a84b501ba47b426785f3262a005c28348a18d5e16cc20b84f10b3a099c2f18b6b0b2a389434484b5097655fc0259277111736cca7c40599162210c2b980591942226454486af11422ddc4458c7891432a248f888291002458c27285b1113231dc5f382a501ce570417a85710d4e3894a668dda911747c441587f9054a5dcc348888b078a165444e88a080b322c4544857300b2327c621951f0bc62cfa45ac695113e214a3d5c7ab23d922c665088430ae61abc02c85731086139454488b10d1258ec5bb48b1913a2fa202cc8430ae61abc2b985e316ed015e02c8056915f01646ee48a580b25b82137c05904dd1e0602c878080130164004478980b21e22429c05910a5215e02c88568bdb01642f6478580b21e123bec0590ef9228e155845a914302b45ee9543176d22761fb80e72b7d226620c84171751210e4218cf69123144c45b488f810e5942444d4dd2796475a34cc5b10016003434c4453880e114a442c02b25bd21fe38f8723072d21ae0af873290871e9c2b9483d8802464232fc7732c4518167ce84ff0625029e20680a68ae72a2432f8605107a15ccafa86aa8ae720f457b860519e62a240518cc3076a0fdc64e8417086220ac3e1857316e6168e2cc93908ae720f43028a89193a197c35585b919e60fdc57b84170146330c1da84311056081c1b38d090b465d5463a82a509ce0f1434494cf096a03540158465095e39bc2c483971f390f168b49723246615cc1e2483d95f6197c421883d10fe21aa181c31d060521fe3ed8a8890d757d465091f12e9e20c241ec83d1512345c323c64d0c8e234a42ac3b9076a303241ec8431512197c103883d18f2345c42a830719c20ebc4c04867877230da41ec83d151121566638851876a26023c3c78723e1213e20b8ca090970364aed84bd0a2f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39ec0dd81b1008e03120e5c02b009a1dc4203809d03963d0c2da897312aa135418a86530cf2529431482e105be035c25487b90c4d25ce026809d03963d0c26b840727be22a4b1b967712d9072e04e804d0ee222a40e58955240a135c4b685b509aa48043298971a96a27ea4aad26f2f8d072e02688a9013a1dc44aa84d70b6a25b4b3b963724024b2c26a81cb235125b62c8896597261e5460149559cf60b449498953889240ea491c9230f2a2e2c9ec8b8292472ffc9ec8bf88cc751e435d44818eb21d74312892280df1204036806f0ab21d543314945a4ce01cc46f493395621e5455149238b6a1d742a9847b0cf11b96b9e800d031d12fe171862f05b90e062a186bb0d3624ca17fc27903964b4214bd6772526480400182c7011e157212cc55d0e961552054c2530b8621d48b1890517c501360548941009a2594372825914f602a43728a7d22ba28d453c84d900ce414c2b38a2484b31b948ae82590ace25142e288770f86248a12cc0a920a501363728a7f07020134b1780a90dca12fc27382590cee0bfc2b3809d208e3fb482c8eb909b60a5c60e42ff81520bfc026492399e22d8ca7d8ae8870354e4054c95312ca01344a98955042228fcb1785670152011449184bf036e17bc1c049699bd246fca7d495592a62554026494589be136c67446e592d21b94026962f128a542418e82d70d42349c37a8675004d25164b48dd11b9e45744a294c5125224fa4b5c40b233125a6372895312cb0134a84962f097d25863dc831292b70d0439e842711f6206c1bb8f07242d255e0e581c301891b9602686e512ae256c4a2962f0ace12fc04e82590cee3ae47f69059052e29524adc2110ace02724abc6e522ba25142af8567127f28ac51e8a8700ce2a3c46bc4d9150512fe2da84bf11430e5c23d82c48dcb01342dd88a111ae0bfe48c962f0dca0bfa48cc7230cee1d7a46bc5bb009a24fc45088d71232248e35087030b6a139c054854123da45e4491961f271d235e0db88d728c924fe0268957127d2566a7d8a8692af027410890528de3105420b8a628dcb1ce425f42ff8eb21d743918675097d02a6b17840b0b6a0bfc48586b108f65f640db81bb099a5b3437286f10151255604e8210870358bc4aa82ff04b21c8c234964f07012466205825701ae05ec48c4955921612fa4a2c955009a1c944a2855f2c5e13ecbcc846503da12fa4a2c94512ab255c026962f12aa542418e82d71a4e009c33a8fdc92ab255c2dd895912aa04541fa804d12b61ddc6e78307086e257e20a8bc492b720c44138115131a2fba4abc95912aa04541fa895f12ae20ac3e186a1009a2554273895a92bf36345d7495992b2476c4ac804d0c925814026895507ea1a84273959f12b7164c8a09153015a054c25c85412a2d256611c89578b7622824aac95522ba255c5b48b1709b635d24abc8811066457411c91f1168925568ae89519c662da24a7c82b1b19253620a8e6a92973304b368ada929313ec2af947c928f164c2c78b5c91ff157cb9a855f0e7223fa49dc467126b035c25c48f199e232ccb618b628fb757fc17044cb890e44ca162c4e70999013602685b5058a132c27d85a10d42139ca6784b50056373c25744cba2ba0d8c02682c509ce457447889f4858b01342da915d058a13ec2af81ed0b421a8427396930056119c232849b0f72062425f871d11750e1e43b888110661f6a162c04d22ba0b141b1856709ce27d426d903a86c724d454342c5809a45741b187510996139c1628387031a27d426d8f712086405c7d381dd06c22b6a162c4e70b2216d40ca8547099e133406e80730d6a1b7416292672c5642b449d48fd97c62ef44838aae89970d8c3a5915d031a01342da86a109ce132c26792e50212040c36e88fd04aa59c400c48fd81ae397a265c74b0b6a151c23d847d046e08d41ec810311fa50bc265801891c740c481e8487091e409c0228eac86c7457402688e309ce06347b9903b09b60d8a026c04d128b254c4a0c02b1b9e531249aca3d2e0229c2494c56720a501360268567127d21164228929090e351a494d035092a3aaa422d0252056123c7544557861e0312265c69b01ae130c26584b91a4e11a4013453d81ae16d449485570a7a1404234869b004e12ec2608d268f730824ab8453d9252155c25e85010d350e965ed844d19a901961d383a4809b45740c685bb0a7a01941bf915d031a16ec298893f0e7a00b43bb8f7d06c6136c82389411f5e251481c804d08f101968ae818d0b76019429ec9390eee3df2032c02b22ba06342dd85b50a6224fc3bb8935208e3df46e7836312823ebc4a2903900ca419c3a6853d20b2162c24384a3205d01960328479108a1ee47229022928b373c015853b098612a47a68f2d0226588a4a0cdcf0056151c29f9039094640bc2449622927f16ec3bb905291c70634471493b945a2904b808a4291c724e47b940c591c6031400c49399c3a28dc513815d14d524d626d84df197633f46698ce906ce2bba499c2ad05c524c62d59752925f072c0e18018925b0e9c16a49298afa4ce2492c687004d0e1e5158a8714e20584543838714e1248e12c95852b4d1a6e351869b004d238e471801890cf4ec443347df8fbe186a490ce290b89247e3a88376923b000cb2f491b9e0234ac6b9912a92331ddc30395a8922b2424489cae1074e) (ReplayFast.packedGroup 6 0x16d40158560800b065c2b39007000a01340cb856722ba0d8c52a843d0b6a0c543a789552b7602a408e919509a90c561c0967705a6047418a443dabe63cea173d3af05cd072e4238d290395065e2da8005087a07b40cb809d089229520cbd58f032d1126b3b920713f510f6002915d127d0e963b19320852f1364498428b84fe4efc32a86f484773ae4811828d1ff9038e904909681bf038c06f87848397211cb1e86ec823b5984a80809c823301b403893a880ff16d42b040538a02014a02dc1c300b5014e39f8548800b01340029385009a0014203805326ce58fa029c005009a101c9b3804d22ba04740298567000a027c04e807f0abe199419385b509ae072c145874d0ea6046497185b505a60b442a087dd2bfa13542ae8dbd2b0d072e0e585c5157a21ec3d6884d0f221b2c3538c2d010e223c24e80dd27fd0466026811d0ace00148ae8053013e01fc04e855f04760462145c47b12e108ee19385b50ace02743a684070fd20b4c16382d1296a5b5cb5d84bd2bfa11ec007800b0b0215747348706823306341d2407f823a159c026800500a6027c04e83270e9a1d4c298807f013a046203fc44922323c0c862914b0c964522029c05309ce01340298327000a1a8437e4053800a01342039367023a116402680050ace457404e963f051610f42af82df0b8a21dc43d87c30f5a01fc02980dd023e2af40438b1f00ce309203fc11d0ace01340028407013a16442228413052d014e01585b5040e109403f823b0a8e070429f85570952128c12b80530c2a054c73f8b1e88b3001408e8567013a58fc1459046887b0134002840726ce04742b3800522ba02742af963f031a0b7c1d2cabd185a11640438e9485170b7c22441b1a0ee42ac14590f8823b0014026811d013d064686c90f9051e42aa08ec11d09f601341938191000a5e9c24041198fd20b4408c411d823a06440268327000a399c3128745036219e4240847b0c9e19542be96cd128a59843f482d3294d0e06b2d82e185c20a3cb2a42e19fc60a1c7fc4191800a1d7439c875f0b6a0644170845f0ec6126a170c191009a00143ae873d2c6e1ce4987811d064e1a6c1709661062a09840d84315858e0b447a38541008657f405580d32efd0b8619381b105bf186c3ef8eeb052242ea0c8c04d000a1d7439e9637023a0c9c04e9677036104760268425000a54ca08cceb91e5a04648234005809a482c02680050b221d542b38771080e064408e844127be104c04e963f052f59dc2248b931d960b8208ec04d0ee200142af875522ba06442b3809d07021d2c20385b505be0c5406e81b11242047494996771b7602b416985412c7e57f414b438189ae11243969292862b16d42af85910ace0c5426a926f23da21141c082e12c7e17d44fa4381832a255c1d243158ace151c90082e085bf16d402680050eaa06442b3809d087a157c2c8874b0016003406b8e7b09ae0b7c17091a924021352170d67725a224cc5c987952f2e2fea16fc5c510ee45a400585b50a8e4a7426a91a92cee47d449141918322040c084804d084a16dc103800500561d542b3855f0ee2457404e946b046e15fca13853f0a8e0704b3b84490396171443d879105be4b94251884518590b7e35384c7239e1b2c3648ff511c6183c23b422986320aa420393b5117907560ea8eae83972c9c55d806718610646454804c81534064757828d1fed014626b8930800b0134905802b009a1dc48ae80a901ba0144a8095f32cc258dc2da81b105be072c261849b0b2206447688749128a154c2ac87db032a5294114800501123b5a002c00517b1064601595010b6a126cb30800d2e7a101c21e88cf282607fc4fd9649290a24740c842df89be09d626d8d0684b3458c43a88be839757ccb1b90171d5a0a347fa41b1889225b2028c0a9009a101c04e80510362135c26185b52e3e09d43bf890b0ab209649d4869b0e923a043ed8ed101ae0c3c4b641b180a20274054804d0ee2101c0e582750362137c26d8aef010a3b5a13ac44127be1094ac341cb809a1dc44a941b1836257c4b1b41b19da237b43a48629268e1562028c09d015200ac0268771080e10f40d8903b0986072c02882751a7a58dc8fe808f259509d6006967713f61d24b6b85591ade561a028c5b5258651ac11b81032c6e070400c967713f6035c3a482d300a257f42a941cb813a3abc6168087157906c604e84df09b6112457780851d5d02a60268771039602a42da81b10e922554a2084d5062a194c0628679294a035cb6741b1809a1dc40e595012be602a40d884d70b6a25b4b1b84071da248b404080431e8e026426a81bb121613041c040a9839657ccb1b804d2a0200ac3b882750e9e1d244aa920509ae16d424d944109aa0c542c880c526a6194c4b2853d296a06544fd804101520b7c36b40a981520b7e7b9904f0a1640a213ac04d03965404af996370362135c2c882df0102259413a82e1098302b44814275ac6e135c16f85b509aa09d4260965a8daf2e9c2268c84898341241478ff685c301343b895012be658dc26b802b0b6a126c2c882df24de150c26082e103f2242cbbf80410d3615f48f684bc85c3130426b81950376427c1d286d720650b7e0fe9677032a2e4c226879517f506c60268771039600ac0d885b509364814267926f0a8601c42ad85f7126a02620d8c1fd03fe)) (q (ReplayFast.packedGroup 6 0x1ddc5bd804913c21a247f696bb09d24cca1a8c2b104720a7419742b5854a1a441aa8351056a4d72158d40d05620f141f8831b119620ac6a2915d01a245a45bd863b1a210ac6a0683f1086e20ac8b493d9056250341f886d2856350341f88437105645a49ec829d0eee1cc410280cf0b4a0ac45c7896517be282ca7894c509d22f5c4c589571d850ac614e832f0e6216940678853084e13a407f82fb096e4c9c3bd86a509a613441589619062d214e14e832f0e62169406784e901fe0bec25b877b240a254a398cd19281a0fc421b882b22d24f643e184e916f609dca5594df18de1a24ae343c587e20ecc1e285a526e11b4e4c083b3078a2694617463b8b421cc4a5543598b4a25c214eccc919f20a74103832309ea0ca41ac8bf5188a0ecc20b8d4518de168407e85b90b025134369839708ca12d21accc3b07ee0c8c1d9824f119620ac3fc916927b2269c15295f9057e02b434482711a210a7667c832309ea0ca41fb940d053a2fd45c7820306b2260455c83c5019e1694a7896e9096e4c9c8f643c5964a5bf421b4355a82e0d544cf435998020a946a288cb185e20a441585a1103a1fe48b483c50e861a241ac82fb22fa2c9214ec32918fa0ecca068d4506460ca41fb88cb105e1fc441587f91052200427a86bd0222093c4d382a52bf20f1405686890d1a1a4c6fb826d053a09c45ef429d84063474b8b833d09c62174429426d84da0bcc31d829c934f0c8c65249a5a9e22ae24cfd6a1057d0a461e2882a82a30f440a8428f8522267c14782991d99267e868828d1e1d0a468928ee9052242e24c0c99f130230824b2c965173d268e5cf89651771267e1db83b9196126760e992848313002c0c4499b81fe0f9c188477d80be1df4075455d8b6a034c2ae499580f207f24c9c81f0f010db61b681f48dd30c8c35a86e8931b0d1c0b693b8931748f46f149898f7217224c1c4f512e926061da8c0e92eb10a406d823312ea04ea4bfc0fd046525ee946923d026925e6607833b1835179607f85b50bc925de6528ce304d230ea4bac1bf0b9125ce86d936d20e525c64998d508bcb17942c5850107cd25b607e85b909d2134c21e84ce838b03ec42385b929ea13a426981c51b65259e21480fd0b7208cc27484d3038a06fc26785c9087a38d24b2c24f171d257e23384b692af49e4a0884bc8e87470c3a182bc9197232c6524955ac5e17da4a9cd151992252e6c28ce2926716d4067820509d221f2491c9330126248a4a2c4ef170d24fe07982aa8fb70c6c15487da927b03e400c4935812207f2499d4e71c5e0f6c0d681b3082203249e84931837a5932491ce2f01fa06b40d980c902691f6e2e687da92432e3c1d68bc2923b024400c42ab82d605ec00c424385564f42120c24104862072485c7970011239e04e943085b3100c16c4461881a542c0b78461044118561d3861491c758fcad948af95322b8c0b28ad2803f0ff400f46b3828222ba10fc5911c6106060c0821e8ba349fc2e8456f81ba0b32180c40526cd091e19d8606818f036c2b780ef06021acc12383d1018e118422d93b8919f09a47ea48a98e325c6a28dc40b040e10a41a093cf1e0e0dd4af795ed06de0adc28d48a38e0e2e4a434c5a90b811f7e20b89268c0f106c3ef42c7858e181a422c9090871206e263892689372e8c24d8bc48fe70fcc1f88c528fb710ac3ed47e386ce343228dc8a30a350f2e1f8824f23860f2c1b243e5999e1c1c611406188520d04af6840b040e57bc15b881b037e07140ca91f5010a07940a993cf06e61c941f2825700c2339a0f4c19d03d11f7e1d888e68e0f067c3834447884a111a3eec40928151df63be87a48c67102431947db81f65884716475d8eba0e7c1ce86752b1d1f266488bd10f63107c718478589b2171212dc5912ee5070e39e8427040a10342a983412c5e4cec17f872f004e070c1f4961304b600641ba82af06dd1dfe3af882a8c3b0fd42c985ab0832170416a861d20d11d7e8b4864c8e8b0fcc3f14739849e1a4483c473389be515a383c085076207a237fc5ab00511bd6434864c8d6f1dc41908423287a1adc0b84025804a17121c1c3830fe51bb670a92ac8d3f2e5ca8e8b7e897f109c9274183881e0aa406684be807b0aa401e41718d6a0c8c07f869e81ef060c0b880f101ee0062166c427040a103c15480cd06360b3449e46d79b222cb2365c3f316091a7e27794228cdf03fc35a94228cc3106ca12464f84021f2489f464b880e18ce19293de8c5324641cb46258d3e554a30ec1dd12cd186e36a895480df1ce40374615883a1bfa307c1750cc105fe26e817e86cf0ed41b3443d8a8610f21b7c36f123917ae21086328b031d84737420f8b3a083a1cac39523bd15fe20c895e8ac3001402c4553884e17aa01dc61d007515262018eec8a7b100c70d44d5883257221dec2950779131e20b8419175d01362c8804c8987057439944c1872e4812254c7b10011128e0438920893b1efc736449b87e652ba240c40b039511de9c8894a88b3057c657423587e6232a05dc5b70a06116406380bb043e095411a44598b6e140c0c0866f04aa087c2244181881a060410d4449a2de0f6c055443da4de17da18ac3fd189101361fb82d4800b0134905800485cf21dc0e5d16905cd065ebcb8a76800b00149d2804c823b509c0e54005832e24a400281970153) (q (ReplayFast.packedGroup 6 0x28ac578945f09b62fc212dc25b14ee2a0c543802102be1f1424e8a5484b70a941ff820128be02d4ad887c10f8e1f0c38787fd10ee0af4719824d19d633542028f40847f185c45a41ef89b6515a03ac07504b6320a0c5c0fd031501d603a81b303de096c03a814516a507be12d807503de08fc56d8cc12cae331a11fc5b901fa13a426784d30cb20fd4103863b05e507be2db83f5041a105c12d8075022210bc11282070b7603f427484cf09a611eca37802b0d4e531411f8c5301a209443bb896d24de12e40f789b90cd24d4c16f425181a21a84bc282508a27120443b425b80ea06cc03a825b0a2602345a2451384b601d43be89810a26197421480fd0b7213a4267897f09a6198e32c968e8cbb581432e45138e4a168421782070b7603f42dc84e912da133c2c0896709a65a4c32c87410cc61ddc289875882e75de40b9814d117526064c080fd0b7213d4267842906824ac44bf498195a2322c16a8ca08eff1ac42c0839704921194b49477d84b6081ca3596050056531432ecad11916197464d43adaa8e181a156c3ad1651096e12d807501a2081c07e85b909d2134c26786590c76156c4b6926f0d7612e4156862592d647b22adc0d10d420ca425c86250ab604e212dc0750366096a17ac4f50e0906ce07e85b92e8e38bc0d984e9099e4c54269425b80ea023403a82f50efa2ce420b825b16f91df607e968d16721a9c8f8882910622004413859110d22ddc3248b5b0cc22ca217ac3f705e716e407e84170222089410384e909a61a9c179823f8b26105c15291f1137220a441588010efe1f0c93d9141014200cc11f42f3886e26e44188827159653bc0af8c73089e31e211fc2f305ea08fc3be477f8402050c40e4477807e49da03ac47700ea26043bf85610b52262c530899f8b220fdc20b844a9317320c26f841724211dfe23b80751302262c52c877f14c1262e03a84771302267c61f951f1315267e20b85912ee6314a4c0c981133d269e20a89a58b260fd4438499f8d7a10bc30fc3330b76579203ac61f08ee01d4641498b80262cea03ac075130318842b0960507ee25ce2c88d8080eb299c03a80590b52311c847945b168901d62c8864900ea58146239157168923ae26d8cbc8c3f187c2b08591082e16a4bb4461f8c3e29c430f8a8f08ee423c20b81ab0d1216441fb843710561f0c2738a3d228223ac05682712f09187e30f8973002611da4b9c42f1892363441587c316a6517c629461f88ee10bc2dd9699082e423c1fb8d8d1062209c30f805929de254690886f189b62da230fc3f71b1a20c4413882b0f86105c381859112a2450405681ab11d6139c344978488ef187c51584770c3e2b4420b84df0de21e1e90885608de3105c378477f8efe47c2378c25b1595187e23b85910f0e25cc53086f114ae158416a886914c621dc30f851a8de316442dd97730c9a1bc44698649104e21a42b949738b22105c8f897731062209c434856114bd1e1e23b84df0f0e25cc2b082d50b8a21dc8b4898f0e1e322c28d8c8292e71e1c23b8647188d1e1e3c3847692a7576c3df918892071c94b3446e38b26391a2fbc4e7061e1b8ca2684cf0d3a17da23bc47712062b44515841715b616ec32489729207240c23b8c830b2216ec324857310d22204419951d1805240e23b85910b7647c4418882710d251ac2b9447788ee2c0423b8ce508ee329c2dd842f0eee0b542b08333151e3b7461e447792062b84b02890308ee26041dc8bfb07ee16446c085bb0ae616448f881ab105620c434487c3104e254a4c0d605120611dc1fb85910b764c8c21a8689105620c43e1882710d215cc4a9c8690ac2316c4a98a7685ab16a420a83f70b220ebc16a490388ee240c56884150b2216ec1d79151264620ac41886890f86209c434857310d215846238a6712a7254ca28850309ce1b8a481c477120626041d68abc930310541fb85912d56279c41588310e1e1f0c3fc882726461a2451589811542517c56594ef0ac126064c097551595260651583f70b760a9427394510b4a533c05680c3057a093428c80170dc625ce2b9921112e3136c57849038b224544418882710d215844818a5f1c6631aa481c5bb0b224544418882710d215cc41587c3075e10544818953147a148454389578b4214f24a9d13f12a1240e2dd859122a220c441388690ae6140ca2883af082a4c8c34485c509ae1b8e2d285b7061e533c37184ce919738cc67f4477995a332c48a84152646240c1fb96ab0b222b6c41587c3082a4c8c46585a108ee2d4a481cadb0b4a232e3448a71299e32f4056808709b6240a42ec4f501a21a8472d8250808f4a14023804102690ad61fc841f0569214e27a80cf02751dee2ff898d0b911de627a974a8ccb25cc8398665247a4dac7684731a86e0afa077c0ef19911b4e946895681df03bc1928c7d0da603bca018b7b0e625d2461d473181de0c7c65246d381de0cac68c436ba7b21c640b2836a81df03bc67c463bae16160434d43c58b4247ec3bd84b686ab069c9e0955886a306bcb7b40ef81de3322158c41923e220a44159163045a1de4115429d883204b62cc977281eb13a49e8893d026d03be158835101a2457414e83b3076a5ae455c946722f606d407780f5025a04a42bd81f504965074a2584b6853b0d4418d829d082e329214ec439105645a43e1829d06a2) (ReplayFast.packedGroup 6 0xbea1f2c1a708990ef6344970a870b13645d2428194ce311c0148ca682b703742f585f51a821cfc2a7944f24de1a14305411d87e603962c7928a80eb1644854406181ca06cc03a806101ca320c6488a670cf6329c0ad85932a0201642d484df0b8621dc08e840507124e9c34483e112d61b7a0add08f1689039603a806101ca539464840e580c2320c072815b00c22b4453386b9080a0a040028561070a21dc43c87bf168a29341de428185020f9443b87c328be311a1f2c5c509be329a1decc8b0e0e300a1c2c5c509be2d0ca778c9e85032d0c3238b2a82b70184072867b1905039603080751921018603094e502b501860308a7101ca0a0403a8061000a0ef4659842500b216a45a98ccb1826164c26f85b922de0374720808919790396072828100ea01841c28cb2877b0a040308075274a32ca140c061050229c21ddc59307750d36385834c850303940ad950100c201642d48281077a0554475945718a50ef619883e4850303940ad84250ee259741e896590fb201848118ffd09ce5d2c8238fed09b60a1c604415b80c201d46594155965a00a45a840e580c20ef4239915d0ac2081c2dc85a9005632f425085c510ee1f0c66589bd16a6164473f83890d162b6c10084a10b8a29c443d87ad097622dc27b84a30502056c0aa80af01ca264c42d44bb96a6019c660428189420a02239c06100ea32cc1de86b908e616e4b4a80dd197a128e25084a314e1128626c84db14dd11ce5108ad9157e547c54a4447a45a48f476843e5884a36221dec07500c232cc379807500c232cc3b883c9077a304a1e4c5b9240223b416243bd813a1fa49b682de8777137c453434396c233d4b2b8cee8257164426f83890b861a2443b8a192bf901a6a6f94ab015a04aa030c061036601d403080690686540433d80590b520eec547811d0dbe56ec3878a8309b25e521ddd50100b216a42c9811d0776137c2e1887722d21b7c9f495ba8777047431087d9084a50a433d8c3d0dbe56ec12b874f07010d0e0308075068629fc67d84df00d2164ca8f8c67000a51a42e1918310ed0d0e03a806100d20ef42b0840b29de21dc3e193a729be0f841a28343015a139c35095a712d60eea1dec06914fe319c1ff82a528be02d43e387fd057a093453f945f0f8621dca7780592b621c3c1bc964f094a4852034c069084a50a48af81d90cf6423c19886210fb22ca45ad82690dbe05ecadd82570ea21d3c85a8f8520da0ef4863411d8cf61094198915e80d3423c5b1406180ea01a403094e5011a2d8a030c06900ea018408e8ae885871d5c994964e84430c3cb46411d80c216ec5b19451023a08842b9962f0a0609be2db85f6844329fcbaa859110d221dc8b48c67054a10049fa876b0e1e1a2443d884d10ee1fe42d294510b72139c25a94cf08ba02b406182bd049a146408484cf08de5d34675411d94fe33ec08e80050c8e319a08eca7f19f6137c2c8805928d221a4014887918ce1efcaed888702a633c42df870f0a360f92030c061080a16ec5508a2b0cf6164458084df023a088412dc5a90b79047643b91690c9a4574565406180c210140c58a3d0c922d6c0028b39084a191c5be87711652047404e8d4280c310941618059147a164443488790f7e09bc59c8b2900c2096a137c5a9005219ec5be425b8e0e2d6a110c18b0ae506a651d864d1461062e2d2932d079208820acccef12ae33d2090d1690f86100ca6f8e7f0ed6029605681530d1237ea034c06900ea0294062d4e515d102960348075014902e627a82070b721dfc0c540a5840e02e427a867b01fa16e40c584cf0d4e1dfc2ad8cf1014a595ca7d8cf70f8219244008ccf0cc2308a05cc20729ca03f42dc84e912da062c267926f0cb21aec34280b90c76189499940b989d2062c67d80a50c9a1a4446988190f2602b4a7d83c519e10296a728c668107021c26d812080d301d412d8447014a0164a7788770f8601a44ac8a2a80d3164ca7788770f8645a443c87bf116a22042d482010cd22ba448b8af50806537c73f87690ed613e471d8033015e054c0ac870f0e2a1c443458d4f100e12845708abd10ae1e24137808301ca06a42398068814b111c2c9805929de21dc43d88790f8645a442687bf116a0294515840329be1dac05686890c622bc422e817f157902962c9844700b253bc43b87c322d221e43df865d116a21ec42687ad0b5216842dc8201040e100ca6f8e7f0ed21dac056803302aa1c3c344868b0c6212ec015845d08ce119472c88b70b1205cc27b885b014a2024250879f0172259c06280550f1227bc0bf897c92cf2664635878901ca223a45acb0119f62a3c2018e7f0ed2054c3878d4f0efb33943838c3c8cbb517c3268a8e893b1c9428d4447840e113c13ac00504ea31fc6398a5f1596137c033427584ea2c04a8f8a2a84eb09d45478a870c9a46bc0104275aa3e344c13a806684b7164c03a825b093a016420194ef10ee1f0c8b494df0ed602b434482710cba19a42238ae88cd3100c2c994ef10ee45a43b4870f0f8639fc0a988790f7e595c6788a871866353c3838cda8cbb2b2cb2b8c7285e71dfc49d82f32899127602c85a903e6516c5439657145507ce1ff85930b4253bc43b87c322d2538c3b580ad03e50bce015858884b701d4103844f000a096c5658a5f18d631cc26d806684b7081c227864904b6)))) (q (q (ReplayFast.packedGroup 6 0x21dc2d4841b033e2f8c5d185391b1e3f34152840107050b9e2c8886910ee45a443a8813080a2fbc1738bc5033e19345d18887162e4e9c19c860717250b9e2c8886910f22f8c5e287bf2cae2c5ca0188a3148d0946173807504a1072e205952b14562a843e78329039509461288061155d0b9e5748251801a1284030859110d2220441991f100422f420d8caa72a562b720c9c59104a100862c887b0801b00840c9800d0f9a01620c9c061004200340c98561064a2fa42d58405097616445bb82e70b81064e03084a1004200345f48193083e16ac25d80590b22146c63b8b750362170228dcc7909761644202851b16ed064e03084a1004200340c98be88977500c02c41938326016408884bb18ee26442bc451b87fe0a9420f82032326232446888d3103a1ff43c983390e1a599410944bb80b2164c2d585c110ee1f0c8b484bb29c62be40568969295613a43c58d0a8977164c2d582518dea17020c9c5ab00b2500c5ba8b3300462d9a0adc02316f9003601081930f9a064c0ad802100c2423c00285670019064e010815b04a212840c9851b147e107c2c885510b7e12ec5be455189d215422dfc51b0b22107c25d85ab0aeb2ce40118b68897728fc2d5948b0b82037443a88770ab6458c3e185c9116612ea0d8c8770f8621d48b183ff29c6084c05685be83271284128815b211e16440c98b7d151e16ac12c95c0832717dc51e85f711e615e20adc25102b600840c984a1083e1644a4580dd0ee206c20c9c4a10b22064ca018111083e41a40ca85750c4b2c045508621922e15e22bac5910b565e5c38d8b5b12d2336a0cbc5930b1e2dc20adc0210942065c0ad457389ce16d42b941b1ac5e139c2da95eb099e06c41cb4573858a533423d844d8492533a0cbc0050942107c2d585b509ce394422782750b2241a4a4585c1032a037443b84cf0f8600ac5438a2b032e53ec2fa8a3d0b4a153a13ac5912ea1056e002840502b613ec2d0844f07c61c942af976106e9056e2c88275000a107c2d59751291617048348877032a45a401581a9040a16940ad8197832e28aa128c02100c21134128454591561932226c44d0f9a159c27485448aa30c94068813f0486152e049891c8a8b2fbc5ed852589b240ea226c0050ace423c226800d8ee22464381962f0b6a139c2b98397001a5a6c16291ed08f6092425c444da11e0014142435987b255f2128c021094201841288771080a2abc9b38b93178a0ec4471425184a2500c2c8806797de2abc58b806703262f8a033d4fb02be25a403387c50f9615d426b886111aa143c32694ab08ba2e8c3449332850b2fbc5238b172a3e2e8a128c00517de04665d18647148d008608c8021089908463e1916929be231ca5541b18cee55d42a2891882ef169417d80cf2799008625081190c4a1494250811902ee164427382510d0200842b38a3f09ce16d420f948b2ea20374af58573099e21fc10886d50dba11f43ad8a7f0e7a0a142e48e010362308a128c4e72c5e064c22781ed000a189a010c4e70b561a042e088770f8633c46338b6300422ba20bbc4a1083e081420694350b4a16442da84e70056162c3dc82510ace05dc31082230a9619ea128c5b50b4a522c941855101ba50b208cc4a100c2046402c8bcb0b22105c8f88e2510621a2441382fb16221fd445f417389ea094208cc5252c5e0d64392855f10da05cc08c84e7089e064c0f68627849255b208cc40b0ac21a849cb80d10652189c27a941d023204fa1acc52500c212845e884e706b219748f8468184a2158232ec59110561f0c8b48b1722a64504a55898f02a602b4344865c86b300ac1ac91f11062209c334467b8dc2580c26746698b8a291c330c4db17b51976387977b0971112e22586e30d951926bdb91f0889b01d467b41ab889a06aa292c0610942149467d862517dd18a62d58831104e2c62312c5ab133d149625080610a4a105c31285ab2edd18968f88831104e1e145ed4621947e10342d2945102ee088c06186e101a6237a305c64d16091496310860a83271c9427d855f0b421494015845d0325188627485bb0eee411c309c4d919d5128e20684a31aa10d6620683588c1701842508bd10b2229fc2fbc4df0f2915e62c9841f0b5641a4a4585c100ba03a443b9169232609722adc5b509d250b2251c5a5005624ca250cc8308e7128403084730ab64e942c8855b080a2ebc65385ab211e2d14251864b064a034464581cb083a1f3c43b822d0b86037426b813a894716ac2c8856114ce137c2e188750946458ca958c8a8ab7311c2bc8baf0ab616ac3e68a6728ae136c64b455b8ab62d122bccbaf0b5615e22dfc153097515e66238ca70046325a2b9c4e70ace58bc31492048ab710140bb87d721625f221f2c4df07c914fe706952a86db0d04206817728361a041b6451b8ace15e228cc4d92399140e02e86b3042512ee202822b045a065406e81f506da024404983e10c2512866418ad100c211cc5d784bb0a062ebc2508771080a10bca0188430b2238c420984448a072ebc25084bb040a16942c885032f2e322a281c77108420d0439e802b0bea14fc3ae44a195a22ebc25084bb8b2216ac2e097971916128e43b8405149a2d12250c591280616ac2e088790f7e12842b095db033a054c0f28a67010a300a250c5ab050111ce0308baf0b2242a4648444d8d12) (ReplayFast.packedGroup 6 0x84c18e9397060654542b0827903e615fc10f427980ce0d3c0c282a90816084c9cb8561063a545422b825104f1084e033834f030a115c2dd87772a9216ec1a7818500ce115c3bb8251055e084c298819d03a23eba157c067069e061422b8251042609e62d48bd10afe5dba109c0670ac20d3c0c28067063616ec22b95e483e716442d597970b821f845aa4159ac5e154c1e6873d12b609243ac875b07a619dc36a892480cf0564033834f030a33441288aaf00ea2ba20acc34f030a07cc2d581590c3a10642c88b19009a5e5c1e1906911020ee406e819510662ca484696ad08d638f46c88c5a83870ee46c1415983e616ac0ac8067069e06142c897970b8221d44328213271a42342068205199e33c40e183cd084e110c67b82af033a11aca8382790e5247d2109c1f30b56056403382130b22170443b821116c5084e5b1896919e107ce1a7818504a2019c0ac8bd103e642340b7938d28a216942c88be3042621a45f486b52bd600ac222421384a22e8c20682050b220d3c0c2887510ee2204432916910664fd424d870f084e0d040e1844317d20abc109801883e705640338251069e061416f8b171746061c0f98be885bf09441a7818517a22c5c5f1966f12d21f0c2d3887727de19a2109c27924e647d40ca89e482b3019c1a78cd10309046658b8a47227e2e8a033c067042604640ac8ae71592064e3148d9082b304641a1806780ce16ec1288213211a05bc08c9451081a08141a7818502b21644bcb819319ca109c1a0872f07d2110c157801904f249cc8fa93650eee5e9c16f8c3c8327046410985bb04a2019c9c6908d02b21644bcb816f28a21034102834f030a064c21383410e5e0fa422182af003209e493991f5032a4d943bb97a705be2fdc4248c22832716442d5819310d237a466b419390ea21dc8b191690c9a315cbc98c5482b3019c08c834f030a070c2c88193069e06140338119038602340ac43bf87ee21c2109c2131602019c08c8213280616ac565802914550d0e2d58b1910ee45a43268aca842704640338251042612ec0ce86070b2238c44349797077e21d443b8ce510ca45a4a3987691a261c3c1a1460780ce084c25d811904a2164471888692f2e0efc43a887710ca45a432687690e1e181ca398c5a8c0f067462d8d4f18e627943d94343aa0e1ed46a7421380ce500c08c834f030a070c0ac859103275e5c67241598b225e5c62d85ab005229da08cc19304a22abc128806702324e342c881590fea181c43b888122d220cc326869e82b309441a7818503862e8c32688d311aa209c41980f1179244d46f441198232064a090c2bb05350466033940304a20462033c0671602019c1098159024216441a18b7516c2106471843438b2218741a1865d19e9048612881590fea019c2c88b1517ce25a4a77812117c105660338213069e06140c985ab02b22cdc5b084010c4a1cf499d8195164e0ee426a41598b2216ac298861d12d2056491b419384a22fba033c0670b22084c1288aaf03262a6469f8a9283272b2c14e8ae880cf084c0338627032619ec5978b330d03106470697928327164412887f50c3a25a40c98c6118be1976a7781218e4a048443b40678426019c32e8b390cf7193446a88331b222d8a32ec5ab0c3a09ee0c98c668427084c580821304a2101413d8bef0b222df468b94ef2f2e21dc5268ce484f7084c1288bef0b562df42c8896904f6344a109c2131596094455785ab00462bc2109c4050c4e084c32e8c79167253bc2c8979710ee293462d465d8c4e16ac0c942138c4e16ac1098b390b2225a4639827b8b4213ec2af82d9246d084eb1786270b560d3c0c28423080a084c1a085530e7a197401387630e5e09ec01486911a5e2952109c5ab0cf6240c2ba81530b265164109467b8b56193446488d322c6209c4d68de919b5197639e8341080a1c8cbba895b0abe47e2313c2510b22019c3fa8ba30c9a008c469882710d22f52033c2510b22019c14246258b56187420c8ce50e8a2cda303cde910d22f72078c57f2a4502fe20c841d15b902ae15780f1017e02aa13dc341063e108c2028d6f04f6367c50945bf889e016229cd0d51da60a64875451b83be2ad225fc2fd04f21eea222c5b512c1110e1a084bf00060dd21e6c5530e461c7c1f486bf04920b5c3434345ad7a21da173d7752af9084e1ff859304250b0e09e84ab026904c607d842b040e0c6c154840b11060344aad813084a30d3c11c8185830a094400684a100c20d143e68771080a14c404f9367088a0c9c17383d90e4a3c1cabe82c3070717cc2f7874085cf2bd46dc887522c60b9c557434580c212840068251030a0d1408894030c4a2aba1a2caaf068a0e0c3e088751b722bd43b3947302a6164473f8a1b0bee2a7a1a2caaf0b220d121c1d1632b6e28aa1a2c41f20d2069c57042e7aa56241451142b78b4203e407985c912be00620c2c00d094200841288061001a10140c2940b06821014298859110d221dc9d382e7162e0d04af68421080a0814aed95ef056e1eca173c86910ee45a45f7864d17450616128806109420034202853103a20b9c3b893a5070606145e2859110d2209c43b841b033e2e8c58b8d8f054a10049d38339079906163928771080a550c0c2926906f20f641a284432a5a559c2f787410ead0e0e29881d1178a1644434887510ca)) (q (ReplayFast.packedGroup 6 0xf242c985a90662170c43b91690f8621d4100802f060e16840e586bd016e15ac18a94d1015e52ac3b482d90c2e13dc0ac43c9967200be19881cb0b520fe4017945709ae02dc8c0877106420184130d74b1ddd00be0e583f906620c1c05b83ef09ae136c212820723021dc4190802b163e5d2c2dc877f099a0f24130802f046d0fbe1fc8307039615ac3b8965d07de02fe2c885a91cce02fc2de43f983960cc4208842b09b62da4675945f0f8e1ff405a859307f2455c6fc83c71d0e0af2215d5f500c1104619880b7082216a4a2b8b630b52515c2c885c3110220cc4b78b28882316a4a2b8b52866306cc0e580b7066229c421291810ee20c84b2e8a6714aa0f44b2c8a770fb22382198c1b3060e02dc1984343868653ba1f4c21110550cc62c885a1147a29c4a77856b10ee0fa416c8a770b0645ea0e5c013039509e613c8b3883970cc42d481b32d06072c62d43e9910220cc46e8a7e866308e403083310b260c1c2d085a9036615ac30f86df02fa119c0ff803f008612dc26b85c30a9221da198c37f060e06cc05b82390c3e1b7c0fb83312f421f643a784471651084e320816d03f107de0be846708fd07262e68212835b19c46634151801e05d40fb81c8820345ec0da83e90af605d479c821c806b5ba401a81ad0202104201ac42b0c8208dc0b480350b060542183c013060d0fa68bd81b50f510c1e18383e90b26126ca80823908861114678449b87d20c1c2218d0d18e616a4a2b84db19fd111663991591935110e18381b3150d0fa65b88307860e08e4b808060860f0c1c1f4950116c50fa611c806116ee0f364cb8db8860f08e403097af05eb105c5a242138852084a16fd46b00b10ab6537919314b1087e26f8602842706d40fe965901260d1c31e41a99a6a33da0d3c2ad16b5037e2d48022816f16441a780df00c202dc0d3800d0b5211cc2e08881106647c45e841a7834e02dc1a780df001a01840d487cd0b52170418388768353019c847834f01be00342d485c110ee1f0c05b80610231069e05b834f01be01845d140b780ce423c2c881a9069e037c239800d00ce076410981a706fe16a42e08881106647c45b185a90b8221dc8b487c310ea107c83481a3291603a4152840329a20bd405b917d0e220b7a0d3c34f01be00342398213083e16a483485c1034e220441991f1199d084e06f8213080a0d3c239841f00ce00342d4975120d217040ca88770bea350410f8a4d1479087e9b3874b126a2252109c34f01be11cc20f800d2ea241a40d382130f9a29da109c34f01be00342d485c110ee11cc20f9069034e087c0d4c1a904260d3c06f8473083e00342d4976918cd084e1a0834f00ce037c00684052b26084c2028877149a2ce20d4c34f01be00340d48472877f297c2fb8c7e8353107c0d48c5a85eb100c17a4343842221da17ad163040608b4120850281bf019c17680de843f45a43268ce48397339453b873316b506a60d3906881e30fdc52f887118fd037e06f908f00cd037e078821f01e22ce447280f10352037c0788a5e83534ff463340f1847206a458b81a90b2203c41a181cb077e2c620e5c3ff047221dc3e1916929c63d9c0e5876b015a054c387868905e90efe2d393ee868706a406f82518472291a078c1a901be08e40338a4727fa2f44183882b10ee53bc5f4825101e10c1e8b482a78c9a2fba0d4c591054e10040d493fd25162d8a0d4c59101be06a4153840119a24a2c51a42a7835216442d585c110ee45a43e183ff29c63d9c056815327ea1dac3878689054e0bd617a837885bf16ac2e0887710ea080c834948b1a3a207402e890a854f16441ff928b0352037c6688a7e835316442d585c110ee45a406f84010c9a0a9c0d493fd25162d82153c4010b56170443b87c322d21dac9458f6702a6538c15c93f50e1e193443a82a727fa33ea153c20314fa10146a793a72b8629d20d0c82b2a450566411867d0d2a202444d40df85be2ce416f81590b5616442e088770222045406f805903422acc63341a18b56170443a91632a56316a06fc159022a0b7c2c8806705d2094463384050b56170443b91690f8652ac20194df274e02cc057833918b616ac2e0887710ea080c20e90692916347440e81a101be0a9a16fc1590b5616442e088811066516c6c882df19a22d8a16fc1590b56516c3238b7c855f00a45b7427980522df20acc11102b1094639e88fa82b308e458b85910472056466882512a3e2fba128ccd104722e6c5d084df0b8a21dc43d87c322d2213473f81cb0a162dfc0bf8b9882b308e4033821f28be516c3e185a9105601642b391352a46401c20a833702b22f1210fc2391745084ea778db91661072e8be93f5160906c60d384d4817f1c3cbb64067817e019c205834f030a0aa49cb8067069e061405f831b0b765794033834f08ae061205fc067069e06142dd8457017e0c1ca8a95ad1b9d02fe128834f030a019c22b856103e602fc9c68af51b7221d48b181b100ea2aba05fc067069e061422b81f304a22abc05f8a970426288a05fc1f300ce02fc1a7818504a2158422b8aaf0396084c55040bf869e061403384570ac216a40f9825122ba164410f80bf04f22b7451283e515cd09e62c885a904f204541df8a9e84f314fc511421f955a2a9c50e8aa5134e2a42109c11515d107ce033840b069e0614154825108ae) (q (ReplayFast.packedGroup 6 0xf34156428581be0554054802f016e0d142b38285078e0cc43238d06866300bc05480df02aa0d1405b8567050a0f1c26d8330878f163cbc58e20850b0a141e384db2076171443d91bd0f5a02b4255945320961a446084285af160a121a2c0df005e02dc02c83cd0fea0d1414243c78c8e32ea1a2c02919950a16537802314d1055605481550ee2037c14282ad92520162142c0df016e16a4142945b06c50a1605b83cd16a505562c780df005e055471085ab0509055606f8155016e00bc06f8567068a07fc80c8fe105260a1c14a8eaf1fee4124bcf94cb13a107fe9b7923d03fd055605b80590b5236e443b916902aa516c156415582aa28ca1a2c78314962c6c3998c10860f16ac011417787a60f1a06fc0a90f9a037a0adc5ab068a170206fc0a928060c1c2d5817701be159c2c880b70b8240644fa88772d92056a183c1770b22037c054802f07de57cc18343ef8b22108ca0f83d129360c1e58b8be3178a2e4c0b285f882ef164405b8177060d0f2e5a989bd0af2332a0bbc5ab02ed0f1e07f938281bf02a4a0180a90f9a037c1e385ab0b220f2cb8085c110ee45a43268d1287972dc42d58e22878f037c2d58591016e05de2e0887722d2193466540df81be00bc0c9802f02ee037e01780b701bd064e4f68b0c82ef1fd40bb819317ce2f8418ac1651a69064e3fa802282ef008c58a40df976e2eec06f8bb2823b16a42d58bca81e30ecc1e540a9815203c463340a9816e00bc054811d01e244d40bb8a7f032633ac2c882d789b6170a0fdc87b109a21d4432853525f612620c9c87722d221d48b18a7f226a16945e88cb32b8216449ec93f5192233c438781790ad614a429581f709fa119416b84e70c0905de0788cfb02ee00bc0789135005105de078811d14fd03c61e38193015207ec0bc81770b4a0fdc1e185ab1c7203c42d5856b0b2223dc4c785c30e1e135c26d852903ee0c5462040f182ee0f0c20c85ab023a03c21e3c881106605dc0178def174507ee017811d02ee064c0fd8ba308320fdcacd85ab07ee38e420c822d01ba10dc4159169078e0fbc9ec8c7287df02dc62584a11b720e2c02c43c7883216ac078c59101e107ee0bb802f110220cc6f7887722d202dc5ca93d91735064e0bb811d14bd05de0c983c7015208140178177089e2f8a0bbc30703f600bc3fa866102ed0f1e18381fb005e1984198c7a327b10c1e017830683f704740fd43158d6a18120bbc591005e170c4408833078d04760548117add253c427481768153045c08e833101520c521ddc2110f9d0c5605b829799e25c046594117823a33ec198811d022e037422585ab052e0c5452d84df07dd0c561dd8314852f112c08b811d0662164c06e80ff08220a5c675444b805e04745e842b789d20ada208c41f19210fbebde8c66866304745b141678cce151208ec3ef023a0cc42d5811701ba10641169163105248d408a8167016e29641d98a4887df0cc42d5811701ba106411691632e510cc6017833117450f1e4b78b92866300bc0b3811d016e0f1c5234167823a045c0b385ab01ba106411683f50832566a196d701174d06be0d7898c82cf047408b802f174603fc2c9802f016e131ca91882b0f8645040568bbd088616842f48e34823b0cc42d5811701ba10641169163105202dc36b83f1086d045e0b38c67005e059c89a8117023a515c26d8cea823b04740b38a7e862b5ef426c8a78822f00bc0b38b0b016e047451a8315022e2cf41969174822f139c5978b47146a1ad41c59707163a1b4c208824f1e7e03b408b8ea0862b00bc0b38b0b0b562cbc08e8a3500522d820b3c167062a045401780b717460f1e08a83f50b2602d489f91571bf21f1c1e387fd057a393c5de4315862a059c08e83ef016e29c420c83f5137210dc0b2882b04222a1a1f7c11d02ce0c5454788d71aed0c5608e81fb805e291a0b3cb390b220cc40b383f30de25efa0b3ca3d023b0c5408e816703f602a605483c9868633da18acb6303f701d401781fb023a0c5426380a90fea164c017844a862b168401780b716122c1458383f1054a47c441587f90e86093c58141fb82ce047419184f5027a04ec048877b0cdd059e08e83c902ce164c2d585c110ee45a43e180b70b420c54a6880ad275a38d20dcc1b903f5059e0b38b62879300bc0b38bd0878700bc5d14167823a0f242c885090b561704440883310ee1f0c20c9069078607646c883ef00ba02dc36b898522a64504019814102ce028425443c9823a0f240178bda879300bc1e4849b89b22fba1e4c02f0b8a126c2c983c91629126e2e28881106621dc3e185a1005e02dc2748307162e454c8a080ad096e49e47ef835d087110465978411168d11161d98d6a83630e9c0d84443898e26e40b28be288235dac58e43f997625c045e443c9805e21dc8b4860a823b00bc05b811d128e44d42e088770f8623c208ec11d079216441f7c3f125150f2601783312e022f8a198c02f162d047601783070b56106437180b7169604745964307816e2ef2130d745084e0d4400c41cb836a5afa017c02f03660c1c10385be82b315ac2d082070b6e06dc27d8555255e23fc3b1854e805f004c0e58307016e0cc401783c902b2135c26d842b07de1dc413043ef87f63174afa8211129e31020acc3c9039605642c985a90b8621dc8c087710642408cb64806082b3) (ReplayFast.packedGroup 6 0x20cc73095f516c60bd449340518002019c56d800100a2500c1e68aa106862bd2028c00100ce2b6c0008ae900a20004033810502320c8c1818acb0662111455e4119898e06aa082c0510b520004557836d154101460a2805081530c8c07d885280a3000403384f500a20c8c07d8305027a04ec4c1857b007e03445658aa12cc6164c157882b15d2245421c405d80022b42028c5a900022ba4568864915410006034810500020c94203844107b20f6c20980d105ba0b8c05485ab00a25b6c02e84d702760374ad2822c80a30414054806900020c94203844107b6034417184130b260b0c09f80dd00a102a60348001064a101cb7d8bdb00d2000419284070f9a5bec24d805d820a01a40008325080e11041ed80d105c61a24a0f94ab11a6209c16e85930aa2003c9d8825b0019015e2d08325080e11041ec83e707b6034416e8551001e219a000c069078601a40008105015204440b98c9113be15e467d40018152106408283f50b56164c1008119022238342e3822d00ba26e421b8141105220ac12087c3056209748a0800100ad0cb62509701193502a60d980a917a104761de876a815304141fa81b300d2047418d84c7086e20c4413832d088602a2196c11d00d20c6c0d984c70bd25c2a054c0a9001a36e45f1411d80d20f0c0348923020a0cb408e8bc900d20fe400685131b710476082806912460cb42018d9f0b265c2c2278bc702e61a2408e8bcf0a321daa196c06912460e141f781050c920cb42504385820a01a46cf89230b265c2c22781730d120e142d488991c490e162c9972311a6235441388330b8647c41c28bac87df16a4006810500d202a4b80825287cf102cac943d387f621dc8b98880815302a45de436d870e2c621b5cbbd06d616a4006436b97a2131cbb7435587e24f9a122c33b07520d52082c069020a05ce350817301a213d48fd41a79652069c1d9951516a504161b58069080e0c941b68245019a086c082813502d20f1e05e893c86db01a41b5864b06da2d6a1dfc0d32c990db6034836b06da0c941e383bf0c962ca41d4826909d258d485243c7877e2d121b6c06906d6192c5ad83bf06da01a41b58325080e11041ed83d9017a0344274855105c60b7409f813b002e1a24b6d80dd05560034aac83770f9e1c3c91843bf80d20dac203941e86d701a48ae836b16fa0f1c1e98591077e0fc4bdf43d383662c5a1e3c07506d90f0e06884e906bd0efe26c8b6886db01a40548b1686d701a48ae8b6286bf0c6c9644355883a0d521aec4e70efd0d361fd836a868b16549f940df8b72037a198c85d0ef10c4e2768b86860f165445442b588321042121d4f306d9062e204818a83ef03e42ad41f38b565bc20c1c31b030500f618d803c83df12846404119856604620c9c1d903e506161a78184801b0d3c006414f829e0d320b3c34f08e502f605e824280234b3400840df840e1622054c7db00c101a6034811918d501a601580a902ce037c08c807f00b253bc43b8069042231fa034c0b70232037c01781670b2615ac054802b00fe0164a778877032645a43e185a10d7a1364201876905b21c3c27b84fd09fe01a40fb845d08ca0d1418981fb07ce11bcb664193a2d21f0c2d08b9503260b644f082b52101064eb648b94815302a40b3859301be046405b87cd0ad613a4015807f03de314463b81930bad07be2928c6a832716843e1916905b20ad42a441678152037ca818b39023307bc08c81670152064ca2f94d90f821a248b18905060e1dc41988c96860f16ac3998d06856b49e4034419383262a0c0f7c0a9032604640b3859301be15ac05b82b50ee2399c38793f511a6209ca7780590b5607bc0e68e1714e229543db8a76856b16ac01181ef151d059e2c88167023216ac05480df0ee215ac733870f0f1a4fd2157c3ff0f8645a4a718e550ed5064e05487cd03250ab699284d0832704640c98c2d060e30f20c9c0b701be04640c98cbd015215ac0e68d07049e3f64b95831f04060ad464b41938232037c05b856b039a064c1278fe083270c1c66541678152037ca818b69165202a406f950316fa13640b341198152037c15681930b2215ac3b88e670e1e046446993f4823302a406f9503005e16443c9882702321702156c3bf0327064c05480df2a0600bc5ed8bef055a046401142ad8f96235415341198ae204620c9c193005e02dc5dd80df1722093c2b582ac832702a406f9503005e02dc2b581ff177a0abcb95831f03250abe3c180231711064e58b8baf2e922e4a06fc0df18e6037c0c9835d055e02a41af84090b1e5f3452f9751188d0efe3e680a886bb037c63f82af01be064c1ae85ab0b1e23d452f42af855e037c1afc35d2e022ce20bbc177283d0d7605b8c52850b0fec1424345877e311a157d4030151064e06f83c282ab0abc7eb40df82aa02a405b81930812037c3b897431fda0abe660824f1865037e06f802f02aa094c0148d1281bf055406f8a868327055406f80a9005e02dc1b181930b560abc5b8945f28ae1f0426d9163120a1dc4a6c868919260cc619086f8855f16ac15787331a25064e2c88bb5161e517c3e1887704a6170c26d8192855b07fc7f042858b1e05940ad41558152037c01780b702aa102414287712f9a5d0c19882ad0b1e13e41a28db920463fb443b835f06ba14421a2c58f09425d445de433194e2))))) (q (q (q (ReplayFast.packedGroup 6 0x504293850d15f502fe2c88a2b1b1a20c4413844f00b20b5c578404d8d722ba2012c00d00c205d457a83cd27b22bec46a818b106647c4574400d804a00340008185177a2abc2c8890717c6008c5f48e610232500c58b4025804a1284006800115a216441fe804d04b22d12026c025094200340008ad10b56500c15a8c91076a0132012c00d0002061405f8051004a0bec2d589690c3a100c02885910686043c6638cb30ee225021a1c25919810bee0008adb15f65c040118af4856f008c5bb40bf801a00040c28025017e083408883cb021f100c2c88258817f00040888621160100962c8841f001a00040c280250f6202fc5a98b77120e008c5b840bf8b220814a0182fb0d12043c37580bf089e33da087c5911c4a32ca05fc591120e1bac67840258b22107c0008aa128060bec57486891c49008e227820907d60adc3044021889e345c3c28d02801b00345d7800d004600840128185017e043c140ca47155e2ef4a1087c310ee082e7198bda821f28b42738771208e136c58640bf8b22009400680bf030a2abc5de8bd1098e39aa05fc021001a2c5a012c0690ac200840068023148e2c5c201802517c615ac0878bd10ee202fc5ed410f898e1984908402580d2158400680231b720f3443b836b177a0c9c2404021804208140068023004a06145578bbd120e2f8c2df890717c60ff42c8886910ee21ec8b487ad0ed62f6c3449607010500960068025031e2f8a012c0690ac200340118db9110220cc8f893a517a10086523800d804600340108025041609d402c8561089e139c0878dcf0da255b213ac4a1168a3984568420b84ea0a02087c44f09ce57ac5f5820b00ee043a140c021004a16440c28a2b147a29c41fe825982ba056a012c021001a008c034856104b20a045a28025080615ac3b88c97017f136c05f428184b200840068023120a458c43a8e330f9e08445b442598042003401180690ac20d0c51e4021801a0814010818f14ce16fc25085ab15a206742c885c110f21efc4278c028043081400685bf22ba01a412c890522c621d4719802115e109668ae8069004228aa012cb45022a3242006c025001a059e1968b44801b09d401285ab06c62a1c51e80b70816003412c8db92a5621dc5268a76804b059c01241fb8b6a00acb90857282cf059c2508c9b079a241c2b0806915a1059e482916310ea232c2d58de8804b2a1c0ba81851456241c538402380462fbc0fd85610502059c0118be91746175426f8b170b2600920fdc5a90502059c26f802303f62ef405b88870b222c5c1c485c30d1221dc43d87c3109a537c056863117262f6c22e817e83f7008c0b384df03f62abc7308b170b8a21dc43c91690f7e0a9c5d195db02a618dc5c941fb804625742d4828102ce137c0c78b170402164c2e188770f8645a4bb3821502a602bc8be94ab0e1e1c5c389868b0ad611fc45d845d17b613dc0fd84710f32216a140c2810ac201a4006802311f90a060b380230502019c2d484df17c636e443b887b0f8621348478b172f2a39fc2858b9302fe2f6a140c02317c60f345de4167948e008e011816705020e2c482916310ea0e921c5ca8f0503008c0b38d1b02ce019c479857902ea28f2011c38b004616ac65383c319360a042b08ca1188e1ccc2ea8b4485030e2c0118ca70786326c26f84a10b560a042c885c310f21efc1e28ad11cc206745a295db192e054cb7143c58942329c26f85910b56170c43a83fd10ee45a43b487130e1e1f0cbdc868b0d1e16844d08203031e15ac5a294df05b202bc27b812b1046117464b81fb08e21e621e1c4df094216ac2c788ee847b08f402c438b804624148b1887507160e967198d068717346c011ca670b5629c4547838b0ac2297c0118a828717164447983cd0f622a1c515806923b215e451e437b882a0f4a187c59109be21042e142cd876a16441f885ab0832520c37588310d12209cb6885c284cf16441da939b10d1005600a8068831f47640344175a2ba01a20a4c149031d03de37780f7059903062b08068802b099c0b4860f02ea0054060426791620dec1ec840f0436099c21d41758b7205d40b4860f061e1122071c0e305ad0546a32842d036e0542111d28d26de088a1c2d13f2d8631ca16bc5a905ad07b610385a1074a07b427d855f11fe117c70a436d854a193a17ac3fb069e0934b5d97a305e90876946936f04390bd6407976685c703fc1c542c3915e1164157c15d02c22d7212ec4ef04b71ba407f86b52f1908b61da8417009906ae028813100c239845be4131800205040308adb026202da0a0c145040e014400094e509d203f42dc8721099e19641e6814115322b9c571863b15820f143488838828313a439085b901fa133c32c853102825a3ca7a41418b520004568841715420f4c58c410581f60c7c4ba405180a204140d581930282500c1168cb28283014408281ab0b5216442e0887722d21f0c43a9163032613d4298822d19662d4c5de832b12d2537ca55948110ba3304056868901ba314cb49813905760502116c5a90b22170443a916303265e4c5de41ab820a10aa0a0d27901d904161fe85910b52170443b91690ed61a2417d8104823316a42e088811066206c3e441058b2201442d485c110f21efc730834f0a6200042dd8105162e2da4731819d011620fa082d4e50b2201442d485c11102) (ReplayFast.packedGroup 6 0x2234030c01500b10086012806100520fc41da94831062209c44682050041018601285ab00520ed41f894831062209c6f4888d085e169403080cf0599018601285a50326158419b821d02aa31ca00ac2050d6a005201bc3b71fb100a600280291b8600140128029120e33c401b81d9040a037c0028025005200dc53f83fd0b2221a443b887922d21efc6758769010e0184afa8bd080c3067406081e8806f01441718cf68053009448381d9040a00dca018061010602fc1fe80250b2216a4434887710f245a43df876b0d1203dc014877c81ef0014012834910d221e43df8c5b0e0e2fda041c061006e500c2c88a7728060094002979704a1018601b9403004a241c0ec82050106018405fc8430ac2062c2278d1318e6094c014406187fa00944838591000a16a4434915d10ee21e48b487bf0ed202fc030810b00520a9c0ce80f71a0d042e43488790f7e2e8c0ce8c6b01ef021c07180c186c2079205fc5911a26087c6394083a80600940ec8205150e2a3c06f94030b2221a48ae88770ebe297a01bc025120e07641028cfb19e2020c66783ab006e29fc06f8591004a16a4434819f043e21e44a98c66806f184c2c88025000a02fc67b8671006e2f4205fc5a92f7a02fa041c025120e33c40ec82050106030406fc44f1085030667d8a7f0b2216a410f80bfa2ba319a041c025120e33c467d85a5000a031c07b913504f5018620487e4804b05d40128aaf00bb08e4002402582ea009402e8ae912e235d202ec02502ea16ac2d2806715b60014204805d159600a458083210ee22af4111907c80bb05d40338adb07fa009400282a906060c64a9d8b010d12137cbdc403d978a53ac5c9402f99e206a46594025804a0004a01800515d200bc57d8671155e10642c8803d15965dcc1718b00807b00142d28205007a060c00185e4805f0094000806715b6500c57483f1000a16a40988051155e2c040d8841915c2164470697732a7a15bc565402582ea28aa00ac5b52bd6042c05f400d80d200042b04005804a037c0068207000a02e42df4005802a00140b34025804a076400a800504e9009601280df001a16e4002820715a2020c0344025804a0014006805d022215840178ad080bb001402e80c0804b0054002800d00c2326c18a8b44802b037c00685b9040e139c2d28025002a00140068061120e326a00ac00d002a001456840c1800a030450f40df801a00141038ca701be2d1408782751942113c196410f800a003406f8b450b72018410380690002158453385a9062a326c01588b702560c3c23386df1921037e0308145002a299c56886b910a23242062c4e70b72081c972847d017d013625a8467009902fe16285a500561ee423d858b0dc21404226408389ce1a84179404d8056037a012c35d2d1a00ac06f80d512bd00160268025022200340308005120e0d3c10380bf0ac201642278b7118e6508405a87c70f5a020c4fa40bf800a00342dc80bf084a0134012806107fa241c2c882071cc221a45b8887710f645a43d6876b0d122da401588b709fe03145be84e706ba09c4b49804b044103162dc9537111d02fe0268025022200340308005120e164410380bf0b7e16a4730822d16c5013600686b9009a03140128111001a01841fe8591040e16e41ae844f2d1a0164434887722d21dac015868901be035413840c5804a00340308005120e33c43ef8831104e232a026c005001a01844838025009a169408883fd0b22081c2dc844f00b216a4434822d10ee33ec8b480290ed6319c344884a809b04446788d13082e191c26f878718e50096012804d001a01840028907018a10bc0ec820729ca113c4218e6114790316a728a86804b01340068061000a241c2c88025017e02e40068061000a164448380bf001a01842dc80fd0e4225b42748023099e5c2c32c968f0466104c0628b771cd633da062c00d00c216a47308575035502fe678880516e1013600686b9009a00140068061040e05142278a7f0167099c02c404d801a01840028907028a2a1a012c591147a201453f4005801a01841038025000a2a84b808af5016600140128aa1009a02fc51585a9018a035ea2d8aca818b14c40028025009a02fc515800d15d201841a785bb018a1dc419386a108a62bc45708e630516239a062c5a90a6200140128aa1009a02fc515800d00c25c0457a83fd0b220d3c2dd8b0109be374c2e1868910ee21ec3e1884d29be02b43188af108ba05fc73140bf818a0032059c44f15f50136002800d00c20094550970115ea168420b83d3009a53bc57d404d801a01841fe834f09f614f42af882b28fa245421a4005801a01841a78069000a101c02696fb0ad616842038425040e16e436f8581046e05f406b8467039612f4b3c921e809b02cc000800d000a01a420380610ac20f342d483fd0b2200941a78b7118664e94b7d8d1309be170c6e988770d12152416896bb097a15ec8bd804d19b502ce006800500c20004b418a5514ee01363ec9736800b00340308005082e0ff4000806912e61582002c00d00c200040348561079a00140128b6319e20f240068061000201a42b083cd19e216842b58b630402277c53f85a907fa164467d84df0b86374c43b868b0f860b64a6f8e7f09ee04ac27f80b3015e055c41084670aae207c02a8780804b0034030820707fa00940c7804d017e)) (q (ReplayFast.packedGroup 6 0x4a033c0010145004e009805180020084051802e804300046644013802601449fc800117da019c2b5802127c2000403a8ca48043019c2b585d3000201d4010842f0d56299203ac0670ad6008403a93e100ce008403a91d9085e0ccc0bc92a7015a0ff4014841904063db421b882b06ae297a03ac5ad07fa38e401740679bae0004010806711f23262033c02100ce16b41fe8e3880cf375c0008021150a019c532406984060ff419d87d52ab1019e9ec88d510660d54529402180424fe4028402180a20184204877126ce0082030c00119f101466eb800117da00046528001005e0144a8186aa80a3000401780e70b5a0ff48ae803d00ba4f6446491632ab2338c210805080bb000468840518002107c10188c911aa458c400822f032a0bc441282a518f900f600086aa805f000454640298b5a38e2012c001238d00860008a8d17da32944bb8c3b19c6039c122400d8ad6031a002c4e901fe16d40fb8989027500060028239004a001405b845708160084014831d235a1f3c4159515000200f45e84001804a019c0068001016e001422b952b14ee045466740298042009405b8067000a115c2dd8001001a16a43bb8dcf1ba2463c0148a4717de2f442bf89a48053009405b8067000a115c2dd80010eee373c6e8918f0042164400680290afe045429f8a7680530094033800d000202dc002845714fe33ec1f28cce80430094033800d0002001405b8457004228f458b8b6308322542012c029005e009435b8004804b00a4002805d005e014401281ac805f01a40178029004a001466580750ce201842eb8cc680eb0094014800500d216ec3bb8cb301f6000427494f50b72133c03a8cc71b6e151c48a912280eb000456d82d5038a32b2034c05d005e00a4000802519962b6c5de85ab12d23304030887729de008c6634061805e009400287c322d2537c32694ab015a18fc629405d805e00a4000802519662b6c30e8bbc805300a4012802114e22d4c629945f0f8621dc7198cbc805300a4072802f804a00845a94029804200940028a7116a632cc08a8239177900960178025000a00a42c9805d28421f0c43b85c10b4e0c143fa8023017d0176012802f0002001455781410ce22bea017c5ab005e0094000802100c2164c1fd828502b617040ae887715ea01742d0853d15f501865508d7b16b500be01280050052164c0178069000201d402ec5930002001402894ef02622c0443b8aaf0f8645a41c382152956464c57480ad0d1222f4565402f80520fec2c980250002001402e806102ba34ec0ad84d7017e04146db87e3005d01a6a1087c310ee1704011806880eb008c57d4069838a1fd2030c00115ea2bec1428db7155d00a6012802101be0adc1fe8591004201444348b7d10ee45a43b5864d0d125c2c59c4025804a00a4034802100ea020c2c980e500c2016427d855f0b420b6443b85c10b5607b4140408380d200840028aa116b628f41d580830ac2016459c855f0c8e2df4190877121f9020e2c88021033e038c5b44075804a00a403480a90b2602cc2b0805900ea13ec2af891501ae168416c8df91056020c56540b39cc253bc570837b15d102a601083fd16c616440604069816600342d48069004200145ad85910b82220441988dd24162d8a014c025015200a407b859301ca018402c84fb0abe1684a3e82d9145e0a02072c00501ca158207bc0a90042001451e80f70ac22ce4323865116f903de0108a3d000a16a4905865104f100a601480a8818f06d43e982128153009405480f7018e042c2b0805900ea51ac08a828082173984a77884115d1031e5158a7f018e398416f40f7804a02a4059c00d29de21dc2b596c9203102a601083fd16c6164407b8aa1015251ac05940f780422d8c0028069001a16a458c88810ad620cc07b831d004200140d3843881ef2d8c2dd877722460ecc59440d78b2628ac4a68a76818f28ac30e8a4680c316a473080d714550096063802106c6037c012805d00c21f0c43b85c509b627d2012c0df001a03dc0128296818f037c063800d01ee53bc4208296818f037c002805d00b2031c03085ab0f9623544879725017d03de06f800500d20034072c319080e1f84a7740df80422dc448383cd001a2a82063c561001a00842c985c110ee1f0ca1097672d8624e4a2d8ac4818300840028239015100961f88021032e16a40128415125902a69458b1680bb398402e407580422d8c53f8c6728b6001411c913480c315840068021032e50841c28a2a80bb0c5457a4029800a482c034402580422d6c18a8cda804300a401080250326001402e8ccb015201d202ec025032600848ae8c5300ba0fdc2c8806100521b649458909018e2ef203ac0250326008402e8075177901868ae805d005200840128193028a2ef43f980e5198101760149403004200940c98cb280530174010802503262ef40028025005200840c980c10606314c6c8882922c65e4c03040c1804200940c98cb3004200940c98029000a0c8420485912f2e11446564029804200940c98029177a332c37f915d18a500a60108025032629c2010c00501be0304002802109ea0b8c12d4021804a008401483b5148e10e441888270415037eafa80c1804a00a421783b50b761ddc81140bf920e2f8a041c193108900860128021019e00a42d282cc804300a401280050042) (q (ReplayFast.packedGroup 6 0x5b435f83170bd60a0a15bc08d01dd0aae8b594aa84cb27ec8ff929284c73dbc75381b3ad665b0205bc035016e01620b9c4e50b620e3421e84d282db17bca5c416b9b46348c6cc851b1af904e615b88d903dd0106020803f2f9103de80e8eb303c23dda069c45300c102561bc80ad0e09024e13d818f04ea09a41d6407fa0b2408c75c902f053212540bf405787520d32008c0bd01a203dc04880930a96015c2f98601069601fc04a80d3285e1cd40084095817a03dc2a580570a0a1d8406880951b3e05cc09c807f0b16024430085fb022e13a4241926501c6101c930844080ff152c2828091069617cc049857b288647b40b685d90e3a14a202bc09501a213a402b869b283a05aa02bc0f7012604e404a80d1022e17bc0d99443128647b403f805701c506ce05e84e901ee024c2be81b301a2025409c85ef04c6045c071840710760b720d9c47b0aba195c5f540f7812a03da0b5cd9f09d218ec34d80d1071612e209cc09501a213a409f80bd01a2025427480930a960e5c09c816b279612dc7ed857d1eae5d6c0f89049014606cc321912c8367122c265416b817a034404a940901f2024c6bf83e6827302f42a580d1012a50246cf84c90272168427f9443128622da09cc0bd01a20254a0480f90a9628fc274813908de0e5c34480931afe102c0d986a9096e15f42c6975b032a0ddc387826100ba13e40b588c90ec905ae43285370b5a03ea09cc0bd02f605ac2a583c70271025606884e9017a03bc04a817b02d6152c1e38136812b03bc13281b30556102c192831b01a213a405e82c7070e04dc7a884cf0122024c2c28094870f03bc13281b30556102c07c812903ea0e1c169962910bd0e1e1c380ee8557102c06884e906820dcc16982571c6a47bc09490b7078d099613282d307110996077840b01a213a405e83c3026e099407c8f2505560e921e1c0910126127c1d2cd7f06e50996194935306360c94900877704ca020a1c4c38909d2034405e970b0972507426781370276152c3548a3f01dd0e261c4839789d20344449438b8a8208c21c4c0f9017a03bc155838789d25c2c068872d2a2d0e16048920286f70ee41db83b100c20084180829686d716b40ce886a82170f6cb6e810a80030004aca436380025c0a1aec00112f10d5e000897681df00040774355800224821a4c0010c1900c60008030868b00045f242a180020a821a1c0012d710cde000940c86670004b93433180025c62196c0012de90c760009530861f0004763430d80025a12182c0012ad10c0e000955e85f7000466e42f38002272a178c00115550b8e0008ac685bf000453942d980022eaa16bc001159d0b560008a0c859b000454542c58002342215bc00119110ad60008b588563000465542a78002333214bc00119c50a2e0008a84850b00045ef428180022bca13dc00119b109e60008cec84eb000464c427180022dca133c00119e509860008d1484b70004589425980022f0a129c001177109460008bcc848b000457242338002313a117c00114d908b60008ad68457000465f4221800232c210fc00115bd08660008afe842b000457e421380022a72105c00114b907ee0008c5883ef00045cf41ed8002318a0f4c00118f507960008c6e8397000455c41c58002303a0dcc001180106d60008bf4836300045c741af8002306a0d6c001184106ae0008b34835300045af41a780022d3a0cbc00116d9064e0008a38831f0004617418b80022c920c2c0011871060e0008a5282ff0004614417d8002138a0bcc001145105d60008b4082cf0004647415b80022de20aac0011a1d05060008d1882630004540412bab9e085a08cc50f0912079208ac04f1111043e1fb83b92905042e1e792fe80cb00045bd8ce319920194688410580023292080c56b2e2503de0688d5281c701840008dd7199200046eb80e3036603bc08080e501ee03ea080c0010d7a1ddc5bd8001281a1664bb9810101fe31f4b5b830c82030004a0685992ee6044407d81f3141a0ac465240fb80022fb207bc0011a2a185467140e580022dea071c0011bae346400080ef199230ec0b983312e5631f206fc59d0cd5035e06894dc81ab16746f940c7818e00d402c85670ba5031e01a80590ace054400085a50d56139c01a80590b6a159c102801503f600ac05190f50f7214041cb8677264e1b8423e84e08183000466493d91a2102fe00089a2816f16bc2ed40a38002341201ad08f1bae00d203ac5952ee500d60008cc9002600d421187d7000201d401a9503014602a42d291bd265a02b40a9808301660ea49fb83450d22343a059c00119b233949ec86910ba102a60008c7c8147004c905803480eb004c01a84090846540c298920b0c324d9cba180750106093c2d291bd2dd2030c996826102d21d243848727097e599c75d802b2bce11b41f08317098a0862041c001187501d6000920b18f900d60008013006a2fb4000806112960004009810100c214c4041940d0606028c5cf8b8f12ca0ecc6a28bdf2e66111484286e700e9028e0008101281a14c42d680a31b2220a48b1822b2a7a065406e84270d6a139c26888c31eb5028e000830318f9020e00080610d5600040098a8b22ba2974041870f0e322a142b587771ccd020e0008101148a106491183b314a501d60d7856b02f2139c13880d50dc211b40dc40139bae) (ReplayFast.packedGroup 6 0x4a24569404983d2246c6958df4800301fc27680d5009201fc000805f03ea0c6c049862d01ad024e2b4856323da177400581270e960e8490091a90c2101fe192832900fe024c05087770475024e077805f011a024a050c07f01de102c02481f50636028406682d1041d02861928329063601fc27481372d4a1ddc8118eb905324162049c1f5023a072a03fc0ef00be0ca41928133031a001c08e877706f6408a003d1e70816033410d816f078e001a024c00103ea0c6c27480d12c6a01242d885dd23ae5374049875500fe0b4c75d4049831a457402f8049023a024e02f81f501a20004194831b0b62475ca6e82c900fe13a409b80f929ba475c316859d0b6258d40158093001e4a74233816b0b16028426685630a861eaa050c53b2eb9024e01591d70b62222407a8209112101fe2748129008a489404d4049863613a4b1a80d1000201fc05083b1063613a4b1a915d01a2017c0008329064a03bc04980492e16168416994430a3e14741bc4093ab6605d2024c1ab076201241288279080624da024c3b107ea10c4414882b1002204c3e1966f050a09d40aa819b04d2012404986c11fe9028618d84e92c6a4574068805f000207d4192807f063a06ac15382b500921484344970b04f501fe2ee94dd05a61d541c0405f80be01fc2b1800080ff539c1ed83cf063638bc05e832901de017c0e381c104aa032412b896d05c9017e07e85b909d2034426784d3026e01c498a4007851e04da000c5d300fe04a4097808103ea0ca418d8325056604440c68001044a5bb4717831d2a961ddc0ca80071e5a3ff47a6843900be028441680eb0f7e1e940f187a10f35001eaa58167035a57541534001864a01fc099812f025203bc147818d06360474003816702ea0ee400085991c4a1484344970b04e90476192831b035a062c0bf80010b3238940af86892e16063a003c32500fe0994128841f064a04cc097812901de0a3c0d48599080606340038267270e0dac3e7827922d20472003c325026604bc09480ef051e06a4201818d010248140118c1704f2001c39682e10f7909960fa807f026604bc09480ef051e063418d83b900020994156807104e2481404d804509721a8c4aa427184e2012429086892e160b12156c4cf0b6a0982147c40b017a4dc410d846b00e247ba132c31b00020ee48ae951d105220ac8b19169270e096c29094ab077a0a120c6c1f50431001e00392050559001e0038f57097101fe0fa831b064a01fc2e984e901a24574109824505ae072c09b8599082e03e4712868926665c2c71a8541031a27ea03fc5d300fd075620c95d6831b48048d4926480ff09940ea818d03ea0ca418d832500fd05fe0d6818b0002575a03fc7771cce1c8c39283710a46407c03f91ff0cf2194c0bf4265811a06320bfc7770fd23c340bf418d83ea03bc9db85b109da11d40c681d4841f0d047da837504ca1c9480f420b9ee63abc0ed8fa883eb00442e9856d002107a648d81e90926121477d41e99de6123489741ab860a059c20f82508333332c0b08b6e8327102422a41838d2221ca098c74f2c9d046605180df8b6613b407e8e2f01be1c8426786590aed02fe20c959b2a7d02ce34485ce811f02a40478c7f167202cc9f085630ad22e7418a8b9a81671dbc05985690bbd02ce59c834f03b20634639815d0b2e5b0c3e087c510ca1efc4308f730ac631ac0598bf30b5a067427c81190a6d02ce1db8d60811f2ce404780b30152158c2b48131017e539402c818309d60c5463841838ee616cc950413182ba5c3a05fc20f18c902ce047834f03b206342b480a8811f2ce40ae834f03b23dcc0c680a90b664de43b78c7e806f1dcc6de4031ac8a26541414003820a023c0418319015200dc190831f00ce000c665822d0d22547c0d39503026223443c896a90061000e1908141006e000c1278fd9075202cca8f80e4816708641909503017e578405940bf863e00d42d28059265a05a417f8726806f0c6418f832100060a8421f818300ce08e412980bf006d060e04282a1044a064c69181828327076404e418383b2349494989fb1d4e1d548f28199072a3a5a098cccb107a08aa07bc18b0d7206c2047c105063e00ba001c321063204c4946936d26de48f40c182a1087e5d0c001808f032607a40ad8ccb016a03dc0b2973302a9064e9ab808f247a4dbc9b6824d0d2206ac119973303ca0d3438c973f02ca0a647cc40f79e323c5c14c8e74811f061434881b480070c8418c8131247a4db4a08808f030a0c840c182a1063204c4a08843f26de48f407b81930005023e759901d05324152001d4111b7e48f49b7936d000606d4171828f03ea097c17b808e83275d0c91e936d2822064c147951f0315064ea088dbf2e8648f49b7800304be0bdc047951f03ea084a0c1c31906420c7c0c1820b0d220b320c1c131063e08bc0c1831926ae48f49b7936d2822000c147825f05ee064c8948f9b06c2453a0c9cdbf087e03dc04781f502f104c61268321063e0c6421182c700ce0b341058691080236fc0988193271a0a2c2ca876b11a21ff416082bf015a0a8c1b797c882630c7c0338321059a0c641058183058e4ad41268691295623443fe8791058202b425c84d70d9a199c09842c780ce0c8418c816d0c5e0c7c3448ca32832002c5278003030634bc16382fd294a59da163c4230f1e)))) (q (q (ReplayFast.packedGroup 6 0x96a0cac5950b32065a0c9c4031202464a097c32f00020cd2043c087006d0426879812f21e61b0c362910680db01b4084400f801e005c04d4187830e2d8a0c6c4ff0c8a4c2a0c3c15f19e105fe01b80870566019c10681d9022205740bf8e8325de39da0bfd61d03663c52075c1d901d505562d893ee82574ad4b00408b811600da050c12901420912083c383020d0126024803682331fe43e1812a814f0a6cafc87f90fd9028e7a984771e5d02160c581a7049e48f4174954b02ea41c201bc0370c72028a01bc03716d20214053938d1979029e051803716d2029c2f18bda814f05fc5788d03014e223467540a782fe2bc4681819d0b5a028c01b8b6907fa167c996819302a6335420e83ab067654ac39d87cf0fa2203440a8c2d06ca0a241c7408582fe2bc46818cff010a379c65e40859a0605fc578803716d233fc0428ceb07ee1654051859f081a04641a080a717b60554bc98d070f9e45a40c381531f6a0ddc2a0870f0eda1a2427884b4830f061c7084119881a0fdc051859f19aa067c1d7843b02a6079c3df882d2d550216681817f15e200dc5b480a30b3e1ae4996819317b6054c66a87e70b5a107470783b1185900de0bf8af11a06028c0428ceb0ee6046465e803717b60674616830119aa0744b58411981461dcc2d187c510c20c1c76a8cfe810b05fc08c8af11506166461683b91bf231ac578808510565474616408595e21664a3d8cbd08162a0c5268cd5075e30b404e80851d4d061e1dc8c2c823305fc5788d03030e31ac000811917b65e4c44687cf090232f20c3c40301461674279818710e652ac0af88c919fe458c2b4979324be2f6a0c3c0a30d22341c3b78dd917b6070c616417f9bae028a0a5c3b1195101ee90083a1073a01ec0a581ce82cb008402e816501c904a609483b9076e0882094c1ad076a071208fc11f042608b40b28280823f0d8c09481a68237019c010811b022222341b38059030e017208dc177020a04441da83f11b0601642da8419124e20bc3d6882922c6039cae085711cd6039410280a3010e046c08f80ad09ae19cc2d2947510f905de033802082ab2f6c1fb841902aa05dc0bf8437105220ac8b187f9101a5e4c5b393b71a9231a404681530d2232dc0788c2682ff106454d859f276e2b0cbb9859527b62baa0bbc0590d022bc20aac90d1b0d053e008802f02fe020c0bb8155029e000c18c829701f609a4073818d2b69053e8ae815502ee020c0bf8407032a108c15480fb052e00840728185075246b46fe8dff0f9e0fb4a95814f21ea09820cac155052e04140418011005e05fc0bb815501f609a40738f5f031b0ea40104155810600440178155031a3a9c04480a282ab00440bb920b01f605540c696611e8906368ae80e502ee03ec0bf8021080e4f7c001920b002200bcaf980592d9258320bbc17f010605dc01041858b420d220bbc4250b7208dc0ca82392d0605dc008802f080e1dc4b7d8141000606141d48296830b061433380a2830b0c3414b835701460cec1c78089053e205a0bfc011023905de0bb8179802200ba0bbd3a5054105d615a826902e905be1fb840103d905ae0b5822107ea069a0b5c3f107f606a20adc2bd26fe1fda047c08f0465055601780e7020905361db808504c504d619d834327e1011e18f92f52416020c18f8b21026a011cbd290e30e9605540a6821882ab07fc1d18fd8829b0c7c5908047026a5e942238399013e0e8c3a58fd926de4a1a09ac135063e027c905804716421d2c01081ff01065cac0544135863e027c90584231b122c843b880fd04320edc010412fa1fe1b048804109824e026a023c31f02ee0c7c023809e81db08b417187390429011e18f8109025e109c6c48b21283e0f441ea83d7080e0e741cf830b12f602ac0a68135008e0554076815b02d608cc665869120163f5c36783a282d70edc7ec8f6f049e057459c415b845a5cac17140ed92f61b6c36a813d027600fc49783a301d905563b880fc826b17fc1a8854b02690536279813b0b9205340a8c59d08c504e686e9079052a43fa097c42710c50426184930281fb06d40e5818b038a5ad40c240eb85860abc5a340c5999605740cc40bb80c2105c082402781d6139c05d85a50b6e081c01580c50f72162c35686b10a020924013810904dd03ae05d86b9007a03f205dd46b025e02ec0758207047204e4227813704f658fcb9b818e82735c0410988d9056904de16b813904e904ce34e88a1049104be05d80208253057c11540fd82520514099812929ca018407e8847017603ac09780c9026e084c10f821501720e9c19d93f1050104de0648e1302b60ad446c80b9032d04ce09494e500c203f4423832c825f03240d382b1045a332c1d7841501721484115412981d605e405d822f040e51ac16f844f11b20a2a05dc11d0176539403080fd108e03ac19680c901ca086414b8141075e148405c805c823b019c017410988d2472a04cc0992bce50b2075d465036e159c0fe81f902061294084824b02a25d1cbcf40d5854200ba064c0c929ca0182064c0eb082e035409680c901510356072808d01a903d6046817481d708e408240d7882e0a94148823481ab03bca72823901921af43bb896d2212033634880a88193539435e87770002404a05ec0fd2811028611683b30395024e00091aa80ff4a941d0405f9226) (q (ReplayFast.packedGroup 6 0x1a8c0db91d6802b006c580801515a203d45748abd07e6086406b8aa1016628ac01481d715f5035e00a8ad1017f03d457486af043102ce07a8ae90432033c0468adb076602cc06b401b802a2b4407a8ae9157a1a4414e889d154228ac0468adb0766035a00ac0f515d2106410c801b1456005458086912ee6548c2b8882f22ce1e442d884e501ba134c353820f0d91005607a8ae907e60864b6f882b0b62377cb578aa101ba005405f8afa8037086407a8ae90832006c550829d02aa2c02056c59907e61064b6f8e2510561a243e194d1015a0aec25c85fd1fad006e07a8ae9157a0acc10c859d019e0234339821d15b6054c1278fd706462c04348801b10561fe440680f08203177410c40f7a8864c9c91f813e81eb1e9c10c40e7a1f2439c0f190e881c3017c0708c150756301a070d2890295028e04f813122bd00d601a8058811f1e9c03b40898ea60b9a042c401049e0edc0b0871910220c1a034c4810f9d014619580510eea00ba028c7750027000c00982a5064e02a2009c08f00d20144193832106560214b418013064e02a4028808f07fa000c07a80e4810b023c0348051069e0c9c190832b0112004c04284e72e950216193800300a201a404780f707fa0d3c1908771014e028c10a80f50109029eaa5827d00f25cbc08081fc8147233c0fd40138006004c02c834f0b4a4cb40b487270376102411180fb2c9a159c07396611eb1022607b83210d721f64044820102ea365a044c32701521ae407b808f00a20ff40018321011205d415a841b06760ea49bf97170fd61fdc401829b2bf2044c2f340898d72000c186832700a20d3c1fe8003011e02d415e87f726fe1ffc3c9937d04f65ccc2cc821705e61fec3f7880101ee0cac1a9881d04da0cf41ad81b30d261a342f68089014e09ac45280e101463af207bc08f00d201441fe8003064e06d4152811f044a5a0c07b81af040202d40ad411f80060c9c0da82a5011e01a402883fd069e0c8419581b10406107c0738771023e1024a819367031e0d7438c881d0fee202c15e8369015a02d40a997c90315047e0da818b0b3202d41a9969c811f020c1938051049e02a2034c08f0b4a4cb4001808f0d72047c17880e70396014419382e3049e0a94204834f0b4a088c190832b013a02946158e7d0dca08f403487dd043d047e3b880a506560274047840900a23bac1db83ab26ce06ba047c77100a20c9c047818b036a072c077c0b502fd023e0778051069e093c19382e30d7a023a07ac0b52bf256bca9040ef80a20d3c193832b013a0294750973326de047c74a40a58112021c0e540518656014204ac08b0f7901de03b814106560184000807702820cac0b780ef014a0c8c04a80f5082e10dc41587c3056e0394b37821881eb06e40b382d7077203d4ab0966e812b01dc0a08323020a03bc03b81410656000404a815302f6423c0b78417086e20ac3e18e7f01c9025603b81410656018400080ef014a165403b814109ea0cac0b7908f025e0a9419180bb012a03920bdc0770436050204ace25086e5a7c344882b0e1e025408c412f800202a203bc001019a0004054819701920c3c0cb82b70002048405285950ed6232409780c901de0ccc152881d067201dc469879301ca59b410c4077880a16543b588d10ffa4fec056870d049a0dcc1ba84e9010650140bd85090d4e45e425b8fdb2e0e01dc49f412f85d21af409741978002029415b8003032e032416c825104b607dc8c988d30f2659bc17888d10f22064c34880ef035209dc1aa83410aa6599c01b82ab0d8e135c35380ff28b906a6064833704a1065e00082b7024202942ca80ef032e1064b6f8e252ee65a7c415868916721c3c3e181d52282054c05684e92c2e12e20cbc00300c1064e0da81ad03620a740c541218806100459c40a5814a036e011805c814b036c0908141019203bc00080a505da09e48478196814b036c0528121028203241a281d1063a3e8a06dc00301de1014090814101920004187805d271a1c9419980db049a0dd419c80a903260392052c121028203bc00080a5000601749c6840506821c941ba824d01b703949c980a8814b03bc09081410192000406d80610282065c17680e5014a10640d881f705e20ee4495419783ca065c14e8284824303bc000832b0646048406d96ed035102961fb843710561f0c39285991c4a39fc05294de845700cc48541a9817608ac13c826704a206a41768245077653a2115c3f7017610dc02e83e901c906fe13080fb020a4e1c10c40db81de00049c6824301b609e40c7828102de0ee40df412181de04849c6805c82430004077812105da0172090c21b01060004195816f06460c741818433105e1fc441591690f8602a41ab80e504321664a5594e30116048210dc32b00c106fe13c82851b060b120c0c3b90a41036e21480db08c215ec11b916f037e04940c0421593f64dd494940378cce00da109c495006d02260448036841f137401b420d892600da0fcc491006d07d6247803683d3123401b41e7891600da0f1c487006d071e2428036838b125c01b404d8b420132034c41d00d104ce2da81328387161c6cf401385d2004a063c111018d07060008230836f013c28b91ec83671004398405f9226017c55b4189802e0622007c00f2d8106ae0939284834f33bc665970116c1066612982f11c26) (ReplayFast.packedGroup 6 0xd1cbd5854a816b02d4210844107a2526a05ac931000202d205cc02f007a385c00a40b59c12159c059c47d2856532a028c001000601447984065809604fa006c00d00ca1ae4059814f00361274086802f02ee022c0a680828167003435c80e5015203d4064951f005d02760728e1302ed003606a95f5013a02d4006802f07ee02ec21b882b01661f0ca9080a8816b035405c8064801b0354032808f001a088405c811c801b027406a8065001a02e407281ed048a03bc017409d81aa019421486a10b7223342738237020624ec22d400d801a01942b581c91292035401a804d01a5003600680650ad6072408e8949006a05ac072802f013a02d4054409da9be1f0c41587c70ffa166405d802100c20414054843107820db2006c00d00cb027403280d5828203243bb80d4813b01940a080c9023a1ae41a440658296044400a80138026460200ac02f02ee019404e8015011e09e4072946b062a0162032c06500b902ce04780e480cb01941b38218813b005408e806500c208e414b81372dce0172032c11d0042047401780c7013a03940328279026a0a9a032c09d023a00bc0638064813b037c08e802f018e039404e859701ae08840f7915901650276072827904ea06548ac809c81af00bc06380d681bf567400ac11d002a0d2206bd70101c90056030802f018e03ec017811b002902ce0268232813b01340f2408f828a45742f180b30d72027401780a5011d02ce35c82cf018e00ba04ac90901c1023e5288ea4811b02a4041824f0041022e09780e4810b00048054077800204fa03ac6f702120502034c0cf0166000603b85b109da153404280e9011e33dc03a806900022f8c074808500d2035c34c808b07722e32045c0e9010a01a46a2808d176d000603a808d012a037c000808b199603a404280d710aa0452045c0d706ce0252000c0950832035c0748085000231340b083b5124e20b43df81eb01162fca06fc077130e01d204ac0e9010a343203ac07502320fdc074808501ae01a406f8be3012a2e3206fc07501be0464074808501ae10640908c350302342a090c119083201d400080d7010a03a409681d502be31b203ac0df023201a404280e900022ce45888b6b16ea106403a4119810a03a40478cf6822b165436c40e980ee03a476741079d5207e475840f39d22079c74540eb81e603ac10681f91dcd03ce8868ee30426445a075cedf038a4442074c56300ed02c67e9820d1fa1021606f80b1010a023406b808f000203a45b18cfb18ce061c0c140e981d21a0406b408581ae03a43408085020e03cc03b80850b3e000410e808f01ae03a40ce853103b201a40758c5f183e04541278d49118a49c47d940eb9bce035a042c001011e035c0748121016204640758b39168e2c740428b5c81d7023c06b80eb1cfe1f140798861060e33c208cd7931b061f3c1dc83b50f862c6ca7d8c0a822b32bc1db8c1e81e7023c65940e981e603a406b8069000201dc08a8b1516722c24348924127ba2f8a08acd49019e041c03b811523ad041e474807681e703a4034808d162d03a60748107024a03cc0a18069000204620a1c0d70772468421c412581ae0004201806900ee15a45f1815f012a04665c8818316fd041e034808f17a103ce06b80690002054c0af8be30e4a5662074c06901622f8c06b8069000203a4b3787cb11aa0c546659193172903a606b8069011e00045e78b972b022ec2058c0770ad202c206bc07701ae15b400d40df80ee16c427985dd0dce1b74a6e812509a5035e2e980768163166c1be8076815b48f49b1810726c102561dc809480d3037c03b405b8af615f42b192f080ab023c44b4053a1ce43bc1068ed680771cf48fa403381ae00cc81581c7206900ce0fc81e720490026072804d02aa002408e8599066e0d3c1fa837f04020b5405480fb04c25ca40f991632a7a54a40d281a3006604148f882a501d25a7c0ea882b103a1c3c08c8701045500ce27780770159002608e807700ce055419b834f01ca0fd4019812d2e52050400481a080670134054400989de0804120859906fe1f0c8b48e7f29be45f43b58153006602c415d82b90e1e016c7eb881d00a6050c380833f0f2e20dc42c8009007605f402a90e523d618d407984c0809b01a40268155adda04720a5d6ed005d0136b76802f007a139c35088cd009a0d22034c0e5066e01a40a5802f0022166400d8e6b0041052e034814b066e00f407283f5086e0754415821102c9052e19b80e507ea094c0cc970100222f8c017803d02630844afd406981ca047406884e906be047403b8d9f00220cdc034801b010606fc1dc844f0a420172097c15d02ed047e174800324ad044ea72802e821b032437981408203101c017807727bd03d60a08051230103c6127866481b3032406c81d9068a01dc078825901ea0d245f1815f10e61a2434881f701a24cd40d882d92c7e3cda07ac0c903b2008c1a240f183360a5a06cc2b50336096a06bd031204e078c81e40bf868a1eba059c4f30b3a16c42a680f6805345f4a559521047d006e00d8015155e04345688029017e2a82014c015155e178c10c401b8202086400d876f1601006e00a8aaf043216cc8b783df1c6e4cac10386bd09ca134c0a881730ba617c42a1886e802b03d45748015159608641fb96df105616c42728ddf15420814b1d95db01b2))) (q (ReplayFast.packedGroup 6 0x5040068003005e00040c980372209009e07280070282000c0178047029e0154010810501525d2404140118062006c0728003005e004400c814f27fa009c0128003005e00040d781fb0562111c12f972a804f000c0178001007215ac0e6802680730234041802100ae0172008c003005e004400c8083004a000c0178001013e00e4223922d1da210148af8091015a0f64966891e807309fcaa59415014e17bc0fe840522be1d441ac4031804a001c0a08003005e000400c801b0ace053c01c80312c6e020c9168ed1149e00dc87f40318072000c01780070032053c2b3802500024ff40ff8083088e04e40b680308073001c00c814f019a0502012c03d007219540038003005e000402080650842011c901958f1b1201bc0c480250caa563ca238067003501be6d887490be901960208039000600bc00093752d8e108c0328d8b00ea457c0374075800e000c01780010c461a0c352406f80721954141800b00ca4ca403c89d1007a001c0a08003005e00040c480fd01da019c06c8fae80cf1d54105406580721954141800b26ea0104001802f08ae03441144053800600bc0009515003100f6001802f007a03fc01e96a5007100f601c8655000600bc000803d070a13a409e403d807a010e001802f008e001c03a403d8072195401e8755006100f6001802f0032000404f40398082000c0178001007a019c69c809f0e921d54003915f0846225c029814f0072010c04d92072546186c037806480eb0004af240678082019c02980030201019e03380530032101c01e8003005e000404980d10215019e00c8003005e00040514065800600bc00089110e8e0bea031c0070eed014e01e9363000600bc00080411fae028c046404d8006500c0174041800e005201ec083000600bc0008fef1ffe0a34752403b800204f2003c03b000600bc42e80410032000c0178041007613bc003804d00c100ee020803d000600bc277800100c6006404180652c5e019c01d920100a60b6c03f94470cb604cc03a407f8a72079c0f48ed880a713bc00086752d4a511c09e403b86824b44916803b079e3ed4044812b0a5e014a033d5f300ce4b440408ed100864a8a032c08300c6010401e8019000600bc277800100ca019c0408ed1149e010c37e8ed103221d2c03f4081a56a0d049b1805301121d341e791f480cf4ad4900806700924ca400591fe80cf258c9b040658106018c01e8003005e13bc35e800d00023f5c03282950526020490080671db20b6c87594472c8e196c88186fb02fa216491784791f8a4d941bc875121f1019e01e8081000600bc00084ef00ce5a9409e4081800600bc0008fd700ca020c1438293245a3b14033c041007a018c00c800d0cea511c03380810ea6000c017800121f902061bc936505dd019e3a4874f0d2d0196001802f00023ffa031c041007a000c017801900c60104050806700ca010401e8003005e00040f680f10441019e020800880cb01040d68009007a01040018019005e018eaf9811701c5016ea0180e480a3003407d802103e6130a020c0030f9a00ba01ec003005e05c401e805b00060974017403d800600bc0238009000600bc023806080531cdcb844009802a003407d82190106043c415916907ee0ee46c18261007a002401080c11c260202004c019000600bc25180088033000c0178001002a13bc0b8963506ae3fba00ac7770029004e0018178801b00640098003005e0034000831d1ffd0066001802f019205040148018806b007cbb84029800225140f88e2e803f000402280648033000c0178001200d0056001802f0002404a009c1130007000c00980610006044400a8067007a00d41a183f7086220ac3e1916902ee006408d801b0ad6031c07285991cfe45f4387835b05ea152200cc177006a000c35e83f7007a019c1a18431105645a43e188291026044400a82d501f60a5c04780e5013a080473f94df2a4252ac8be801b02b2007c0b180af0c2e1c4c02c867f00321cac01440358082031c072803d0069010600680030036046c07d403d866e0034196403587ee000c0888131002900663e18e7f0402055c00f8391072619fc0318695113e1e02001c003003600f40288019007a0a84001811101ca021c01a80b30ace593446d8041237a1c9c23e855901321d2425380e6803300f40bb834f02220064072803d00a3053c0a0951f0151006620495030031009e0468fd6800700f40138051014a000c07d806703b2022c7b6800d084a2674850400380060294028817701ca044401380590b461f0440980fb001a0a5c0cf824701050296033805102ee022c0728111004e01640ec8225033a029400185991ae102967d081ab1ed9014601381d90d72014405a80be804f009c07d80a50e7a076405b808b01ca16d40338349030a56f427d855f0e1e1bb205bc03d016b014430c40a5807a019c010829706760eac0cd8331040623641fe805d014a0bac40e810500060a8c21195d8814b1f042d180818baa0392028c051010e0444040865e810f014408880b680a3457402840818222020401a80870035020604087a7014902068de80c3081220d404083be816716d401a801a803346f479988350186051c9358019037600d202dc05b016a159470480b31261016e05a81bd09da016c9cf40b5926202d405c95f3084e526a05cc0b907c2) (q (ReplayFast.packedGroup 5 0xfc01b80410006008c0158663009a010c028801300a601cc0e18fbb024e12b421480292491012602591ed294617cc17c400380820124001405580be01740e28f9280931e7494f92db008e49240128884806f00f401b80330082008c0e993cb002500de0198041009647b42f99249005600f402484af006e0192024c20700c900fe01992eb008201dc02591ed0be64924000813d005601cca518056806701040338001006601242a388c12d1e4a7c461948f0bde49244cd803f0046000402a807b07be015a01fc0330092151c033800100aa0192019c067000207c4951803f017a07c403685470065019e92680410092151c460929f1186523c924802b00ad019601181d080b7016c0588213038a3f3a031cee31dc2079c77340118022007c8f6400581f20012030c01300ae012c8f685f30bde22e4283405f81e63a3202ec1f503ce3a3202dce9d1d3207e474f40038bc2000a02bc15100050156189800280a722240014051871a000a026c5dd0005011ea7c80028087172c00140418ad2000a01ec563000500ee2d8800280731dbc00140378b66000a018c4e5000500be3b98002804f167c00140258b3a000a011c56d000500662e98002802b00540388018802b000c01585d3002a475c00c81230045001600184f3005616c42ce800101fe00144454023a62a53e2010c06900050066001859d2886048c1c64015800613cc2ce80010b6200541c68123297e224407b4015800616c403886a904e62242009d4dd000500462768002801f162c28a8148801b4a5400140098cda000a003c09500bd000e0208007000600bca018349000600bc011801103b200342178008801b0184009801103b20034001802f008e003c3e09163037d003e0078013000600bc31980e5000e00442d180208027004c00881d9001a00641a28331000e0044001802f00a2016a003c007002a000c01784e92806039400780d1004a00440038141001a0004049813b112e0f6420980dd01b200c401381b08063003c20595a5044d009e008800d000600bc00082d92b720962012c11f00a6003e0038141019a000c01784e9004e03fc000813b000600bc0008027001e010c92b8018801f000c0178007006205b42748001004e03fc00880250282003c18890df09a201f409480470505003e0038003005e033c1a480cb006212c425984e9004e02ac07f801103b246d401b862b031a003c2964037800600bc07f803a8063000c042802e804f010402680e50152001c0a0801103b20034001802f23261a44464887322c6057c06d81be8027003407d4011803600440018117005d0046008801b004e018c0098025000e) (ReplayFast.packedGroup 4 0x3200c400087550099000600080070006016c00280230035001e003807100d60142003c023000200f400380151ec9001e0128001096d001607581df020e3ab2000c031000200840208001000a47b42f9802b000e00f401180090086003400b809700a6002c02080052ee245e4011803d000e00ac8f685f3001a007400b80270092003c009801a801b001401388ad0a0e12ba004c00900010016025804f0ce500060118001007a0164005804d0eaa1d2c001802d000a14cc8189035038a3aac022909100a100167d28fab03ce3e9a000c025001a0004020801f279645e42a081c1002200d40158007001600a401180390086006c002810918fe0b2c257925d06f200ba002d26f000a0142017cccb018a5c3c0d34007800e08241ee83e3040e00f40118033039e01e4017839c80670f741f1839f005f1d2c6e7400b807a008c461800b07c60f74a49839b000d002e01e8041005e002c9e5802b00c100be01e8041004a120c98a85fb0bde011c3d58884800f01042a080231be20f541f183730052001c6d14029805e0132009c0130052390c0ed81e103d23f22014c01300c6390c0ee8e9f03ce3a6a001c03d0005004e02f80551f2a07a47cb40038056010400186630066004c012803b00a201cc02440138066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36899 : (runProg 6 (evenMask 217) (s36899,get4 s36899 0) p36899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h44 h62 h63 h64 h80 h84 h92 h100 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s36899 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,(R (R (R Z7424 u16 16) u24 24) u80 80),(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4671 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5335 u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2515 113),(R Z6456 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z141,Z3764,(R (R Z7515 u44 44) u92 92),Z141⟩,⟨(R Z985 u84 84),(R Z4863 u100 100),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1811,Z5516,Z1811,Z1811⟩,⟨(R u113 Z2708 113),(R Z6747 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z340,Z4062,(R Z7674 u24 24),Z340⟩,⟨Z1182,(R (R Z5053 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u109 Z2121 109),(R Z5775 u100 100),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2902 49),Z6857,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z502,(R (R (R Z4312 u63 63) u84 84) u127 127),Z502,Z502⟩,⟨Z1362,(R Z5194 u84 84),Z1362,Z1362⟩,⟨(R u109 Z2317 109),Z6244,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3321,(R Z7208 u44 44),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,(R (R (R Z7442 u16 16) u80 80) u92 92),(R u65 Z30 65)⟩,⟨(R Z721 u80 80),Z4738,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5368 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),(R Z6516 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3817,Z7555,(R u1 Z195 1)⟩,⟨(R Z1015 u24 24),(R (R Z4920 u63 63) u127 127),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z5576 u63 63) u127 127),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u102 Z2776 102),(R (R Z6779 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4126 u84 84),(R (R Z7716 u44 44) u92 92),(R (R Z379 u16 16) u24 24)⟩,⟨Z1236,(R Z5081 u84 84),Z1236,Z1236⟩,⟨Z2180,Z5968,Z2180,Z2180⟩,⟨(R u124 Z2986 124),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z524,(R (R Z4417 u63 63) u127 127),Z524,Z524⟩,⟨(R Z1410 u92 92),Z5218,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R (R Z6304 u16 16) u24 24) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3373,(R (R (R Z7295 u16 16) u24 24) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R (R Z7464 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4771,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1653 u80 80) u92 92),(R Z5421 u100 100),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u49 Z2579 49),Z6580,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z281,Z3857,Z7602,Z281⟩,⟨(R Z1118 u24 24),Z4955,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2009 103),(R (R Z5637 u63 63) u127 127),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2843,Z6800,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4187 u63 63) u127 127),(R Z7776 u44 44),(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),Z5110,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2220,Z6012,Z2220,Z2220⟩,⟨(R Z3051 u127 127),(R (R Z7069 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z551,(R (R Z4467 u63 63) u127 127),Z551,Z551⟩,⟨(R u29 Z1469 29),Z5252,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6332 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3451,(R (R Z7332 u24 24) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3710,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨(R Z932 u84 84),Z4813,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1736,Z5458,Z1736,Z1736⟩,⟨(R u113 Z2617 113),Z6656,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z303,(R Z3986 u84 84),(R (R Z7641 u24 24) u92 92),Z303⟩,⟨Z1144,(R (R Z5001 u63 63) u127 127),Z1144,Z1144⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z5697 u63 63) u127 127),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2878,(R Z6830 u92 92),Z2878,Z2878⟩⟩,⟨⟨Z475,(R (R Z4251 u63 63) u127 127),Z475,Z475⟩,⟨Z1323,Z5144,Z1323,Z1323⟩,⟨Z2272,(R Z6168 u64 64),Z2272,Z2272⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7111 u24 24) u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z579,(R (R Z4550 u63 63) u127 127),Z579,Z579⟩,⟨(R u93 Z1493 93),Z5294,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2487 u80 80),(R Z6400 u64 64),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨Z3500,(R (R (R Z7404 u16 16) u44 44) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,(R (R (R Z7428 u16 16) u24 24) u80 80),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4691 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1529 93),(R (R Z5342 u84 84) u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2519 113),(R Z6472 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z160,Z3771,(R Z7524 u44 44),Z160⟩,⟨Z992,(R (R Z4893 u63 63) u127 127),Z992,Z992⟩,⟨Z1822,Z5527,Z1822,Z1822⟩,⟨Z2734,Z6754,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z344 103),Z4074,(R (R Z7681 u24 24) u64 64),(R u103 Z344 103)⟩,⟨Z1187,Z5060,Z1187,Z1187⟩,⟨Z2136,Z5838,Z2136,Z2136⟩,⟨(R u113 Z2933 113),(R Z6866 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z506,Z4319,Z506,Z506⟩,⟨Z1370,(R (R Z5198 u84 84) u100 100),Z1370,Z1370⟩,⟨(R u109 Z2323 109),Z6264,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3327,(R Z7240 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R (R (R Z7446 u16 16) u44 44) u80 80),Z35⟩,⟨(R Z746 u16 16),Z4746,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5377 u84 84) u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2552 113),(R (R Z6532 u64 64) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3825,(R Z7570 u24 24),(R u65 Z232 65)⟩,⟨(R u93 Z1070 93),Z4931,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1965 102),Z5587,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R Z6783 u16 16) u80 80),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z385,Z4134,(R (R Z7726 u64 64) u92 92),Z385⟩,⟨Z1243,(R (R (R Z5087 u63 63) u84 84) u127 127),Z1243,Z1243⟩,⟨Z2185,Z5978,Z2185,Z2185⟩,⟨Z2999,(R (R Z6941 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z532,Z4422,Z532,Z532⟩,⟨Z1415,Z5229,Z1415,Z1415⟩,⟨(R u45 Z2383 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3393,(R (R (R Z7300 u16 16) u44 44) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R (R (R Z7468 u16 16) u44 44) u80 80),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4784 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u92 92),Z5432,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u49 Z2589 49),Z6596,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z285,Z3873,(R Z7613 u44 44),Z285⟩,⟨Z1125,Z4962,Z1125,Z1125⟩,⟨(R u103 Z2021 103),(R (R Z5646 u63 63) u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6811 u44 44),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4194,(R Z7816 u64 64),(R u65 Z441 65)⟩,⟨(R u93 Z1293 93),(R Z5117 u100 100),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2225,(R Z6028 u64 64),Z2225,Z2225⟩,⟨(R u124 Z3083 124),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z557,Z4490,Z557,Z557⟩,⟨(R u29 Z1475 29),Z5261,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2466,(R (R Z6342 u16 16) u80 80),Z2466,Z2466⟩,⟨Z3456,(R Z7344 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z113,Z3719,(R Z7490 u92 92),Z113⟩,⟨Z941,(R Z4828 u100 100),Z941,Z941⟩,⟨(R u102 Z1757 102),(R Z5467 u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2649 u60 60),(R Z6672 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z314,Z4022,(R (R Z7653 u24 24) u44 44),Z314⟩,⟨Z1148,(R (R Z5011 u63 63) u127 127),Z1148,Z1148⟩,⟨(R u103 (R u102 Z2060 102) 103),(R Z5713 u100 100),(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z2882,(R Z6834 u92 92),Z2882,Z2882⟩⟩,⟨⟨Z486,(R Z4258 u84 84),Z486,Z486⟩,⟨Z1332,(R (R (R Z5156 u63 63) u100 100) u127 127),Z1332,Z1332⟩,⟨(R u124 Z2280 124),(R Z6192 u92 92),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7180,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4563 u100 100),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1497 93),(R (R Z5302 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2500 49),Z6412,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3506,(R (R Z7408 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R (R (R Z7432 u16 16) u24 24) u80 80),(R u65 Z22 65)⟩,⟨(R Z693 u16 16),(R (R Z4707 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1552 u126 126),(R Z5348 u84 84),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2524 49),(R (R Z6492 u24 24) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z172,Z3794,Z7533,Z172⟩,⟨Z999,Z4904,Z999,Z999⟩,⟨Z1830,(R (R Z5541 u63 63) u127 127),Z1830,Z1830⟩,⟨(R u62 Z2749 62),Z6758,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z353,Z4094,(R Z7691 u92 92),Z353⟩,⟨Z1197,Z5067,Z1197,Z1197⟩,⟨(R Z2159 u44 44),(R (R Z5846 u63 63) u127 127),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 Z2952 62),(R Z6873 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z510,Z4345,Z510,Z510⟩,⟨Z1382,(R Z5204 u84 84),Z1382,Z1382⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6292 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3335,Z7249,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3618,(R (R Z7453 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z767,Z4753,Z767,Z767⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5399 u84 84),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2556 113),Z6548,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z255,Z3842,(R (R Z7577 u24 24) u64 64),Z255⟩,⟨(R u93 Z1083 93),(R Z4938 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1969 102),Z5603,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u103 Z2819 103),(R (R Z6787 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z392,Z4146,(R Z7740 u64 64),Z392⟩,⟨(R Z1250 u84 84),Z5095,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2189,(R Z5988 u92 92),Z2189,Z2189⟩,⟨(R Z3023 u60 60),Z6949,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z542,Z4442,Z542,Z542⟩,⟨Z1421,Z5236,Z1421,Z1421⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6318 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3417,Z7307,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R (R (R Z7472 u16 16) u44 44) u80 80),(R u65 Z71 65)⟩,⟨Z905,(R (R Z4789 u84 84) u100 100),Z905,Z905⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5439,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2603 113),Z6620,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3877,Z7618,(R u102 Z289 102)⟩,⟨Z1133,(R (R Z4978 u63 63) u127 127),Z1133,Z1133⟩,⟨(R u103 (R Z2026 u101 101) 103),(R Z5666 u100 100),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2868,(R (R Z6818 u24 24) u92 92),Z2868,Z2868⟩⟩,⟨⟨Z455,Z4211,Z455,Z455⟩,⟨Z1309,Z5123,Z1309,Z1309⟩,⟨Z2235,(R Z6100 u64 64),Z2235,Z2235⟩,⟨(R u124 Z3090 124),(R Z7083 u24 24),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z561,(R (R Z4512 u63 63) u127 127),Z561,Z561⟩,⟨(R u93 Z1485 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2473,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2473,Z2473⟩,⟨Z3463,Z7356,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,(R Z7500 u64 64),(R u65 Z118 65)⟩,⟨Z954,(R (R Z4837 u63 63) u127 127),Z954,Z954⟩,⟨Z1773,Z5490,Z1773,Z1773⟩,⟨(R Z2653 u60 60),Z6696,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z329,Z4034,(R Z7661 u24 24),Z329⟩,⟨(R Z1169 u24 24),(R (R (R Z5020 u63 63) u100 100) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u102 Z2070 102),(R (R Z5737 u63 63) u127 127),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2886,(R Z6841 u44 44),Z2886,Z2886⟩⟩,⟨⟨Z492,(R Z4270 u84 84),Z492,Z492⟩,⟨Z1353,(R (R Z5177 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u45 Z2297 45),(R Z6208 u44 44),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3308 124),(R (R Z7194 u16 16) u80 80),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z600,(R (R (R Z4586 u63 63) u100 100) u127 127),Z600,Z600⟩,⟨(R u29 Z1501 29),(R (R Z5317 u84 84) u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2507 113),Z6426,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3512,(R (R (R Z7412 u16 16) u80 80) u92 92),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3581,(R (R (R (R Z7437 u16 16) u44 44) u80 80) u92 92),(R u65 Z26 65)⟩,⟨Z715,(R (R Z4720 u63 63) u127 127),Z715,Z715⟩,⟨(R u29 Z1556 29),(R Z5357 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2528 49),(R (R Z6506 u44 44) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3800,(R Z7548 u44 44),(R (R Z190 u84 84) u100 100)⟩,⟨Z1009,Z4910,Z1009,Z1009⟩,⟨(R Z1839 u44 44),Z5567,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2764,Z6769,Z2764,Z2764⟩⟩,⟨⟨Z366,(R (R Z4118 u63 63) u127 127),(R (R Z7711 u64 64) u92 92),Z366⟩,⟨Z1229,(R Z5074 u84 84),Z1229,Z1229⟩,⟨Z2173,(R (R Z5865 u63 63) u127 127),Z2173,Z2173⟩,⟨(R u62 Z2965 62),Z6911,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z516,(R (R Z4365 u63 63) u127 127),Z516,Z516⟩,⟨Z1406,(R Z5212 u100 100),Z1406,Z1406⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6298 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3352,Z7280,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3633,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨(R Z774 u80 80),Z4763,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5408 u84 84),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2575,Z6564,Z2575,Z2575⟩⟩,⟨⟨(R Z270 u38 38),Z3849,(R Z7583 u92 92),(R Z270 u38 38)⟩,⟨Z1105,(R Z4947 u84 84),Z1105,Z1105⟩,⟨(R u102 (R Z1973 u101 101) 102),(R Z5612 u100 100),(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u103 Z2832 103),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z402,Z4164,(R (R Z7753 u44 44) u64 64),Z402⟩,⟨Z1254,(R (R Z5101 u63 63) u127 127),Z1254,Z1254⟩,⟨(R Z2212 u44 44),(R Z6002 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3033 124),Z7054,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z546,Z4452,Z546,Z546⟩,⟨Z1430,Z5242,Z1430,Z1430⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3427,Z7316,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3689,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨Z927,Z4800,Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5449,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6640 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3974,(R (R (R Z7636 u24 24) u44 44) u92 92),(R u102 Z293 102)⟩,⟨Z1139,Z4987,Z1139,Z1139⟩,⟨Z2047,Z5688,Z2047,Z2047⟩,⟨Z2873,(R Z6823 u24 24),Z2873,Z2873⟩⟩,⟨⟨Z466,Z4231,Z466,Z466⟩,⟨Z1316,Z5133,Z1316,Z1316⟩,⟨Z2239,Z6132,Z2239,Z2239⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7088 u44 44),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z565,Z4530,Z565,Z565⟩,⟨(R u93 Z1489 93),(R Z5273 u100 100),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2483 u80 80),(R Z6360 u92 92),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3488,(R (R (R Z7400 u16 16) u80 80) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R Z7507 u24 24),(R u65 Z128 65)⟩,⟨Z979,(R Z4849 u100 100),Z979,Z979⟩,⟨(R Z1791 u39 39),(R (R Z5498 u63 63) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2677 u84 84) u100 100),Z6732,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4048 u63 63) u127 127),(R (R Z7667 u24 24) u44 44),(R u103 Z333 103)⟩,⟨Z1177,Z5043,Z1177,Z1177⟩,⟨(R u45 Z2084 45),(R (R Z5746 u63 63) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2890,(R Z6849 u44 44),Z2890,Z2890⟩⟩,⟨⟨Z498,(R Z4298 u84 84),Z498,Z498⟩,⟨(R Z1357 u92 92),Z5183,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6224,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3317,(R (R Z7199 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4654,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u29 Z1505 29),(R Z5327 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2511 113),Z6444,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3528,(R (R Z7417 u16 16) u80 80),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3538,(R (R (R Z7425 u16 16) u24 24) u80 80),(R u1 Z14 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4672 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R Z5339 u63 63) u84 84) u127 127),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2516 113),(R Z6460 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z147,Z3765,(R Z7516 u92 92),Z147⟩,⟨(R Z986 u84 84),(R (R (R Z4867 u63 63) u100 100) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1815 u100 100),(R (R Z5520 u63 63) u127 127),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2714 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4067,(R Z7676 u24 24),(R u103 Z341 103)⟩,⟨Z1183,(R Z5057 u84 84),Z1183,Z1183⟩,⟨(R u109 Z2122 109),(R (R (R Z5778 u63 63) u100 100) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2908 49),(R Z6862 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z503,Z4314,Z503,Z503⟩,⟨Z1364,(R Z5195 u84 84),Z1364,Z1364⟩,⟨(R u109 Z2318 109),(R Z6248 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3323,Z7218,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R u65 Z31 65)⟩,⟨Z722,Z4739,Z722,Z722⟩,⟨(R u93 Z1581 93),(R (R (R Z5372 u63 63) u84 84) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),(R Z6520 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3818,(R Z7556 u64 64),(R u1 Z200 1)⟩,⟨Z1042,(R Z4921 u84 84),Z1042,Z1042⟩,⟨(R u102 Z1961 102),Z5577,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u102 Z2779 102),(R (R Z6780 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z380,(R Z4128 u84 84),(R (R (R Z7717 u44 44) u64 64) u92 92),Z380⟩,⟨Z1237,(R Z5082 u84 84),Z1237,Z1237⟩,⟨Z2182,(R (R Z5970 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u124 Z2987 124),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z525,(R (R Z4418 u63 63) u127 127),Z525,Z525⟩,⟨(R Z1411 u92 92),(R (R Z5221 u63 63) u127 127),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2362 109),(R (R (R Z6306 u16 16) u80 80) u92 92),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3375,(R (R (R Z7296 u16 16) u80 80) u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R (R Z7465 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4777,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1654 u92 92),Z5425,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2586 49),Z6584,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3861,Z7603,(R u102 Z282 102)⟩,⟨(R Z1119 u24 24),(R Z4956 u100 100),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2010 103),Z5638,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2846,(R Z6805 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4188 u63 63) u127 127),(R (R Z7781 u44 44) u64 64),(R u1 Z414 1)⟩,⟨(R u93 Z1286 93),Z5111,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2222,Z6016,Z2222,Z2222⟩,⟨(R u124 Z3079 124),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z554,(R (R Z4468 u63 63) u127 127),Z554,Z554⟩,⟨(R u29 Z1470 29),Z5253,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6336 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3452,(R (R Z7336 u24 24) u44 44),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3715,(R (R Z7486 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z933 u84 84),Z4814,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1737 u38 38),Z5459,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2626,Z6660,Z2626,Z2626⟩⟩,⟨⟨Z305,Z3992,(R (R (R Z7642 u24 24) u64 64) u92 92),Z305⟩,⟨Z1145,Z5005,Z1145,Z1145⟩,⟨(R (R Z2054 u38 38) u39 39),(R (R Z5701 u63 63) u127 127),(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨Z2879,(R Z6831 u92 92),Z2879,Z2879⟩⟩,⟨⟨Z476,(R (R Z4252 u63 63) u127 127),Z476,Z476⟩,⟨Z1327,(R (R Z5147 u63 63) u127 127),Z1327,Z1327⟩,⟨(R u124 Z2274 124),(R (R Z6173 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7112 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4551 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5297 u63 63) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2490 49),(R Z6404 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3501,(R (R Z7405 u16 16) u80 80),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R (R (R Z7429 u16 16) u24 24) u80 80),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4692 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5345 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),(R Z6476 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z161,Z3773,Z7525,Z161⟩,⟨Z993,Z4894,Z993,Z993⟩,⟨Z1824,(R (R Z5531 u63 63) u127 127),Z1824,Z1824⟩,⟨(R u62 Z2736 62),Z6755,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u103 Z345 103),Z4078,(R Z7688 u92 92),(R u103 Z345 103)⟩,⟨Z1193,Z5062,Z1193,Z1193⟩,⟨Z2156,Z5839,Z2156,Z2156⟩,⟨(R u113 Z2939 113),(R Z6867 u44 44),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z507,Z4322,Z507,Z507⟩,⟨Z1374,(R Z5201 u84 84),Z1374,Z1374⟩,⟨(R u109 (R Z2328 u101 101) 109),(R Z6268 u44 44),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3328,(R (R Z7241 u44 44) u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R (R Z7447 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z747 u16 16),(R (R Z4750 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5378 u84 84) u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),Z6536,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z244 u101 101),Z3827,(R (R Z7571 u24 24) u44 44),(R Z244 u101 101)⟩,⟨(R u93 Z1076 93),Z4932,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1966 102),Z5593,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2810 u39 39),(R (R Z6784 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z386,Z4138,Z7733,Z386⟩,⟨Z1247,Z5088,Z1247,Z1247⟩,⟨Z2186,Z5980,Z2186,Z2186⟩,⟨Z3019,(R (R Z6944 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨Z536,Z4427,Z536,Z536⟩,⟨Z1416,Z5230,Z1416,Z1416⟩,⟨(R u45 Z2386 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3394,(R (R Z7301 u16 16) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R (R (R Z7469 u16 16) u44 44) u80 80),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4786 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u92 92),Z5436,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2590 49),(R Z6604 u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3874,(R Z7614 u44 44),(R u102 Z286 102)⟩,⟨Z1127,(R (R Z4965 u63 63) u127 127),Z1127,Z1127⟩,⟨(R u103 Z2022 103),(R (R Z5649 u63 63) u127 127),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6812,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4203,(R Z7817 u64 64),(R u65 Z446 65)⟩,⟨(R u93 Z1299 93),Z5120,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2229,(R (R Z6042 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u124 Z3084 124),(R (R Z7080 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z558,Z4493,Z558,Z558⟩,⟨(R u29 Z1477 29),Z5262,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2467,(R (R Z6344 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3458,(R Z7345 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,Z7491,(R u65 Z115 65)⟩,⟨Z942,Z4831,Z942,Z942⟩,⟨Z1758,(R (R (R Z5472 u63 63) u100 100) u127 127),Z1758,Z1758⟩,⟨(R Z2650 u60 60),Z6680,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z322 u39 39),Z4026,(R Z7654 u24 24),(R Z322 u39 39)⟩,⟨Z1160,(R Z5014 u100 100),Z1160,Z1160⟩,⟨(R u103 Z2064 103),(R (R (R Z5716 u63 63) u100 100) u127 127),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2883,(R (R Z6838 u64 64) u92 92),Z2883,Z2883⟩⟩,⟨⟨Z488,(R Z4262 u84 84),Z488,Z488⟩,⟨Z1333,Z5172,Z1333,Z1333⟩,⟨(R u124 Z2284 124),Z6196,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7188 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z4567 u100 100),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1498 93),Z5303,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2502 49),Z6416,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3508,(R (R Z7409 u16 16) u80 80),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u65 Z23 65)⟩,⟨(R Z694 u16 16),(R (R Z4708 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1553,(R (R (R Z5351 u63 63) u84 84) u127 127),Z1553,Z1553⟩,⟨(R u49 Z2525 49),(R Z6496 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z178,Z3795,Z7536,Z178⟩,⟨Z1003,Z4906,Z1003,Z1003⟩,⟨Z1831,(R Z5544 u100 100),Z1831,Z1831⟩,⟨(R u62 Z2752 62),Z6761,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z354,Z4095,(R Z7702 u92 92),Z354⟩,⟨Z1198,Z5068,Z1198,Z1198⟩,⟨Z2164,(R (R Z5849 u63 63) u127 127),Z2164,Z2164⟩,⟨(R u62 Z2953 62),(R (R Z6886 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z511,Z4346,Z511,Z511⟩,⟨Z1383,(R (R (R Z5207 u63 63) u84 84) u127 127),Z1383,Z1383⟩,⟨(R u45 Z2333 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3337,Z7257,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3619,(R (R (R Z7454 u16 16) u44 44) u80 80),(R u1 Z40 1)⟩,⟨(R Z771 u80 80),Z4755,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5402 u63 63) u84 84) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2557 113),Z6552,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z258,Z3845,(R Z7579 u92 92),Z258⟩,⟨Z1095,(R Z4939 u84 84),Z1095,Z1095⟩,⟨(R u102 Z1970 102),(R (R Z5607 u63 63) u127 127),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2820,(R (R Z6788 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z398,(R Z4151 u100 100),(R Z7741 u44 44),Z398⟩,⟨Z1251,Z5096,Z1251,Z1251⟩,⟨Z2209,Z5992,Z2209,Z2209⟩,⟨(R (R Z3024 u60 60) u63 63),Z6953,(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩,⟨⟨Z543,Z4443,Z543,Z543⟩,⟨Z1424,(R Z5237 u100 100),Z1424,Z1424⟩,⟨(R u109 Z2412 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3420,(R Z7309 u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z87,Z3665,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z87⟩,⟨Z906,(R Z4794 u84 84),Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5442 u63 63) u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2604 113),(R Z6630 u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z290,Z3878,(R Z7622 u64 64),Z290⟩,⟨Z1134,Z4980,Z1134,Z1134⟩,⟨(R u103 (R Z2027 u101 101) 103),(R Z5668 u100 100),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z2870,(R Z6820 u24 24),Z2870,Z2870⟩⟩,⟨⟨Z459,(R Z4213 u100 100),Z459,Z459⟩,⟨Z1310,(R (R Z5126 u63 63) u127 127),Z1310,Z1310⟩,⟨Z2236,Z6108,Z2236,Z2236⟩,⟨(R u124 Z3092 124),(R Z7084 u92 92),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z562,(R Z4514 u100 100),Z562,Z562⟩,⟨(R u93 Z1486 93),(R Z5270 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2475,Z6350,Z2475,Z2475⟩,⟨Z3464,Z7371,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R (R Z7501 u24 24) u92 92),(R u65 Z125 65)⟩,⟨Z959,Z4844,Z959,Z959⟩,⟨Z1785,(R (R Z5493 u63 63) u127 127),Z1785,Z1785⟩,⟨(R Z2654 u60 60),(R Z6700 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4045 u63 63) u127 127),(R Z7662 u24 24),(R u103 Z330 103)⟩,⟨(R Z1170 u24 24),Z5037,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u102 Z2071 102),Z5738,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2887,Z6842,Z2887,Z2887⟩⟩,⟨⟨Z495,(R (R Z4274 u84 84) u100 100),Z495,Z495⟩,⟨(R Z1354 u92 92),Z5178,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2301 45),Z6212,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3309 124),(R (R (R Z7195 u16 16) u44 44) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z606,(R (R (R Z4587 u63 63) u100 100) u127 127),Z606,Z606⟩,⟨(R u29 Z1502 29),(R Z5321 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2508 113),Z6428,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3524,(R (R Z7414 u16 16) u80 80),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3582,(R (R (R Z7438 u16 16) u80 80) u92 92),(R u65 Z27 65)⟩,⟨(R Z718 u80 80),Z4733,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5358 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),(R (R Z6508 u44 44) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3810,(R Z7549 u44 44),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1010 u24 24),(R Z4911 u100 100),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1840 u44 44),(R (R Z5571 u63 63) u127 127),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u102 Z2770 102),Z6770,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4119 u63 63) u127 127),(R (R Z7713 u44 44) u92 92),(R (R Z374 u16 16) u24 24)⟩,⟨Z1230,(R Z5075 u84 84),Z1230,Z1230⟩,⟨Z2175,Z5956,Z2175,Z2175⟩,⟨(R Z2970 u60 60),Z6918,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z518,(R (R Z4366 u63 63) u127 127),Z518,Z518⟩,⟨(R Z1407 u92 92),Z5215,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2356 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3357,(R Z7286 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R (R (R Z7461 u16 16) u44 44) u80 80),(R u1 Z44 1)⟩,⟨Z776,Z4764,Z776,Z776⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z5411 u63 63) u84 84) u127 127),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2576 49),(R Z6568 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z275,Z3852,(R (R Z7587 u64 64) u92 92),Z275⟩,⟨Z1114,(R Z4948 u84 84),Z1114,Z1114⟩,⟨(R u102 (R Z1974 u101 101) 102),(R Z5613 u100 100),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R Z2835 u127 127),Z6793,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z403 u80 80),Z4175,(R Z7758 u64 64),(R Z403 u80 80)⟩,⟨(R u29 Z1255 29),Z5102,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2217,(R Z6004 u44 44),Z2217,Z2217⟩,⟨(R u124 Z3034 124),(R Z7057 u92 92),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z547,Z4454,Z547,Z547⟩,⟨(R Z1437 u60 60),Z5243,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2435,(R (R Z6326 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3430,Z7318,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3690,(R (R Z7481 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z929,Z4802,Z929,Z929⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5453 u63 63) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2614 113),(R Z6644 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z294,Z3975,(R (R Z7637 u24 24) u92 92),Z294⟩,⟨Z1140,(R (R Z4990 u63 63) u127 127),Z1140,Z1140⟩,⟨Z2048,(R (R Z5692 u63 63) u127 127),Z2048,Z2048⟩,⟨Z2874,(R Z6827 u24 24),Z2874,Z2874⟩⟩,⟨⟨Z470,Z4239,Z470,Z470⟩,⟨Z1317,(R (R Z5137 u63 63) u127 127),Z1317,Z1317⟩,⟨Z2240,Z6136,Z2240,Z2240⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7089,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z567,Z4534,Z567,Z567⟩,⟨(R u93 Z1490 93),(R (R (R Z5276 u63 63) u100 100) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2484 u80 80),Z6368,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3489,(R (R Z7401 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,(R Z7510 u24 24),(R u65 Z129 65)⟩,⟨Z980,Z4852,Z980,Z980⟩,⟨(R u103 Z1808 103),Z5499,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2682 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z334,Z4050,(R (R Z7671 u24 24) u44 44),Z334⟩,⟨Z1179,(R (R Z5046 u63 63) u127 127),Z1179,Z1179⟩,⟨(R u109 Z2110 109),(R (R Z5749 u63 63) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2891,Z6850,Z2891,Z2891⟩⟩,⟨⟨Z499,(R Z4300 u84 84),Z499,Z499⟩,⟨Z1358,(R (R Z5186 u63 63) u127 127),Z1358,Z1358⟩,⟨(R u109 Z2313 109),(R Z6232 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3318,(R (R Z7200 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z615 u92 92),Z4656,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u29 Z1506 29),(R Z5328 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2512 113),(R Z6448 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3530,(R (R Z7421 u16 16) u80 80),Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3540,(R (R (R Z7426 u16 16) u24 24) u80 80),(R u1 Z15 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4679,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5340 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2517 113),(R Z6464 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z158,Z3767,(R (R Z7521 u64 64) u92 92),Z158⟩,⟨Z988,Z4884,Z988,Z988⟩,⟨Z1819,Z5525,Z1819,Z1819⟩,⟨(R u113 Z2720 113),Z6750,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4070,(R (R Z7677 u24 24) u64 64),(R u103 Z342 103)⟩,⟨Z1184,Z5058,Z1184,Z1184⟩,⟨(R u109 Z2128 109),(R (R (R Z5782 u63 63) u100 100) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),(R Z6863 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z504,Z4317,Z504,Z504⟩,⟨Z1368,(R Z5196 u84 84),Z1368,Z1368⟩,⟨(R u109 Z2320 109),Z6256,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,(R Z7220 u44 44),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R (R Z7444 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z724,Z4740,Z724,Z724⟩,⟨(R u93 Z1582 93),(R (R Z5375 u84 84) u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2550 113),(R Z6524 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3820,(R (R Z7567 u24 24) u92 92),(R u1 Z201 1)⟩,⟨(R u29 Z1044 29),Z4925,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1962 102),(R (R Z5580 u63 63) u127 127),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2782 u126 126),(R (R (R Z6781 u16 16) u24 24) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z382,Z4130,(R Z7718 u92 92),Z382⟩,⟨Z1241,(R Z5083 u84 84),Z1241,Z1241⟩,⟨Z2183,(R (R Z5972 u16 16) u80 80),Z2183,Z2183⟩,⟨(R u124 Z2988 124),(R (R Z6938 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z530,(R (R Z4419 u63 63) u127 127),Z530,Z530⟩,⟨Z1412,(R Z5225 u100 100),Z1412,Z1412⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3384,(R (R Z7298 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,(R (R Z7466 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4779,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1655 u80 80) u92 92),Z5426,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u49 Z2587 49),Z6588,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3866,(R Z7611 u64 64),(R u102 Z283 102)⟩,⟨(R Z1121 u24 24),Z4959,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2011 103),Z5639,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2852,(R Z6806 u24 24),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z420 1),(R Z4190 u84 84),(R Z7786 u64 64),(R u1 Z420 1)⟩,⟨(R u93 Z1287 93),(R (R Z5114 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2223,Z6020,Z2223,Z2223⟩,⟨(R u124 Z3080 124),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z555,Z4471,Z555,Z555⟩,⟨(R u29 Z1473 29),(R (R Z5257 u63 63) u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z6337 u16 16) u80 80),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3454,(R Z7337 u24 24),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z103 1)⟩,⟨Z934,Z4821,Z934,Z934⟩,⟨(R u102 Z1755 102),Z5460,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2628,Z6664,Z2628,Z2628⟩⟩,⟨⟨Z306,Z3998,(R Z7644 u24 24),Z306⟩,⟨Z1146,Z5007,Z1146,Z1146⟩,⟨(R u103 (R u102 Z2058 102) 103),(R (R Z5704 u63 63) u127 127),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨Z2880,(R (R Z6832 u44 44) u92 92),Z2880,Z2880⟩⟩,⟨⟨Z478,(R Z4254 u84 84),Z478,Z478⟩,⟨Z1328,(R Z5150 u100 100),Z1328,Z1328⟩,⟨Z2275,(R (R Z6176 u16 16) u80 80),Z2275,Z2275⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z7127 u64 64) u92 92),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4552 u63 63) u127 127),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1495 93),Z5298,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2492 49),(R Z6406 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3503,(R (R Z7406 u16 16) u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R (R (R Z7430 u16 16) u24 24) u80 80),(R u65 Z20 65)⟩,⟨Z671,(R (R Z4705 u63 63) u127 127),Z671,Z671⟩,⟨(R u93 Z1532 93),(R Z5346 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2522,(R Z6480 u24 24),Z2522,Z2522⟩⟩,⟨⟨Z164,Z3774,Z7527,Z164⟩,⟨Z997,(R (R Z4897 u63 63) u127 127),Z997,Z997⟩,⟨Z1825,(R Z5532 u100 100),Z1825,Z1825⟩,⟨(R u62 Z2743 62),Z6756,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4082 u100 100),(R Z7689 u92 92),(R u103 Z346 103)⟩,⟨Z1195,(R Z5063 u100 100),Z1195,Z1195⟩,⟨(R Z2157 u44 44),(R (R Z5842 u63 63) u127 127),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2942,(R (R Z6868 u44 44) u64 64),Z2942,Z2942⟩⟩,⟨⟨Z508,(R Z4332 u100 100),Z508,Z508⟩,⟨Z1380,(R Z5202 u84 84),Z1380,Z1380⟩,⟨Z2329,Z6272,Z2329,Z2329⟩,⟨Z3331,(R Z7245 u92 92),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R (R Z7451 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z748 u16 16),Z4751,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1604 u127 127),(R (R (R (R Z5381 u63 63) u84 84) u100 100) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2554 113),Z6540,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,Z3829,(R Z7572 u24 24),Z247⟩,⟨(R u93 Z1077 93),Z4933,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1967 102),(R (R Z5597 u63 63) u127 127),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u103 Z2816 103),(R (R Z6785 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z389,Z4142,(R Z7734 u44 44),Z389⟩,⟨(R Z1248 u84 84),Z5089,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2187,(R Z5984 u24 24),Z2187,Z2187⟩,⟨(R (R Z3021 u60 60) u63 63),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩,⟨⟨Z539,(R Z4430 u100 100),Z539,Z539⟩,⟨Z1418,Z5231,Z1418,Z1418⟩,⟨(R u45 Z2395 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3395,(R (R Z7305 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R (R (R Z7470 u16 16) u44 44) u80 80),(R u65 Z69 65)⟩,⟨Z883,(R Z4787 u84 84),Z883,Z883⟩,⟨Z1659,Z5437,Z1659,Z1659⟩,⟨(R u49 Z2591 49),Z6608,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z287,Z3875,(R Z7615 u44 44),Z287⟩,⟨Z1128,(R Z4969 u100 100),Z1128,Z1128⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5658,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6813,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4206,(R Z7830 u44 44),(R u65 Z447 65)⟩,⟨Z1304,Z5121,Z1304,Z1304⟩,⟨Z2230,(R Z6056 u24 24),Z2230,Z2230⟩,⟨(R u124 Z3086 124),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z559,(R (R Z4510 u63 63) u127 127),Z559,Z559⟩,⟨(R (R u29 Z1483 29) u61 61),Z5263,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2469,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2469,Z2469⟩,⟨Z3460,(R (R Z7352 u64 64) u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R Z7494 u44 44),(R u65 Z116 65)⟩,⟨Z943,Z4833,Z943,Z943⟩,⟨(R Z1762 u100 100),Z5488,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2651,(R Z6688 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R Z323 u39 39),Z4030,(R Z7658 u24 24),(R Z323 u39 39)⟩,⟨Z1161,(R Z5015 u100 100),Z1161,Z1161⟩,⟨(R u103 Z2065 103),Z5733,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2884,Z6839,Z2884,Z2884⟩⟩,⟨⟨Z489,(R Z4266 u84 84),Z489,Z489⟩,⟨Z1341,Z5173,Z1341,Z1341⟩,⟨(R u124 Z2287 124),Z6200,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z593,(R Z4576 u100 100),Z593,Z593⟩,⟨(R u93 Z1499 93),(R (R Z5306 u63 63) u127 127),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2505 49),Z6420,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3509,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R (R (R Z7435 u16 16) u80 80) u92 92),(R u65 Z24 65)⟩,⟨(R Z695 u16 16),(R (R Z4718 u63 63) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5352 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2526 49),(R Z6500 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3797,Z7537,(R Z188 u84 84)⟩,⟨Z1004,Z4908,Z1004,Z1004⟩,⟨Z1834,(R Z5545 u100 100),Z1834,Z1834⟩,⟨(R Z2757 u38 38),(R Z6763 u64 64),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z357,Z4107,(R Z7703 u92 92),Z357⟩,⟨Z1199,Z5069,Z1199,Z1199⟩,⟨Z2166,(R (R Z5856 u63 63) u127 127),Z2166,Z2166⟩,⟨(R u62 Z2963 62),(R (R Z6902 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z512,Z4350,Z512,Z512⟩,⟨Z1400,Z5209,Z1400,Z1400⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6296 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3339,Z7259,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3620,(R (R Z7455 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z772 u80 80),Z4757,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5404 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),Z6556,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z261,Z3847,(R (R Z7581 u44 44) u92 92),Z261⟩,⟨Z1101,(R Z4940 u84 84),Z1101,Z1101⟩,⟨(R u102 (R Z1971 u101 101) 102),(R Z5610 u100 100),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u103 Z2823 103),(R (R Z6790 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4152 u100 100),Z7742,(R Z400 u80 80)⟩,⟨(R Z1252 u84 84),Z5097,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R Z2210 u44 44),Z5996,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3028 124),(R Z6964 u44 44),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z544,Z4447,Z544,Z544⟩,⟨Z1425,Z5240,Z1425,Z1425⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3422,Z7310,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z88,Z3668,(R (R Z7474 u16 16) u80 80),Z88⟩,⟨Z907,(R (R (R Z4798 u63 63) u84 84) u127 127),Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5443,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2605 113),(R Z6632 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3879,(R (R Z7634 u24 24) u92 92),(R u102 Z291 102)⟩,⟨Z1136,(R Z4981 u100 100),Z1136,Z1136⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z2871,(R Z6821 u24 24),Z2871,Z2871⟩⟩,⟨⟨Z460,(R Z4215 u100 100),Z460,Z460⟩,⟨Z1311,Z5127,Z1311,Z1311⟩,⟨Z2237,(R (R Z6110 u16 16) u80 80),Z2237,Z2237⟩,⟨(R u124 Z3095 124),Z7085,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z563,Z4526,Z563,Z563⟩,⟨(R u93 Z1487 93),(R Z5271 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2478,(R Z6356 u24 24),Z2478,Z2478⟩,⟨Z3465,(R (R Z7398 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R Z7503 u24 24),(R u65 Z126 65)⟩,⟨Z960,Z4845,Z960,Z960⟩,⟨(R Z1788 u39 39),Z5494,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u124 Z2659 124),Z6714,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z331,(R (R Z4046 u63 63) u127 127),(R Z7663 u24 24),Z331⟩,⟨(R Z1172 u24 24),(R (R Z5041 u63 63) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u102 Z2072 102),Z5739,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2888,(R Z6847 u64 64),Z2888,Z2888⟩⟩,⟨⟨Z496,(R Z4286 u84 84),Z496,Z496⟩,⟨(R Z1355 u92 92),Z5179,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2302 45),Z6216,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3310,(R (R Z7196 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (R Z4588 u63 63) u100 100) u127 127),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1503 29),(R Z5322 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2509 113),Z6432,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3525,(R (R Z7415 u16 16) u80 80),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R (R (R Z7439 u16 16) u80 80) u92 92),(R u65 Z28 65)⟩,⟨(R Z719 u80 80),Z4734,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5363 u84 84) u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2530 49),(R Z6510 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3811,(R Z7550 u44 44),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1011 u24 24),Z4916,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R Z1843 u44 44),Z5572,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u102 Z2772 102),Z6771,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4120 u63 63) u127 127),(R (R Z7714 u44 44) u92 92),(R (R Z377 u16 16) u24 24)⟩,⟨Z1231,(R Z5077 u84 84),Z1231,Z1231⟩,⟨Z2176,Z5960,Z2176,Z2176⟩,⟨(R u124 Z2975 124),(R (R Z6932 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z519,(R (R Z4367 u63 63) u127 127),Z519,Z519⟩,⟨(R Z1408 u92 92),Z5216,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3359,(R (R Z7293 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R (R Z7462 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4767 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1641,(R (R (R Z5414 u63 63) u84 84) u127 127),Z1641,Z1641⟩,⟨(R u49 Z2577 49),Z6572,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z276,Z3854,Z7588,Z276⟩,⟨(R Z1116 u24 24),(R (R (R Z4951 u63 63) u84 84) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z2840,(R Z6795 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R Z404 u80 80),Z4176,(R Z7769 u44 44),(R Z404 u80 80)⟩,⟨(R u29 Z1261 29),Z5104,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2218,Z6006,Z2218,Z2218⟩,⟨(R u124 Z3035 124),Z7062,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z548,(R (R Z4465 u63 63) u127 127),Z548,Z548⟩,⟨(R Z1439 u60 60),(R (R Z5246 u63 63) u127 127),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6328 u16 16) u80 80),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3433,(R Z7320 u24 24),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3691,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z99 1)⟩,⟨(R Z930 u84 84),Z4808,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1712,(R Z5454 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2615 113),(R Z6648 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z3978,(R (R Z7638 u24 24) u92 92),Z300⟩,⟨Z1142,Z4991,Z1142,Z1142⟩,⟨Z2049,Z5693,Z2049,Z2049⟩,⟨Z2875,(R (R Z6828 u24 24) u64 64),Z2875,Z2875⟩⟩,⟨⟨Z471,(R (R Z4249 u63 63) u127 127),Z471,Z471⟩,⟨Z1321,Z5141,Z1321,Z1321⟩,⟨Z2241,(R Z6144 u44 44),Z2241,Z2241⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z7106 u64 64),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z568,Z4536,Z568,Z568⟩,⟨(R u93 Z1491 93),Z5292,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2485 u80 80),(R Z6376 u44 44),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3491,(R (R Z7402 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R (R Z7511 u24 24) u64 64),(R u65 Z130 65)⟩,⟨(R Z983 u84 84),Z4855,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u103 Z1809 103),(R (R Z5502 u63 63) u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2687 49),Z6734,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4051,(R (R (R Z7672 u24 24) u44 44) u64 64),(R u103 Z335 103)⟩,⟨Z1180,Z5047,Z1180,Z1180⟩,⟨(R u109 Z2115 109),(R Z5770 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2892,(R Z6855 u64 64),Z2892,Z2892⟩⟩,⟨⟨Z500,(R (R (R Z4309 u63 63) u84 84) u127 127),Z500,Z500⟩,⟨(R Z1359 u92 92),(R (R Z5189 u63 63) u127 127),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2314 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3319,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4659,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5329 u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2513 113),(R (R Z6450 u24 24) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3553,(R (R (R (R Z7427 u16 16) u24 24) u44 44) u80 80),(R u1 Z16 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4690 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),(R Z5341 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2518 113),(R (R Z6468 u24 24) u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z159,Z3769,Z7522,Z159⟩,⟨Z991,(R (R Z4888 u63 63) u127 127),Z991,Z991⟩,⟨Z1821,Z5526,Z1821,Z1821⟩,⟨(R Z2731 u101 101),(R Z6753 u92 92),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z343,Z4071,(R Z7678 u24 24),Z343⟩,⟨Z1186,Z5059,Z1186,Z1186⟩,⟨Z2133,(R (R (R Z5785 u63 63) u100 100) u127 127),Z2133,Z2133⟩,⟨(R u113 Z2928 113),(R Z6864 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z505,Z4318,Z505,Z505⟩,⟨Z1369,(R Z5197 u84 84),Z1369,Z1369⟩,⟨(R u109 Z2321 109),Z6260,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3326,(R Z7239 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R (R Z7445 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z745 u16 16),Z4744,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5376 u84 84) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),(R Z6528 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,(R Z7569 u24 24),(R u65 Z221 65)⟩,⟨Z1065,Z4926,Z1065,Z1065⟩,⟨(R u102 Z1963 102),(R (R Z5583 u63 63) u127 127),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2787,(R (R (R Z6782 u16 16) u80 80) u92 92),Z2787,Z2787⟩⟩,⟨⟨Z383,Z4132,(R (R Z7722 u64 64) u92 92),Z383⟩,⟨Z1242,(R Z5084 u84 84),Z1242,Z1242⟩,⟨Z2184,Z5976,Z2184,Z2184⟩,⟨(R Z2997 u126 126),(R (R Z6940 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z531,(R (R Z4420 u63 63) u127 127),Z531,Z531⟩,⟨Z1414,Z5228,Z1414,Z1414⟩,⟨Z2382,(R (R Z6309 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3385,(R (R Z7299 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4783 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1656 u80 80),(R (R Z5430 u63 63) u127 127),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2588 49),Z6592,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z284,Z3868,(R Z7612 u44 44),Z284⟩,⟨Z1122,Z4961,Z1122,Z1122⟩,⟨(R u103 Z2013 103),(R (R Z5642 u63 63) u127 127),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6807 u92 92),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4191 u84 84),(R Z7797 u44 44),(R u65 Z434 65)⟩,⟨(R u93 Z1292 93),Z5116,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2224,Z6024,Z2224,Z2224⟩,⟨(R u124 Z3081 124),(R (R Z7074 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z556,Z4487,Z556,Z556⟩,⟨(R u29 Z1474 29),(R Z5258 u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6340 u16 16) u80 80),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3455,(R Z7341 u24 24),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z104 1)⟩,⟨Z936,(R (R Z4825 u63 63) u127 127),Z936,Z936⟩,⟨(R u102 Z1756 102),(R (R Z5463 u63 63) u127 127),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2647,Z6668,Z2647,Z2647⟩⟩,⟨⟨Z308,(R Z4010 u100 100),(R (R Z7645 u24 24) u44 44),Z308⟩,⟨Z1147,Z5008,Z1147,Z1147⟩,⟨(R u103 (R u102 Z2059 102) 103),(R Z5712 u100 100),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨Z2881,(R Z6833 u92 92),Z2881,Z2881⟩⟩,⟨⟨Z483,(R Z4256 u84 84),Z483,Z483⟩,⟨Z1330,(R Z5151 u100 100),Z1330,Z1330⟩,⟨(R u124 Z2278 124),Z6180,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7162 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4562 u100 100),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1496 93),Z5299,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2496 49),(R Z6408 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3505,(R (R Z7407 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R (R (R Z7431 u16 16) u24 24) u80 80),(R u65 Z21 65)⟩,⟨(R Z692 u16 16),(R (R Z4706 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5347 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2523 49),(R Z6484 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z165,Z3793,Z7529,Z165⟩,⟨Z998,(R (R Z4900 u63 63) u127 127),Z998,Z998⟩,⟨Z1828,Z5537,Z1828,Z1828⟩,⟨(R u62 Z2745 62),(R Z6757 u44 44),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z347,(R Z4083 u100 100),(R (R Z7690 u44 44) u92 92),Z347⟩,⟨Z1196,Z5066,Z1196,Z1196⟩,⟨(R Z2158 u44 44),Z5843,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2946,Z6869,Z2946,Z2946⟩⟩,⟨⟨Z509,Z4342,Z509,Z509⟩,⟨Z1381,(R Z5203 u84 84),Z1381,Z1381⟩,⟨(R u45 Z2330 45),(R Z6289 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3333,Z7248,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3617,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨Z750,(R Z4752 u84 84),Z750,Z750⟩,⟨Z1606,(R Z5398 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2555 113),(R Z6544 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z249,Z3830,(R Z7576 u24 24),Z249⟩,⟨(R u93 Z1082 93),(R (R Z4936 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1968 102),Z5601,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2817,(R (R (R Z6786 u16 16) u44 44) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z391,Z4143,Z7735,Z391⟩,⟨(R Z1249 u84 84),Z5091,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2188,(R Z5986 u92 92),Z2188,Z2188⟩,⟨(R (R Z3022 u60 60) u63 63),(R Z6948 u92 92),(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩,⟨⟨Z541,(R Z4432 u100 100),Z541,Z541⟩,⟨Z1419,(R (R Z5234 u63 63) u127 127),Z1419,Z1419⟩,⟨(R u109 Z2409 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3399,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3660,(R (R (R Z7471 u16 16) u44 44) u80 80),(R u65 Z70 65)⟩,⟨Z894,(R Z4788 u84 84),Z894,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5438,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2602 113),Z6612,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3876,(R Z7616 u44 44),(R u102 Z288 102)⟩,⟨Z1132,Z4974,Z1132,Z1132⟩,⟨(R u103 (R Z2025 u101 101) 103),(R (R Z5662 u63 63) u127 127),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z2867,(R Z6817 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z452 65),Z4210,(R Z7847 u64 64),(R u65 Z452 65)⟩,⟨Z1307,Z5122,Z1307,Z1307⟩,⟨Z2232,Z6080,Z2232,Z2232⟩,⟨(R u124 Z3089 124),Z7082,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z560,(R (R Z4511 u63 63) u127 127),Z560,Z560⟩,⟨(R u93 Z1484 93),Z5264,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2472,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2472,Z2472⟩,⟨Z3462,Z7354,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,Z7495,(R u65 Z117 65)⟩,⟨Z953,Z4834,Z953,Z953⟩,⟨Z1765,Z5489,Z1765,Z1765⟩,⟨(R Z2652 u60 60),Z6692,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z328,Z4032,(R (R Z7660 u24 24) u44 44),Z328⟩,⟨Z1167,(R Z5017 u100 100),Z1167,Z1167⟩,⟨(R u103 Z2066 103),Z5734,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2885,Z6840,Z2885,Z2885⟩⟩,⟨⟨Z491,(R Z4268 u84 84),Z491,Z491⟩,⟨Z1350,Z5174,Z1350,Z1350⟩,⟨(R Z2290 u100 100),Z6204,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u124 Z3307 124),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z595,(R (R (R Z4585 u63 63) u100 100) u127 127),Z595,Z595⟩,⟨Z1500,(R (R Z5309 u63 63) u127 127),Z1500,Z1500⟩,⟨(R u113 Z2506 113),(R Z6424 u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3510,(R (R (R Z7411 u16 16) u24 24) u80 80),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3577,(R (R (R Z7436 u16 16) u80 80) u92 92),(R u65 Z25 65)⟩,⟨Z696,(R (R Z4719 u63 63) u127 127),Z696,Z696⟩,⟨(R u29 Z1555 29),(R (R Z5353 u84 84) u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2527 49),(R Z6504 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3799,(R Z7546 u44 44),(R Z189 u100 100)⟩,⟨Z1005,Z4909,Z1005,Z1005⟩,⟨Z1837,(R (R (R Z5550 u63 63) u100 100) u127 127),Z1837,Z1837⟩,⟨(R u102 Z2763 102),(R (R Z6764 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z360,(R (R Z4117 u63 63) u127 127),(R Z7706 u92 92),Z360⟩,⟨Z1200,(R (R Z5072 u63 63) u127 127),Z1200,Z1200⟩,⟨Z2171,(R (R Z5859 u63 63) u127 127),Z2171,Z2171⟩,⟨(R u62 Z2964 62),(R Z6906 u92 92),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z513,Z4352,Z513,Z513⟩,⟨Z1403,Z5211,Z1403,Z1403⟩,⟨(R u45 Z2336 45),(R (R Z6297 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3349,Z7266,Z3349,Z3349⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R (R Z7459 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z773 u80 80),Z4761,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z5407 u63 63) u84 84) u127 127),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2574,Z6560,Z2574,Z2574⟩⟩,⟨⟨Z264,Z3848,(R Z7582 u92 92),Z264⟩,⟨Z1102,(R Z4941 u84 84),Z1102,Z1102⟩,⟨(R u102 (R Z1972 u101 101) 102),(R Z5611 u100 100),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u103 Z2829 103),(R (R Z6791 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z401 u80 80),Z4162,(R Z7748 u44 44),(R Z401 u80 80)⟩,⟨(R Z1253 u84 84),Z5098,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R Z2211 u44 44),Z6000,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3029 124),(R (R Z7053 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z545,Z4450,Z545,Z545⟩,⟨Z1427,Z5241,Z1427,Z1427⟩,⟨(R u109 Z2421 109),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3424,Z7314,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3670,(R (R Z7477 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z926,Z4799,Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5448,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2612 113),(R Z6636 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3881,(R (R Z7635 u24 24) u92 92),(R u102 Z292 102)⟩,⟨Z1137,Z4986,Z1137,Z1137⟩,⟨Z2030,Z5687,Z2030,Z2030⟩,⟨Z2872,(R (R Z6822 u24 24) u44 44),Z2872,Z2872⟩⟩,⟨⟨Z465,Z4227,Z465,Z465⟩,⟨Z1315,Z5132,Z1315,Z1315⟩,⟨Z2238,(R (R Z6112 u16 16) u80 80),Z2238,Z2238⟩,⟨(R u124 (R Z3100 u92 92) 124),Z7086,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z564,Z4527,Z564,Z564⟩,⟨(R u93 Z1488 93),(R Z5272 u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2482,(R Z6358 u92 92),Z2482,Z2482⟩,⟨Z3467,(R (R (R Z7399 u16 16) u24 24) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R (R Z7505 u24 24) u44 44),(R u65 Z127 65)⟩,⟨Z962,(R (R Z4848 u63 63) u127 127),Z962,Z962⟩,⟨Z1789,Z5495,Z1789,Z1789⟩,⟨(R u124 Z2665 124),(R (R Z6716 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z332,(R (R Z4047 u63 63) u127 127),(R (R Z7666 u24 24) u64 64),Z332⟩,⟨Z1175,Z5042,Z1175,Z1175⟩,⟨Z2083,(R (R Z5742 u63 63) u127 127),Z2083,Z2083⟩,⟨Z2889,Z6848,Z2889,Z2889⟩⟩,⟨⟨Z497,(R Z4294 u84 84),Z497,Z497⟩,⟨(R Z1356 u92 92),(R (R Z5182 u63 63) u127 127),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2305 45),Z6220,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7197 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R Z613 u80 80),Z4651,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R Z5326 u63 63) u84 84) u127 127),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2510 113),Z6436,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3527,(R (R (R Z7416 u16 16) u44 44) u80 80),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3591,(R (R (R Z7440 u16 16) u80 80) u92 92),(R u65 Z29 65)⟩,⟨(R Z720 u80 80),Z4737,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5366 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2531 49),(R Z6512 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3813,Z7553,(R (R Z193 u84 84) u100 100)⟩,⟨(R Z1014 u24 24),Z4917,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1844 u44 44),Z5573,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2773,Z6773,Z2773,Z2773⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4123,(R (R Z7715 u44 44) u92 92),(R (R Z378 u16 16) u24 24)⟩,⟨Z1235,(R (R Z5078 u84 84) u100 100),Z1235,Z1235⟩,⟨Z2177,Z5964,Z2177,Z2177⟩,⟨(R u124 Z2976 124),(R (R Z6933 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z522,Z4402,Z522,Z522⟩,⟨(R Z1409 u92 92),Z5217,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2359 109),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3372,(R (R Z7294 u16 16) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R (R Z7463 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4768 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1647,Z5418,Z1647,Z1647⟩,⟨(R u49 Z2578 49),(R Z6576 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3855,(R Z7590 u44 44),(R u102 Z277 102)⟩,⟨(R Z1117 u24 24),Z4953,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2008 103),Z5633,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2841,(R Z6799 u44 44),Z2841,Z2841⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4186 u63 63) u127 127),Z7770,(R Z405 u80 80)⟩,⟨Z1278,Z5109,Z1278,Z1278⟩,⟨Z2219,Z6008,Z2219,Z2219⟩,⟨Z3041,(R (R Z7068 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z550,(R (R Z4466 u63 63) u127 127),Z550,Z550⟩,⟨(R u29 Z1468 29),(R Z5248 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6330 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3434,Z7323,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,(R (R Z7484 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R Z931 u84 84),(R (R Z4812 u63 63) u127 127),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1735 u38 38),Z5457,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2616 113),(R (R Z6652 u44 44) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z302,Z3983,(R (R Z7639 u24 24) u92 92),Z302⟩,⟨Z1143,Z4997,Z1143,Z1143⟩,⟨Z2050,Z5694,Z2050,Z2050⟩,⟨Z2877,(R Z6829 u92 92),Z2877,Z2877⟩⟩,⟨⟨Z472,(R (R Z4250 u63 63) u127 127),Z472,Z472⟩,⟨Z1322,Z5143,Z1322,Z1322⟩,⟨(R u124 Z2271 124),Z6152,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 (R Z3104 u92 92) 124),(R (R Z7107 u24 24) u92 92),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z573,(R (R Z4549 u63 63) u127 127),Z573,Z573⟩,⟨(R u93 Z1492 93),Z5293,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2486 u80 80),Z6392,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3498,(R (R Z7403 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3763,(R Z7513 u92 92),Z139⟩,⟨(R Z984 u84 84),(R (R Z4858 u63 63) u127 127),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u103 Z1810 103),(R (R Z5505 u63 63) u127 127),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2688 49),(R Z6736 u24 24),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4058 u84 84),(R Z7673 u24 24),(R u103 Z336 103)⟩,⟨Z1181,(R (R Z5050 u63 63) u127 127),Z1181,Z1181⟩,⟨(R u109 Z2116 109),(R (R (R Z5773 u63 63) u100 100) u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),(R Z6856 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z501,(R (R (R Z4310 u63 63) u84 84) u127 127),Z501,Z501⟩,⟨Z1360,(R Z5193 u84 84),Z1360,Z1360⟩,⟨(R u109 Z2316 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3320,Z7206,Z3320,Z3320⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z4670 u63 63) u127 127),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u29 Z1508 29),(R Z5333 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2514 113),(R (R Z6452 u24 24) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3533,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u92 92),Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36899 ok36899)
