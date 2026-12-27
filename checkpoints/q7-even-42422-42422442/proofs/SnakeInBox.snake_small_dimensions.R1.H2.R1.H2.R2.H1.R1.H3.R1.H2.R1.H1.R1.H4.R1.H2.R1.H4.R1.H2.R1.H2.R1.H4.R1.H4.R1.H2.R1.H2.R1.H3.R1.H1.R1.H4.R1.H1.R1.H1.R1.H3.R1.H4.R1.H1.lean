import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s33943 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 1044953873959944260) (lf 57349)) (node (lf 104465350082702) (lf 136350381572192) (lf 104465350082702) (lf 104465350082702)) (node (lf 46734814781461) (lf 1116991671688134708) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896979) (lf 138004279394342) (lf 7986896979) (lf 7986896979))) (node (node (lf 110512261111943) (lf 131954482937896) (lf 110512261111943) (lf 110512261111943)) (node (lf 136901614280873) (lf 9150503887250951602216) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389369933) (lf 131955086164032) (lf 8389369933) (lf 8389369933)) (node (lf 9150697582724241866934) (lf 8707493781512778776584) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5704687637) (lf 98966985769012) (lf 5704687637) (lf 5704687637)) (node (lf 46734412128261) (lf 1080976072298299436) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443547845) (lf 9298122895628379537484) (lf 16443547845) (lf 16443547845)) (node (lf 9445881521099734106334) (lf 972859992413749262) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 30239724216359) (lf 918844288233209928) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 918829987132964910) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 1130512367248523272) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424565) (lf 1044936279626416164) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3244399) (lf 1153055658313941062) (lf 1597579)) (node (lf 12282405043) (lf 139654083887171) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 963870381587300406) (lf 119311441748167) (lf 119311441748167)) (node (lf 112434676557187077582389300) (lf 1130512371275055172) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1207006482449645572) (lf 107213927071788) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1564851) (lf 131952670408744) (lf 1564851) (lf 1564851)) (node (lf 17047478486) (lf 139646433132608) (lf 17047478486) (lf 17047478486)) (node (lf 136905775456441) (lf 891813890416492552) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 117657878806662) (lf 900819991971561526) (lf 117657878806662) (lf 117657878806662)) (node (lf 127008023060679) (lf 9150548925446248644652) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 139646433132622) (lf 16577798375) (lf 16577798375)) (node (lf 3187075) (lf 1153052356020912142) (lf 3187075) (lf 3187075))) (node (node (lf 7046766601) (lf 112161125564492) (lf 7046766601) (lf 7046766601)) (node (lf 100344827939109294114947084) (lf 963865984212058158) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 1130512367516958732) (lf 139104127590605) (lf 139104127590605)) (node (lf 3522881) (lf 1153049058962374692) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 140753998905462) (lf 11074084997)) (node (lf 103916265447589) (lf 7379481348182792060968) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 963870381587415094) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827109511283) (lf 1130537660177088582) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1171471) (lf 1144008874291871788) (lf 1171471) (lf 1171471)) (node (lf 16980091061) (lf 810742495222071340) (lf 16980091061) (lf 16980091061)) (node (lf 1925349) (lf 918844280381472840) (lf 1925349) (lf 1925349)) (node (lf 9445854497302006923448) (lf 9002947931467330224136) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120958896734348) (lf 1135007172595253302) (lf 120958896734348) (lf 120958896734348)) (node (lf 57729796874309) (lf 810743596075876398) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 1144031961552699476) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457291) (lf 9003074038853966594068) (lf 3457291) (lf 3457291))) (node (node (lf 11745452171) (lf 13087014990) (lf 11745452171) (lf 11745452171)) (node (lf 44535523106831) (lf 7527091336166825705524) (lf 44535523106831) (lf 44535523106831)) (node (lf 13503516619794991923246) (lf 1130531059349127182) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3440973) (lf 118760410644548) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4764852231) (lf 13086752803) (lf 4764852231) (lf 4764852231)) (node (lf 65424633159703) (lf 92364211748904) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 1116992771199860790) (lf 1810643) (lf 1810643)) (node (lf 140204444672231) (lf 1130533264412213352) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1155209) (lf 963877534318641198) (lf 1155209) (lf 1155209)) (node (lf 17114325175) (lf 9371765739143089799212) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 1135039060915486792) (lf 7852597349) (lf 7852597349)) (node (lf 141304224719085) (lf 7674584201973245181964) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274378863047984037892) (lf 10939531328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119311039013061) (lf 9371765740242601426990) (lf 119311039013061) (lf 119311039013061)) (node (lf 9150666052579047833768) (lf 1144046261109768278) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3195173) (lf 7674737329858134196246) (lf 3195173) (lf 3195173))) (node (node (lf 1062944631225090188) (lf 138549404860500) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1513254010252525640) (lf 1080973873811882036) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 132507192107217) (lf 140754333892628) (lf 132507192107217) (lf 132507192107217)) (node (lf 3424599) (lf 135254427238518) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286727) (lf 3309923) (lf 1153051260133146692) (lf 286727)) (node (lf 130854635823246) (lf 138546787385411) (lf 130854635823246) (lf 130854635823246)) (node (lf 64327135043605) (lf 1080981570393391156) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 138005219033126) (lf 16577880275) (lf 16577880275))) (node (node (lf 900812293645844612) (lf 1144021519011135528) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 136351858475176) (lf 92365419823144) (lf 136351858475176) (lf 136351858475176)) (node (lf 1826911) (lf 5637783616) (lf 1826911) (lf 1826911)) (node (lf 66528440393833) (lf 8559928836122088685576) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1237015) (lf 98966985932852) (lf 1237015) (lf 1237015)) (node (lf 97926681115941660810297348) (lf 963864884029276204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 1135019264605683788) (lf 1892455) (lf 1892455)) (node (lf 9408965512754617893054) (lf 1044913185855160334) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88859811120682653817520134) (lf 109964249792584) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980235) (lf 9371864819434403758126) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091627) (lf 1130531058946473992) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408183) (lf 7674737337554715590692) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 3482023) (lf 140751985573968) (lf 1089541)) (node (lf 16308953267) (lf 1144050655733727352) (lf 16308953267) (lf 16308953267)) (node (lf 135804250415303) (lf 1135007169977516086) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576181) (lf 1130533261996294212) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11610988683) (lf 963864884028997667) (lf 11610988683) (lf 11610988683)) (node (lf 2056371) (lf 1144046258022760488) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 1135024762163740736) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956283577) (lf 140749837500424) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 963870385950048390) (lf 963870386754863158) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1035945575462789314) (lf 1116987273641721900) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781959) (lf 1135024762163740750) (lf 16577781959) (lf 16577781959)) (node (lf 3293443) (lf 7674584206371291693076) (lf 3293443) (lf 3293443))) (node (node (lf 128105521160329) (lf 131955087138892) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323589) (lf 9371909855430677545006) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298240007368016167116) (lf 1130533258238197772) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3227973) (lf 134152767569958) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 9076870070726705397868) (lf 13221601413)) (node (lf 134702591025301) (lf 783718700582027304) (lf 134702591025301) (lf 134702591025301)) (node (lf 16644776150) (lf 1135007169977630774) (lf 16644776150) (lf 16644776150)) (node (lf 69827109511223) (lf 1130531063778312272) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 5301723143) (lf 819750793317302307) (lf 5301723143) (lf 5301723143)) (node (lf 1564735) (lf 1080962878158569516) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 131954817744968) (lf 1925351) (lf 1925351)) (node (lf 1040507) (lf 1108004264716713992) (lf 1040507) (lf 1040507))) (node (node (lf 157236471513102) (lf 109962102112320) (lf 157236471513102) (lf 157236471513102)) (node (lf 12101532530700077023300) (lf 9150395804158429397038) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 128108608430249) (lf 139646433230932) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162383) (lf 828752501456273430) (lf 3162383) (lf 3162383))) (node (node (lf 3020251173) (lf 138546787237955) (lf 3020251173) (lf 3020251173)) (node (lf 61028197556239) (lf 9297978767246163886132) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192058031) (lf 140754333843470) (lf 132507192058031) (lf 132507192058031)) (node (lf 3457359) (lf 118760544862278) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9597689991) (lf 774711505823563816) (lf 9597689991) (lf 9597689991)) (node (lf 105015777091735) (lf 7527172394363048755240) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827019) (lf 1144046258962284598) (lf 1827019) (lf 1827019)) (node (lf 136905775440055) (lf 140754334580840) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 114358739894408) (lf 107214061436974) (lf 114358739894408) (lf 114358739894408)) (node (lf 1597507) (lf 963864884029161516) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 112155823816780) (lf 7315693637) (lf 7315693637)) (node (lf 9445872513900345000124) (lf 140749837533196) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 95119098552453) (lf 16107462720) (lf 95119098552453) (lf 95119098552453)) (node (lf 119310502109321) (lf 963865983540789294) (lf 119310502109321) (lf 119310502109321)) (node (lf 109412288176133265261412394) (lf 139654083887200) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3227943) (lf 1098997066401480726) (lf 3227943) (lf 3227943))) (node (node (lf 1433647) (lf 139646433132611) (lf 1433647) (lf 1433647)) (node (lf 16174948557) (lf 918833286473154612) (lf 16174948557) (lf 16174948557)) (node (lf 141303419347177) (lf 1130512368188047382) (lf 141303419347177) (lf 141303419347177)) (node (lf 3391835) (lf 140753059119208) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3228009) (lf 1153035867104346182) (lf 1204357)) (node (lf 4362461225) (lf 139651063988320) (lf 4362461225) (lf 4362461225)) (node (lf 12544308434414017740820) (lf 1116991671688233012) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 68727329415253) (lf 138002669437008) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11476770955) (lf 819749693805658147) (lf 11476770955) (lf 11476770955)) (node (lf 1007677) (lf 92365419872296) (lf 1007677) (lf 1007677)) (node (lf 794719) (lf 136347495546944) (lf 794719) (lf 794719)) (node (lf 141303956300021) (lf 7674584199774221926408) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 712727) (lf 107214464090164) (lf 712727) (lf 712727)) (node (lf 918844288368394372) (lf 1144008871808450604) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274535) (lf 1144046260438679628) (lf 7047274535) (lf 7047274535)) (node (lf 141304224751857) (lf 140749837549582) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 22542605918217) (lf 1144024267454660680) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 131953072914478) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639725) (lf 1130538755527983112) (lf 139104127639725) (lf 139104127639725)) (node (lf 3391803) (lf 8781587017975575740452) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 1153052360450097232) (lf 4630585349)) (node (lf 64324987297813) (lf 6420241649148895789096) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 918834385179476022) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664461493) (lf 140750642700356) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13758472325) (lf 94564442988588) (lf 13758472325) (lf 13758472325)) (node (lf 4362575925) (lf 783720897457799212) (lf 4362575925) (lf 4362575925)) (node (lf 876645) (lf 138546787385408) (lf 876645) (lf 876645)) (node (lf 141303956185305) (lf 8560172030501967134728) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 18790662152) (lf 107214598307894) (lf 18790662152) (lf 18790662152)) (node (lf 1035945575395639430) (lf 1135039059036438572) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500509225) (lf 138546787385422) (lf 66527500509225) (lf 66527500509225)) (node (lf 3449251) (lf 936849887495585812) (lf 3449251) (lf 3449251))) (node (node (lf 127555698237576) (lf 1144026463994478659) (lf 127555698237576) (lf 127555698237576)) (node (lf 8707854109071898132676) (lf 1144009971320225838) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 140754333827084) (lf 1957999) (lf 1957999)) (node (lf 3211591) (lf 127557845188646) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9002857885867424759972) (lf 7527082322370501181480) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778333) (lf 1116992771199762486) (lf 778333) (lf 778333)) (node (lf 69826975260727) (lf 1130538760359821392) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 11745222791) (lf 107214061174830) (lf 11745222791) (lf 11745222791)) (node (lf 8523358271) (lf 7527091331768779194412) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 131954817794120) (lf 1990891) (lf 1990891)) (node (lf 2056435) (lf 9003074032256896827400) (lf 2056435) (lf 2056435))) (node (node (lf 352291) (lf 5235015715) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 7527091332868290822190) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803273) (lf 1135043453861691476) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490073) (lf 882806692101259286) (lf 3490073) (lf 3490073))) (node (node (lf 7315234853) (lf 117660831105108) (lf 7315234853) (lf 7315234853)) (node (lf 100948774286038799349235726) (lf 963869282075672628) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144046262788374758) (lf 1130512368053829652) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3195219) (lf 118761215950928) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355835527) (lf 900827139132686376) (lf 13355835527) (lf 13355835527)) (node (lf 1107989974287311026) (lf 900812290893873192) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 2056395) (lf 109956397858880) (lf 2056395) (lf 2056395)) (node (lf 135805995245751) (lf 1130538762238869612) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5570224147) (lf 1116988376039227438) (lf 5570224147) (lf 5570224147)) (node (lf 680003) (lf 1135001672419377196) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 1144026463994495052) (lf 6778560549) (lf 6778560549)) (node (lf 69826975227999) (lf 1153035863212032012) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 99517413499013) (lf 136352529055808) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035209) (lf 1135002771931004974) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943787) (lf 1135043461646352504) (lf 16040943787) (lf 16040943787)) (node (lf 3457327) (lf 9076861016248450646038) (lf 3457327) (lf 3457327))) (node (node (lf 7449468967) (lf 131955757334595) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 9371864822732938641460) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731837160) (lf 1130533258909286422) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3539291) (lf 972886384317087812) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335431) (lf 3195245) (lf 140751985492038) (lf 1335431)) (node (lf 167130062749736) (lf 138554572562556) (lf 167130062749736) (lf 167130062749736)) (node (lf 65427317907527) (lf 9372080995515052818484) (lf 65427317907527) (lf 65427317907527)) (node (lf 66528305913909) (lf 138004682702958) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 909820592747806859) (lf 900814494413422636) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1564861) (lf 963862685677174824) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 6443139136) (lf 8523604047) (lf 8523604047)) (node (lf 141303956300009) (lf 882780298319020040) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 5838921751) (lf 100059853537315) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 1116987273641623596) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 117653516222542) (lf 7986798663) (lf 7986798663)) (node (lf 141304291885296) (lf 1098997065864609806) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 57727112241161) (lf 112155823800387) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162573) (lf 95663954755630) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823917) (lf 1130485979237498892) (lf 132507057823917) (lf 132507057823917)) (node (lf 3375425) (lf 1044953871812460580) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 1108015265201700972) (lf 4630683653)) (node (lf 101716973740197) (lf 774711500521963560) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 9150503894947532996662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1117027414004498612) (lf 138003206422598) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11610988677) (lf 131954482970668) (lf 11610988677) (lf 11610988677)) (node (lf 8389107765) (lf 7895990184446622285868) (lf 8389107765) (lf 8389107765)) (node (lf 942183) (lf 139654083887168) (lf 942183) (lf 942183)) (node (lf 9445854497302812360920) (lf 8560181037701221892104) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1548429) (lf 131954483052598) (lf 1548429) (lf 1548429)) (node (lf 40136939708425) (lf 810743594733699118) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751456828358694338600) (lf 1144052852273938510) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3211529) (lf 7674737328758622568468) (lf 3211529) (lf 3211529))) (node (node (lf 90068884478223274941366282) (lf 117653516173379) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 9298276001523035996206) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438291535) (lf 1130511268139532302) (lf 69826438291535) (lf 69826438291535)) (node (lf 3424585) (lf 1108015258624950310) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 9002857885867424645268) (lf 819747497601056808) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1007711) (lf 1080981570527608886) (lf 1007711) (lf 1007711)) (node (lf 113038991888536552793096246) (lf 138004682965102) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14026924173) (lf 918829992434565166) (lf 14026924173) (lf 14026924173)) (node (lf 516143) (lf 819749696624312364) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 131954817892424) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675347516) (lf 828744804203675660) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1466531) (lf 5637693504) (lf 1466531) (lf 1466531)) (node (lf 114912455614601) (lf 819750796135940142) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052579048063176) (lf 1117010363385905238) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473695) (lf 1044936278686892054) (lf 3473695) (lf 3473695))) (node (node (lf 130304812884133) (lf 16106815555) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523156041) (lf 1135006070465888308) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144046262788341934) (lf 1130533258775068692) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3473749) (lf 127557845844072) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4899282953) (lf 92365419511843) (lf 4899282953) (lf 4899282953)) (node (lf 1107989974220161174) (lf 9371846801737359360040) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321741) (lf 112155421147200) (lf 6510321741) (lf 6510321741)) (node (lf 135805189939383) (lf 140754334629998) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14161207443) (lf 1135002771931029550) (lf 14161207443) (lf 14161207443)) (node (lf 1728707) (lf 918828887218683948) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1117004865827668044) (lf 15638241445) (lf 15638241445)) (node (lf 115457101795695841518534718) (lf 1153055654421626892) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412526040113757855906) (lf 138551552344128) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8560226109437932765320) (lf 900815589428756526) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792478765) (lf 1130485978969063432) (lf 68726792478765) (lf 68726792478765)) (node (lf 3195187) (lf 140748494520356) (lf 3195187) (lf 3195187))) (node (node (lf 61026049777679) (lf 1144031966183538774) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 1135006070466002996) (lf 16309215443) (lf 16309215443)) (node (lf 1153054011597586640) (lf 138001863180326) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3440993) (lf 972891881875308612) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 1062968272469459012) (lf 90117)) (node (lf 130854635823274) (lf 136347495694403) (lf 130854635823274) (lf 130854635823274)) (node (lf 64327135158293) (lf 1135006070466052148) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 138004547862566) (lf 16577896691) (lf 16577896691))) (node (node (lf 11342520453) (lf 1116999921246863400) (lf 11342520453) (lf 11342520453)) (node (lf 101717040857256) (lf 9298077839840896450600) (lf 101717040857256) (lf 101717040857256)) (node (lf 16980353229) (lf 1117004865827602496) (lf 16980353229) (lf 16980353229)) (node (lf 9372063017957162926262) (lf 9002641686692668473352) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12147925139) (lf 107214463828020) (lf 12147925139) (lf 12147925139)) (node (lf 97926681115943860034904130) (lf 9150503889449974857772) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547813) (lf 9371909871923351961676) (lf 16443547813) (lf 16443547813)) (node (lf 9445881521099734106302) (lf 8781325797102559870990) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88858040197222780681601030) (lf 109964249645128) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302231115) (lf 918829987938271278) (lf 5302231115) (lf 5302231115)) (node (lf 13429788191944845590604) (lf 1130517864806744072) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3506485) (lf 1062950678135930916) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335443) (lf 3260783) (lf 1044953874765250640) (lf 1335443)) (node (lf 12148170899) (lf 139654084452478) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 100062001102902) (lf 119311441748119) (lf 119311441748119)) (node (lf 112434528969722038816768052) (lf 1130517868833275972) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9887797121270128132100) (lf 94568939421740) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1564843) (lf 1134999473396383784) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348688) (lf 117654187327552) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775325369) (lf 118759604944904) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117659959222418) (lf 900827140072210486) (lf 117659959222418) (lf 117659959222418)) (node (lf 118210990497927) (lf 9298122878036193493036) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 117654187327566) (lf 15638257863) (lf 15638257863)) (node (lf 3195139) (lf 1153055654555844622) (lf 3195139) (lf 3195139))) (node (node (lf 101716168319113) (lf 112156629106755) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724082885) (lf 1080981569990737966) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590573) (lf 1130517865075179532) (lf 139104127590573) (lf 139104127590573)) (node (lf 3547567) (lf 9076861023945032040484) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 9076861061328427384936) (lf 13221568645)) (node (lf 134702859493557) (lf 7527055300772736909352) (lf 134702859493557) (lf 134702859493557)) (node (lf 136903762043081) (lf 100062001217590) (lf 136903762043081) (lf 136903762043081)) (node (lf 66528440377431) (lf 1130538759688732742) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 3154239499) (lf 1144021519279570988) (lf 3154239499) (lf 3154239499)) (node (lf 1548461) (lf 7527082324569524437036) (lf 1548461) (lf 1548461)) (node (lf 1990885) (lf 918844280784126024) (lf 1990885) (lf 1990885)) (node (lf 9445854496202495295672) (lf 1044953869933412360) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 157234323701774) (lf 1135014320695902262) (lf 157234323701774) (lf 157234323701774)) (node (lf 44535120437257) (lf 7896017207143898185774) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404841) (lf 16106913876) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178765) (lf 9076861015148939018260) (lf 3178765) (lf 3178765))) (node (node (lf 15772016811) (lf 16107724878) (lf 15772016811) (lf 15772016811)) (node (lf 61028331806735) (lf 7896026217641687826484) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735787) (lf 1130533258372415502) (lf 140203907735787) (lf 140203907735787)) (node (lf 3457357) (lf 1044942878038360132) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617434119) (lf 13086916643) (lf 2617434119) (lf 2617434119)) (node (lf 11437260579116744491030) (lf 92365419708456) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810635) (lf 1135007169977778230) (lf 1810635) (lf 1810635)) (node (lf 140204444672215) (lf 1130534363923857512) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14026907785) (lf 95663954444323) (lf 14026907785) (lf 14026907785)) (node (lf 17114325167) (lf 918828887084367916) (lf 17114325167) (lf 17114325167)) (node (lf 7047258181) (lf 1144046260170244168) (lf 7047258181) (lf 7047258181)) (node (lf 141304224653533) (lf 972867688861040652) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88255274414891845003001860) (lf 6442999872) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035269) (lf 918829986595995694) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052578913616040) (lf 9372081014206750490710) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3227941) (lf 972886381230080022) (lf 3227941) (lf 3227941))) (node (node (lf 1062952877763674252) (lf 138546787287107) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513262256791076936) (lf 918833285265195060) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 141303419363561) (lf 137998775926806) (lf 141303419363561) (lf 141303419363561)) (node (lf 3490135) (lf 17181638840) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 1153055658179723332) (lf 77978150488493595035746308)) (node (lf 1071961176664260750) (lf 138551552344160) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308438262509879364) (lf 9298122882434240004148) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9224480056519836713138) (lf 17181925414) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1006739467) (lf 783720896249823267) (lf 1006739467) (lf 1006739467)) (node (lf 136351858458792) (lf 131952670261288) (lf 136351858458792) (lf 136351858458792)) (node (lf 6510338135) (lf 117653516173376) (lf 6510338135) (lf 6510338135)) (node (lf 206716307161204) (lf 828744803935240200) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 188435) (lf 107214463991860) (lf 188435) (lf 188435)) (node (lf 125907840344261) (lf 94564443078700) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 1144026463994642508) (lf 7449944167) (lf 7449944167)) (node (lf 141304359002361) (lf 140747018125326) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88859811120685952352403462) (lf 131954818703432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053954476615417994) (lf 95663149400110) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057873101) (lf 1130533257969762312) (lf 132507057873101) (lf 132507057873101)) (node (lf 3424567) (lf 972891879727824932) (lf 3424567) (lf 3424567)))) (node (node (node (lf 872488965) (lf 3195253) (lf 1153049061915164752) (lf 872488965)) (node (lf 16308920467) (lf 1144050657881211000) (lf 16308920467) (lf 16308920467)) (node (lf 119311441649815) (lf 1144014369366474806) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104933028069) (lf 1130534361507938372) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13758472331) (lf 963864889196724268) (lf 13758472331) (lf 13758472331)) (node (lf 2056363) (lf 9372080988917983051816) (lf 2056363) (lf 2056363)) (node (lf 193520556818512) (lf 1144031961552699456) (lf 193520556818512) (lf 193520556818512)) (node (lf 136905641238745) (lf 7305793433487435923464) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1543675913) (lf 963877534855512118) (lf 1543675913) (lf 1543675913)) (node (lf 963880284776317062) (lf 1135001672419639340) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1108016365787996358) (lf 1144031961552699470) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3318163) (lf 9002749779680795328532) (lf 3318163) (lf 3318163))) (node (node (lf 101166412497032) (lf 1117004870861127756) (lf 101166412497032) (lf 101166412497032)) (node (lf 114912724033677) (lf 131953073061934) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368016167084) (lf 1130534357749841932) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3293509) (lf 17181376550) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 9076897092324469669996) (lf 11074183301)) (node (lf 103915996881045) (lf 1080959579355201576) (lf 103915996881045) (lf 103915996881045)) (node (lf 136354006221000) (lf 1144014369366589494) (lf 136354006221000) (lf 136354006221000)) (node (lf 66528440279127) (lf 1130533262801600592) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 5301985295) (lf 878301994572759086) (lf 5301985295) (lf 5301985295)) (node (lf 4362592311) (lf 9297969755648862617644) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 1135017065582280776) (lf 1990887) (lf 1990887)) (node (lf 1007723) (lf 140751984984072) (lf 1007723) (lf 1007723))) (node (node (lf 1288081174635397134) (lf 109964249595968) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 12101532530700077006856) (lf 9297969756748374245422) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 136905372803301) (lf 136355548954708) (lf 136905372803301) (lf 136905372803301)) (node (lf 3244303) (lf 7674584207470803320854) (lf 3244303) (lf 3244303))) (node (node (lf 7315234859) (lf 138551552344142) (lf 7315234859) (lf 7315234859)) (node (lf 52232104501263) (lf 918833285130879028) (lf 52232104501263) (lf 52232104501263)) (node (lf 140203907735727) (lf 137998641709076) (lf 140203907735727) (lf 140203907735727)) (node (lf 3178833) (lf 1044943977549987910) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10134560903) (lf 783718705078321192) (lf 10134560903) (lf 10134560903)) (node (lf 135802102669463) (lf 900812289685913640) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056415) (lf 9298276005921082507318) (lf 2056415) (lf 2056415)) (node (lf 136905775308983) (lf 1130534364192292972) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1543675923) (lf 131953072652323) (lf 1543675923) (lf 1543675923)) (node (lf 565315) (lf 94564442964012) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 112156629123148) (lf 7315693605) (lf 7315693605)) (node (lf 9445872513899808129212) (lf 972885281047347212) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125905692598437) (lf 16106676288) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595131529) (lf 95663954591790) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 1135043453861691488) (lf 16040960235) (lf 16040960235)) (node (lf 3309863) (lf 140751985098774) (lf 3309863) (lf 3309863))) (node (node (lf 3154468903) (lf 139651063988308) (lf 3154468903) (lf 3154468903)) (node (lf 16174948553) (lf 1080976072835170356) (lf 16174948553) (lf 16174948553)) (node (lf 132507057856721) (lf 1130517865746268182) (lf 132507057856721) (lf 132507057856721)) (node (lf 3440987) (lf 1108015263054217324) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1044953874094161990) (lf 1335429)) (node (lf 4362444841) (lf 136355548954659) (lf 4362444841) (lf 4362444841)) (node (lf 12544308438262509764628) (lf 1135006070466150452) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727329415221) (lf 16846094520) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13624254603) (lf 819749701120606252) (lf 13624254603) (lf 13624254603)) (node (lf 516147) (lf 131952670310440) (lf 516147) (lf 516147)) (node (lf 6376054863) (lf 138546787237952) (lf 6376054863) (lf 6376054863)) (node (lf 136905775554793) (lf 972867688592605192) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838659591) (lf 131954483036212) (lf 5838659591) (lf 5838659591)) (node (lf 8412634141899923931268) (lf 963864884029325356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 9298276018015710412876) (lf 7986864231) (lf 7986864231)) (node (lf 1157564759124410608) (lf 972886380693209102) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 57727112241189) (lf 1144024264971190339) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132727140421) (lf 1135002771931119662) (lf 51132727140421) (lf 51132727140421)) (node (lf 130307900154029) (lf 140754333794312) (lf 130307900154029) (lf 130307900154029)) (node (lf 3473723) (lf 9002947946860493013028) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409392645) (lf 3277175) (lf 1071984269159415912) (lf 1409392645)) (node (lf 11363464594523139899412) (lf 7379472340983537303592) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804653068487) (lf 7896125297933001785398) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135043461982863588) (lf 140754334285892) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1417357) (lf 107213927219244) (lf 1417357) (lf 1417357)) (node (lf 4362575917) (lf 7527055302971760164908) (lf 4362575917) (lf 4362575917)) (node (lf 827459) (lf 139646433230912) (lf 827459) (lf 827459)) (node (lf 141303956185273) (lf 8707745983091911983112) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18790645768) (lf 131953609588771) (lf 18790645768) (lf 18790645768)) (node (lf 1646665) (lf 9298276000423524368428) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004680) (lf 139646433230926) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3482023) (lf 118759605043220) (lf 3482023) (lf 3482023))) (node (node (lf 1044936279962452104) (lf 1144026468625399884) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8117504253868195217548) (lf 1117024660661141550) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438324303) (lf 1130485979371716622) (lf 69826438324303) (lf 69826438324303)) (node (lf 3227975) (lf 130856380121126) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 9002857885867424759956) (lf 810740298346299432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761939) (lf 1135007169977679926) (lf 761939) (lf 761939)) (node (lf 65428660084791) (lf 140754334384208) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 95667109314694) (lf 900815593925050414) (lf 95667109314694) (lf 95667109314694)) (node (lf 4228309039) (lf 819749695416352812) (lf 4228309039) (lf 4228309039)) (node (lf 1925315) (lf 1135017065582329928) (lf 1925315) (lf 1925315)) (node (lf 2056427) (lf 9076861008551869251592) (lf 2056427) (lf 2056427))) (node (node (lf 417827) (lf 10939383872) (lf 417827) (lf 417827)) (node (lf 110514274869385) (lf 819750794927980590) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803241) (lf 1144050653250650196) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359007) (lf 891813891356016662) (lf 3359007) (lf 3359007))) (node (node (lf 7315234829) (lf 10939531348) (lf 7315234829) (lf 7315234829)) (node (lf 100949364644900102929465358) (lf 98962489475124) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9372026984762366017710) (lf 1130517865612050452) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3375445) (lf 1044949475108126800) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13355901063) (lf 918841537642201128) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361651925142) (lf 1080973873006575656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967398977738) (lf 109957605818432) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 140204310323415) (lf 140754334613612) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10134659219) (lf 1116999921649516590) (lf 10134659219) (lf 10134659219)) (node (lf 1614019) (lf 1144008871808335916) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 963882476215369804) (lf 15906709733) (lf 15906709733)) (node (lf 14093884496544902529118) (lf 1062968268711362572) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125906229502117) (lf 138546787123235) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668906121) (lf 1144009971319963694) (lf 128107668906121) (lf 128107668906121)) (node (lf 9224444023324234301610) (lf 1130480481410842632) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178801) (lf 101166075920420) (lf 3178801) (lf 3178801))) (node (node (lf 7449468943) (lf 131955758227542) (lf 7449468943) (lf 7449468943)) (node (lf 7718215763) (lf 963869282075787316) (lf 7718215763) (lf 7718215763)) (node (lf 1085498367919587536) (lf 1130534358420930582) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3318163) (lf 8560181070686570725444) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 1153049061244076102) (lf 1597575)) (node (lf 1466419) (lf 138554572243011) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 918834384642506806) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329300565) (lf 138005085356148) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1155085) (lf 900827139401121836) (lf 1155085) (lf 1155085)) (node (lf 1548467) (lf 1080981569588084776) (lf 1548467) (lf 1548467)) (node (lf 778319) (lf 16106815552) (lf 778319) (lf 778319)) (node (lf 141303956299993) (lf 118756382916616) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 118209782145171) (lf 100066497396790) (lf 118209782145171) (lf 118209782145171)) (node (lf 47834058006599) (lf 1135001672419541036) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798631) (lf 6443139150) (lf 7986798631) (lf 7986798631)) (node (lf 141304291852528) (lf 140751985033230) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 2751766537) (lf 112163272949836) (lf 2751766537) (lf 2751766537)) (node (lf 59928551661581) (lf 131953072963630) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091597) (lf 137998104838156) (lf 139104396091597) (lf 139104396091597)) (node (lf 3408193) (lf 1062968270321975332) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 140753327816812) (lf 4630814725)) (node (lf 101716973740181) (lf 774711501327269928) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 9298077847537477845046) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980596) (lf 1130531063107223622) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13758472325) (lf 1116987276527599660) (lf 13758472325) (lf 13758472325)) (node (lf 8389107757) (lf 783720899605282860) (lf 8389107757) (lf 8389107757)) (node (lf 942147) (lf 1135043453861691456) (lf 942147) (lf 942147)) (node (lf 9445854497302812360888) (lf 972891877848776712) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1810573) (lf 1116992771199516707) (lf 1810573) (lf 1810573)) (node (lf 57729796874311) (lf 7379508373079091216430) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757367775272) (lf 117654187327572) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3227913) (lf 9002947938064399990804) (lf 3227913) (lf 3227913))) (node (node (lf 11745468587) (lf 117660831105102) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898083468) (lf 9372062977818008420398) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438291503) (lf 1130512367651176462) (lf 69826438291503) (lf 69826438291503)) (node (lf 3457353) (lf 140753461166118) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (node (lf 1499191) (lf 1080963977401778216) (lf 1499191) (lf 1499191)) (node (lf 680011) (lf 9298122883533751631926) (lf 680011) (lf 680011)) (node (lf 140204444672243) (lf 138005085618292) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1171593) (lf 107214061289518) (lf 1171593) (lf 1171593)) (node (lf 8523341871) (lf 1080963977670213676) (lf 8523341871) (lf 8523341871)) (node (lf 8929278100447367282850) (lf 1117002666804510792) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020088513050675216444) (lf 972859992279531532) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1351717) (lf 13086916672) (lf 1351717) (lf 1351717)) (node (lf 128107668906183) (lf 1080963977804431406) (lf 128107668906183) (lf 128107668906183)) (node (lf 9150666052579048063144) (lf 1135024762163822678) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490079) (lf 1071957876451164182) (lf 3490079) (lf 3490079))) (node (node (lf 130303739076749) (lf 16107724884) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 1144013269854847028) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144045712696983726) (lf 1130534358286712852) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3490133) (lf 129756869099628) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9740205152082650513412) (lf 92365419733032) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101717107974313) (lf 918826688598081576) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389402717) (lf 112155823800384) (lf 8389402717) (lf 8389402717)) (node (lf 9372063017957968363734) (lf 1130538762775740532) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 945853788350218387) (lf 1135014320159031342) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1613893) (lf 918828887621337132) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1135019264605585484) (lf 16443613413) (lf 16443613413)) (node (lf 141304358953199) (lf 828743704826249230) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8412490009117514285188) (lf 139648916504640) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262138234951729288) (lf 1080973873409228846) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 59930564993069) (lf 137997836402696) (lf 59930564993069) (lf 59930564993069)) (node (lf 3277107) (lf 882806693040783396) (lf 3277107) (lf 3277107))) (node (node (lf 91277957943849737030778894) (lf 16107462752) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 1144013269854961716) (lf 14430134419) (lf 14430134419)) (node (lf 1990771) (lf 138001997414438) (lf 1990771) (lf 1990771)) (node (lf 3473761) (lf 8560226106682844512324) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 286725) (lf 3195235) (lf 140751985475652) (lf 286725)) (node (lf 130853629149326) (lf 136352529055840) (lf 130853629149326) (lf 130853629149326)) (node (lf 64327672045637) (lf 1144013269855010868) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662547) (lf 138004682096678) (lf 16443662547) (lf 16443662547))) (node (node (lf 13490004101) (lf 1135014319756378152) (lf 13490004101) (lf 13490004101)) (node (lf 136351858475188) (lf 9371864816135868874792) (lf 136351858475188) (lf 136351858475188)) (node (lf 1810637) (lf 1135019264605519936) (lf 1810637) (lf 1810637)) (node (lf 9372058511608756486326) (lf 639585916427550728) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12147925125) (lf 900827139937992756) (lf 12147925125) (lf 12147925125)) (node (lf 97926090784102505085681668) (lf 9298077842039919706156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369543845) (lf 131955086327884) (lf 15369543845) (lf 15369543845)) (node (lf 9445881521099733975230) (lf 7674584203072756809742) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88859811120685952419553314) (lf 109964249694280) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5302214667) (lf 1080976072432517166) (lf 5302214667) (lf 5302214667)) (node (lf 13429788191944845590572) (lf 118756383612936) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522869) (lf 140749837729828) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597587) (lf 3285391) (lf 1062968273274765392) (lf 1597587)) (node (lf 16308936883) (lf 1135043456478969976) (lf 16308936883) (lf 16308936883)) (node (lf 122610110881991) (lf 131953609670710) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104933028083) (lf 138003206406212) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1207006484530044932) (lf 94563637682220) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 2056383) (lf 1144006672785342504) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348688) (lf 131955757334592) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956283625) (lf 1044936277747367944) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 963870385950048390) (lf 100066497560630) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 127007083520135) (lf 9371909854331165917228) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577847527) (lf 131955757334606) (lf 16577847527) (lf 16577847527)) (node (lf 3219847) (lf 7674521155976508391444) (lf 3219847) (lf 3219847))) (node (node (lf 128105521160357) (lf 112163273048140) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871749) (lf 9150548926545760272430) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 138003205947404) (lf 130307497500845) (lf 130307497500845)) (node (lf 3178821) (lf 107764488110118) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 1153052362060709992) (lf 10000375941)) (node (lf 101716973625493) (lf 783718699776720936) (lf 101716973625493) (lf 101716973625493)) (node (lf 136354006221000) (lf 131953609785398) (lf 136354006221000) (lf 136354006221000)) (node (lf 69827109511271) (lf 140754334302278) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 5301723147) (lf 810743593928343587) (lf 5301723147) (lf 5301723147)) (node (lf 16980091053) (lf 7896017206044386557996) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 1080976074177347656) (lf 1876163) (lf 1876163)) (node (lf 2056315) (lf 1071975467697684488) (lf 2056315) (lf 2056315))) (node (node (lf 157236471185422) (lf 1144021519950659638) (lf 157236471185422) (lf 157236471185422)) (node (lf 57729259970569) (lf 810743596881182766) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915977) (lf 136347495694420) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195149) (lf 1153051256911921172) (lf 3195149) (lf 3195149))) (node (node (lf 8633859947400709554314) (lf 136350381572174) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 61028197556295) (lf 819754094670823476) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192090799) (lf 1130534357884059662) (lf 132507192090799) (lf 132507192090799)) (node (lf 3490125) (lf 140750643200068) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4764917767) (lf 117660831105059) (lf 4764917767) (lf 4764917767)) (node (lf 11437512784544503578646) (lf 1116985074618204200) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056413) (lf 1144014369366736950) (lf 2056413) (lf 2056413)) (node (lf 140204444672183) (lf 1130537662458789992) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1712269) (lf 95668451147822) (lf 1712269) (lf 1712269)) (node (lf 139650796011694) (lf 94563235004460) (lf 139650796011694) (lf 139650796011694)) (node (lf 7047258149) (lf 9298276015816687157320) (lf 7047258149) (lf 7047258149)) (node (lf 9445872513900345131228) (lf 118759604977676) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88255274414894044026257412) (lf 13087014976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455598217) (lf 95662746632238) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 136355548954720) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 9002947939163911618582) (lf 3162407) (lf 3162407))) (node (node (lf 8707709974640019669132) (lf 138551552344148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178579145) (lf 918833285667848244) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074449) (lf 138001058545686) (lf 132507192074449) (lf 132507192074449)) (node (lf 3539287) (lf 1099005864776204392) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 972891882009526342) (lf 1106053)) (node (lf 3154485289) (lf 139648916504672) (lf 3154485289) (lf 3154485289)) (node (lf 12544200348022960848916) (lf 9371909858729212428340) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007157) (lf 138001864130628) (lf 2007157) (lf 2007157))) (node (node (lf 9814001136676590682123) (lf 783720904101576748) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 516157) (lf 1134999473396236328) (lf 516157) (lf 516157)) (node (lf 6510338127) (lf 6443089984) (lf 6510338127) (lf 6510338127)) (node (lf 206716307161192) (lf 972859992011096072) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 188423) (lf 98966986031156) (lf 188423) (lf 188423)) (node (lf 112713432342661) (lf 131952938696748) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986815079) (lf 1117024662674407500) (lf 7986815079) (lf 7986815079)) (node (lf 141304359002353) (lf 118759604994062) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1384489) (lf 1117002669690388552) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 963865983540903982) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 1130534357481406472) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506487) (lf 8560226089090658467876) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1409359877) (lf 3309941) (lf 9076861048134287851600) (lf 1409359877)) (node (lf 8929043885775664726162) (lf 1144052852273938499) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415255) (lf 900819987475267638) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104933028021) (lf 1130537660042870852) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1155205) (lf 963877534184423468) (lf 1155205) (lf 1155205)) (node (lf 1126004373065187498) (lf 6641611587432091074604) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 193520556802128) (lf 16106913856) (lf 193520556802128) (lf 193520556802128)) (node (lf 136905641238713) (lf 7674728314962298044424) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 153933104447496) (lf 100066497658934) (lf 153933104447496) (lf 153933104447496)) (node (lf 1035937878814244998) (lf 1144008871808598060) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908841) (lf 16106913870) (lf 1908841) (lf 1908841)) (node (lf 3326211) (lf 1098959680723795988) (lf 3326211) (lf 3326211))) (node (node (lf 127555698237604) (lf 1135019269370642508) (lf 127555698237604) (lf 127555698237604)) (node (lf 130306960629957) (lf 1116988373153349678) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855504637150434525356) (lf 1130537656284774412) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3342661) (lf 140750776483878) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 1153055660864077932) (lf 13221666949)) (node (lf 134702322458773) (lf 9371729708147047514152) (lf 134702322458773) (lf 134702322458773)) (node (lf 136354006221000) (lf 100062001266742) (lf 136354006221000) (lf 136354006221000)) (node (lf 66528440148023) (lf 1130534362313244752) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 9961593105863866925062) (lf 95661806960675) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362592303) (lf 9371756731943835041836) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 1144024264971239496) (lf 1892547) (lf 1892547)) (node (lf 2072827) (lf 8707908112678497615880) (lf 2072827) (lf 2072827))) (node (node (lf 303139) (lf 112161125400640) (lf 303139) (lf 303139)) (node (lf 114912455614661) (lf 9371756733043346669614) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789388489) (lf 138554572243028) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375385) (lf 972867689532129302) (lf 3375385) (lf 3375385))) (node (node (lf 4094009381) (lf 139651063988302) (lf 4094009381) (lf 4094009381)) (node (lf 61028197523471) (lf 98961281515572) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773485231) (lf 138001058529300) (lf 140203773485231) (lf 140203773485231)) (node (lf 3211601) (lf 1098987173078532166) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355786375) (lf 92369916002344) (lf 13355786375) (lf 13355786375)) (node (lf 135801968418967) (lf 900812290088566824) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728715) (lf 9372080996614564446262) (lf 1728715) (lf 1728715)) (node (lf 140204310421719) (lf 1130537662727225452) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 3422724115) (lf 131953073610798) (lf 3422724115) (lf 3422724115)) (node (lf 581699) (lf 131952938582060) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 131955086180428) (lf 7852564549) (lf 7852564549)) (node (lf 9335178535360133824700) (lf 972891878117212172) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 99517145063557) (lf 16107724864) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107668971721) (lf 131953072799790) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906726059) (lf 1144050653250650208) (lf 15906726059) (lf 15906726059)) (node (lf 3326247) (lf 1153049058022850582) (lf 3326247) (lf 3326247))) (node (node (lf 3154468879) (lf 117654187327555) (lf 3154468879) (lf 3154468879)) (node (lf 131955422757064) (lf 9150503893848021368884) (lf 131955422757064) (lf 131955422757064)) (node (lf 141303419347153) (lf 138003206029334) (lf 141303419347153) (lf 141303419347153)) (node (lf 3473755) (lf 140753998643318) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 1071975471858434118) (lf 1597573)) (node (lf 167128854790184) (lf 136355549569144) (lf 167128854790184) (lf 167128854790184)) (node (lf 1761367) (lf 1144013269855109172) (lf 1761367) (lf 1761367)) (node (lf 68727597867093) (lf 138004280049768) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 11476787339) (lf 94568939257900) (lf 11476787339) (lf 11476787339)) (node (lf 1007679) (lf 1134999473396285480) (lf 1007679) (lf 1007679)) (node (lf 8523604055) (lf 139646433083456) (lf 8523604055) (lf 8523604055)) (node (lf 136905775554777) (lf 1153011673687425032) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5838921751) (lf 1116991674574110772) (lf 5838921751) (lf 5838921751)) (node (lf 1026930679425286276) (lf 94564443127852) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 9372062994310682837068) (lf 7449927751) (lf 7449927751)) (node (lf 1157564759124410608) (lf 972891878251429902) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 2751782921) (lf 1144024269602144328) (lf 2751782921) (lf 2751782921)) (node (lf 59928820162629) (lf 1144009971320078382) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091621) (lf 1130481581190922252) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506491) (lf 9076734923155465437220) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483134469) (lf 3342711) (lf 1099005866923688040) (lf 2483134469)) (node (lf 11363716799950764785684) (lf 7527046293573482151976) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 122609976533143) (lf 918834385984782390) (lf 122609976533143) (lf 122609976533143)) (node (lf 9298276040563618513076) (lf 936857582399258694) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1679501) (lf 131952938418211) (lf 1679501) (lf 1679501)) (node (lf 8389140541) (lf 783720898397323308) (lf 8389140541) (lf 8389140541)) (node (lf 827427) (lf 136355548954688) (lf 827427) (lf 827427)) (node (lf 141303956054201) (lf 7674737322161552801800) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1220749) (lf 131953610481718) (lf 1220749) (lf 1220749)) (node (lf 44535120453701) (lf 9372062976718496792620) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196222757368004648) (lf 138554572243022) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3547567) (lf 1044936278552674324) (lf 3547567) (lf 3547567))) (node (node (lf 1400875) (lf 5637783619) (lf 1400875) (lf 1400875)) (node (lf 8707800064226900869260) (lf 1135039059170656302) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438324271) (lf 137998239055886) (lf 69826438324271) (lf 69826438324271)) (node (lf 3293511) (lf 17181638694) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1006706695) (lf 3408255) (lf 1006706695) (lf 1006706695)) (node (lf 9002839869819446395028) (lf 1080962877890134056) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761931) (lf 1144014369366638646) (lf 761931) (lf 761931)) (node (lf 69826975162423) (lf 138004280311912) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 9597722761) (lf 900827139535339566) (lf 9597722761) (lf 9597722761)) (node (lf 516151) (lf 819749695819005996) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 963880277863219272) (lf 1925283) (lf 1925283)) (node (lf 2072701) (lf 1153052355618258952) (lf 2072701) (lf 2072701))) (node (node (lf 1351843) (lf 13086867520) (lf 1351843) (lf 1351843)) (node (lf 119311039013063) (lf 819750795330633774) (lf 119311039013063) (lf 119311039013063)) (node (lf 132506789159081) (lf 1144052852273938516) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408159) (lf 936849887629803542) (lf 3408159) (lf 3408159))) (node (node (lf 130303739125925) (lf 6443139139) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644899552838074382) (lf 131953475452980) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1080995317913796782) (lf 138003206012948) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3391829) (lf 1098992670636671056) (lf 3391829) (lf 3391829)))) (node (node (node (lf 891795199122014343) (lf 107213658636328) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 1107986675685277846) (lf 9150485872852442087464) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1810525) (lf 131954817695808) (lf 1810525) (lf 1810525)) (node (lf 140204310323383) (lf 1130537662861443182) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12013707411) (lf 1135002771930857507) (lf 12013707411) (lf 12013707411)) (node (lf 1630403) (lf 7527172396562072010796) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 112156629172300) (lf 16443580645) (lf 16443580645)) (node (lf 14093884496544902398014) (lf 140751985016844) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 125906229436549) (lf 138549404860480) (lf 125906229436549) (lf 125906229436549)) (node (lf 8560262142083443769540) (lf 7527172397661583638574) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 1130481580922486792) (lf 1941613) (lf 1941613)) (node (lf 3211569) (lf 936838887815561252) (lf 3211569) (lf 3211569))) (node (node (lf 25841409253391) (lf 1135024762163740739) (lf 25841409253391) (lf 25841409253391)) (node (lf 7718232147) (lf 98962489589812) (lf 7718232147) (lf 7718232147)) (node (lf 1153054011731837136) (lf 1130538756467507222) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3375457) (lf 8707755023276515573828) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204363) (lf 3309933) (lf 9076861042636729712710) (lf 1204363)) (node (lf 3691421747) (lf 138554572824700) (lf 3691421747) (lf 3691421747)) (node (lf 12617996332616565440534) (lf 100060793143350) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727329169461) (lf 138005219573878) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 42334217674757) (lf 918841537910636588) (lf 42334217674757) (lf 42334217674757)) (node (lf 1548459) (lf 9298122875837170237480) (lf 1548459) (lf 1548459)) (node (lf 1040479) (lf 136347495596096) (lf 1040479) (lf 1040479)) (node (lf 141303956299961) (lf 140746615472136) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 118209782145159) (lf 100060054945846) (lf 118209782145159) (lf 118209782145159)) (node (lf 98531217785703672605851654) (lf 963864884700430380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 16106815566) (lf 6912794663) (lf 6912794663)) (node (lf 141304157634800) (lf 1153049057485979662) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 7046766629) (lf 963882476215304259) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947140) (lf 1135002771931168814) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091565) (lf 138001058463756) (lf 139104396091565) (lf 139104396091565)) (node (lf 3440961) (lf 1108004266595762212) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9463472261) (lf 3539321) (lf 140753462034542) (lf 9463472261)) (node (lf 99517816152213) (lf 1080958479843557416) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 9371864823832450269238) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135043461982748852) (lf 1130533262130511942) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 112711552835717) (lf 1116999921515298860) (lf 112711552835717) (lf 112711552835717)) (node (lf 12685058221) (lf 9297942734051098345516) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 1144050653250650176) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445854497302812229816) (lf 8560226073697495678984) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1810621) (lf 1116992774085738550) (lf 1810621) (lf 1810621)) (node (lf 44535120453641) (lf 7527082325669036064814) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196222757233557544) (lf 131955757334612) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3293449) (lf 1153035863748902932) (lf 3293449) (lf 3293449))) (node (node (lf 11611234443) (lf 10939531342) (lf 11611234443) (lf 11611234443)) (node (lf 44535523139655) (lf 9372080992216517935150) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826438094895) (lf 1130517865209397262) (lf 69826438094895) (lf 69826438094895)) (node (lf 3375437) (lf 891820490707484740) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1543626759) (lf 3539327) (lf 1543626759) (lf 1543626759)) (node (lf 30239992635415) (lf 900812289283194920) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696389844770111562) (lf 9371909859828724056118) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 136905775538391) (lf 138005219836022) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14026924169) (lf 95663149309998) (lf 14026924169) (lf 14026924169)) (node (lf 1040447) (lf 9150404810258172526636) (lf 1040447) (lf 1040447)) (node (lf 1876069) (lf 1135017065582428232) (lf 1876069) (lf 1876069)) (node (lf 14020088513050138345532) (lf 9002686724887965515788) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 29140078370853) (lf 117653516083264) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125705) (lf 9150404811357684154414) (lf 119310502125705) (lf 119310502125705)) (node (lf 8855486620552901755048) (lf 1144031961552781398) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522847) (lf 1098979474215436310) (lf 3522847) (lf 3522847))) (node (node (lf 846771849111306380) (lf 136350381572180) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412361) (lf 900818886755680308) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192107241) (lf 1130537656821645332) (lf 132507192107241) (lf 132507192107241)) (node (lf 3539285) (lf 130856380727406) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11342520455) (lf 107213658783784) (lf 11342520455) (lf 11342520455)) (node (lf 136901614297269) (lf 918826689403387944) (lf 136901614297269) (lf 136901614297269)) (node (lf 6241820749) (lf 963882476215304256) (lf 6241820749) (lf 6241820749)) (node (lf 9372063017957968363702) (lf 140754334679156) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1220629) (lf 1144009973803499566) (lf 1220629) (lf 1220629)) (node (lf 46734412161093) (lf 7896125292435443646508) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 1144026463994544204) (lf 15906676933) (lf 15906676933)) (node (lf 141304358887647) (lf 675618011981463566) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8412526037914533249156) (lf 139646432993344) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560262142083443769480) (lf 9298059828740921819182) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792429645) (lf 138001058430984) (lf 68726792429645) (lf 68726792429645)) (node (lf 3375413) (lf 936849888569327652) (lf 3375413) (lf 3375413))) (node (node (lf 131403384971407) (lf 16106913859) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309182611) (lf 98962489638964) (lf 16309182611) (lf 16309182611)) (node (lf 7986913395) (lf 138002668584998) (lf 7986913395) (lf 7986913395)) (node (lf 3490145) (lf 8707800059272789360708) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 90119) (lf 3260771) (lf 9076861041537218084932) (lf 90119)) (node (lf 1071961176664260750) (lf 138549404860512) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995510293) (lf 963869282746941492) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662515) (lf 138005084799014) (lf 16443662515) (lf 16443662515))) (node (node (lf 13490266249) (lf 1144006675268616232) (lf 13490266249) (lf 13490266249)) (node (lf 1116994424628740264) (lf 92364614516776) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 2072797) (lf 1144026463994478656) (lf 2072797) (lf 2072797)) (node (lf 2039929) (lf 7674485120582419595272) (lf 2039929) (lf 2039929))) (node (node (lf 98966046916740) (lf 918841538447507508) (lf 98966046916740) (lf 98966046916740)) (node (lf 97926681079912863791333380) (lf 9371864818334892130348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 1117004865827766348) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9445881521099197104318) (lf 118756785569806) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88859811084653856798556166) (lf 963880284506996808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772262603) (lf 9298077843139431333934) (lf 15772262603) (lf 15772262603)) (node (lf 13429720636300764741676) (lf 138003205914632) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3359031) (lf 7674728330355460833316) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 1098997070293794896) (lf 7158066364012550996100)) (node (lf 12282388627) (lf 1135043458626453624) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 1116992771199598646) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905641320629) (lf 1130531062973005892) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1155211) (lf 107213927120940) (lf 1155211) (lf 1155211)) (node (lf 1466539) (lf 1117024660258488360) (lf 1466539) (lf 1466539)) (node (lf 193520556818524) (lf 1117010363385823296) (lf 193520556818524) (lf 193520556818524)) (node (lf 141303956283609) (lf 1098979473275912200) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 117659959222406) (lf 107214598209590) (lf 117659959222406) (lf 117659959222406)) (node (lf 127008023044231) (lf 131952938844204) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911047) (lf 1117010363385823310) (lf 16040911047) (lf 16040911047)) (node (lf 3227907) (lf 828752501322055700) (lf 3227907) (lf 3227907))) (node (node (lf 128104447385737) (lf 131955086876748) (lf 128104447385737) (lf 128104447385737)) (node (lf 121510062301381) (lf 9298122879135705120814) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127393965) (lf 1130531059214909452) (lf 139104127393965) (lf 139104127393965)) (node (lf 3195205) (lf 127555697704998) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 1153056760107286632) (lf 11074117765)) (node (lf 134702591025317) (lf 7895990182247599030312) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564376776) (lf 1116992771199713334) (lf 14564376776) (lf 14564376776)) (node (lf 69827109511255) (lf 138003206504528) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 43433863536651) (lf 878300895061114926) (lf 43433863536651) (lf 43433863536651)) (node (lf 2072765) (lf 810742497369554988) (lf 2072765) (lf 2072765)) (node (lf 1876131) (lf 109957605867592) (lf 1876131) (lf 1876131)) (node (lf 1024123) (lf 1098997065461956616) (lf 1024123) (lf 1024123))) (node (node (lf 157236471513110) (lf 109955995140131) (lf 157236471513110) (lf 157236471513110)) (node (lf 57729796874249) (lf 1080962878292787246) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915945) (lf 138546787385428) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244301) (lf 1153055654958497812) (lf 3244301) (lf 3244301))) (node (node (lf 1417261) (lf 136352529055822) (lf 1417261) (lf 1417261)) (node (lf 43435743043599) (lf 1080963978207084596) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203907735783) (lf 1130538755930636302) (lf 140203907735783) (lf 140203907735783)) (node (lf 3359055) (lf 936857586492899398) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4765048839) (lf 16107724835) (lf 4765048839) (lf 4765048839)) (node (lf 101717107957911) (lf 1134999473396121640) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827027) (lf 1135039059707527222) (lf 1827027) (lf 1827027)) (node (lf 136905775440087) (lf 1130538761970434152) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1712265) (lf 95663954616366) (lf 1712265) (lf 1712265)) (node (lf 175926223028284) (lf 94563637657644) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852630117) (lf 9372062992111659581512) (lf 7852630117) (lf 7852630117)) (node (lf 9445872513900345131196) (lf 1062950676525318156) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 99517413531813) (lf 16106651683) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668906181) (lf 95663149285422) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 138554572243040) (lf 7449976939) (lf 7449976939)) (node (lf 3211559) (lf 1071975468637208598) (lf 3211559) (lf 3211559))) (node (node (lf 1062952877763625100) (lf 139648916504660) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027432137) (lf 7896125296833490157620) (lf 14027432137) (lf 14027432137)) (node (lf 141303419363537) (lf 1130511268676403222) (lf 141303419363537) (lf 141303419363537)) (node (lf 3359067) (lf 1108013064030961768) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 8560226107782356140102) (lf 1138821)) (node (lf 4362461229) (lf 139646433230915) (lf 4362461229) (lf 4362461229)) (node (lf 12544308438262509879316) (lf 131953475715124) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727597867123) (lf 138001998348358) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9597722763) (lf 810742501865848876) (lf 9597722763) (lf 9597722763)) (node (lf 499763) (lf 1144006672785195048) (lf 499763) (lf 499763)) (node (lf 8523620447) (lf 16106766400) (lf 8523620447) (lf 8523620447)) (node (lf 206716307144808) (lf 828752500516749320) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 450583) (lf 98962489499700) (lf 450583) (lf 450583)) (node (lf 1026932878649893058) (lf 1135001672419491884) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047274567) (lf 1135039061183922252) (lf 7047274567) (lf 7047274567)) (node (lf 141304358969585) (lf 1098979473678565390) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 2751782949) (lf 1135017070347386952) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 95663954706478) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104127639757) (lf 1130537656016338952) (lf 139104127639757) (lf 139104127639757)) (node (lf 3359035) (lf 8707800041680603316260) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483101701) (lf 3211639) (lf 1153051260938453072) (lf 2483101701)) (node (lf 1482805) (lf 1144052856904466556) (lf 1482805) (lf 1482805)) (node (lf 135804116164807) (lf 918834384776822838) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641205941) (lf 1130538759554515012) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11610988677) (lf 94568939520044) (lf 11610988677) (lf 11610988677)) (node (lf 1548349) (lf 6715398563727063498796) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 136347495694400) (lf 843877) (lf 843877)) (node (lf 136905641107641) (lf 972885280778911752) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 18790662164) (lf 100062001127478) (lf 18790662164) (lf 18790662164)) (node (lf 8486466154191170060422) (lf 1117024660526923820) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 136347495694414) (lf 66527500738633) (lf 66527500738633)) (node (lf 3416479) (lf 891813891221798932) (lf 3416479) (lf 3416479))) (node (node (lf 127554691563656) (lf 1144026466477916236) (lf 127554691563656) (lf 127554691563656)) (node (lf 130305886822541) (lf 1135002771931267118) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 1130538755796418572) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3162439) (lf 140751447654438) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 1153056760375722092) (lf 13221798021)) (node (lf 6936804533563976614036) (lf 7379508369780556333096) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16644776136) (lf 131953609834550) (lf 16644776136) (lf 16644776136)) (node (lf 69826975260759) (lf 1130537660848177232) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 11745222795) (lf 95668450885678) (lf 11745222795) (lf 11745222795)) (node (lf 532543) (lf 819749694476828716) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 109957605916744) (lf 1892515) (lf 1892515)) (node (lf 2089211) (lf 9003056017858387312648) (lf 2089211) (lf 2089211))) (node (node (lf 319523) (lf 112163272884288) (lf 319523) (lf 319523)) (node (lf 119310502125765) (lf 819750793988456494) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789388457) (lf 139654083887188) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424537) (lf 1071939182068547606) (lf 3424537) (lf 3424537))) (node (node (lf 3020201997) (lf 117653516222531) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644900102929465414) (lf 98961684168756) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773452463) (lf 1130511268542185492) (lf 140203773452463) (lf 140203773452463)) (node (lf 3244369) (lf 140750777417798) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10134610055) (lf 107213658521640) (lf 10134610055) (lf 10134610055)) (node (lf 855785096552530070) (lf 7896107275837910876200) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 2056403) (lf 918844280247222336) (lf 2056403) (lf 2056403)) (node (lf 140204310421687) (lf 1108015258960576620) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 5570207763) (lf 131954482987054) (lf 5570207763) (lf 5570207763)) (node (lf 614467) (lf 1116987273641459756) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 1135019264605536332) (lf 7852564517) (lf 7852564517)) (node (lf 2089087) (lf 8707800028486463782924) (lf 2089087) (lf 2089087))) (node (node (lf 125906229469349) (lf 136350381572160) (lf 125906229469349) (lf 125906229469349)) (node (lf 119311039013001) (lf 1116988373153087534) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040943819) (lf 1144052852273938528) (lf 16040943819) (lf 16040943819)) (node (lf 3326251) (lf 9003074039953478221846) (lf 3326251) (lf 3326251))) (node (node (lf 3154436111) (lf 117660831187030) (lf 3154436111) (lf 3154436111)) (node (lf 1728595) (lf 9298077846437966217268) (lf 1728595) (lf 1728595)) (node (lf 141303419314385) (lf 1130531059885998102) (lf 141303419314385) (lf 141303419314385)) (node (lf 3490139) (lf 7674737355146901635140) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 1098997069622706246) (lf 1204359)) (node (lf 167130062766120) (lf 138554572242979) (lf 167130062766120) (lf 167130062766120)) (node (lf 65426781003847) (lf 1135039059573309492) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867061) (lf 138004548485228) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624270987) (lf 107213926957100) (lf 13624270987) (lf 13624270987)) (node (lf 11585104751533025017898) (lf 1144006672785244200) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 778327) (lf 117653516222528) (lf 778327) (lf 778327)) (node (lf 136905775554745) (lf 101164196872200) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 47832446984211) (lf 1135006073083625524) (lf 47832446984211) (lf 47832446984211)) (node (lf 1026932878448541828) (lf 131952938745900) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927719) (lf 9372081008709192351820) (lf 7449927719) (lf 7449927719)) (node (lf 141304291885304) (lf 1071975468100337678) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 7046766631) (lf 112163272900684) (lf 7046766631) (lf 7046766631)) (node (lf 44535388872717) (lf 963865983540953134) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057823949) (lf 1130484879725854732) (lf 132507057823949) (lf 132507057823949)) (node (lf 3350935) (lf 1153035864822644772) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 140753059381352) (lf 4630618117)) (node (lf 11363716799950764670996) (lf 774711500119310376) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9076798002144061571270) (lf 1080976072969388086) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135043461982863540) (lf 1130517868967493702) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 13758734477) (lf 131952939393068) (lf 13758734477) (lf 13758734477)) (node (lf 4094074925) (lf 783720898799976492) (lf 4094074925) (lf 4094074925)) (node (lf 876647) (lf 138554572243008) (lf 876647) (lf 876647)) (node (lf 136904835801273) (lf 972886380290555912) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1810581) (lf 131953609695286) (lf 1810581) (lf 1810581)) (node (lf 57729259987013) (lf 9372080991117006307372) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282128667113555558440) (lf 139654083887182) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3178761) (lf 1098979474081218580) (lf 3178761) (lf 3178761))) (node (node (lf 3154485291) (lf 13086916686) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132620) (lf 1144046258425413678) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61030076637231) (lf 138001058480142) (lf 61030076637231) (lf 61030076637231)) (node (lf 3342663) (lf 140753058463782) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1543577607) (lf 3441023) (lf 1543577607) (lf 1543577607)) (node (lf 9002857884217955877012) (lf 819747495453573160) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778323) (lf 963870382258569270) (lf 778323) (lf 778323)) (node (lf 69826975031351) (lf 138004548747372) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1171597) (lf 918829986595848227) (lf 1171597) (lf 1171597)) (node (lf 8523341879) (lf 7896026213243641315372) (lf 8523341879) (lf 8523341879)) (node (lf 1990851) (lf 1080981571735568456) (lf 1990851) (lf 1990851)) (node (lf 14020088513050675347548) (lf 9002677717688710758412) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1400995) (lf 10939433024) (lf 1400995) (lf 1400995)) (node (lf 128107132035271) (lf 7896026214343152943150) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835670185) (lf 131955757416534) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440927) (lf 118759605059606) (lf 3440927) (lf 3440927))) (node (node (lf 130303739125901) (lf 13087014996) (lf 130303739125901) (lf 130303739125901)) (node (lf 1712209) (lf 1116991671687970868) (lf 1712209) (lf 1712209)) (node (lf 1144046262788374702) (lf 1130531059751780372) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3424597) (lf 140751448506448) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 107213658685480) (lf 1122313) (lf 1122313)) (node (lf 1107989974287310998) (lf 9298059825442386935848) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 6510321749) (lf 1144024264971190336) (lf 6510321749) (lf 6510321749)) (node (lf 140204310192311) (lf 1130538762373087342) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12013723795) (lf 1135002774548742190) (lf 12013723795) (lf 12013723795)) (node (lf 1663171) (lf 900814488709169196) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 131955086229580) (lf 15638241477) (lf 15638241477)) (node (lf 14093884496544365527102) (lf 9076861010750892507148) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6641602578041397330052) (lf 138546787147840) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7969930299079227113608) (lf 900815588220796974) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792478797) (lf 1130484879457419272) (lf 68726792478797) (lf 68726792478797)) (node (lf 3244337) (lf 118758261964836) (lf 3244337) (lf 3244337))) (node (node (lf 34637770711055) (lf 1135024766928781398) (lf 34637770711055) (lf 34637770711055)) (node (lf 102158438002440724053245970) (lf 131953475567668) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731804368) (lf 16845832230) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3408225) (lf 1153030369411907652) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335435) (lf 3162479) (lf 1153052359779008582) (lf 1335435)) (node (lf 92487031301390908245950482) (lf 139654083887139) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248672278) (lf 100061195796534) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 112434676557187077582389332) (lf 17181925560) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1206988890263601156) (lf 94568939372588) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 2056381) (lf 9371909852132142661672) (lf 2056381) (lf 2056381)) (node (lf 17114587351) (lf 138546787287104) (lf 17114587351) (lf 17114587351)) (node (lf 136905775456473) (lf 882806691161735176) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 100065692762246) (lf 107214598045750) (lf 100065692762246) (lf 100065692762246)) (node (lf 98531217821732469624815622) (lf 1080981569856520236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 138546787287118) (lf 16040927463) (lf 16040927463)) (node (lf 3162371) (lf 9076861011850404134926) (lf 3162371) (lf 3162371))) (node (node (lf 57727112224777) (lf 963882483530252364) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344237589254090412032012) (lf 1144009971320127534) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057627309) (lf 1130511268005314572) (lf 132507057627309) (lf 132507057627309)) (node (lf 3506497) (lf 140751985213476) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 140753864687732) (lf 10000343173)) (node (lf 134702322573461) (lf 6715398561528040243240) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061472918) (lf 100061195911222) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 1130534361642156102) (lf 2023543) (lf 2023543))) (node (node (lf 13758734477) (lf 1135001675037114412) (lf 13758734477) (lf 13758734477)) (node (lf 1548469) (lf 9371729710346070769708) (lf 1548469) (lf 1548469)) (node (lf 1892581) (lf 1144052852273938496) (lf 1892581) (lf 1892581)) (node (lf 9187586568371679461560) (lf 8707800026287440527368) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14832279693) (lf 1135007169977434147) (lf 14832279693) (lf 14832279693)) (node (lf 57729259986953) (lf 810743595673223214) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803303) (lf 1135024762163740756) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326217) (lf 1098997066267262996) (lf 3326217) (lf 3326217))) (node (node (lf 15772000427) (lf 6443089987) (lf 15772000427) (lf 15772000427)) (node (lf 61028331806791) (lf 819754092523339828) (lf 61028331806791) (lf 61028331806791)) (node (lf 13503584176538450182190) (lf 138003205963790) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3391821) (lf 936856486981271620) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617368583) (lf 107213658325027) (lf 2617368583) (lf 2617368583)) (node (lf 34638307581975) (lf 918826688061112360) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827037) (lf 131953609932854) (lf 1827037) (lf 1827037)) (node (lf 136905775538359) (lf 17181925592) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1712271) (lf 107214061338670) (lf 1712271) (lf 1712271)) (node (lf 12819292335) (lf 9297978762848117375020) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1144024264971386952) (lf 7315726437) (lf 7315726437)) (node (lf 114852565098911132447113276) (lf 828752500785184780) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88253503491431971867082756) (lf 117660831105088) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128106595147913) (lf 9297978763947629002798) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150634525732254580904) (lf 1135039061855010902) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178789) (lf 140749837615126) (lf 3178789) (lf 3178789))) (node (node (lf 1062952877763674276) (lf 136352529055828) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395977) (lf 900818887963639860) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363565) (lf 1130538756333289492) (lf 141303419363565) (lf 141303419363565)) (node (lf 3359063) (lf 134154915610740) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13490004103) (lf 131952670957608) (lf 13490004103) (lf 13490004103)) (node (lf 136901614297257) (lf 1080976072029863976) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389369941) (lf 112156629106752) (lf 8389369941) (lf 8389369941)) (node (lf 9372063017957968232630) (lf 140754334695542) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 3556941843) (lf 1144021519413788718) (lf 3556941843) (lf 3556941843)) (node (lf 55531042086981) (lf 918828888426643500) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676901) (lf 1080981572004003916) (lf 15906676901) (lf 15906676901)) (node (lf 140204310388959) (lf 7674521152677973508110) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8412526040113556504708) (lf 139651063988288) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8560262142083443753096) (lf 918829986730311726) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 59930162339885) (lf 1130511267736879112) (lf 59930162339885) (lf 59930162339885)) (node (lf 3391797) (lf 118759605174308) (lf 3391797) (lf 3391797))) (node (node (lf 131404458745999) (lf 16107724896) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327135158341) (lf 131953475616820) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 16846094374) (lf 7852679251) (lf 7852679251)) (node (lf 3514795) (lf 1153035866970128452) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p33943 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18e2340c4f70d0115967c691850ac9463e8c7873d0fe61dac0c3919103d2148c0f891971f21466e2b585aca33307c42e0517785d600c41844565a2ee3e347ba917b0ac946462ee9190a32f15ac2ea45659f1215942fdd17d1f15159628e814f00b60bb403d910f0e721cfc39e88410f2e1fcc40287b70ed60c7c8c1818703d217ec7ca8653097a15942db8f91232b177428f85d48bf714740a7818703d20bb42fd5193882a096c092517ba31a3df2340c2f322f517ee290868109a217ec25e85b71f2217742ea51779f1a45dc8c2d1851f1546460f88f90a31f0bd403d802900623e1c1a884f7062946363598f96a317070c156518986a20cb288ed11d0f4d461e0a7851b04c206228c2c52305ea0d6c19651779f1e3e347c491771f1545ee026917aa307053c28e8188a207440c7c85177a2ee3dd22dfc5670b7d45de02d917d00f61cf43f9876b0e7e1e5c3db82ed029e14748bb8f9522b206247a5825b0a3a0bb439f87970f6e0c7c8c0c415024545de28e814f00b61a7c8bf873d22ee1fcc12d876b031145fe03d917d805200c47c382f309ee45ee1b38314a2ef148428e814f0e7a45dc3f9876b030e07c47c885e31f2d45e60f781868d030bb40a7851d03120c7c12d84150d0145de28e814f05da1ce439f873d10821e5c3f988050f6e1dac18f8187082a07a434084d10bf6175425e85671f2145d6343842d089945ce08a831ea2e31f7c3d8516f8fe61daa8b6c6b51f2d45ae26885da8847109c2118472a2d343ec406516783e2061a8b2c4d10c65440e37d8f96887f19f42e684da86a70bd41a99102887b10f4233843ea2c7180c28084daa2c31404882480385e6200a8afc26122954576199834f0a72138c7c3515b805e00ac77051598a32106c18f51578fe61cf2197c06b011109de294806d065d09d613a82a104ed455602e808b0015452e0a7914aa2a71da43a5c8310e954546215832ea29f0044006811ea29b0034090514b8a22018c0c4432985ea0ca212cc0710659095612c829b04a94526364848f05ba1bd48a3d051028d45162148328a2870d8c27b855895972b2c5ec82bb15812b2e15a82b105662b2a093c46508be0b843824123824e005c09151418cca432231ec155008e05da31bc63d098618da89fc6170c32327a89ec50f0a7144ee282817ea2730b7c137513781e6048289ac797102944ce0798106a26303cc04780268d071b3c36687168cff19fc26586828f1720ec3c5512f8a4a1bec33e512d84d610e2415c841105544ae0ab81bd004d443e02d910ea253006426d51278a3a4496176831ca2470bb4033831ea2430884156511f8bb21cda886c33d221944764208738a23720443bbc8310eed446629b9117830e44562ec880ca22720fc3b9510da202443403d5111a1f61f2a887c2ed063a01ec3d7910d907e1cda885c34706763602884c40b220f21243ebc83b0fad441617983692207010c18a460989b61b443048472a2030bb40a787650f5e0624326831e908b0d9c2ac472f908a1cbc3fb84a690730b3417347318e6220e287fc47b0dad43f61758306a1f720fc3d74161829a058236cc6c70db143e6220844aa1ef1b1c15c86d8a1eb0bac2718341060d43ce3a38762a1e30e0c23c839ea1df1b3c24f86770e0943b616a810f028d43ae16c80cb029143a615d85810db9439e3fe87ff0f3d439623b84a2a1c7107c870d0890ead1bae24186eaa1bf1b3437486eb0c0613ec26d50dd82aa01042818247034605f286dc04d06211c9600587250e4543662b7838aa1af1b3c32d870508ce182a86ac4a90dee434e42887f48e9f20ec3a750d185c61c22867c4f7061d4336285853aa19713940b050ab85ea42aa864c2e10e05431e11482aca18b088413850c3809a041a860c01d024142fe41f880ca17b03cc09247098d9e1c22857c2f5215d42ee1798155009e009a85cc351215920b60dd81dc903f20fc40f472b8e5620b285bcdc508e542d6282804f062542ce3f987aa8ec321043b050b1845e0a12857c42b06aa0caa856c523214942ae2158355065d42a607a82aca117012c12681068ea7422c3a950a785ea0caa852c2f50659428e248849b1615426e84d8752a14316c4103509f8e661d6236bc6c70dad03de07b811ea13b03cc08f509b90a61fd284cc1bb040d0cc617a8330a12f42342545095837616740f150938e1a32c2848c7a90e8f20c43a347c790a61f1a40dc83110351e1630186328e6b1cd43c2508f8d9a1baa3efc8410f4d1f2642987de8e671ccc3e4508da0b21fda845c85310851f8e3ff87e2a1131cc43f050878fc61ffc3c6508589060ee2381c6cf0e05420e3d38841101d420630b82b90db51e063c0883b109141fe0dd82028ac714842ac45618ac212fc2b1507d899613442e8507b897e13042e85079813615d483750778a4a19f283ac851108541ce13c82a7041541c60ab8159055941be0dd81e2a0db1b3416285a70dd941ae82e82e6a0d3059c15e81dca0cf1e6c3bfc8470efd419617b82f908e5418e1f8841ea0c3088482fc1bb057a0ab282ed0590f35200e28083148bb320fc3b245d78bae13242ec47a18e6a1e82390c721100612f23b8c8290ee1416e0798026a0b3211c42250578f3241564298752a0a70524828c85b0eb71ffc3ad485190a62142256c2bd03bd12ae24882cf028d114625684510955) (ReplayFast.packedGroup 6 0x10a413b431588960d6c7c48315100a3e4419983371f163e1c8b08f930d1245d27c8cf8b062a445c1ad8f890a1e3e447ca8f75032e440441f880d0a6d3e4688b8f7d100a0c54343835b1f12143c216826b1eea19fc0cb87a72205201618a8687100a0ccc2278f8a900b3d2c7ba8805222e3e2a402cf8906b6065c28782ed222a1e5c3b69183022a0c7c3da87f3102646fa3b2c50f234a42fc89e43159f163df48b683150eca3ca23d7c4fd10091d963d7833308960d6c7c483371f0e010c7ba8197029e143c07080db1dc23c1404581ef030e1d9c42091ae806700cc8aa43159eea0d6c0cb844b1f121ebc19b8f8700860bcc1999117029e143c29683150622131c25f84c109fa46047a58535101a20fc3b2915f030e3e540f481f1225e3e442fc85d48f5f112c88b8f75029e0d6c7c4850f032e44f4406883f0eca061c0f7919c8313053c28782ed227a203441f87650f5e45cc0c4506185be41828d7c03305e61d148d78310a38708bc083512f86b6452c12d912ea37f0d6c28791b0a36f1e5c3b651b1832e14da8d2c14f05da1d943d7818923260c7a8c0c03f00d645f60798027016a12141c483b6a22f112c1ad84dd09c645f2866c197029e43340f89116a25f053c0c381e903e23e4429286fb22d644ba88cc0db08953a462928e90a22b0d6c28788150a6d1e9e0a781f122311cf688a8536880f010c1b4832e863b096c8c04309893e4342183c03905da1d9c3b688410f2e1e9c3db830706120c7c18e84070802124c1c1845d0e7a107a8b4d1690a6d464635a844ca28b14a48a2518d8816459e3fb87d5908e1f528aec2eb0611456e0a781889d231bec33d444b9f16112c8b68f7c8fc3053c8b3444b9f1646c48e18f8b1d22112c79487e1085646323f0ce911f16471c8e1844b1e523df48e8802d06b606840958f4b089a46447ca807b0e7e1e5c40a915a8e7b1f8441d87ea8897470c7c591c71d220d6c0d08f7d089610a42158f951e96143402b873d14ea46fc8ae473d86b61a248d2444b9f163df48e18e9106b6068439e8f4b00e603cc092825b04d63dd47ca814f0a2201640c4876d0f2e20548ad844aa30b1a247c9515b86b606848db473d86b6068402b8f750e7a132c25f85290a4e46147ca8f911f261a248af911521991cf61ad81a122b61cf403d51bfa37e0d3c7c3473d86b6144439e87f30ed6473c8e651d180b23dd28e7c0710661472e27191c98a1614da8e1cf8b1d220d6c0d08f89067e472c7be86a30d5e3e547c991c910261fcc39e91c300b60bb43518f9506b60cfc0d086af1f264724406883f0f5e45647a5850f063e10543b280f3237e3e1c026810704fa04947ba806f239b45e478251cb9d223e2402d835b067e143c17691c703423dd47be8449082a0c7c3da87f30ed646ac8c151c989c21a2489e51c3a3863ca28e3c35b238b14b40d751c380b60d6c19f81a1238300b403d5175a2ea3e528dfc03106b646f60d0881323771fcc39e807aa2b704d48ad51b9a10644f28dbc35b069e3e1c27183330a1a14da89ac73f226a14da8bdd1350e7d10be219842ea2a31db425e8797101543560399150865b0bd4199832c904720cc41288229f1b123c86a4819908220621adcf8d22f60d6a8dac4ed0812188a1adc35b1f151d2641f8748904320c441051b383a613a41cd918e86b70d6c8d8c333089d46be1c680a0a35b444c10a51a9829e460c0c3825b03d2047c8d0c01d01a546360958f4a842f053c10b517f807e02223c7c1c1040117ee07091a91dc2031401b81d30736028a1afc8530f1e0a5a1adcf8d06be17ec0388f0500da3a447ba805300363e2c1ad8523032a45fc39e87f30ed645e428d91451f2917ee1af8f8d1f123df42fd918d1f163dd40348f0503de014c28e814f03520dcc8d0818b2357096c144517da20a3e1a2fdcf8d06be3e247ba851d1d2245f40378f0500a606548bc8765107e1cdc2fd807aa2f3053c0ca9178a2fb3a447a58f8b22fa3e247ba8053032a01ec28e82ed0e7e1cf43cb87f30f6e1dac18f811523051596301867a896714541e6912486bf12cc7488f8d0aca0bd4291835f065946a60a780e101b63b84782808b03de017c0c591a7a2a60332396c66b04e915967c6917b1f1212cc7488f8d1efa469c3968f4b1f163dd40d480890a3a019c0a7914f01b6096c78281ef0aca062a396c72d234f0dcc7c551a59f260924145472d83520224014803f007a3ca477080eb01b63c147ba851d00ce053c17681ef22aa1cb439487970fe61edc3b5831f0232062a8d1c2f30629468628e80670ac91d2e066874b0f65467e1538200a33b036c7824217830e085c889d1130ec920161798049100946461358288a31f159c2c351518a460bd41ad9150a3130bb41309159230645be8b787b4900b0ebc189442f885e11ca2b2c2ed100a1db2259cf8d0aca46448bd84b2896b196c26d44b3896a12bc259918f23111c563708714a31f3dd402c918ea31312d42578f8900b6462428f8f751f223e2c8be807b0e7a1fcc3b59166a3133e247c5805b096645f403d8f75096a12bc39e87f30ed6061c0f481f11f2217748cb44b39f1e13a47c382f30966148c8c444b39f123e3c2748f87096612bc7c5805b22fa0d9c03d873f100b1e5c3db831f082a112a2b2d1910ac91eae420880509791cae39587aaa32306547ba51858492)) (q (ReplayFast.packedGroup 6 0x3b4c0958feb048a3d0a3f8c4071da606547dc475f82563d0a203c0e11052021c414818d1fd63ee42038f7100c606a4821851103463e8c77b8035039e1fc43af85d921b63c7c034818703e241243b0880f23a6201480e8a3501ba40b251ac33b0a6d20a68d28ef7207220a47ba8a3501120ccc1ae836906e6407480390430a1e41b251ac8291dee010c02090071f4607840e78a349eeb014c0368069203a3ee47be8f1e90533bdc81c8feb1eea010c1b4808900a601b4034901d1f723c7c1e081970116410c41486b723553dd677b84071ee2401c1758037072e3dd406d8f1f011601748c4806d203a3ee419a83c1222946262038f711dee45fc0448f43008203ac7d1814d039e1c7c3a180a29eeb40e41b991d92085101e77b90391eea101c803918906660d741b78373203a40b4821850f20da47660cb8fb8a3133bdc81c8f75080e401c19780411f4607848c481cf234a28d61eb8397076a28d27bacfeb207206340d181a91f46410c7dc84e5039e14448ea875f0ec61d842ec8777101e3e3c78f80dd205a14dc10a8333067607c480e904908563dd28b4d1692249475e87e90830a6d475601a81cf02c1474e81c84e309c2401c8b0904aa3a31f5c3ca51cd8a0605f28e3c22105be09ca88dc215223614ea8e1c4bf214946fe0208088a3730af483751af816e0ed28d3c4f902f50f8e1e083e2a34b039c816519d80ce14743f05189831e3ee28c2c04103c1460e282817ca3030a8c0f1400b813e1d1c00551798a0a05ea8bac01d020d45ce01d91c302c50eee2888199030d0ed61da8463077520c628e806703e20efc41851718b3e17ca8b7c4e32372214a836d06d10a545b631284da83af1d14050409183ae15b40485163806e0e5c8405159894e45563bc87f6a1030f843e687cb0fbe43ec840474b80c212cc0f9874aa2a7070c26d513d901e14ca89dc1f30b8144be2b8809181220712893d0830a6520fe292883ea233042c3925117871a0c5a848c4e9011600dc0e980a3212243f288ac1ef00be022c1cb80cd0e921f2c1f05111872a43d2886c2e10559440e26f8532a20301ac89b50f18a4e0cc2420c05f108143be88883e090a700dc42950eb89da4572874c11114dd436e0f78186905314740f78828a1b307bc4194b8d971a04645a950cf9f02065c7b950cd8812330a865d171063d14f6406853b8a7a12bc29d50bf901a14ca85ac06d214d42be1c48098a0e70b7c83950ab854e09e2840d0fd095e4492836d0831f153e5e3cc82e69f2b3e2c2718039101e1f7c8ae4f938a1e44927c7c05f03de14440c34f8b89c614da7c4c6890a690f8e287912522220f8a7c3d16f1e953df61e081ef011614744194853872e43d2418c8311e09211e16f8270908b029c01348419efa14740f78830907f41f433d483b84b61a12419c0cd22a6061a418c7b7236e061a414d1a70315209612d8122902f146c886443f8a4a10fa3d3c5110f4d202e28890cc862b0bcc18a480980b245e2403c2f322c51ffe03391888ffb0bb48ac47f38d123f623f8c14d21951fbe36390e88fdb0f6c87847eb89ee211236fc6c70dbd05960a6816482bf05340af4163829a058a181c2eb06050c1617583048317053c0c54183829e060a18fc2ed063d061e0a78186830b053c0c246f98d921be237ac6c90de91bce36486f28f471b1c84046db8d8e1b6a36ec6c70db91bde36486f68ebb1e8c3ae477b8ffe1dea3edc7ff0ff91f163ff87da8f2f1ffc3e247518ffe1d420dcc79703711cfe3cb873e8e531fcc39447b58fe61ed22b4c8290ad10236414808c8f8720a43e147bb90521eea3dcc83b0f711de642387788e83211c3a047bf908e1efa3c8c8530f211e1e42987868e4f209439347e9904a20ca3e7c8310f9d0fde42083f6843f210410f474590821d1238fc83f0e3d15a640b8568897b202c25e47e7901212f23e8c807097911763f8845c8f2b1fac22e47938fda11723c8c7e708b91dee3f7845c8ef31fa422e43f78fa20fda14bc795052d1dbe3c982968e831e4414b421f8ef2087a393c77b043d06e63b781b8811b1d04046400b8e4e002a38fc71f00151ca6394800a9efb147403383c122493dd62938328896701842594f4b80ce460a12cc2f504b13ca60aa913a9e0b019c8934ee185ee4362375c6cd0dd5205624d90ea8edb0bcc86d472380e642ba383c2f3219d1c1603990aa8c171b4430541c582ae0712380c6cf0e011bb636787048dd31b3c383438b85ee0e2a0bfc15502fd05f60aa817c82f305540bc417b82aa05ea188c2f306210c5e17983168ae71b4c2b946e78d9a1ba2372c6cd0dcd17ee36686e4845b0564116417782aa05da25dc6cd0dd90c4e1798312861f0bcc187444b85c243ba1adc2f321690cae241906c862b0eac18941e7854e0a8c138403380663e2418a806103cd00ce225803306ba3e2a019c2f5089600cc035832b08563e2a0f3d1191e0907860f0829d03cd00ce7a58f751efa3e2c225919d08960d6c031831504ee3e542888261032e452c3b68797102a20d485f8ee10d123e4c8b08f871f2e1a1c25d876710821d1439180331e52092431b86e10bf63e3a770d1170a6a0d6a019c44b029e03ac07080331dc112ee225835b05d612ec7c3865922c2461285fc44b06ba01b417a841506553e4603690a48f4f065c3d348058a4e429213bc35d05ea) (ReplayFast.packedGroup 6 0xd8c28f84071da60cf490491a481db0d8c2038ed301da04fc1998805203a0cfc19e9043205a147c27c81898bca157209fc0ed06c63ee43f88189203a149c402833104723d0c900904b095e410c2709039069e0d542158443200e40b47b8813f0f4a17648a5825b1fd620a4143413f880e3b4c01883631ce2214c87e8ef7071a024c09f8420847303b40c4901d06c6149c0ffc331080e3b4c81c842b1ee906260768fb9080e3b4c7388189208613e43408f43005a3fac0ff85711ee21d7c11c82470482412c78f817b1efa1c1480382f322560ab4134811e9efb101c769851d00b21fc43d285d921f63d2c8c9831e9e3f101c769802d00b21fc402791d3200d1d7e7f584071da61a047a1802d0312410c27c8fb900b21fc40be804f200e4764356828a8ae3101c76986810ebd07fe7f584071da61a047a18189208613e41b1851f018e03b40aa8e71002205f411c824704823dd4012801d01f2182c26d8571055a07fc0694705881243aa340c189208612be02591e51fd506267f580c71f72147407684071da601643f88189105209147b88f432352101c769802d1f7201643f881d7a3761daa0c4cfb90a3a101c76980590fe239bc0c48f7103ae3d0c81c84af2096140c357817d050e013c12d900722b6138c18344af9ee23ee428e84071da601643f88e6f09c212bc0be804f229e401c12d830722b512be28e87f10a0a401c1e5c4091f29075e0768155018e012c079920502fa05dc26280272256023c0f14189880e3b4c7dc80590fe204ac7a1804b031103b62038ed3018e3ee402c87f1001a01c4037901d1ee203b4821833f1fd620a40c4c17d09ba47d40c440ef8a0a0d8418a40ed818e01bc7b8800d09f220a40be40c7880e3b4c7dc80c701da0644077804b1f4503b60eb84071da63c7c02a80ed200e00c403d87370bb23ee486d8feb03ae101c7698f1f00aa03b4803803100f61ce43b080c71f7212bc2889043240645cc7d141f789a218e20ebc0ed200e101c7699039068a410c19991eb1fd503be0638fb9080e3b4c0c881991f463fac8f2904281db03b477b8135018d03b60769043018e01340778fb90a22101c7698f1f01160c441c681d70ece20220ebc4071da600ac0eb40ef86663ee42038ed31e3e03b482185110332412439b85d9101103b634080c79fd63d0c81c84071da604ac06340eb8a0a44d2063cf1f1efa410c2038ed3005a01547dc81990e0a01ec39b85d90776053c288915b03ee031c80e83630a4e3dc4039842b0661031e016805500f61cdc87d873905da443c18f83cb018e1c9407580ef01da0994843841e8e0b101c7698363068e0cfc816901d0a4e1c147ba4f7d880e3b4c0168fb91e3e01541b1851f240e3e8c0c88f7d203a40e428e86b721b61dac8ab807b067a0ce481690070bca450a904c5e52059481e0d284f906c6147c2038ed3005a3ee478f8055032a3df480e90390a3a1adc404855f0ed60ccc8dd5203809647928b9d1d52405181e80384f122e508b6303822ca40b012c12582c302ed480e09a8ef6a403012c281824d02f947fe0248310a3fb0d3c8d151fb8a020c5a8fcc4e523a93b86282804f062d024e0498ee0a3ef178c82751f58d0e0a2a8f9c50f067e00bc27283a6a3e3071415651e18ae207128d2c4071da60ccc19c91a50ab944ee26884c10c714126015805500f512c60798245020d0d8e1b187370bb241243f884071da63ee402c87e086c7101c769918906c6101c76984b11dee00ac3f8807aa26b013c8d143a7a26a01ea1d1c07b0e721d848ea436386c60e8c7b8436386c6410c2038ed3068e40b419f901d0e4640e21d1c33306c6410c2038ed3068e40b419f901d20720d148038e7102563d0c3b6844707460e9c210c425084211ca258c3632086101c76984b106660d1c1a2902d200e01241d58310a22f1fc4203807b1da512c68f087f1080e3b4c06b8f1f00aa01ec06b8f1f222e407482483632086142c3f8873722ae207c4098f8b0a6e401c25884dd227647b41e1902ca3db0d3418a51e1880e3b4c01681351e8545a618b80b702fd445e82483632086142c3f884071da6016c8f09125221e1ecc014802f00621f3c7d1900722d21414816911707c147861e683bf1e3e03648165169880e3b4c01780311f46401c28283ab062d42e628583bf22d10d8e8f084071da642e480e836323d30cf48f44363a09242e480e8515080e3b4c02d87f123da401c27b8fb903e220c40c3902d0ed60d8c8ab831500f600ac77b51ef809a200a18ac049062947b682490b9203a14542038ed323c21fc4018910f077e47a606f902ca173101c76990b9231301647dc50b9a31247841ab902d00e2101c76991e923da00c485c9006a3d3101c769834323d147b682487f1080e3b4c03d87370bb23ee43f0c5170fc1478682484071da63c7c8f685d923c23ee28f6cfeb23ce101c76980550fe21cdc03d8333207247ae35b844ea3d3401c340c6812071479e2038ed3005200bc0168fa31e8647960d284f923c709140be51e18a2e20228efc4f50d4a15621abc52306ad435628a802b21a947761c38572a3b7088413951d9a096474e27684090f5b45743d6873f00f546ae27b91a2a34b13dc80351899efa3d0a88fd11f030d445628a90d5877e443a1abc35704b13df62038ed302563dc486a90389eeb04ac7b84829880e))) (q (q (ReplayFast.packedGroup 6 0x16c18f524782e20772921c4fd06c20c4e1d48312a47f48fc9215245899216ba921c6b10dcd490604580a2a47f13d43558558a47b016c26f81a1067e143c1d350b387360d1487e50918736424240ec81d216643f291dc491241d444e0f8851700b208548898186a473021c2aa8378a46f0b3c1735235810e06ba919c111028905e61238178a4631724852522f8b16165c26d522d88f641ac36e51358e2244d2915c711058e121c905908f0c4a488a914c44f0879489e12691f6a44b070410343a188f20e82911c5950b12136a910c6290c62136a90fc48b091e32aa90ec4cb097e18e290dd09b08a148660a091ef0769485e2a0921586420dd2909c50123de468c05dc0bb0281484623684690875483e0a4920da136129a75ecffb1d7a0ce4807519b8bc2466a883c47f0c3a1b7c8839208a4170b1c373520987e2103a903c09308e548162439134a3f3134431d51f78a0605fa8fac2e30413198c24f86ec840b082415182048fdf11e484b87eea3e7166c1d851eb87e21e428f4c5cb23b1479e0f38202a3cb1bd41c28856a3b30b8c37451d588f61e8a8e9c3fb01f542c68588848a3770b7424e86f6a3530adc0ae8236a34b13fc0bd41f789f607dc2d650a1818242828d0c4ff02f1464e33286ec8f131d043c48262a3130a7414c829b040645ce37d8270a2d3140c27f84baa287160424086dea26b0b1c847511789021fba887c70f0b9645021d0c383074143ae31686e6a1631f5c207508786020bfc82dc7290fcd40fe31b903ea09f16642c684da9da71254769504b85a21bd2821c2b90c3a1b6a120c241083d02a605780a8a07306ec1718206815302a4013502d82ce06aa80ec469076d401e3eb838108160bec1d94feb8c6e3f7a7dcc3b31f4713f48d1477b8ef621327bec63f1eeb042413a4269893a09a212fc47f0d16097c36d41ff83fe0e727b8c383073913be15c84ef0db53d0e3c587569e3f172c17182028fbb214437b47358fba1cd411b4ef78f4220f2769c6470de939c624d80cb029539be0b3825090af186434547f18b3a423a3f5c7db09451f8e2cf8797816e078a3c0c2490c6d1dbe84f83d28ec30b7482986f48ebf14a419447258aea078a303c5bd0ded13be3c0823489cb41643d1440781960f4a1d1c2a703bd0e4e23f86150db50e16398885686c7100c36f43078cae1bd2134c2d70c921bd212fc731109109063f1885a83ff1e5c42641cd90921cc434741c9871611ca0b1c04b02ed045e084863f04e503b627c8178818f01cc853408d89f20116020817a805f0d8c06381ff04724074017851d1f7100be1838e7104821d7c1b180c703fe08e480e81630fe203042038ed31cde00bc7b883a31f7201ec0a682ed0e721cdc3b085d921f605847a59125063e07340e4825f04ba045c3b78725070a0232017c1ff04d21ce43b0802f1e8603cc1838e7104821d7c0b180ed0fe2101c76983a31dee0114303804523550c1e0178f43048207fc27884ef200e47bc82542699ce21d7c1c9402f848200bc3f884071da639c40b1875f00f61cec3bb8219039e09a2017c363018e07fc11c901d005e03b47f58fb90a3a39c4120875f02c61fc42038ed3060e154c03d87390e6e1d842ec8f4b030e096c10790b102bd0c1e1b180c703fe08e480e80ed1fd63ee428e8e7102c6147c2038ed31cde04ac81c86b70ab21fac26e84c1200e175418384e49ce30d8c06381ff0472407420391e91da509060768241005d20a6037905a8ebf03b48f38fea8d0303cc85d41ff81da07fc1b3903889cb058c3f881e91f7212be28e81868727058c88b41ff880e3b4c3f881630666401c01881ff1f4613c41d1826984d23bda0ffc0ed03fe00ba1a8c1e904b60cb620a812884833e8c0ffc1a51fd5058e20391891da503b62038ed32312090480e80ed1e860d8c29380c700e207fa076c4071da6090480e839301da3bdc015904306c6149c0638071065a1fc403d9157102614ea076c363018e08e425780ed1f46012c0aa82f5018e01c4047802701e63dc41b190430a4e0cb42038ed30062138c0b1915710260d421c9c6871fd603b47d190430fe209147dc851109ca20342ec839289cb410c7dc85110482139480e4571806201ea272d04306c6149c0638071065a08e43f88f8b095f401c1a790388727456c12d828486a3410c1b18527018e01c419687f10a7214447dc4241880e3b4c12080290062401c0168f4300563bdc0768fa30a0a3fac12291688483101c7699043067e143c88b87370bb243ec120831e852f478415642878d0e14ea094c06f234204a2120c41504823dc43f88fb9104a3d2a120c7f1022a3d2c7dc41638fe2101c769813f80ae01ea076c40702b606bc017c13f080e3b4c1b180c71f7201643f880ed1f4600bc03d87390ec2058c11c82691dee47548fc84f120860d448034163a072407414382411f72147409f84071da603b47d1802f00b21fc4737910f00f61ce439b87df0ec2176487d816102c63d2c0c3831f056e087416981b709260a5c8f9904306da0d9c8169007077a43f48ae839307e21dea143c0ed1f461394821836309ba13bc825904f0a3e178c352855a84d3035c063424186c609a482191f7048109a60768fa31f72101c76980590fe247ca120c13f0fe229ca09fc0c706c6101c76983330472407419f813f208508e60388804827f) (ReplayFast.packedGroup 6 0x127416e905510a24c628c9c2e123254dce127850304a54dc612884ff25e91be642d86f888b70bf4205845b07394b8697082aca6df120c2cd84baa6db216c3ad9294a6d704249a5536980de047a9b3c66504e504b63a7812c883f19341f88119083d4d962a985f8a6c7171c381458b8b86162a9b0c49919194d1e28f9346a6bf19349aec3f121c7125c871535b857a07841268140a6b319243455357857a09340ed8140a6ab0c5c770804903b94d0626684d30ba105c615e817126814d4e24e82dd044209c49a5931b8c7e042498d5351834206547d352e5a5ca1d5a9a7c3f90cba189c97b514785ba12748a391baa69b0cdc75a534b844209ba9a4c7530dad4d1e2908708a68b125c16e83070232451a9a1c5bd1a5908f611e82aca68300f40ee52eb85c64baa99fc10f04c9195624e90ec8ca3194432a90bf8e4242fa997c221261e4cba99ec2cb05cd06060c08c62a6770ad436d53398cee1c2299bc62d266b1c44905533383760b042ce84bb048e077a998c59d0e224a2a997c22120c20b7c36992b48b17162c8ee532d8c7e16c437c532b82ce0782994c5cf21a14bae2e785cd25d54c9e3858665024e1b9a992c59f03c14c8e1518708a643419486f531f82da093a98ec59b0dd506065518181175d181e24c860690bb4afc42e531ba28e4a8298cd2a1022e051a98bc46108da0ee298ac5530be14bbe0ac92eea62706ec78f50a1a3764284933501d88be4072988c6d3037e0ab2987c2bd02e618bc128530d85420a64129530b8a5a06c2973c0bf25cd417e38791408447088c82f425f8c2a097a05dc10501754c261f29170a40f04ec05f9206a60f18cc129530582060414013530385c208843328270a603126c87652ff859e497c94a52fd857a0a9c11e81dca5f70a9c14e9152a5f30a9c14e825098af044462b52f7844a182a395c72b0e094bd61288253009605ea979c8af1166136a4fdc9fb13fe136a86bc2250c4e435a978c3b906c20eda184c66306114bbe1118026a5db18bc35d52eb857a417c838822509b54ba682a8148a5cf12140a052e58e9e04c2960c67525814b8e964800d00860cc41be52e1870e0e240e252df85c61b3c33a866f22a741c48a982aca5b30b3496c52dd85124b6e0b381aea5b30b2c5ac52d7844a0ab296ac2f305ea0dd2969c119028507960f28256a5a30ab483881bf09b54b3e0b981e0a59b497c87652cb89fa4b261bf837500da0cc2963c09503894b1615e8485017e050412281e0a587173c26d52c18cde136a95fc7a105cd4af61678148a5770b0c3cb52b98b9a4772946c75d25194ade08c8497028d4ad695782709cdf088473741e5854e0792959c23d03c94ac630887aaa55f197c33484daa55b05bc0d652ab82ce06ca954c5c50b92136a90cc4852431458e19a91629f1b1b247c647158d4e1c5293fc33b24fd20ce02f8832a4cb1444932522d856a48b285cc33b217145be19d916e946b143c51a506d868241b2909c5012425418e2459062a503142c881526b89c24a02919c05b24d5441e15c910687430f6c1d050db892e48ca3b0c49d0ec139be15e8e6e8d97017c86d43f785e20fda2b4c6cb0ad11c9e0a98726843f054c10f41b982a206e2950c49d25410c1e16b8306a5170b0494544af80ce12ba89ac487226905e62818178a08711fc821470580721c128a1c2bb228547f602691fc9f1f065c7c7514585ea45123fec0650ff94a9e1e6851503e6159c2e04fe19fc21a247ef43ad89fe0eb2116c23f04593a262808e88a2f3013c8bc520b890e482a046c1a701193ca60278f2888770b7482a8851093a4a840a3863f021210ea952c49d108641544288149254707cc8dd52a185ba1bd2183c495060d484e187848524254a7e24784a6a53b172483f529b857a02cc83084650281020e2a98082a533043c25544739b4a11ca871d0e3028d4a5e151829903bd4a5624b8111028d4a4e0608148a523129c869d0d30de94a3e16f8200a51b0e0c23e845ca51718b437243a3857a0e8c1285289856a0e4a943c5a70dd53c2617185cb0e0512d633084b4810702cc1618167050241a40d982a700fa020c127810322550eb602381db02fd0e961d283ad08e508b607a822c877701641dd4e89809a0c5a2afc5210d3e157a742ce85034206547844e859d0a065c7445285885219fa941c5270ba14a0628686890a711b0622186c0a4ff019c85c473d8e7a061a93ec06f01a544a600d9128a4f313f40249278a4f701643d35279875e0c5a93bc38d24eb138c87e52738cee1102938c34d24dd425e84b86dca4df0ea41ad51b5808e49ba395c72b236949be27f81db02f52e2e2048b8aa4db0dcc21b41d783ae202239dc0a10e8e1cea935c339224949a603b80e8906707e428b83c31065499e24e8148a4cb137c0cc8536a4c714cc8418852a4c3205492fd05705cd0f8e19d83e284d31274134905121d948f6015923ca1ab0cf486a525d83e246b43f0525b86b649661d481e2a4af198c21b50d9887642d21b2c05f21b10c4e27e804306ca0c4a051c3970145441e0809106a32b15ac8ca52558e161b9a003c007013d028e19a803707c2458c3e680070e8a028a929c3bf07c10c1688e8304a4a3189430550f3a1e6028a913c04b244d493e28f85d0a33713f48cd524d89a216ba925c0670f4d1d2e04583cd0e95466e1d4919aa493)) (q (ReplayFast.packedGroup 6 0x434a21dc43b0fe9524e08782d51f0152460d685211fd9523e15a948da53e522e95f88008723185424086c707e2122c87287f50fee1f5482c840b0dae0e443c854898c5a51aaa09c2e728261e7aa43c2e30e05521622890e7a1ce4eda8eec58f23b9520e15882e6a903032c3b7547f8916129a858d0430c3a42c2a3ec2dd02954ffe4178658883f125c20f530384fa4c0a38ac5ed0e290f8e03083e2a5a70b149ff52b985aa4b4a24ac48f0929181e0e192b887fb0b6c303422b84560ff23b2c0670ec9420619a9080a8f701bc89b481780ce205a84bc47b212d479616891e4a5df0afc98292ef04ad50a64a789792852225aa3cc66b086d4a9616692a48fbb123c3ee84a6a84b50943fa54779d5e0d047614fb384a247bc1274f079f663c1c0f88f16a8eb0aec36d4fa59f4a065474f5473859e4a52a38d30704e5443688684a8a8df0b747c6546d88f211dc53d4fcb9d3e0cdc75045079f860ce47e543118c5e141a0f2c1e50621141e0b98506a8bb516ca24ceaf28ba3b0a74dd4491d86065c74d546b858212ea3f5c7eb10b5434e86984a88fbb1f743fa546182aa5182a34c4870975519e1688f8ca8cb0d147fc4439823e10e2a31cd7d0342385210bc1f1042d516ea2d90010672404aa30c15703bd517ea2d8eaf28bb0cdc75b545b867e0d147f8545988f211dc63d545788f211dc5c0545588f611dc4f2545389fe16baa28c0eb0769505615f930525de5052777c1d1039e3bbaa27c35b061e1db42808254a89b38e46d28d871cae48f472a516589f645942d7544b89ea13e41285449832a06847d842178a2e085aa23c47b08ee327aa22c7c50f3d079602781e4a88711e423b899aa8830b0491084baa523123c9485351a6a251040cb8e96a8834d44752524d89864932a1fc2bf25de094c128815526093a4ea1f8e9b031e3a4aa1fc19b032a3ddaa1ec1550355011627f8044a48b12fc922520d892248340a252d1857a4b42a1dc79b20b24cea8c1cc272306329aa1cc2d916c550de8069023067e3aeaa1ac4fd061d50ce15a82e6a21b426c0a34f81892248340a3419f8d9e0884886419183223e040c9819f1d2d3e0674781991ee506467c08fa703223a92a18d4312866064c0cf8e9aa8673a4c0cc8f76a8633e6476181911f61079615e8049009a0792a17c615204d50b67708256a8570acc15a88bea8530f7c3f7542788f611e46425425a0aa43b27d9c1f303de3eca265c4cb097e18caa11d28920d70ad48355421a0b2445aa0fc491059e5076254909b0291506e92f8148a8330b6491d541788f611e423b8cfaa82b0504013846101f5483e24882cf241d4c1e129860326e64c1aa09c7db08a150461eb852d0be5503e55882bb16e14286428905503760b7c85041f585b207d2a06c4d7098a18e2a05c4fb0b5950268bc91a10c7a0ed23c3c11126f24a520fad0550f0e0d7c0a181f504c541d683a86dc98af043c62b5321890e4c8299fc2d5267d4fde2818634a79b4fdc9e68c12a7ef185c9fb540784fe079c94754058a0618eaa01c4ff02fd0a5e00e8227052d500624f86e8a7ff168c31586e482330b5408c53fd89f618ea1c2c3850d194b9e16192e6a7f7050490081dca7f30b7c9cf53f78c2a2ff29fac017020d4fce02581dca7e3410c68d53ef829e45440c253ed856a1b729f5c1eb04c518262948608a7d3040490453e78caa192499fc7570f164cfa9f2c2d505ba31929f1c1b7056e1d029f0c59f25754cfe10e933ea7bf0ae436f53dd89fe06b28b5c4cb22d54db616e936d1da545d60079174a76303049d8531b85be0b7424e9139263609c29edcc15182209a45e25287858a4a1a9ecc2c50c4a1b9a9ebc2c505594f560be81e0a7a705ac0f053d183ba15ac9e7c4ff0b51025e04b838aa79b18646a353cb82b615d40f053c98a5a01dc0d7539585ba4e529e3c22904e14f1616f907e90bb0b4442e43fd87fa182a9e1d1a30771135626784d50ba14f0682a885121414efe30e847f020213ba24ac4950932348a9dec2b1276d4eee0aa81aca6874d0c6b440bd82d202f40f05343a6862eaa9dcc22704e54e8e9d18798a76f0b4417353b585960b4463253b3822204ba9d7c483275d4eae0d693ab03614ec6084863f0b6241ca9d7c5a1267318ac2fd516d85c24ce2375c4830dd61b9c2c785a122d94eb629184daa2e74a3c10282a722e547862ab81b083fb07f48f053ab808247da3a8c1330ea21e0a9d4c07702654e9e0ee93a189fe4e829d2c1df008e13e40be53a3a0aa499a9d0c04102f94e7e82a885126320a9c85052b78f364cf2850c2dd2141460e16a92b69e87013c8c141198232125c1328f43028d4e760f181df239b011c8e652c38b9a4b0a9b0c85126c21bd29cdc2c126e212ea9ccc253009609429cbc49d05ba051a933c2dd24cd14f62ec83330a794e5617390570ca94e4e30a81cc815702ac85753918b624e3e0608204a71b04140ba825490bb217437b538ba27201bc1025389893e1c229c3cf4304c5414e8dd82dd093a414a9c2c24f26e605ea9c1cad9165a09a45945381a0f605ea2d5c4ff0b554dfe110862f2569462e369918aa5af1b4496b5255858218b492a51e1812a47829bec62d0e16482a9bdc60f0e4102ee24282bf01754c7e15f8105263d4de63ab874f025d4dde07e9208934326844d28026a6eb419424289a4a633) (q (ReplayFast.packedGroup 6 0xeec0f483510a2e457c8d9825b0d9e203487d9123082a193432b85d702520a040b38b35041e32f2094c1830a8e069439f81291b2a1a04a5c473f9bda3664340c3ad0bf21ad4142451780b246cc12d8dc71b5e01ec0168ddf048a0eb40179265101a43ec8918415022a536c6fa43518a221b44366873722ae43ec40991230a7614dc343864d09c20c7473d41d7a98614942938f8f0da21b346dd8e4322be37a40eb9157102649ac29d8e410d0e0c7612393f683af01bc02c91b300f63684016808f0d0237420c3c18d00b21f840c18f8f2986061c40991572366075c293831d1b7603646d0431da98606340c185111f1e01643f08187101a204c8ab91b303ae149429390fb22b60eec0f48547034a03ec155829f0d9e448c2eb85e1063a0d840778daf03c6193432b8f290502339a18ecf8f289a03646df41d79b8a03646d54187831a01643f094c3009e060c2a381a524ca061c2928e6b248639620c3d26500b21f84a6181d70a4e061a0ebd4c30a5649c47354187a9860eec0f486cf0a56175c2f385e124ca39ca0c1c547034a03ec0c681551b123804a6f851706a24fbc0c382f3009e530c28485270a4a38ec73387ff1bde075c3b588091b8244c40c141d780b22d720c3d3ef0a2e151c0d280fb1b12380402c818d0da60aac15286cf1c4e00c40c382011b82176c28481d6830f037c1a8418380b21b4c36781831cce146c0c3915b03d2176c2938e3b063a1edc39f9496863b0c7489141838da61b44367852520ee176c12d81e903054fbe1a885170a8e069407d8d891c0201640c68e630fc21dac8ab93ef1c4e53960189496a7df380402c8e630fc21dac5aed1572366369c0778e5486a3145c2a381a501f636247008059031a0d4473187e10ed649748ab81c700f600c40168e271bae091479443518a8e0694724851729be38040c686d30da21b3c0aa884106a20bd429384db0ba213fc34185f886a3069407d818d1c760d44a6194d916ba399a1a8c1a51c76147407d8d8900b206340aa84cd0a4a399c3ff8def16ba013c898949706a21cda898c06f005600b46d391311bad2d7671d851d1b12392402c86cf1c4e0de40189497102e1cdc67385d921f6456c32b91229083380436982ab054a1b3c1008dc10bb621042938e3a8a2f537c2a381a501f63624700818d05560a9419994e51c4e52dc1a18e491caa539c1018e6303e2380428b82eb054a1b3c1548723228a37bc13c8e6704c22d745b08b530c8216cc73493ef16b613a42f68e60a9cf1b4c15582a50d9e149c11c82010bb5539619980eaa9c703bc92181e2a9c31ad473454df8a8e069473486b51ca95376a6185271cc6071c88954db80de42f2a6cc6d10d9e19ec33e841504b63e1e7c39122a9af17bc6c953ad8da61b4417a93aca9ab037c6c154d18da611c423584651c5e388417a8608a61700ac0168d9686a3176487d8f4b030e0d4418f4b7b8a4606c2265c6cd0d0e1a242658e1a8a8f2dec70694c3261638542a385430626387a5bdc0fb036203ec6be94d11c1e0ce46fb82ab054a055427c94d50a86152428f82031c3207c45bd54d59bee1b4c15586d1054a136ca6a82031c3207c446a855511dd5356a6a85e31c3d53563679340a9a31b4c368815505ea4c2c70a84f927594c2e07d930aa16700ac26f90b2a99b0e6c87e52838da61b3c94154cb9c72389472c852729851a162148684a98f395419f8d86a1b33914419ce330672364a189c6cd0d9e1c4a13bcd871c720ce471240fb83460c4ca6580fb1c260ccc13b883281f7532c1898333034603ec419c0eb1c1e0cdc70640fba99a0c4c199846b08de4364a6694cb0626068c0c680e700da0bd402086d3055611c415286cf055211bc0aa80e101b6080404c802701f647f4a6894c7106553461a08e10906737e46cf8e231b7238ac0458832a3fb14148fe54cd86260ccca6694d129a710ac06354d18346384a597cb2f1766083c65a54cf8d0617c2a66d4cb06260ccc07580e71023204419d83411c41204671b83371c451dce10a87730eee176440884af0a6a138470354cb8346069c70a54c98da61b3ca634db787862d4a189c1a3034e385406d81a3062617646fb8f8f1b6d531e29385da862720340d181a7031a0c4c70a54c58a4a176aa61c6d30da20554179850509b545860f485da86271b4c238846b08ca055418982f5298214143049160a98337dc70685111f1552f673591cb1c510c4e18994bd297e3e2c70654bf8a1e14446fd54bd8da61b440aa82f30a0a136c29291619c2638748b0926b1c350c4e7078e190a1e472c29b84df1c1a37dc4188e1706263842a5dd4bb1b7636d49258dc4a97743ec2ec8f8f1c0a12cc6fd54b99bfe3e3c6df54b79c76389c19c8d88a96b138c2708e2ca967065c033873ca963017c0cb81ef0e793b8e0e88ee2a95f147c0d754ad8a2214e2a55c335072a13a4892800121f91cf6288873c8df3127416d88150b7a1d6c37c54a985a211eca4754a788ee4a7aa52c3e90b3e17d2975c6cf25d5528e087937921d9528601884e922b9473612391cca93b527480c443388661d7aa4fc6cb24821da63a38768a93b3b2c19c9004a93702d41da549984b617647a551b3805646caa4bc0592367065403d51238a3a448a40ec39b006e20748d94165807605923f5c48f0fd6412aa4ac6990d3e1a847f150d3891e) (ReplayFast.packedGroup 6 0x7e425e8d91063a09bc34044bd829e17f413084bd104b46dc0c547ff811e0222342c08f0ed61a146c483330f5f01b48df476b82aa13e49d6468586860ccc04782ab054a392472a8e15063a399c3918def0d0a380413094e71cc6080c0ca876583e228fa342c31d054a0aa413c46818da21b3c29486848b07179c722454787d6252a1d7c0312221076e40c92b10b0506962e885e71b25060e36986cd0b5616a40ed838d1ae600dc93a40fb8aee00143d540ef8bce39a2047c0fb031a151c0c1808f1af603bc6fc8345065a52fc7c5880f0fbe023c0c180fb1af603bc6fc83450a8e06346ff873f1c0e06944094361809612c2196c3451bfe1cfc703831d1c1249ac40788130fbe06968ab81a4863b1b4436786a302d9069601887051b96012c122810701e604fc6f140ef81f6023c6bd8547030606940c686d3055611c414f846b054a11940aa82f30a0a530c0778dfb0c12149c704820304d637f493891ed03c63ca412382811c0e533c3448b2e84d711ac17981550a0a119436984710c1238241a38dff0e7e0d3c8fe8e071b9649ac016881322ae04ac03d8de300a61a02077c0fb011e35ec2a38183031a37fc027c505009e37f41b0831524de366c91e8e02809f1cfc70384e1067e016ca61804f217228d4702880d1026149487d91571c121ff403d8de3005a12c46e5408f8306151c07d808f04d60a043b5831d1afe03bc8858d8316ba361a077c08f01f6060c0c680ef101a17643b58d8100ce1f846c684af03d21ebc2928d9122be35e42888f8f1aea0ebc12d90fb065a448a18ec08f01f6151c0c180ef101a17647c78d75031a1dac6c080670fc2363418e84af03d21ebc2928d9122be35e4037880f0fbe138c19b87651b0e03cc39f8d770c76363a3d7c6d30d9e176a3b5c08f01f6361c04780fb0a8e060c077880d0bb209ac0c68511075e096c3518d9122be35e421581228d0310ac853426b81f6023c1358d86885303ac6bf426b830603ec0478547031a1444077880d0bb23e3c6ba83af063a43ec1358d9122be35e42148d8100ce209420a831f2216535231dc3370e0910a6037842b21e20aac15286cf040636340f88bbb0cae2e921d7c1851e9607a40f88d812992363218ec0ef101a176407d8547011e060c0c68687030e363c3448d911b0e09ae18e825b04d6452c6bc431d8da21b3c94290771b0246746c640ef81f6023c36686cf01de1a1c38b8d92830f1b44366831c81df023c07d8547030614440c6853509c203bc6c7416d8a5210a433d40ef8e7e361a047c5470a2e060c04785d9101a03bc19f818d02da1444a5a853682db151c0c1808f0ed6455c2ec880d01de0cfc1d787b52246105402c91b324ca060c0c6847108d61194237816d030e18ec72b83ad08e5061e34394c30632060c2a381a5031a1b3c13d8167030e19fc27086890a5628d4017919b1ca118ee5ae863b146a13846d683ad1cd918ee72583ad1b4505b60c1818d0a7503be04785d9101a060c2888547031a1b4436680ef02da18ec28281290a73141417981550a72138472d416d82da18ee2888e25068a3e2a1a6c4e3068a45da0b6c16d24e238e20b6c0eb06660d349328e3c81df023c2ec880d0ed6455c0c185110a8e063414f846502aa1cfc0b682f30a0a18ec29c8b5d01de09140a0463b80b2137c27087ff1c8239b41a391b3069e1ebc6d645398a720d1c29b45398da611c423584651c6e393c3048f891ca105b62a3873f011e17644068183031a52d40b6863b068e0d14711416d8a8e1cfc04785d9101a1dac8ab87670fbe01640c185110da61b340b6833306aa38848d99265006249d46d08e3d071a13fc0ed85ae82db52d40c6816d068a14e4343844e82db52d40c686cd0d9e14d434387171c65023e02c81830a8e06940c6808f06660d1c1a2833f0d021cfc6df816d02de0a040b38b351c421f846d74b3580b2371c7c787e11669371e1ad82f300b20eec0f486cf02aa490c3f08dc707d2175a6e3c6d308e211ac2328e751c7e533c3048b2f0d1239da6dfcf8f0fc22cd45ae8e211b5f539c7154b5d90123ca259ace4d1c6e08e46de4809809e0aac14f94e28fff137c2708e6d1c9e49c4720473f8da21b3412386af27ed1a063f094ca811f151c28b8183011e1a04409915729ca01640c68183011e204c8ab880d21f61f847c7851122b6096c1dd81e91c5636e439f915f1bce01bca648e212246105485e807b005a373a39fce2b0da61b3ca628e2e8d0352d40c6863b8a2214da28bc6d10d9a091ca0243af8a0a1b443668129848e18ea047c059030614442a381a5031a1f84094808f048e091473a8ddb09c200b40ebc53722f6525a047c0590fc23e3c6e2850505e614448ad825b0da611c423584650d9e05540eb8e770c1238fc14391b31b560eb47359265101a43ec89181151be601bc04742878e6e455c87d8813224614ec20a86870cfd075e02c87e11f1e3714a6186d10d9a18fc8af852b1be601c40478dab2366455c409926b0a7639d434393f6811f01641d6808f1cd642ec93280f31026376c8ab91c08253060c7c794c3031a144402c915b0a8e1b44366852503ae0d448d98517025249949358187075e0eb41438dac875f1b443668e6d050f0a1c9fb41878a0a1b4c366824702ce39b46d683af0b5d04a60c1818d0a8e144402c915b1f1e061ca61852503ae))))) (q (q (q (ReplayFast.packedGroup 6 0x382a0bacd930332382a002c005097e05d42598e5f0aba14641058053011e2024a5a8533101e387c3ef86f1102339f4719863b1bc11bc602591e28abb1cfc70f44b38d9a1b3c38c41758416395473480090625001636986d102aa157400284db09661cfc047820b00a605d41b7898a8967023c0aa86d10da6136c00a912904161bc42598833102205d2419c053041620244c58a1506de1ad46c944b38416202404784b3110228540cc86b51c1512ce047820b09651bc6404808f002a05f411780531c4e39942fe872b1bae091440886f11b1120461b780888de3023c259c07702eb518c44040058416140c40484ff09ba146402980051cc214cc40690fb0966037c6e140058416140c40484dd0a320bb40298567000a389c71685330bfa203c3d5814f1bf100162b3820b0aba140c40484dd0a3218fc1eb831905da014c047846b0d9a1b3c23780050882204418986b50886338c6708a7319a23364378847f09461fdc82c904317c205d419794629023042436686cf1022110c6718ce114e6334466c86f108fe128c7058e691cfa1fe40cc8409025920463668a131ae2352c7348e7d0c2242fa404c68706261ebe73486891cf9001628184ff09ba15741058053011e1b3436780051cd21c4c004c6b51c2900162b3851905da0a7c36686cf0a66203487d80050e4217f4004864f19c62aa41b78d8f0332381a004ccd724920dbc6c740058a3214cc40690fb101e1f7c0028009142e287c93a8f930b0216f445a88eb0ecb02cc837455d8a3218fc105831905da014c235846f1caa389421b84e30aba13fc2818e571cb6159c2fe86890a66203c3d5814f1bfd15762718053011e1b4c23886d108d6119436686cf08de055426d855d1cae46d42d48473071a00dc87e8a2313e61f7c323913c8abb159c4338a2313e6191c32790be84170f5c27c820b06da0fac1f3855d0a8a1d9472e87af1cb61a9472f47af8d9e1b4c2e88e591c4a055436884db0d8a1b3450e8a2313b627ec4d489c308fe1bc41ff84a3070645523b2c6991cbd1576105836d07d61b3c36687131cbd14d69bd87a487631b44366863284ef0654705420b81be082a130ccc90b7a338a105c0e5011e13e40c482a50556081c029820b1b5636540f983cd16ed082e04784f903120a9415582070416014c238846b08ca11bc13b8261216e38ac8488e6a84ef00ac04784f903120a94155820700a61b4c238846b08ca1b3423785eb0eca15742d5838d0a12071c1308e05216e0654a4f42618e9636d40ca81f11481082e073820a82db0aac14f816c8417023ca6b820b0ac20db46c3420b9b261ac46c3405f8a8a136a029c33300a6017c10583b106b609dc29a855f04c220ca3b2c6d30d9a17ac2d4455f8abe0cf419c8e228abf360c19a8d7e8a6b017c19983b106b6014c10582771b0238841a18e3704c239120c4c51f03110ec6105805f00a60ccc075827705524364130c6cd0d9e0982154c08f08e211941d991b50761098635885ef0e25082e105805f00a652dc6c48e3b067a531c3b28e488417014c02f82610666023c155829f041609dc8bc835b016e496a130d10b1b060cfc71b420b80a6017c885820b067e0cdc6bf87651b05082e029805f2216360471b83450eca38820b6c0e303c5017e105806900a6039c035801b0666023c36982ab0da20a94154815504021ebc0b6881100be38dc6dd8dfb1bd238ec0f784f90abe136c13c8e430a3e09846db8e3e80bf082c02980e70f5e20440b6806b00d2006c199808f0da61b44235846f02aa14d404684f9038e136c02f84bf0abe14fc87c47af81ce082c0298333011e45e4a61835b038e0a941558069040201ac14f86cf0fc6175c02f8e371b7637ec71f83c31011017e15282ab04021b3c2eb805f0f5e378c6f58db3078220260f78b908f5f0a9415582010d9e175c3d78dfd1b6a38141e081f317211ebe36785d70f5e36f46e281f1077e2e423d7c6cf0bae11ac15282a908de07bc3d78e631c9a14841e0827908822e323d7c1ef079a2e4202fc33b1b7a37f402f8e4c8ecb023c40491788abb17ac2ae45359c4e0cd4724420b866628fa0b6ce251c720cd472340538666014c0b6820a8997023c155829f02ee05f427f81e282db023c3d7405380a61dac0b68e2708531dac700808f22f20654a6e416d80a60ccc1a3842902da068429a416d811e1a1c0b6917929861d9434484cb030e393c4048e5a8ecb11ac17a815508ca1b4c23885050c12023c8bc8e5d101239420b6c6870da21b3c712871502da38ba38ac6870d1238340c38e2c8d0b03ac715453581d6388c7128df90a22016429a880d0bb2456c12d87230d02379c1308e2e8853014c19986cf09be03ac7118e25296a38a438a8e328417014c199842880a70bd436982ab08e21b4423582a508ca1b3c154815505d61a142718345146a182426d85090a4e1d94029807300e201b41938d7904f2082c6ba8d7b1b22363413081f9029e2d5c5a98b61031616cc32791508ecb1a141a28155146a0ccc1a08a3f1af61b4436982f509b6149c235846508e218246c88d831b0e023c15282a90e4635e413c82611b1a35ec15582a50406065c3b24a3f811e46fa02fc19700be497251ac685068a0ccc25ec50309fe12fc27182eb054a0aa412c91c300a601cc0368d791af6361c6c58d8f1aea1444a738d8d0ace) (ReplayFast.packedGroup 6 0x1ac47294099813205d4025808f014e0014708436f806e5332105c5e91ca502660ba820b01310d862f48db0860713e4029808f0da61b440aa830309b6147c701831f906239aa181c87106e6395a130c4f900a61b4c3668d731b5200c42d485dd222a36aa105c397072a082c6ce808f236a385a105c08f0de2091427f8163016636a204cc17500960014154808f14f60264053c24502c602cc265409982ea0014154808f10e61b34541805314d2480402583190da61b440aa820b0c2a18745408a5101320de427c805e813321cc155847100fe50fc05380db0131082e0ba808f2402386a0c5c3f123a248220bac0050552023c6e981751b9a29ec6ea808f0d9a2a0c39f8ddd0c2a2a0435a8de082eb023c1ca83971bb246d46cb40678aa24b52032c503076100160328e13000a0dbc033817500ca082c02984e10a1e518c29b881322ae38342598d7c800b05d40338065000a0f5c02986c50d9a1b3c0c582611c3a1a6c66d8ce719ca138428782ed08f6123c25187f50fee214482c904b0dea1bcc14682db0dba159c940880d103e17041e287910bfe251c39042618d9e1b34047805307ae00140ba818b04c2019410586870e2615c4706426194ee29e4538847b091e128c3fa8851209629720c5c0651c3d05d610580651c2903ee87d85d90da61b44367887114f2136c2928df91c563c142de84ae80cf00140338e5d1cb6140c1d886911cbd019e0328e1b0a06019400286d10d9a387434a863280cb0014105805301f61cfc0328e651cf6143ca5a8e0700ce20348d840678d46381c033850f0da21b3c87d831f082a19ec292924b1ce9019607d800500ca39fc35a868280cb03ec1058053011e1a8c03281751c02061c6eb86f1048a058c25f84ff02da53640ca8d88830f389c2768e0100ce14740a782ed0d9a1b3c20487050f4a176487d830322463c1429284151cc619fc12d818b0b7a16dc6a9937b1aa905d639f831900a652d40ba8df9030e372c38287a51c1617b42f38e031c0a2074a5d80d91b35061e351808f048a0a2a0bac6a30d061cfc35180530d9e061c1309123082a19fc12d8417032e3d2a032c0fb0d46082c02986d30da21b3c404818706c2143c258867b0cfa1054216825b00ca019c0ba91230ba61edc0f4882480cb37e46e58de30e0a019486544b181f62024705852501f61cfc029820b0d4620240c383610d9e05d412d867f082a0984891417581f61cfc404841702e9098613087b0882f09843b3417580ce03ec39f94b50a1e2024029818b02ea203c130c7df102105d6367817506de098473c43618d9e389c6eb870508121e942ec90fb060614242928e011cc6019c8918f05082a0d8433f43038da21b3c33d8415224638020c3c6a30416014c04786f1048a058c25f84ff02da061c6c48e01032a53620c3cd931c160664a6c417582ea14da07dc00504160c64029808f0da211ac367846f1caa389472e850f030e396c07d8303082e375437884bf0cf644b433e44178d9e37fc033870508121e942ec90fb1e0a448c20a883f0cfe39641b0c25b031616f46a743038d3a397a07dc1871cb6389472a805307d603ec1818dd506c2361a0c3c697030d03ee07d8dfe86c3014c04786cd2402091472d81a1069b29dc536861d149d0c0e7128053011e010486e8e5b1bfe03ec6ea917f048a4fd207dc409032e3e52002c20b0632001407d83031caa12c41bd430381f6001428c820b00a61cfc1b78303069a36246c784e30d1214cc407880d0fbe43ec31d87fd1aee0d846bc434d800a03ec18185190416014c047834d0de2137427f84170c3e203c40687df21f61ff41b08df1216604d46cc4417811e1bc427f84dd0062014c73083611bde1ff43d887df21fa0e6c09a8da6869b001407d83030e7e14641058053069a39946eb87050f4a43ec924841529c211221a6c03100b6146402984e3237a187a181c0530e7e082c71394b50a321c54299880d21f60dbc6bf9249082a112435a8e3281f7001428c820b00a6023c20b873f01f6389c38a94b50a66203487d87fd1bce157443c8d7e81f71cfc28c8053011e20cc2ae886709c603ec1b083031b1e187c40690fb0699187e02981a10a6d0d3628c88788607138c28c8689081214cc40690fb10f235da07dc86709c620cc047855d0e7e1464176805301f61bc41818d8f1aee1a248938704860722d48bb40fb89c6014c27f80fb1b1e39b470391772106499207dc4e30bfa1a24299880f0fbe20ac1a6915d0606187c07d8d8a90cf082c419808f0aba1cfc28c80531cca362443388b58f4a43ec43cd249082a111a433c0530e0a0d846eb483388d618fc23783190882111a20bce250416395400284b11b0e014c04781a108d60c6431f846f086e14643678f8b14f229bc40686570bb23d2c6ff40059c2600141058e14800b3834002820b082e387c2b8c4e300a617b42f38e1728c6386440e80e31b39105e271851907ae0bb4029808f0d8a1b3c7c5880f101a1f7c87d87fd1bca15746be8031249248cc1a692750832105c23e83830f221fd42528aa50c9e387c2f685e71c2e386443c85670f5512ce02d8570800b12cc00248098d6a0c4a258c0411c4a138c28c805321ba396c3448533101e20343ef90fb0c761ff46ea84b11bd91576020836f065d0016002820b00a61b3c7348e791c66138c2eb81e92966)) (q (ReplayFast.packedGroup 6 0xd860cb8098814f0f0487780a6830f061c07d80050552014c2fc80090d0e1a0a1a6c68701360aac14f81e30da21b3c73084e906de074c3d28b071c0243ec89184150c8e3a44733400981360aac14f81e306320d3473081d316062bd40048374830f03ec01c80530bbe061c734834d8a1e138c931418789fe026470581951c1602640cb8d890d0e0264029808f032e385486e86f11cca1ebc6eb81871ccd0c0e03083c122c5082e6e081971b6900e604c803906060d3473583610416398a1b0c5e91cf10d3601c8099069a36340ca8e04869b03ec1ca8575060600e400282a90be6014c36982ab0da20a7c0aa84f9011a09841e0834d1b890c0e01c8319000a03ec04c82a900a61b4c368846b0d9e11bc0aa80a31cd60e541818e6309f226a46888cc509b614842a28e771c0a34340ca86471b1a49b467f430380720c0a1a6c0d503c50c0e04c820b832e381201cc005055203ec1df803906c20d34051c6d30d9a4f3a01cc005055203ec105830301f60efc04791b5000a0aa436986cd09fe16bc0e380a3013200e41cb83b1832e366a01cc0fb077e023c8da800505521b4c36684ff0b5e071c05184e300a600e487e87df0761028e0518da6807313fc04791b5007200dc6cb83cb8de236721d8c3bf00a61f341f04303800a0aa407d85f304170efc36986d102aa13e418184db132e0e541cb89c304160aac1528e03040607c446d430389f20efc36986cd060616a41b0834d85560a94101834c86c30e54676434d9c0607c45c8430389f2014c36982ab0da20a940aa854104c20e541cb820b1c06080c0f88b768417023c8da836081f7001415486d30d9a03ec71384f9041638a42d485e91c65082e0028e23076238ac1df83b11c561454002820b01f6389c27c8e230552014c36986d102aa09841818399104e367c3da912500b60d321d8c20b0aea03ec71384f9011e1b4c15586d1053e055428f84db002a05ec0f18df9013206541a6c0d51afd0c0e07d8e2709f2001415480530da61b440aa82610606142428f8e2b1bf2159c8cc43038da61b4436684db1396270c2bb8e330bc638ac28a85c103e237e2130cced1982265c2a084da841703ec71380051c46014c6dc83c104c2082c3d942619e0a37e2105c6d30d9e20849538e2b0a3e17442f18e3281f702640cb8df8814f01841e08f928133001404c82a90632014c04786d30d9a055407d8e29236a13fc2d48d9f0416029c1bc82611c561d2c06d8db88417082c130c5df1c65082e1308e2281f7001404c82a900a6023c36686cf02aa082c713850f09be14dc406830314ee29a42c08a33069a03ec1e5434d80a6023c366850302e60d3471643038132082c71384df0a1e014c0028537101a176418c86d10d9e0dd418184bf076238bc6fc94d91e96110c41d43b18132082c71384df0a1e014c0028537101a0aa404786cd0d9e0ec2181c20b000a026471384df0a1e014c29b880d0552023c36686cf06060f2e71783b19bf243ec2ec82ed029e3d2c89186530cae1c84555857715090c0e04c820b1c4e137c0028e230da61b440aa830309b614946fc927f1c550c0e18c800504160dd404c8e2709be143c0298537101a15d415482ed011e1b44366888510be21cc44085770e4217e434d88830c1e18cc716420b81320014029808f0da61b440aa84f90606029c1058e2f0a42220426d43039c461b4c368887109b6147c130ce2b077e29aa105c4f9011e1b4c368815500be05540478053000a026427c80a70d9e2aa432486471f0e37e2053ce230da61b442a08e3309b6178c71583bf10e9017e053888100be2a9a053c5510a82220c26d4099800a0aa4029808f0da61b440aa820b04c213e404c839514d221cc26d854114fd026613084f901320014029808f02aa029c36886cd0c661ab470840a78da61b4472780a7081221dc26d8541152509861058099007200141548053011e098428183030a1e0ec41e58e4e8763444484183b0860739247328395081229ea130c20b000a0aa404782610606105c724430384c2082c00282a9011e0c0c20bc39514fd0c0e28782610132001418c8053011e1b443668a731f2a0dd4204830284c3082c2748575013200e400280530da21b34130850f0a6e3e5440784090fbe17e48888e471c9e1a9c3194261841613a42ba809900720014154831900a6023c155829f1c920e5453490fd06f21ea4020881b02f6071c8c78e6303c60354420420b8132001415480530da61b4436682611c9613fc2d4820b1c92143c7ca84091c8e0c0e72786330d4e394a130c0050552014c047815504c20c0c28180650d0e105c36986d10d9a395c72a85a90a7e154443884da882f023c238846b08ca11bc8b783739cae46d4239430381320984002831900a6023c181852d06ea29b42048e5a86070264130800505520c64029808f095e0dcc2048a6d10ee0ddc1ba84b10605098604c80050552014c0478417085a12bc1b984ed081229b443b84b11cc20c0c13044b1811e1b4c36886cd02aa46d427f8da709b615042d444af81fa0a7c232809b028110b6287906d0132105c287805307960dca20bc6d10d9a140c31986870d4e1aac734916f1ce6023c8da8db08763143c7c54373811e39b48da8dac84c3014c0478261236a362c02d80310f5905d636986cd041616a2053c6cd14da29dc30a8e4714ea) (ReplayFast.packedGroup 6 0x1c8201cc005001204a43b580391cc6014c04782ab054a380410181f114820d5472a41298ed603be0ca8e00807300243b580050da61b3c29380ef0ba100260028003001200e47108e2b2506179c71940398012001401c86d30d9e04a40228d8d0a4e0692094c00301ce360201cc009000a000c01c8e3f01c638e42c188091c89038e0018e0e80730024002800709be014c04780390a2e038c73a803105d6137c36686cf1c0a053c288819900b24994407880d1cb21f7c2ec8355063a528493a915b14ee29e473b86150aee1942066c1990199038e36986cf0a4e176c0f481a100a60cb4066c0590e7900e6004800500720d54a738e188073002400286d30d9e396429385d10bce397a004c005001200e4022c04100da0d643ff4039800a142c00384df00a600e46bf81a10a6e20342ec8df903e20eea01cc0050012001c26f8053011e207406680451ae647346c780e30fbe203c01c91ca81c7014c04787051aee1bc46c383550979011602984df103a15d401881a12396203c40987df22ae0114029808f05560a7c0f181791b5a1c146cb824502c50336002800700a6137c40e8d9d00a614b4a3191cb101a207c00280090a16001c2b3808f05560a9407180fb0b7e170406683551b0d03ee0f88d7a81c7014c8e5881322ae00140188044819b16c42de82031481011606c949700f601546da4009800e137c00180531c4220746d080092396203c3ef8e0f00a6023c8e68e410e0a04d46e840098006001c02984df1c4220746d081a101c63602003c003011e00247108e3d236a368401b80cd1c76001c0cb8dfa800f023c8da8da1006e033471d80071c7e014c8e5880f0fbe49d41c680a30bda3912003c08f000e360402281c7236a368401b80cd1c76014c2f080a3071a49d43d48747248203746dd4007811e46d46d08037019a38ec02981a1000e472c71f85e101460e346fd927500534474a4b4007811e46d46d0803700a6203c40987df0e8a455c014807b038e001a066c0530bd603346c08dfb0da61b3c0ca8059292e1cdc2ec87e1249e38fa066c08f06e2158472286b31c1d0026029808f0da61b440aa82f50ed600247138e61236a13fc6d384db006e380428485271cc607c404c80e71b1102660ca8059223e525a004c2f50da61b4436781550012149c26d85d109fe179c7394009801200e60cb81a101ce35ea004c03900121b4c36680991cd616ac1f480a68133014c8e5880f0fbe00a4029808f013205ec0bb85031cda1c146ec82451c2d026614f84650096011c0a0402980a6023c8d280a7005249da01cc00300a6023c15582a502aa38a471584ff29a237e4101871503e2202c520805906b235fa004c2f500a61b4c238846b08ca055400494bd239613fc30494c11cee145c9358e74801320342ec82f50da611c4235846502aa002473584ff0c12381473b915f1be61c8c72c4009901e1f7c2718053011e0024539835506b2395c27f80a303060e3401890fc801320342ec82ab053e0a9410180090bda078c70180e303e20eec6c5400980a6023c70581f1077629041ac8d92800b000c029808f0da60aac23886d108d60a9423286cd0d9e05541548e371c460bd43b58e490012001472584ff0b52413c30485090a4e37f41018e511c9a065c0f891cb149a290440683210bb2291c32b8184800b37f40018e370ed6392401c8e4f000a388c3b58e4909c6014c04c880f0fbe0dbc6d194b101ae36f204cc5110a6500e636886cd0a0604a47084009800638dc3b58e49055200246d180a71c96026401c8e4e8133026470840a78da61b34a294099800a388c1cd8e5301321ad4723409983a62c0a004c0031c6e1dac7248e2300a6023c023863d02f608bc2818e4f000a38441228dd309c61c1439587df097244f2002c6891ca2384418e8e468007000c0028099001239240cb8dfc8073023c0bc8e108013001400182a909f205d427c800301f6026400282a900a61b4c15586d1054a055472580091c9a14542b3803909b614847288dfd014e368c10181f1032a360c70880d521ba480c6de8e4f1ba60f345c540a7829e13a417686cf07360dbc3d290fb0e42448c2fe86430c9e391c72786ab1a2900e60478015234e000c0028e4b001239342b3851501f613a4176805305560a7c36681e31ca6384490186b3239a374c72784090e0a2794431853513bd002600180050012178c72940098da6147c36785d0800703ec04c80050552014c04786d30da21b3c0aa8039001213e428f84db002a469c05385d105560a7c2f181e3019a0e540018dc904ee03546c940cd8bc639ca053c6d30d9a17742d4400981f6023c0048395072e029c73091b51b4d029e01c80fb00120e541cb80a7011e03348da85df1b61033607d8009072a02640cb8e02814f001415480a31cc20d840664009807203ec00282a90632014c05380a3030e0334662837901aa39a46d3834d0011061e00282a9014e028c01c831900a6023c155829f0d9e03341b0809b03c6061c0209380830f0de466240cd85560a9436782010bad029e029808f030e03348da8da7014e0d846ca40cd830e03ec04c8053076239846d380031b8238040ca80d51b11000e274806107820f8484087cd0f96000c40c87df21f61d24a5580cd096e08342c343b1830e02640298361014e082a1b0c09907620d840d080d51af5))) (q (q (ReplayFast.packedGroup 6 0xb471f80ed1bf5011601c808f0002141402d86f11e86091c027805300b239046e884e1005a01146fd4059800200e402d81a104d60004a618527011e3d0c01c81a100b6091c027800307ae14248bc81c705f6014c02c80cd00f6455c4098539069e49743424039811e00047a1805b048e013c8bc81c72986014c6c08d8f0ed6149c6c48d7b1b1a00e40cb80fb2235016e6be804f0006023c70b91b51c1e0004a61850900a6149c0518e1901da37da027c0530002530c02780650006142404791790d9e016c28f8e611c0246d4051809903d2175c2cf8ee080b7016c00094c30a12014c02f8e011c0a0efc89287b30f9e494c1c68dff06ce0d6a02fc0030002530c282808f22f2014c36986d102aa06544188e6b1cc646d429080a71cee00ac40b805f06b6167c539406585560a946bd8d890a3e080c6c683bf03e22ddc2a08b90809f014c02780651af636340cb883080cb14b418c8001298614ac001808f00a61b3c02d81a100ca038c03d802b014e46d418f40e38e6e526414340a7906236aa032c003011e380c70291b521aa366a027c00100ca06840538dff009e37da053c1a10006033402980a7292d03360008505011e00b405191b51bb21bc470b40a78002530c29280530e6e455c2ec90fb10263d2c891853b0c9a0d4470e40a380021414047802b07964c2a032c001298614942d882ed000614240478f43045e45e40e3850500a61b146bd8d91029e065c6be82470de2363c6bb85fd0d1249ac2708773101e20340f5882b0f5643ec310862322463c1423f840308320ef42b4879280530f041df8dc4800f01640ca925c800b03ac0004003800215d4047917905560a7c0f1808f000245e405b8ee08003000c003876b00020014029802909be01946fc8059019a1e9c0f494c91c550196002800300a60004003876b00520ebc3ef880f24ca068419694c08053389c700803109d20e5401490fc8007001c3b5800100a6000c7148e610062138c7018045833214440eb4003808a001c3b582f5000200141eb82a900a6023c3688155236a028c053904f0a4e000c1cb8da71b56366c271927a8007055400384ff0ed6000400180531c4e0194a688df90e2a01644054045800e00141eb82a9011e0aac15280e300ca16c402282031bf207c452140e3800e1dac17a8001000a0f5c15480530da2055401880e31cc2028c053904f0a12149c7008e6301db07c404c40e3800200c403b80070ed600141eb80e306fe0aa4029808f0d9e138c87a87a50fbe17644078045150a03b48e4816281db138c02280070002014c701851100b252b48ad825b0c921a0401740e3800a0f5c1548053011e29a4022c0070ed600040d080ee800f000403b800507ae0aa40018053011e38840038e3b06f2038c71e91b51b420e5c02240e3800638840038e3b000a0f5c000807706f20aa4029808f072a01160d08a68800f00040018e21006200141eb82a900a6055427c80071c7a13a41ca90fd0f52206c07181c7231e011471f40e38006388400280071c7a0e54000803100a613a487e87a509f20bac04786d30da2055407691a7002a136c0948e41048e383a000c00507ae0aa400180530da60aac368829f02aa000427c876b1c42360404680071c7a078c1ca80451c7e098406a8008808b1b4c368851f09b626a42f18e44800f000c3b5800507ae0aa405185e91c8900060018001000e3602004c3c31b75001e00180051c4238ec00380e11b41001e6fd94bf01c50006002808f0002001c0048d8b1afe46d40b18d730a16038c6bd4009808a01940048e5702c70bd4002808f0da61b440aa91b509fe136c28485271b563814071c19720d9019617a86d30da205547148e2b09fe149c26d4045800a0f5c154800300a605540228e2909fe029ca6881c71bf21c540cb81f122350116285800500a6138c00480450a66203c3ef8853011e11c4235846508de0dca022c68700ca0bd4369847108d611940aa8e571cb613fc34486091cb900260368041011e038a003c00105ea00141eb82a900a6023c36982ab0da20a940aa8e611c4e36248da84ff1b4e136c1cb8e010a4e398c10181f1000e2dd2000c053001201140008e2701b6370407090911b4d00060368041011e00040718e24800300141ca857505ea0f5c1548053011e1b4c368815502c6149c26d8503000237fc703806d06ba45fc8668dca8003065c288852709be1b4c3678537101e1f7c888800122c21cf20b1ce050be6065c53f40e386ba0222022c00905ea001402986d30da205546c48d8d1afe137c29384db0a06363c01c80452206203c3ef9111000235ec0cb873d03d25322022cd890a2235ea01cc6891b22361c18e8d7c801300140048d7f072a16c42ba83d705520aac15280fb0be6080c5c24009800a16c42ba83d70552014c047800909be17cc01c8395103a33141ae804501aa3692022ca7f0b620aac1528207170a07cc105403989be00e406a8db9296237e201cc57505560a7c0f18d9f0732074c5804009800a15d471383950b6200141eb82a900a617cc662800786ba3952002c003000a001c2ba80090072038c71d80451b11038e3b58d8102da023201cc009000a001c0018053011e00e47108e3b05d613a427c80e32406145c6e88e410e0a1e940948e450bde1acc2ad41298a12147c2908e3f1c8637ec2b385fd029e) (ReplayFast.packedGroup 6 0x3944d280b301c20de44c4803905fa113c4fd89c1266e038c1ae85af1ff903de91b905d2285023e00a801b011e03dc04480fd13ae040448882bf08322694070814112ca117c24389c114161b1c09289ef02a60ef4502415385ea009400d82f90886054c21c412589360fc4946947281ef0f140478087131203ec07e82f3057e10644d289d7089e0bf407389c101c63fec3588ffe811f102407e89d70202244415f841901ee049443e808f090e04ec1f084d3098a0db499583730b510db64d284d3098a0bcc1ae85af1d023b34759839706da3afa047c0fd13ae040448882bf024a21f426984cd098a135c0a080e507c2023c4fd43e181fa275c0808911057e10644d2844f13120bf41f04419890a02d40a043e193ae0404488812510fa0a0407b82f31d3d03de07b89d684a70ac497f40f7824a21f420482f505e603dc20c812510fa102407b84d3099a131426b855513f503de1f0810112220afc07e82f505e6113c4c482810a0e094c358822101ee3f121f0c101122204ac07e82f505e60f8422789890d560a0428343e1857e134c26284d707c21124319848706de10140a0849f011e02d4059871b0b5a48121f0c0250036110c2ab828107c1102617a82f30811049617a82f3024a102607d898906ee03ec20489888853121c0728255858e0502092c255024a113c17a82f308330de4204c3eb0259101624380e5028109561e2812504aa13140c684cd0ab6259420484050bc6084c10888b311d2105e171907e881303f4092825512ca0afc2028717090e05040598402880b25940c680fd1d520a24109821111664a6c474425584aa503415f80fd098a135c3198487028202cc4b28403842622ca1e5c2b525fd095612a83c5922204044eb4255831a03f4262801504aa088415f825712ca05ec94d821111d109560c680fd098a00541e282bd051205ec12a43c5831a0a2407e82f304a63e9407bc12b0036275c20480f71eb904960c680fd098a009400d801505e60f2c35586b7078a04ac03c898908860db44eb810112220afc12a825302f6088497380b3024a269476c8f51072e3d521e2c6b70d560bcc75383c51d3d0f2e17983cb1d623a9435783c51d9d0f2e012801b025601e44c4844313ae040448883cb07c304847ac43cb804a006c35a827d024a3db21e2c40913ad0ef69c9928887770fac1bc43b18582094a1d7c22105c24d9a1d5cfcb067e0d147de437387d6023a08cc21d0c9a04621b8c2f705e6169c05b908486df1b34243906486d7402420481371e890da630a861712150d9e7ff839b1de10d8615a933c86bb282c2c088b286b30f6c3f743558aa217e21a9c58120110d46253848d132d0d36873929e865b0b44948431f887a0c7608484aa855311948768815124e418446f42a592da09de4b280fb1296121c242894f07d609dc143c3db12a909de4bc895b01f6252c26282f509ae0bcc1ba855112e218cca17426b898a135c84785fb058218e2130c2f705e647ca123c3fd11f5069e0d3817c84170acc97f41d79366445c46141a99352160445c4185833a063c7d8416d8546077207dc2f301f6075c0c2803902da06a47e083351fa107ae4a782fd12b503ee17a82f31fe2061401c81d7201a0d0407d41d781ce00e20c3c2e122e5061601c8333003600540444177839e3bca0b6c16d1ff20cdc811416d86760cd4800403985e60bd401c945b02da05dc0c28186834b459c2064185898a0bcc17a803928b613341998184830f00e417a82f31f920ce47e041858ab21acca4e41778bde527201cc16d007206142f78176830b0bcc17a949c82f3037c102417785ea0bcca2440398666133417a82f30072517c0bc8ec2825b134c26684c509ae27ea01cc2f51d6e00e4096831b136d04b617982f5293a3b1c0bb84090666131426682f305ea517c761855900723adc18d816d07ae1a64764841b08322704872812d0ff100e64f984cd05ea05b41eb8ec71d6e36140bb84d305f200e421b8489093e174476289ff13b60ffc20289c3078a4554872403985e60bd4a2f8ec30666131426680388307279417e89ac82f3477ca4e417785e63aba051c49f014505d612681e082db0bd4179816d1d5e3adc19a8eba82db0bd4179816d067a0d0c7f8416d85ea0bcc7fc83392019058e24882d52219054e17a82f928f1053e2e5881511f504a605988a081f7404c0d48fc881df0d149a640ed89a6133426284d725e64cac48840e3804a006c00a802107b20f744d040cd82a2054c3a040a7a0aa2052051c2f505f2495a04cc3e70769023e17a82f324710196043855a80bf270c1ed89a880b743b4491405981ce038477681cf0065014e2f581e0809f15ac2b68206808b12fc26485ac807352542ac402da4f23a240a0400387be0f746764001800600b4708808f000214148bc86f125ce3b82016c08f000245e477083ab05560a7c92c40059c7a0efc735400380023b84282802d220a03ac002852d011e45e415582a50006080c98480390d9e2aa45458a4b0b7a396201cc001000a14140169105032e37fa001c0011dc21414016910506a6001400194c3011e3d0c8bc846b0d9e11bc29284371cae37fc72e859f032e2a6c55486470cae384c553827d14b500160168001000a0dac1b48e54805b0004282808f009e016c3788039008a10a400094c30a12014c71d8dd10a3e)) (q (ReplayFast.packedGroup 6 0x24e41b08a1c89d343b427482cf123d13b64b689f3143a11ec1a844e9a1da4a5449544e584424e12270c2c30ec912f6821890282770bd4179813b1d7a0cdc204c33f1d590c0e3859286855311dc907413b85ea0bcc7f780ef201d01664c3898508ee0d42010c3630042102409d82c709ba016209dc3630d9e04ec832836f08ea016602c8491059e0c0c1548f8082770d8c02c813b132e0aa423c82cf1f0104ee244836300421c3c02c813b0c1a482c181c4dd00b20c0c1ed805900421c3c1a889f7283e12a406080cb0fea1fdc470905520b2172c81c9299222e450456b4351897a51ca181c2cf09ba267c0a7c1111f0104ee1b1813b133e51cc3aa87d520b2053c99b89071336040423b9208829f137499d89ac8277122422f847907b612a423c8025002a1fd43fb90550f7e416499d813b266e481408385750282026c1d0413ba8e627da010c059004a006c010870d06de127c09082c72416121c902859d0aea4c741b784890276050404d82cf029e11e47c084a705521fdc3df83a0855304444dd414f933e082c44e413b826a489c2248ef51f3e3dac0e78111115900861b1805909ba00844d589ad13364a2442687db06a1008626e80590d9e0084832849f0276272c4dd82cf09da51fa09dc6cf00424194244805907b612a43fa84e109ca41540a7402189d2117c248801b004247a406984c509ae18cc02c82f505e604ec15489cb138e26dc46d8615059a402c8108ef909da3c8c18184a887770ccc1dd44e989d2016424882cf139613be25384ed856a522a047c2e3011d13a636782a920ca1bf4272c3db091a016425487f520aa1384a0f88150182081447d44e187b60ad42468369896e12a2154c3db091a01641548a27283e12a406080cb0fee23cc82c85cb222e40e445e42a988be0f6c246805909521fd43fb905520b21394944933b09c20aa41b444e585ea0be416794732532051c4fb8943021249ca270d289222e229a25bc2cf2915128e1ed84a882fb03740d7405982fa01641f584b70d9e2554272894b01f6128c13b89790e1a13b424f8444894712dc02c83eb02fa13944aa848d09c2252c07d844d08961294a12891e82fb01641f5854701f61024223405980b225e4272817d12aa12dc367827789ca123425187f520aa0d8c4a787ef112e524c40a891f20c2234202cc4e502fa12dc38682c100b213b422f849f24aa112202cc2f505e603ec13b894b211e0ddc1ba859d011a016444b44e588f611e44bc8261129d05f625b84e902fa03ec4a5837305163f420bec4b709ca13a42708903098a0054276845f093e11341b9886f02fa00cc0ae80ed112d13b64aa848d096e47a446884bd102913a6204895f12b6240c012801b002a0484083810102223c92272c955096e25e4481848d09461fdc82c904312b513864818955091a12dc387870d12e225e430b847b05721b6c42687db21ca256a26fc4e50fed137623d84791359132e08094a2897b426c25244b9890a419225bc363050f0a1c4a744b38fea1142258cf671ec63c043a58eda895f167489a44398b3644d21b6c2c50b3a1b92076c2c50fe100e6076836d24160b1c243803905ea12bc202814101ae038421c84b10d5e1aac7988f2f1df60f8c79a44b185ea0bcc07d8377131110e60768487058e050406b840508720db400a80250042006c4ff8363134200e417a89c109620a2c1b9898907b23cf2258cf311e5e0f0477d44af887200540128106887325941b6843901da27fc902859d116611ce1599236887327fc0769337002a0094010801b06c626841b689d708fa2814905860d00720bd4179879b0f3a1f543a78731082604cc17e807713120fac1bc84038a5a1a3a1b6c0ed06de122424389ff0e221c344b28a0514220db4239879910a210e48258649126209ec4e0887d014e23a4999840288e703b41b7836d13fe25943868a1105a20b1c24384d3099a131426b82e705664bcc059859d26b612ea21cc48910a2412c32489310442270498c80a705be23a21b6c9ff01da25943868a1105a2122448882b1276e27043cc80a720aa214447486f727220522130c3e909060982076c36d10fa282c4b282b501da2814167843913fe00e417a82f3085a26241f5855127520de2216c079026503b64eb80ed14150db64ff836d06e626241ddc44f01f50db61b6891113fe0a042a983bb131210b403b8965059e282c15a803908df04cc21cc74f0f3a0b9a216c2f505e60eae1d585071d490eee17a82f3010e0eea204c2f5004a006c17c870f0896127c331811f08810f86a39811126f10f160838140877b185c15a87a309de213c14992be86c70bdc179848506c50db65058965056a48dc3cd90592086275a1b1c3e906bb02d41d9412d8f4248da047c5cb040d00e601c84871416275c0478a0501db259415a928901c7417491b408f92ca00e44eb848714161b1c232845f26ea023c29682f505e6038c4e0812d07d60dd4221812513dd038e01c848714160ad44e0803908ca117c9ba8383090a262407189d705fa04044888487141611d4047852d00360054010813b09360d740e383630aea03b48dc887d11d2022406980cb1d090d8e363839d0f7a1f0c3c8884b06c50d7626984c505ea0bcc1ae85af1fea3ff419f80e71d6500e6047852d01fa134c26684c505ea135c17989d70202244415f84190282) (q (ReplayFast.packedGroup 6 0xbe41b7836300b6129c3fa87f71002415482c87a102a6019c051844f088e04dc0d1c31d088104de335869b0d3e146427440a3803600e4002846506de0d8c02d8021091a11d425387f720b2054c09b80a282a7256c4bc828704ee12f2051c039091a129c3fb90590fea21440308067014646ec81886330012068a09dc2d12865028e01c848d05ea0bcc90783cd07923ce48088e351fde456438b840102a60d444e8406787b60b3c90789b300bf0f0c3ee405b8072008423a806105ea0a9402c80670e2e40a480c83bf2079016607d848d05f226541e98059087612a2004c6b10e2d001600d806109a6131417a82f306de0d8c832800901b6035c28a85370b5e00142fa85f306ee1ac4341400980c2002200dc9db00b600e400d896d014611dc50e8a1525121244397401b8072016c05183bb13b611dc03082f5004a006c1b78489093e129c09084490fea415402f894b12be436c283811101820394258405f80b600e4051836f00be127c24483bb0276016202fc3d700bd04ee01c805b01460dbc24f8449004a006c09082c70776018426684c505ea0054179850701be039c072840506f612c4083855b0a1609ec7e48ee51fba1d2c786405b92da00e409d805b144504ee23b89da80b70b44311836f0072124494f87f51002415442887a1209618fc2e984a111de1824135805b06e222e415982e680b7121c22786cd05ee108c01c84b907da0b1c243855709a61314012801b002a176435a86a7097616b405981bb028207740838167238e022409d805a8bb314644c5426b890e0b1c26984c50bb2110c38d826b241616b4a069357016620b2311c62312d918ce51589eb251228ba311c03928aa124450e8621856a187e25b84a68c1f483c0f987dc848f091c4e5460985ea412c31f831e8bff27ac1fe88de8bb30f9c032400589a613142d7806105ea260c29d80051c9514de17a82f30a6d017e032805e8ba70ff44e145bf816607722aec3eb0ab916de08781628b571854a3a458785ba4a522c1c47b28e915c617a80250036047c21e84a08ad3433c0ce818f1f4d157e44d8981222e263a2aec5510bed155e26684c5247e156229dc981113616044c745398e5e1b720efc2ab03bd00a619d83471d55002600480291c9a0f346de400980c20bd471f80091c6d14de2af8e371b020d0c710453588fe0fc408090b080c3018401c4515a0ca0a7c155800103b913767b981951d1d07ae0f5894a89730f4c4cb83df13050f4e1ed83dd1301018603084b90b620b74a2187dc86eb110c0334367890e0f120d1c49105ea0bcc1ba844306a227e2030c061004225fc0308021097226cc26e82f505e60d9c2f185df0a2a26541e983df0276114407088010f4214740f081a31fa63efc19b8fc68a3b11cc461451580c200841b385df06e62224108821311fe230c05984c5002a46e49ea43d3803600544ca83df011204ea1b3c061004212e44d9836707b627321b3c49100c2008425c89b308f213742d882f31ffe12a43fa87c7139a0e0c1e983672056146427194b11f5d0d9e0308021097226cc2488479095213743fb905905e61774817853501660d9a26ec49100c2008425c851512fe179c2f084dd07ae16c428e88010f420b3c4bf92052866106a29ac1d7240a28ba28ec3d70951145625c80610bce178426e83d70b6251ba26ed20509b9135e7d081971ef112e61b1806086d7138c01d819d23ad0d760609052835341d48dd406585ee0bcc1ae406180c24d0403284b90a2a0bdc17981a9090a02d41dc41a9a40a00e405186cf035214dc90280a3098a135c1798633209a0dac4ed406580ca4d0225cd3410972028c01c44b9a682145426984c50b5a1b3c0308535097106a60d48a1c8a2b14549a0803901461b3c03084d3099a1754171851d0a6f14d4832451d8586134c2628485090e16a428e4515a68200e405180610a2a14d624f84488a6702cc0a0451589a613349a085d50a2a0b0c36784c505f20dbc2d4920720dd14760dd81e301b208020efc00103bd146617a82f31ffe404419b902a8a2f0b0487543ff87fe1de2030c4d3099a01842e8441b92f2519c517406180c2019601c80a30dfa0dbc38e406180ca037c07380e50d9e03ec26984c505ea0bcc78d9019200a3b2c77a80610116424481d841b09720dbc2d4441b85e6401401882f5203203ec17480250036127c37f812120823dac3fe841b0f62219488c40658072133426282f505e64d04051806501f6262a28ac2f705e6121405f83b28a0f133426282f505e601961bb806506e90d76242835c89d3248c1b0898e8147028c2748021092224e448985152945028e274802105c2028c10485068a2b04044ed450792da244c12989f289db09fc13a40a389d2008438580a3143a13b415a82b9120513b6248850700be13b2283c2f705e602d424283b9076615d41eb909681471c2c33282e109d20084367849f0146110c38486b10972137426984cd0036005424885d500be0fb425387f720b2141c09d808901b6501a283c905131e410c4c244e98042009400d85070e164c0c274450984fa4312274c11f0a2a13a2283c50904fa006c01285068a13009400d850905c2141e08f85070a2b0bd417c849f0cc61102287c47b2925142e087811112551426012801b041204841d7850780424df4274c4910a0e415c274450792da) (ReplayFast.packedGroup 6 0x18644f046338c66242430a89148c9f3ddc0cb8f988c87055426b463d8682475a31dcf83039e3b9a319c6170c3a2772311c159108d182610e93be8bff0b442ecd043109e1e84a4145d38d9a0b1c8384573899e13640ac826f04ea0b8433d45718e36423a2afc491093a126c69944638b12118c374845f08d2423c14e857288c70a64151908f08c615ca2abc2f52191151e33984cc8a77172c38445398cd6501a29bd25f028d1476363847f0ef114660e191dc8017313c6128c5f188a1234200800b18ce0ad425b400b984a317c622848d080220043d087f520aa1464163881516b648dc1598adb20de169c0058c368a33146462f8479016a30da28ccc5f092202cc56d80b5186e146425483db1889146661282b3096d116e23e845a8a2b415c40a450b89ea1e12283c48b080113a630c840e89b7007400b837a89a719cc3368152896348240ec929486d3459c207400b8aea317c23c8c45091a0f6c1c184a90fea1fdc82a87bf07420e7401b836905662b6c005881516b50da623c848d07b60da2005c575091a12a43fb905927da319c3fa9055126e24cc0e385a30962134c1718c690d92499c25580c90f22022c078800a89a74264060941e896306ec163848d095220043d089350b62519c63482e309620c7a266c49f0e0113162439205241610eca0544bd859e12e69bc8146896b520440a44b1a5ae2f1c252c2b1246d11ae088935c83b31f5c3ab41d583aa0764156446581161cec824443f899209f411084bf050d10ee16293d925a6423c2c88152884f1494847856b030501c603890a6883715ac2938152880b0ed47948032880311dc25343d387e2122c20e43bb892244321cdc6b30bde1582024c04924f20c5c28084ba800b0014414437b800a50fa1bbc00525dd0dd600292d086e70014a204371800a50521b7c00526090d8e00286ea86a300149bf431f800a4b0a18ec00525d50c16002915285f3001497d42f7800a4cba17ac00525810bce00292de85d3001425a4083800a020a152c005209d0a1e00292b484ef0014954426b800a4aba130c0052455093e0029222848f001491741eb800a4882054c0050151075e002917c834f001421f41a3800a44aa0c1c00521bd054e00284da804f0014013414d893e198c3804137826e3c5c1e09014826f0efc1e18f12825301040d340fb88f6123c29c40ad81c20502051c47f216101eea10879a80cf0a9c14e824e80cb00140568844806300c4182807a80c300448a640038006331202dc3df07b6332202cc05900b63bb41ca8eea80b70e641cd8ff880b340947798397200500e61fe9051102900960a684f10076416a010d2870d4e0caa00dc7112639005623d84ee8013522c25340058072006c0108009000a515424884a710021e844aa89cd0276272a004c01b0072009400a8261058e002419980fb07761c4499b84b92416041c35584050a31002600289550072006c010849104c2510c25387f510a20b1c002800906e6273443a91bb241e084c0f988a10252425446d40099306001600d803900420bd4246800507ae0fac1f49443094a1fd43fb905510a21efc004805900c22654825836f0c7e016c250844f063d01861dd805b8012001400d8025002a0b1c99b81070809016601c944307ae151c0f5894f07760e0c1ce85752269002601c801b000a0fa4072848d00ca00240a9854708ca1454a14400980ce019401c801b0042123400283e928860f5c1f584a510021e843fb90590fea214407280df056a002436e85150aea04f403081e30bfe016c02c82a705460d8482183fd089e232c463827d2631019e032803900360084246800507d2510c1eb83eb094a1fd4428905505ea0be44bc8a2f131e412c07d863f0346111a032c03900360084246800507d2510c1eb83eb094a1fd442882f505e611ac0a9806513ca28bc4d68247131e106c17e80fb0776483ca4983cd12863fdc16f86b5273d019601c801b091a00141f4944307ae12943fb846b02a6117c40087a120b21fd442880e501be009400a82b50dba15d400481e100c20b0c1b0805b0282078c1fe8107048a0a8c9a988ca80c3018483782992131002601c80212886123425287f720b20ad440087a1276e075a002c0650036001423580390146054c24694550042129c3fb90590fea214417a82f30942019c02d946f07fa412c31f8009048e483ca498137079a250c38b8fef21420dd40c1855e8013006c01c80210942515403082b50dba15d42fa85f30e2e00241ba80fb0ae214ec85088d482a700e42469455094e1fdc82c836302a5028e01c801b091a008417a82e905e60984a2180a310c2256c4bf894f050e1b241c184510fea4154a3785b30b720b749338f81021a042c0628791079a09aa09bc06105ea40441e690308147028c07e801b0072001422f8261091a510c2538021058e1284033805b28de050406b80e1026e3c54743842702563bfa09bc2f5079a403475a842702563d82051c01b007209842469443094e1fd44288021026e26cc16886f700ce028a09bc03900360984a21848d07b612a402d813728cd09ae1f990871fdd04de1ed80a3891a12a43fc874f05ea04cc03b920f01820f3407481351e71016e40087a10fea415400d80390042018490788152926030447f894505be081c0dd851c800b001423a84650072123400d802105ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x525436147a5858e51a23cbc4f509e617ea3c9cf4307691e1616f81bb04011dce24f86630e160b8c3764705a8da11dc5438705058e1dac51c82b315261c5454b80390d2e29123b5c0bf25ce1d962d3832b0ea748040f0474b8b361a9e1f4949a86a309f41a841d58002075202dc2d50d4d000e02d800281df0d0407744638e1a118a29dc2e30a75136e00884da875f09f41d7416589e2059217cc49d28f90a7e15182f8825313e409441df853e077a3a4c6cd26410a1e16f82868e7f0b0c9fd435185be0d420f2d43503c91cf616a93e68e7713cc9ee42f784fa0bda17cc2ab05f11cde24f90d10a32134a397c49f09a61bb2395c2290c151c869fc87988e2b1c3498e470588f611dc54a470183764f82053c0a70fe91bfe16285a70f2d18ce16286328df302dc99246538ca63c840f78fba8de71b349eb415982b21bae0ab81550b7d1aae17182ac8b7f0b0c2df4159912a007c4348211116e0564446469784de48da311c1570c45056644a85d9059e23040ab815911761a5c16f8623840608042d8835c82b31aac455849d02b2188c9ca85371126042433584d88c4750ac99b86228d574bfc9b6942b0c464cdc45d4683a546499a340c49b0a6d19ee3a9939682c300d487981608c87190c31ac18f033a3eda26ec15509ba063c0cd8e968c671674a3045d982ae3c7a2e9c2490509136616f827889ab1784102436788f6053a149c27b218909be3cc8243a0aa214434f41f9856a48da096c2b501c61e8a08fd08d28fd008e2ec8293277d007e0aa812d03f2183400f828104fe1ab435781af01c2090c1378023059e188c173879b20b21b1434089408047008c00c811f02aa225448d810f1db6073c7a6426f89aa2582121c2c706cd007e0fc812d098e136400f8635050a174c17082df04de18cc00f81f9098e136431a812d050a174c17082df04de090c33d88ba8487007c0fc84c709b218d409682c7050a174c16482e105be09bc31182e70f324154248814901821e7c3ed879d0e62214430680f70486106407e82e70f3a1cc40aa846f27921a3a121c60d135e236434185b10ca6521434789a70dc2504207bc479094d007e0fc812d04f609241218419003e246c4b0894d021e0b5423c83bb07b6254a00fc12d03f2090c124841904f6183400980190046007c355942b0dd622bc50380f713411bae16782e70f321e6c82a90590d8a2504374c49121d91b1623d933a8d5704b40fc8243049209ec3068155090e050407081af0a5a1aac1598893115e1a1445146ab859e0b9c3cc879d20aa1cc43478a01253224f2353c10f26bd1a7e933939123751a5e449826911811a0e8dd89ae8c6722bc10788e4877b41648ea41f983f21a0c09683bd11760acc1678a0109221a5c512847b246e14dc3cd810f20b224f499d827b0c651a5e15982cf0ba614dc087893d05be19ee10788f0877b07e4167867b07791a3624885e988f6129a1dec0130046041c0968683050a07e42f48633077a1a34a11890913a611eca1d94828d1b245c08089e08bd3055490585d3058e121c25d82e102821c6c07085e9035d0ef60ab81550c663cac1de9423117e083c0e88a1911ee3d047a385df0d130b7c10143bd9212274c4f0847b077919ee0fc82cf025a05640aa827b057e095c07e867b0d12043c34689d30a1e2782346c2cf2846281c24884bc8d132494a1189408cf7482c2e9867b112624b449282b3092212dc200467b8d121c34171867a8d1309a450689e70d0b11dca4941f98d0604b44b0849112de07e44ba847b2926129c48d87f704f641643d1890083f325bc00980230ba60b244ab8477292648ec48d827b05c20b7c480810712f6233c30c81010fba07e47964683825a09fc341891b12c2124487690550fea124420089568d0704b4140862304fe13543408491246e1e7c3ed840112491a0609682810c4609fc26a867fa67a1e6482a92988c470ac4159888e89ab243449682cf0562043c29b849b13790e1624786f684df25ec467803912a504b6a1e812d04de021c4a4426f870a1354096826f287a4eec26784c7010e036c2ac898d041e234c10286230b9624841348990870b1354096826f287a4eec26784c7010e036c2ac8385041e234a1c2c15709b2081494785cb20ed09bea1e8087113104b626a943d00ee4eec0968895117609bc31f852d0cfe043c0888893115619dc4608385254119fe167867e84df0b3c137867f82621d3482a81470936227a137c109021e09d4449412d825a09bc1598109287a006406d815700460564090811f251e1a041388677059e19fa340c2e105920acc33fc20f11fa127429b426f825a0424a1e801901b601dc0ab802302b2048408f928f119e09bc13882e112f615ce972939684df18fc33b868112f504b6a1e80e1025a0ccc0aa867f021e055433f8275099e00640888929214a48a212ac48704a904b6a1e80db01c24eec296815702b218fc096928f04de15cc33b82c90d061a1451488f10df22712342c2b30cfb19f417346838c7e25ec46786818df2254a096c63f02aa04b4340891a825b0554096893d0d03043c33f412d856604b233fcf49039e3b62096c68d025a20f233ecef70d191356a1e93bb02ae154c33d80db0402081417184d486cf004c01183668cf723b445b820f12d1194e0f981f11e15194674a81951ef118ce3198a25122e) (ReplayFast.packedGroup 6 0x19740a9479585c219bc38444f587f24bda213c5c308c5103633b853a87ab1c7437643d181fa09521bbc2c30a650bc6385814d240a149c177c2c70e16053417b81eb0ad60dda148c2c70ffa484c148825485d71bec21341a589ea13cc3d2402d805a0f540d286c908f61fc20d2c02d07aa069424786c913c611dc3ca41a5805a0f5424787a301fa1f343f082eb034a26d401c89d911ba166c27088a50566217491b83c327450bb61f4834e85d7114407e87f70faa0bac168848f0fea214437b85b10f8e0bb417789b507a20ff4060820511b90bae17582f108ee10323fec04d23de3e8c3d247e181fa123c3f081a513311f8623c87e08f9b1e8c01683d5091e03f40d289588f4700b41ea87cd091e1b2417882ef0f4645620d2c2eb05e211dc0d2840087ab0f5401647df90461962319c57509c1188e07285f30dc217da1eac96313aa0f5450486cd05ba1274311923729060acc48788b10166095407e84bd021e24bc83088e7042227f443d859d2655188e4b189d507aa2824163849d0d920bac17882ef0f321e6c3c887d50fbe02d412a80fd082218349b789fc87ab127417882ef03f214743cd4291a4f21e92016c623005a0f541488a0913da18cc50747378562186439b82e68c6727f44b1849f08ae1c348f488b1041e239a148c02d07aa0a4423b8633058e27a43d1871513b11f3e17086818cee194611082788c9f171c2a3463388ee278a148c02d07aa18cc4bb8291091a2722319c6330c9e25f4a49891d12d61c34225464f89220a42319c62312ba12441488477139d0f56328863313a900b6311802d0f9e0f544bb865112c50f5632789f51436127c50482ed05de1c3c8f4814d139223e416785b1091a032c1ea909f0291193e32886810212043c49789d5075e193a340c2cf056a1a044df47cf8c4600b43e78a2c8fe30bc4177849122b11f3e3288a0e805b00b43e7870b13620b1c4f48a0f09220bac178847708021fdc3ea840d0fb303f420c47cf805a48143e789b10b3628823e7c2c7005a1f3c4ce871513e11f3e9059205058e121c28b86cd0fe2127c0249279074a09541fd90c2805b1f64016870b144100b63ec838d058e121c902920b005a1f7c51087f113da12443e747f18c4a13ec17582ed029a106c7f887cb1f791f661c682eb05e20bbc89a933503d61c442ba80490fbe18343fe840b0fb21f0c1ce87f113da1f9450747fd939e1f944f447f187ae0f7c1ed89b90fca264c22192168fcb171c0a647e1891e0a42328c4910ca1193e327890e8fbf1e8c4ea847d13451e8e23b84791331194617782f10d8e11ec3bc87f70bd1193e23f865085230bc417784a70c9e1fd41488790823f11ec08f87a28f9f0bac17882ef1c624562327c2f105de002414a91588c47188c32747cd858e1062327c64f12b10c5e2e593c480930b1c243804904aa0134744831709fa1e923e5c6af0d6a1b9a1d8c27d07611e5617882ef22b118ce4b1863314051cbe080872e8c470bc4177864f092e044431187e521121d740a382950f2a11dc4b147bd8faa10423a4d1bb0786499a0ffc1ff222d1cdea2284108e5f186420846eba68e1562341c52904b1194617582f120861874884464f892e188c87094728c871e640fc463385d60bc430a847f22124a22311c2f105da044420e44118822114c2094117825e045c34545d9826a4fcc083456382d6153c0d94185830a193a2add05510a21a0a1d8c2210761155e0dd824f262a4e7222bc59d0e1a4812051d0430146213422b87db080113769e68c111a8a18746b544d38bd6158a1a7c0b5058e121c2cd936f0e9640741db921908da48441a78440899f182c230846d076e3b82009c0130e5d131e0098736898b004c2ab441b8026106a21fc01309a5109e00984268877004c21d4377802613121b9c013087d01960098064800b004c002437180260dda1b7c01306e50d8e009837086a3004c1b7431f80261d2217bc01306c50bd6009835085d3004c18f42a580260bda143c01305e909de00982e884d7004c152426180260a1a127c01304ed091e009826a83d7004c13041d78026093a0d3c013048d066e00981ea8153004c05441838026075a0acc013034d055e009880682ab004c0c141538026054a013c013004d018e0319186803f12442004019820e0952009c01302b2133c0ab82df0bb2188c4bd4013803e063400c82890026055c3888159123625d428789608033004c00f81550ad200642f1815782b225a200cc4cf003e081406d84dc802705644b4801302ae18cc0ac8895003e083426386eb0ab5004e0cd801f031a004c00c80890aa2190a0cdc01f0ca2063c0cd8e9c8ca3007c0aa86508ab7007c0aa8f85031e3eaa0abc4cf02b225d44b0847b12d217644bd949302ae246a0acc159003d133e00f84cf02b3084c0ac44cf803e233c1068158898f007c0c684cf098e05643218213041a156c2ec88ce8dd725ec467801f031a0a240abc2df0c45007e0ab86eb003d1ede2aa923482af21b40ab87b7110e0564107869710d51ede0ac820f10d6176443f415782ae055415985bf10d113ae159939482c3022c275816083273fa47d581931f091ed64289055093a051c7be92a08f670ad49ca44bb890612ea3d8c5f70ad617e23d7c5530f5b06c402081ac8f53089c8e947a78cbe08a4139445d89020e0c22e46bd8d7a)) (q (ReplayFast.packedGroup 6 0xbfc17e850d074d0e8e084811b025e01941e842738b3a088443b816704f60a8c0df83a304e619e40cd43bb8776124416784070a8e229425487f5100241543d0814702124a64167948303f22d7c3e78b4a8a8f101ca0b83bb059e124425487f520aa051c08488010f42507c06584070422151c33b82e10e660ad425488010f4220e2399c85f10da2a322a3c49109521fd482a929910021e84a0f80cb03f23122203c547080e0eec167941308a20abc15982b10fea2acc59e905501664a6412a810516a1101e2a383bb11721c342258457059e13342d88407116a2b42203c49121da043c107875902c62be43998455080d22e61dd854711720b3c61b867705c20844a098a7f05620a4c5f548b98922486c876454787760b3c248847909521fd482a92990a8e22e43868457089622d455748b98a8e0eec248847909521fd482a929916b619dc17082cf092211e425488010f42520c3fa9055028e04243288b468a8f124423c84a90fea41541dd9299283e032c10785470e1a115c2258ad28a8f0eec2488479095220043d08211041e0b3ca4187f520aa4a640a381090a8e2b6c33b82e1159221b451e4547877611e4a0f80cb059e124425488010f42520c3fa905525320b140598255188a04145fb44cd884e1c3424f84cd0a8e50021ddc49f1176509c45c8b6316e21b1c24884a90fea41543e390ed169e112c8b686770b622db43878b6516de0e0c3c883cf07de0c64220810907760a343ff8b6691871244a1384a90fea415446187f720b243b4463cc29222e2b3a461d0ed18351d0e3a1809e917322eca13849109521fd43fb905520b222e4225867705c20b6440a814719260424647870f192247543288bcc918302cc07448b99176509c24888b8917722ec5b1849108f212a43fa905521da2d3c225870d16d9151e2a38299063d22fe385814c917722ec225870d117e320245dc8bb1836043ca2c8162917f124423c84a90fea415445ec815191d04161708677033e041408181a3023a1942450c625114122ee2488479117312a43fa905521da22de40a8c1c913f0b6444f48b58566504a432c36100151bc615993b6877b123425187ef0fee2bbc1de8ac08dc70b0431886e486ab0fac1aa45919926322460e8609179915165b28ab116c612343f741a5a69e18bc0a9417f86a20952025c17f0096011c12a403d807a21920b8d34703490106020803f00ce05c20c7cfb5031e3e7a190c3210a8a1566333852a834b06942ac40bfa5ce02fc378454f8a9e054a1e2c43d086e453c1e241c98dc616440e448b388f211dc67c4887a32e221a458c49f22d922be33c8274910f221c2ea472b87f21caa444c8af19f9020608e8081064601d23d4c11b0f511cae338872a835706c444481aa915f2fc40518d16915b4e940f141999fd23aa40cc8faa8d63059c97c9068832b3b2c0ca8fb4864f0c9c035843d0d6214aa378c1dd0de222ae0f184ff03b9229e08e872c914b11ec23c8b8691470e0c23c87ed20f20e72450c7e5084e054a44fc0cb110122762f6921704d5193e24f91e8862317dc2fa853f04d507960f28310863b127c2c885a3063a10fc868458b884e193c0cd4529837e162a187c5290a420df20f2c30f0a0207922d2c5a5259d226e67894a719d1226616882cd1729225e5ce813b173d2256241836e898f0ba426348938cee09d2447c49f0e16464a206c49f0819223607581e0911313e42ac4643a0aa190a443c1bf03c51aae36781bb0d552216065920e9107078c0f0804b03452206248941c90ff164489d87a490fb0c7410140978ade025a43dc5e7089521e608e811b004d21de0b384ac90eb42ac0f1487390e62f5c65d861d193921ce89f8bd90c2a2f3a438c3c3095121be16182ad262206ec2ed486d84f6476a435c2a7256516962d2859302a521a6316832a90cf1854207423d800208f2204cebd01de10247f743fb97b632f48ea8cbe878b11841fd83c4814704040514865807e0952431c3f90c15218600e83fb03910066007801890bf520c5fc484788ee211a429d20b0f4a167438d45c18a264fb436283610aee18442e0484788f233f2422c06d087921062e583088dc3059c83481e10dc24be241fc2871e1120f600b800d020d20ee28f82048de706ec2ec80f50de5155e00e80f523e10eb68fb83ad0f490db638882c50b3a0db496986250aad20ce080873688c7172c23191e908be3c24330865b105a075c99c4831a5a609da416c277290d20ae23b847919e520a6163870b24164ebc17b8625105110ee38592d308764f64414c2e90cc2521a413d37d020d1f9e080812e8fbf09fc3168e6e8b831f7c2e047298e521f9a412cb210c922b5a028c30d00a1208e23f93ec9043126442e481f8da2431a40ec5fd103719643f487d0805b126c9664025805a00920edc02d03b51c7e016871e8fcf00b43f347ab805a1eaa3e8c02d0fa11ca60168728902f2054692481388fe18749ef441185f61042408c5410a55203e24d8d2289bf11ec26f868c8f171d543ab87410f164faa406c48f07b61dbe1c18815019616f43b7480ba67e43b2274c10109d120262de885c900f0a2c13a47ff8726423420047fd8f320f0c97447f1844209ec98d47e185464c623e6c54d0bf1119e332919308ce1f3409391410b8e170c0eb933902a51f3611492508f4709dc376465d8cce) (ReplayFast.packedGroup 6 0x109c2304403859e2e140658175247504ee08b821507b611e409d82cf0dca188415a8b93080634e2372c2cf092211e431082b51726129c7c094931002042462487a105c219dc10887328c4311e430fc4910c3d15f62488620827715f4221811707b608541eb813b0a5e226423c8d370c1e2e4209dc44308f20f6c331888f0e1604ec2c8d493188915f623c811707b608541eb840f113215f45c8849100120acc2818ab48afb085408b83db081e226423c83d70afa140c20185908c2711e400445919622162e248858585660022281c59d0166214c0b6825503c2480428185550be645ac31c457d88f20f6c2018d36881f11e408b83db042a15f45c88491059e115c20780088afb045c1ed8215059a121c2be84cd08ae109c38685c70896482c90283ff09f61774142804b035a08441078a368afb0b1c23c83db0922524c0048c4505660ac45868bf70166041412a446185820ffc0cd84610dca16540eb843f25ed15de1588008842b045c10a857718f20f74637457787be0f6c63844b3a926002a1a4d493185108561a48117092212cc10a8b6318f2205482a85678fea100463d421584e612441ed8c930aa2110ca138567192a32245b282d901461004a498bcd0fea085460e45678e1e198c0a687e508961ae42e181a50b2112cea1384b316c6321463c80a70d1912ce1eb83db19262d94648868d05b248ec7c087f70182042482c91d5222e2f3457282bf016603a4644808500fe18541b190ff037a1c921a4c349096631e4643803916c512ce08b83db069212cc5b2452f8aa207ac024921489673254254c2dd08f2100e3ee81f324750ffe160819b0dcd0f36316934f25161ae433381d68693045c1a4870d089612441e683db183631ec1ff94a2879b1244386844b183a32241e694a287ff1c3408083bb17950f363868101179a0eee2c5920a8693045c139cc8107b6323a0bac47902a311dc67b413b8aa21ae431588a0822f10541dd827307fe045c4528491059e12a43fa87f71002415482c87a121da520c0ba94670fd6144c09d868702a22d2c4628b3d27da4cec2bb857d1039054634388a50fd6519c289849109521fd482a90ed0fee416420a8151170e235c5c093ed2676159c30d85fd03b64ffa0a8c687114a1faca3385130d920b3c24884a90fea41540a3810b10021e84a4190ed0fee416420a8349056a4fb499d85770afa17f432c882f043e1eac0a8835e86932294167849109521fd482a90ed16be085613e87b48343144c36487bf070603142d987790c02196417f882f1ee215fc3d5413b877609cc1ff8117114a05d424884a910021e840d0813b170d0686167941f092212a43fb87fb0f7620043d087f520aa051c0d087170fd6519c289810b00ba1efc44b81f9177219045c985b1018a16cc1e688f505fe3dc42ba85f10bea14b41f5834916f9068609d8bb482eb229424884a910021e840fc8bbc822f0ffc13983bb022e515c167849109521fdc40087bf0faa1e84a418175169a2cf4a3385b1168e1c4499a9135168218342ba845b0aba2cea0bac2cf092212a43fa9055028e042ca0f805d0fee121c99b94890aea2edca3387eb17222e1428986c90f7e0e0c0628f710b6623ac5cd87790c020bfa08bc27328ae045c1ff82cf09221b5413983bb0952507ca3387f9100203043a787310f42520c0ba8b4928260acc55680b310a609543068e8901fa1a3c099807703422d1c07482150b3a0fac3ba8b3f1676113c40c85b30a5e0d142c2900282eb0ffc1678273077605d40b68403116a2aca201c27307fe045c1dd817502da100c1679413081f0acc55a44038fd6124425487f70d920e0c3bc8601059e1fd482a81470216507c02e87d50f7e519c289941305662adc445841282eb0ffc167849109521fd482a81470216507c02e87f70f7e045c3f5946704e60eec38d92050aea2e445c28513018a16cc7b88bb3173623ac32082fe82db02cc429859d02e9045e16383ff059e09cc1dd8bbb1712504c23c845129260acc15887f916c22afc5a6874f0e620884059885304aa183407e8249049a05b408b43ff84e60eec20a8b7309222d8c46682dd08f23e3486984a90b62144c3fa87f70ff2415482c873121da2d3c2078b7108061a1c1ff8b3905721b7436d857709650ffe5b187ef15620b0c05982dd08f212a43fa9055028e04243fb90590f7e434c31f86c904fa2d9c8ed82a303c62d942ba83831ee20ffc87f440396e22dbc38b8b670c2a43fc2ba8b6d080617c2207c27307762dcc16e849116c611e425487f520aa051c085810d0fee1f543df90d31f1a144c44088cd16da184c5b39337266a2ce43068b650202103c1f9841290370bf4397461384e60eec5b18b7305ba11e48698b6f0c82124425487f70f7e1f543fa9055028e042c0868f8d0a2622044668b6716ca104e23c80c50b660bfc7b887ed0aea026c3d282550c1a03f420944b38afa184c40d4273877609cc423855b096509ce139848f0952151e2ad87f484e7151c1dd82730922507c25480cb100234e43d081f884e7227c41c82cd2826084410794931f020ac45478b11189604241398bfa9073507c0658d368a8f0eec2a38479190e00e463c45478776124425487f520aa20542ad8c9485ff0c0417f872882eb05d412a44078bbe1e921e8c2b70c320404397868b0d1e08dc09991a90076))) (q (q (ReplayFast.packedGroup 6 0x52406087850956042416f809303720b1c18c82212316104c340871a8633000c04987f5034212441679055029203043c288010f42520c23c85851591087e855928e8373124416787f520aa0524060878508f21c742258243086d06860498491043e000c0dc82a501260c64447841504e6068465c438b84fe021c8f041a18fee1fd442890550d0e096c2488479272e499c8dd92a1021a042c6478967193606845764319892203dc00187f5058e121c36682df092211e413982a5191e0fdc110918b055a07041c584130e36127c33b88b10b620c6421186508827121c902804507fd0fde00182a506b31fe4398874f0fee1f543bf8cb519362bb43998bd4854b0b1c36682df0166418437982548373024c2488003043e1fdc82c8273196e124423c81b905be0b0c0dd80b320de15d410086dd01820a34440421f875a323a0f4c273196e06e63f78aec812711e40018093054a06e40f587110b9214fc2fb83d7271e507a0dcc359092206e420083ad059e30fc18e8d1e8373210424884790fea1fdc82a905921da06e4636911727da18cc57041b98fea4154255810b021a0b3c40087a1290612440a490ed0fee41643df88510d0e11e40f484150d9246ec950851308260e0c1ed80c50b661e443008659105e20d41fb821f037224fc5e481a105fe0afc4518ade8373416415a911703721d02209c479187e17046244359892211e433584a7059e12443fa880120aa1e8425581492906042406084ad0f0a2b2c91b42a59082124423c82a503d64cd489a87110b9214fc30685750aba17dc1eb84a70fea1fdc82a88510f7e1f5434f8ca108b631da152c491054a0eb42008c88854b21043438491082a1fd43fb905510a2416487682a51856231c48c8c2923764a8427085130aea43fc2fe86590fd2307c30d8c1d0b661f42152c7f720b21fd44208359054a09f49fc8cbf222e2bca1acc7f720b2210423c8359197e2f6c88b82b915e618cc36e43598fea1a1c24884152142104c5e68bd906b22b02209c7f510a246ec950851320aa4e5c085810d24ce1b2424890ed0fee11e4209838307b61e443008659105e0fdc0518af112e60682209cc9301463222049c00301261a4c33384e3092211e437284a7059e124423c87f50fee415487684130b0a2b82209d0550956042c0868491059e052487687d50f7e214423c841523764a8428987750c820024159889115aa104c31e4775892211e462383db0ee91b962488479094e0b7c27182c7090e0b3c24887f51002415412187a10956052408480c10dca08848c5820504f217243bcc67103ae0dba372c2cf290612442c28acc8d27024c248847900061a4c20684a70b960b3c24884790fea41548768149018240e400480150ef11a4e04982cf0922000c34986e501ee1fd482a90ed002a31b23bcc2b315bd1dd6628893b03422b72349c2cf092211e434980f70fea41540a480c10f0a10de0048015085f0acc59b40938922000c049849f0c9e14ec206870d0cda19cc21b87f50fee415482c90ed118e0fee13584e08127000c24884790dca03dc65e87f70ff2524c3bf87d520b21d3c3988c2b05be0fec36682c709c62bcc650873317b6088415681c101260d44068811d2272081413c82490b9219c40eb87a48127121c36682df04aa1ea406b80e100ca0474102807504f2024c217473382020f44086812e87f70b7c65f83fb222e2bcc392c1bb253608f42df46e580061a4e21b82430fe9138e05984e2895b09f48e3431d856a4b320b9c2e303760c74256817310f9199e386864e88270f6c20946438922132a21ed493179110de24880f6879f0aec3ff43198f8e41541c183cf063210dc21e83ef02121e4414a81468c7b524c56942178b324b3a0cac195042e3ed2310c19b25ed15f668b853789220052251c2b3056a2c1205fc2c3017d0c9e333832688cb0c94408445d8d8e11721d6c4790945092e0158464847b092c11e4047808e0eb2285c70b1061139e15e886a89a713cc26944e3858a42521b6d33106d9118e3858462899b1c3c3f244678e1a119a230c6930a150a4e16f829286e70b7c1b941db89ce076a207c4e30c790f7e1678536842b211c10a431f8166095210ac00905660ac4583816d17e104ee06b817e822f00546774003863e0f7c09d821516fe0b3408b800309220054677846108ae083c57c43df863e045c09d83dd091a2dd440a90550fea1004661431f863e085408b83df02760f6c5bb82cd08f2000c24884a710021e84a41820f04222f7457b808314d50c7e10a811707be04ec1ed8b77059a11e418f8ccb056a1244004431f822e0f7c09d83db16ee11e42078491199a151c253413b863e04ec10a84cd19de14be23d857c8a07190c40a44cd842a04ec18f848d059e133445284ef170d1336167848d102a41543fa8401282e13bc67d4403891a343c1e6c2cf00290c7e09d821508062dfc1668491063e110c67685510e220f346748be308ee15da18fc13b08062dfc1998ced063e118667885471135100e09d811707ae100c221852f091a2e1440a90550fea100467b4403822e04ec199821507ae100c18f850308c2515c01c884688c30b3c246846100721614559446197120dae065923a863f127c213870d099a115c22585c708c20a14163920500920c7c2ca85dd1f8a3fb40258fe91f0a14341b544618e1a) (ReplayFast.packedGroup 6 0x1c9c3e8413b8afa10dc02a848f000604ec0b9867f0de22c7a0b9c4790ace11e43788ad706c22c8c99b8825065904ee21b8055000612a415f82d108f21f742d881730d9a04ec55c82b3069905ce23c929f0fee4164196863f02e60a4c325911704262a72325c2d1091e13bc591417382e62ae22bec43708f2000c2be864b066611e40b6949318b119fe3cf87db0cfb0eb4692464b8afa10dc02a847900060ccc0b680b3054a19fc3fa864b0cf919fe23c929e8cfb08842ad8a4704f61f84834464b84222e8a0b6d33102d917f636690608afb01542be847900060ccc23c85fd1abd15f602a800308f20ccc24784790afa192c3cf87db075a100468c464b85a20b9c15a949318b515f624784a90afa1e7c3ed840107f22e5a2bec2d105ce0ad41fc8ba68acf1e7c3ed929e886f01540018567086e15f46048479069a4a7c15987f5158a138c2ad8b428acf015423c80030666159a2fec2d1291d16de00a8d5e8acf0b4424785670afb11e42bdc2b10699159e00a8c0a880744cc9dc81068763047c5b843a18c5a0ec21a4c63f0525090632b824080ab01541a48cb886db16dc610434980aa000c23c8333194905ce88b8ba680ab11e4001805502e6487c1d084a70fee416423c8349086e2bcc88b84ed197d0d261fc836d09c20d241fac5750dba0a340a743a1a43e0e8457484ed19520c6618c87ee874311e41fc81639842043c0b1831987b6322a07fcc93222e2b9204dc07f01d1015623c800302e6487c25387f720b21fd482a8403063210dc65e8af3029e524c86d9117059230ac0608cbf090e0b1c02a8221231608142e4871e80ab11e425387f720b22bcc88b8cbf0fea415486d814f052a04443fc87310e9e1efc5ed8131025e015407e80ff0852095404d8047192a0e0c1ed83a10fda03143c880330af60fd411880250c961a2a21bc479066504ee31e81c1040a034409d431987f2138c27085750631100e23c921f094e1fd442890550d3e32aa0b9c479000605cc1998b69101a322a199c2dd029d05ce5b980931955045ea498c5c81270b640a74003822e159c0498003066605cc2488773059e505c251800882e70ccc00181170ace024c0b98403086e2c1c159867c886f000c0498567022e0ccc0b98403091e10dc159873308022bea21bc0930ace000c1998173022e10dc201c2cf06e63444247813f02ea00220b9c0930ace0b3c1998117080605cc99b813f0cfa123c2be8477001105ce20180930ace0b3c19984a302e617f433ec2cf187a199e24892cc8bfb11ec04983330ace128ca4644b78bfa076e0ed93fe8807000c08b84ed08060dce33582df057e09f41b98221269e12b4453918b02a6046c17a9373271a009c12881c10479100e04983330ace128c444848f08064ef442e87990f3e41543ed840124ce505c4388ce88807123c25b840117c90cce00181170ace024c1998403054a002c0ba94928afb4e546184437a72a002a201c333037602cc16181e30aea0b3c9168d0e866706ec05982c303c615d41fc836d059e48b461d849121da41543fa840119f505ce61d93951a2d0546225840d0e3904fe15982b11585045e2b380930006054408b8403027e05cc1598ad1292611dc57d4173859e0b9c3cc9055092210da09fc2c7037602cc2e0825502e602cc12a81c7090e1c6c42985d30e7e3a247748fc51fc6063401b908b089e02940798333010e1d147af8ea90e7204fa201c1170126159c0a882cf0006138c2018667160e0acc2488009259a11dc61844038126159c10a82cf091e024c2b3826915a20acc42e93b728261e6482a9267078630ba10acb030566100a08bc0930ace05441678003042a15f433e8491022d19f624f82cf0a76172c31f866d0ce60fec251840305ce504c33e879907ae14b482a85f30aea48b494c8c3a880719fc61c43a3859e4b3210ac48f05a200546898269187505462b380930006100c152821516020acc24882cf02a2002210ac0030806159c049840d0746124416782148747000c2b383a30f570acc34b43a38006100c15285670126090c3a6879907464ef456144038ace024c3d5871d089615f424782d1022f100c08b47ab8ace024c00183f9081a128c34b857c8acf024c64080930ace306ca2c94928acf000c2488093081a321c12185668f53509ca498c1a8eeb0b3c3a1c2b325991cce3fa905521da30da2becc87059e15f202fc2dd00be48ea38fc3ff06df177c1b746e5810e03a2349c0d104091a0624382c705c6127c36786771162067c2e681c110c2194408e867180ca05fa32cc5c9040918f616f91208c6749a409945a9858602cc83785a90c430b0c0dd80b3115517060dd85be8b230a4c9cd44ed83d61c442e4853f08b7081406f85f687f30b7c16181bb016622ac40f824f20fd0e8e163848705be08848c583a306de075c1fc86710c410e8e16f85c90cf2081432880d10745068606780d1004d024e23c84910126068422d83ad0b21116e0d0809309221fd482a8437a1da002a211c479018a0e847b880370e3e1d0a1fbc205019e03441b1417385c605cc379431989221fd482a90ed184e1fdc82c8c2921fe185460f41a1812612440d083ad0373100468e41a183420b3c049849100061fd440090550f4212ac0a49483021203043c281b90cd613b42568ac9042629520dcc0030922068416787f520aa)) (q (ReplayFast.packedGroup 6 0x11e02390550fea05d4a3f419d8e1a109c1ff816d897e0d32098c055007604fc2488003260604c4a0b814f051a0b3c6428c830ffe31ea098cd01079a31f201dc03b08ee000c02a819d18f6094c5f24047a8e650e494a403b8006015409f830700760674a3f87f520aa121c120804708760c62023c00300aa0c1c01d819d0fea4154a398bcb02221fe4398874f02da4ecc09880fd00ee095405980e5008e2b8c13980330462057434791c514bd067663e8be7059e12441b694828077121c163813f00aa000c386842708ae119c0b19205241613ec14384c5009617848ca8049089240dc802904120523e7c286819d0076103a183c05500060c1c67f83b1000601541838cff28fe1fd482a805528e63202183c13f00aa000c1d08307076311eca13825317dd0c1ea3f87f520aa0c1c332870f1e120902183c30702da047ca398bca8743340463e8be7004633ca1c7c66f050e075c371434d8b8e1312183d47319090906a39809316c505b6a398c82827f04fc02a80031a06321c1678847029d04fe09f816d00aa000c1838cfe822b123c16b8657022a114c948416d827e05b41a6824100aa32041c783a1075b03f41f0438f80aa094c5f54241869a0904199436d8f3e1f6c1b6434d8006015409f8cfe860f01541998477268a30c20b6c055027e0ec423d8d0e827f05b4423813e85ab0b5432690e282db05b409f847708ea015400183070e22145c5f2882b0b0e41543cc93bd28b10c1e09f8003105609069b688b282db505c09f4115860e0454120413f8006015409f8d0328fe1fd482a9473190d04fe19983ad027e0e3c02a8003069a0acc0b68afc827f0e3c02a8003077a12bc09f834c877b0ef4a3f832d1002191c3d093bd17d90ef62bd8be6875b015400183ad0762159c68143b1875a000c02a833305a2123c2778d00875b0154643838f80aa000c1998c7c86db100467943618c8630821acc061226507a61a88140803313142e3829703ae207c897801903890756290845a832b109c2e591e9107e117c2ca87970be103fe2a9827f0bf21ec42ca824727561aea07bc61d27d10166591820f174d015607b805900aa11e4001856701fd044e13d934a81ff11e424880ff094e20043d084730225058e213870d107e1654847411388f2124425387f70f7e2c2445483db059e483c7c080c90216108c2ba92050e1a2c7a07fc491058e115c059867d04aa1fd440090550f4203fc15286ab059e4bf4a419299178503fe248867d0fea415440b8ba281ef01642be80f700b2000c23c85670a5e2c8a07bc0f700b211e42b340f780b2015400184790922044c07b80ff0b52173420b4113892203dc98980ff879a2e9a07bc2cd092200544428d288173171c0a9408f801e003405c817e80b3000c23c8055011e01649be848702c603dc23c848b094e1fd40a78295091611e464d83f10f220e0c64740f7884e1c341ff84bf0b8e1124262903d02460d847b582050226036c0ca405980b2000c07b84790916129c3fb905901fe0e0c0a7829522b20fc45739117193d03de5748ca90922445c42687db01ed023e23c805500b2058c04781d503d20c66001870b2416481431585ad0ad64504091814f02220b247b586950e0507a623c848b06b2129a0eac08f02c6016424581e8811f058c02c805508f20c6416384870e1a423c2ca804b0916129c3fc874f0fea41541b6846708c60754378808f0e4d0db638682c7090e1b9c306908f0b2a109c24584a70ff21cc41b68f09107e18fc0aa8521050a5244345819314c90db6306848b094e1fdc3ea86f127d21c9a18cc16300b211e424584a70fee416402a80ff07b6230c049831920be172c2a2864a86330e0c24583db08f2053c14a915907e20ef464f416380b201540018ae902c632a46528487058e1c34213920b211e13ec645849108f20f6c1d6836d0fea20fc82a881516d1058e2488318811f04543f3405980b2023c001805502c632941c7839183760b8c310887c871f11e41b0416388f2058c9898361a9260e3a047c05900aa000c0b1847906c2023ca498c24811f06ec24584a70fea415438f808e86c311e41b0869e871f024c5a743618de2115c32585350e4d075645b8b4e82c711e40b1405980aa1b3c1d89061076211e400183610916129c3fb87f90e9e02cc33f847901661c9c02a864b00b24c0c1f8848b0006112438e8ef50a3a0e0c1c783911921016623c864b0166416402a800300b20fd40f0405985c20af411093110166085c14381d51dc24314170827d048a11240a0805908be049c2f387088e4f024c5b3464b81262dc21d8c4790762192c24584a70fea41543c2871f8182436a325c00317a20a9465480a3192d0ec602a800306c20b0c05983b10c961a7a378c09316711a7e23c809316d9192e33284790916129c3fc874f0e1e049c3258140876302cc23c848b094e1fe43a783b10cff0954325c0fd27650ec60498b3907622dba1b0cb6908f204eea0c81178196322a02ac13b00aa000c1b081168c270acc1588acc822f11e4167814f022d0d860018055027611e42b38361164a15f616784910566184a1b0c47906c2159e24584a9894e1fd482a947286c312441678361181a019c54f821117520fe46b04067816609ec0b3906900ce06f41a8843780fa40b21b0d4830f3e1f6c1d68d2a827711e4199813a82e7) (q (ReplayFast.packedGroup 6 0x6540aac70d0b9605540eac1d51e11009601281cf87a21452012c019058e00b401281cf056e30545e984eb17890ade0168019058e00940e78195856e0e5c0ca82b7072e0adc39e869718450e5e22d8cb2839f0a1438681550762036c32c4195995e04d69ca8c60804b00945e9820f16890096016804b00320a140129205035a15542ee844f1efe3f740e78ee5026a035c7998f0d020207cc5cc4025805a1c340ca8caf004a35b20cac02d0e1a065400c802504d2308a0cac423176100662908aeb17a60064531815d005a103c0ca8cb305be1b3427682c700960a2c6578c99072e1864080874b083246a4861877d06da42a21cbcc7f193201240808f7b1e4e3dfc09a844f1dbe0fac1cb80328a4300b420781950a422cb400c84ed05a22b1c158828b071d1486159802d081e065400c84ed05160b3c109838f1549103e2078aeb003214565b5820d14c5103e00c840e89eb084c552440f87a22aec1088a3a87a3083c1098a4881ff103c5a24019805a006407f84f507a22baa285c2dd0a290f460ca8cb3191a126416f850b18fe065465982dd195e2f4c64c810109720434121874d0efa1f4c41b83d081ff1c4413f8553071603fc0d893ab01ba1b0c29c84468a2b41544289267272e03040848205265a087a27ac01909ea1eac563850d85621a5a285c2c70e9610649b7804d218644ec90e9133044e055c13c44f5805a065416784ed165a30543098d6d09ea1d2c17d88331a9113d60ca84ed1ada30542af8d0b246e0f7c3cd879d021a1dfc3ea874f0e620f446a44473893a1dba00cc02d0096006413f85530359006600c847316d613be01c8c8c88e70064012c49d05a211cc55d8b4517322eb415993bd0c3204043cc879b0972479439b885d20aa1dfc086810b0c8a19045c79267046e16cc061802488e700e41078b0a88bb3ca41da4019805a00645d88b2d0847083c65940198e1a0062016c02d19590e9e6598269195d09be0889146808b120c149827b08e6125ca35402d805a108c6b4849d074e0b7c0228d0509060b1c20c80fd04de117438d920b097a09249b5426f884635a41688c0f2906108c6b4826f074d108e59382b309de108a278c49b074513be59383a71a5a126c15992ff059e355c33b923707be1e6408490552526087a262c3e70dc9128e13e84a289630b04a448570892f0b041718631092d128e3168221048e164224bc2eb218911e624b880e85d7120c1758519050d030e06280c3171d11ce2c785a1050d118e08784bc85df0b8c24f82ef08c61c22233c3e7100a1102231c5cf0b9a22540cd85a109ea131a177c2c7090e19b433982eb098e14640fbc5a11129011659382b303ee0b3c0228d6905de4e5462f42ef83ee0b3c0228d69090e0bbc22e83a685df35a424e82cf164e0acc6078253290621741ef8d570f3216c4084866b20aa499c06090730566107c5d54045871a1c2c9be92052416303c6a1804505de183423e81010962355a22ec2210c5a09f43f8939a88b74ed421dcc650abe4b320fbc1f7005b0b3c5938c5f056600b4696441396b20ef462141f783ee0e3421d871b164e303c10782c104422eac16f918b082510ee0fb82cf071a2c9c6968c0f05660b9c97f87991aae41543408815175507de0fb82b108470b3c173879920aa002c9808d2c83ef0e3411781f7074e108c33b82cf05620b9c3cc90551a5a126c1ef81490212030410fc2df043d012e163848722d2012a211c2531aad107e1de8d2c874f2eac1078b2686030b3c15882e70f361dfc30c883302020c04278823686030b3c15882e70f3a1cc43a7879b0faa186441981011036215c1808133025e1a3c286821100ae0e9a207cc1500722fd21fac41f21c24ae21edc2b1077b145491b43bb80b62c521d8c70d1e12055429081b082ab109c78491e908be05521c7c72105cd027604e8728833b1c341dd4127884e1c340ce81270cea0e3a0fbc71b03ed0e865d580391a590db615387e086cf1c2c1b341f7a40a07dc905436785c610ec22f91d90dda1734285434d887e13d218fc48103510c661f8886685f3124c8f5425d84ba0be2183c70f2325071600781c485e70b7c13f8247278d0b562a585990bf10a563ae845c842b0854194427385821b9c136c6310c52093c10241958e1a0652120d067046d08c6145863d0511085603885270409003600680d284173f1477483971fad05d616186aa82c709b41794019a40a165422b8487084e0b1c36782e1033a058c00c41318a96054a01dc13f023204c401d8055000605d4245937d022208c412082730166082c10a427384aa03f425e42418416320a118cc1b25fe0f8415980fd063e2b420bacc331056524a098c1190076015400182bf0262122c3d482cf02ea524c96683e108ea128c07e853282eb0d9c61d41319a0230cc63e82cf056a199a08cc131007604fc02a800302460b1c24381190e1605d40888f6b0f963d7a08cc0550076000c0ba811102322f045f6820b85aa114ca49411984a6306c08c8c8282eb30cc5f38c7d021e124415883de826300ec0018055026205d412987a882eb2f042878bee826334046198be70572043c24883df18f9011e23d93ec807700ec09f8055000604c4243819d0d9e33fc023906102ea11dca2c820b15f505d60888491094e053c90687f5052a0b3c3e48c7b07e20f4c8ac83c718f1) (ReplayFast.packedGroup 6 0x169c1f491af058a1f8c0de80b720de0cac41e91ef01a6131201bc019005a02dc2d3803700bb4cac3b54037803200b43b58019005a4a1c38682c50b4e120c05b832b017a1bfc0f082a302d602dc837921d0c72221c301870908d240741dc83e7234500b602e80370032138c01680b304aa06ec2e0823d0592095497e817501fa317c0878d69093a12e202ec08f00ba006404f802c814b0a8c0df8012811f023c02e8019090e03b4024408f80ba00640598255011e1c6c429859d0ea5023e02e870d00910176016801900ba18b414080b30d61017600c802d006e01740b380b304aa023c90581030b7e174c21b81a280bb00b400c80b32656059c2df86e1006e09542e98853014a040c04781a300fa167415180fd025e1d3482a81af00ba05c424490ed18bd017600c8853005a02cc99585a30b3a09540b385bf037e03f42a48153069a0172052c0190b3a00dc0878c5e806f006401685fd006e006401687df013f4cc4024ccad175608445504037818a03fc016822f0032071c059825500ce214c024824924023f147748f85006e05943b18747014a027c105808b01be3c4207fc019005a031438d859d01660954033875310a50316016812700320b14059825501fa041402ecd5707c21e1c16c8b6a805b00b402e801909c632b202ec019005a138c016805d00320a940628c0f003202cc0dd85bf02b6095407e82b1043a08cc3bf92b6818b0d9c5e2850d18c9017600c802d037616fc0ad82a5059e02cc12a80fd018a03fc429860d00ba0ada07fc0190166095416282e30de503161628bc505620b9c02e879b0c1a1dfc429823304361aaa016c02d018a308c07f8019095e115c1d340ff995a031601680c5178a303c00c84af08ae0ada062c019005a02cc12a80fd05624b64a41879d0e9e104c087812e805b00b400c84af005a03145b5801908ae0272062c02d018a1bbc16780190b3a02cc12a885303c203f4306815b00ba03fa062c02d059e00642ce80b304aa115c42981e101fa3054306815b00bb0ac412082e6805b0e840168019058a01746598b6b17a631fc447932705b232646518479191a183423e811101964fa40ec814a80bb35a400c80b304aa03f444783e11aad00b66568d65003202cc12a805d005a33ac5f483db1705017660a8bb10562107a016c87f01fa0f846ab8487059e1b3424f844b116221842ea8107243a003c3d281c907de00b45a28b99290611f4a2284e8805b303c1588301077a346a00cc02d00320b0402e84830b361c549b79489018a2bac5968b29083203f41248b0b0abe4db49c184bd00722c7408480cd157503160168019058201749b7860d0906166ca448141018a05246578c2305ae19249ac9361106d0316016805d0032166c0a48483291203120a4c14905660504168802d00ba0b9c3cc885107d212741ef92a10212073e31f834e82930acc0a0801900ba120c016859b2912112416083e90e96106405a80bb0522040c1db849510ba0e241c385b1004e225403f830f08c90506016801905820174241859b29121c546598149041e05020a4c02d00ba0064160871519660acc98e820f029104d616e86c9036e16f4065874104ba07ea066c2c126de18a4318859b049e22bc28c889480bb0064016933700ba00b400c80cd27060174594802d00320334596936d163a088416086cd090e2c2c01c8abb05be090c31e918b106e07040e282790c7e19e409a83fe819b2ca4093819d15b20eec58e405d805a017499b801880bb01740668c23195e073c1348cb2839f0064016819d194632641fa80c1191a032c5b585cb0409033602e80c5995e006464c8487005a049c659822105821b340668ca3018a2dac16f863d231607040e282790cf21de20e2c11d023619c209ac7610d16030430684070409033616e864708d503160168019024e02762778cb280bb07141078141059e0acc17381350f321e6c42887bf20aa1b24159826924ce4e5c95091bb019a30d402e810b0c8a19046268c4308fa0e0c1e180c5013905061598487059e0064160802d03d6073c90592050c6218a40eb824f03aa3194087855f097203f40a080d704e5073e01682cf039d07ae5d68bb116b206745d0805b1731073e386843a838b083c00c802d039e482c902862903ae02b40e2802d0032049c27a41cf841e0acc0a481c5859e0acc173879b0f7e1e6442890550d9212741ef926723764a84066810d02161a5c2898bad17062e645c780c30c8211f41c183c3013b16cc17f8f71073e15fc04e4149890e00b400c8127059e08841608bb125fe0b7c8c582e71aba1e6482a855f028e052408480c104f2081433c836e815b121c160827b0a8606b40d892270159065624187110b3617ec312931d05324ebc213827726c6054a0aac0cf2449009693c80e8803300640168025087207ac99a860d02aa2bac5638ad915fe2c54158821d020211f411a877d0f0641543e293e9163a133432a8b2c82ab00b40aa84ed00490556012802d03d614fc89a8589266a012c163848700321b340aa82e5038a0504070862303d614fc0ca94af050507161168557055a07140834195835a073a0aad33503d614fc89a858909f61c4413b84cd0b8e15742fb8429107a429c2954025804a006456c8ac72146132c58a402580320b1c016802502aa06549ed42b7982209a460a4195858e))))) (q (q (q (ReplayFast.packedGroup 6 0x40c16c929520aa1fd4049850708f60974a23410380060b0402a803b083203f416c848b022212e2053c5f50bee016629f81a6800700ec0018055014e040c08b805908f60b6491d8f810c1e032c0848d2b075e524c620405982b634a40ad83e90072358c38780590b3e02dc11e82170a5240743d1411782b632a423d813a8207029c0018055022e040c16c8491026a48ec25380cb0fee416468c8d27251234a209ac47b08ee34fa081c2c126de120c2cd83e9083202d42248103076e48641c48387005a05fc44a83250a820df208bc0a700aa0b6464b8477022e48ea085c3fd10aa216442d87710eb604d2053c003014e08d4085815b00aa05cc0ce847b08ee08b401c8d54833b124490784a701961fd4107855b162105ce0ad82d909221c3c0d281c5029a110c2d88015039e115423b822d096a0f74669410b8006029c02a819d0486056ca23823505b2124491d84a71f02032c3fa87f712a232545728c9310a2416436483852926042c0db82bb28ea16ec2da835f0c3618440b9419d82b6511c15f934f05b2124438784cd034a069c221923b094e0fa420c80cb0ff24d9407e8c710e9e10b453040a7833a000c02a80a705521c5c15f81cb05490aa602a8003033a029c0e282a5839e11ec23b825d841e2c6a0e7c2d90922483c065820f002a2c3a0cec00300aa06740e7825c84e7032c649425d8486511c38b82d90922100491d87f5019621441208c95237616c4a5241cf85b212441218477080248ec7c087f5019604241f48851192a073c950425b807232f2121cc89007232820cec00300aa06740e2944705b212441b582419922324c64483cf15c908f615182990fc506969a7870f0cc613340a685c3034a054c2a586b8846b02d415f841907d2167c3f1821703aa07840df92c508861544126865d0d7d08ce2e181530a9617e20ebc2c10e29071624f86cf057e106405a83e90a52167c3f186f9235e085c273843f0546093426783750b8e1c22053c2c126de0674241859b07d21d2c04780b5083247bc80e83b7047e11b41c4838703ae05fc44a82e5064619e40e2844080bb11ec23b8d4c8007015424882d9014e000c01d805d0b6e3292001c003046a0b64248823d102a41543fa8232845b11ec23b8d1e80070afc0018419016608b211ec0151a6908d616c94472476032c64740a7814e083c5868b1701960aa2053c491191e029c0d14233880217a46a6422d8b4e4cac3b241a38802326a0cdc57526c904662e181a480ab015459c81a30336015408c84390a5e2d2a0edc49f060d068e02a8b3902320b3c2488b49002a2d2c163819b0e2a166c9b78b4d26da2d0c1f480b508321d2c90c830d0a0218e48998603069d066e02a8b4683230644421405580aa066c01d82bf045a076c0ad80ad241e030411980b325ce068c1f4810303aa00b40744233892200ec0ad80ad094e1fdc82c82bf045a076c90780c1090a02ec1c686870466088413e8235008e1b142ba860d09b6094405a83e90d4e0edc074850523460e2401642358fea0b3c3da8bbc8467124405684a70fee4164a4982cf029e2d8411a8b5f11922abc19687dd008e1b14289821b8af212da0edc15b015a12441c68687119a2dc45b9821b16ce1b1c16e833304b609f420092910fba48ec3fa87f70a260db482c8b65079216cc3f191591562503c1f9858303b603ea116c03b02b61c3c9818233045a086a11ac2cf16aa0c745ce42338b3e0fa41aa81d4845b0b3c248822d08f62af43a18b5e845b0b3c2489493002a2d7a10dcb710a1e2d3a0cdc055045a2e6c23b84912926129c3fa8b5b04fa2edc0c8c2dd0f6902b623d84771739015601d8055033602b41f482bf016a106407e82cf092200545ce84770802483c3fc80c10e9e18ca056c19b00aa023c1608715059e4dbc2cd848307d202d420c9219076e040c11f8249244e0e241c381d7005a225417280ad0a8206442488a310e0a161202ac19b00aa08cc5b8868d0fee1f545b883e916de0afc20c80fd16ce086c30a859f082246ba119c49100aa0b049b7860d16ce100420c874b0fee03f417d87bc8337066c5b68491059e00545da421b8922086a0cdc19b0075017605b85a700b9066e241822d0962163c160871b0dce066c20c824916da12441198401173508ce3fa905510a212aca3986e902122d6c13a863f0cf24a845d4422d96da2e6c23b82cf092210040a78ba30fea415437484ab16b604243e7421b96de2d9c5b8940f0ffd015602a8b62841706b43d6940283db0f943e641eb878e0f4a0ebc47125c1075605b859f28a21be20e5c59f07d252943f185f9037e147c2ed41c98906169c25841a3837a42ba0b8c5a502a505ae15a842e82cb0e04978415b8e22120c28b4143821e1e2c0a181ef03da1e220a4c3e90b3e4d920a0c3e9016e167c3c986f8824f0ff442d875b1eea041616c8e7081ff1c3c2e585f681e70a7c10140ed87d25022062c2dd093a1b1c37b81a910aa072c3a040bd80de430493e409fa8ee3aea01bd2e323f50036007800c805b021403f8026804313ec8fc85ae80330064162802d016e169c8378483250e0cac04780370e3612c42eb934300421aa4348809f107a220c95d876b003a004407982a301a6100c2628803210a484462b8f5a813f0064016848306ed00de00c802d250e1c2c01b408f8ed6120c1bb86f902ce) (ReplayFast.packedGroup 6 0x8bc00181bb0fc6001401d822f00060af40dd80b703c6164c45590690156022c4348719090a4b9c05f873f00560d4435e844701a24d3c32e817110761aea045c03b000a0af4117800303761f8c1178003000a00ec0e48713057a06ec05b81dd000241a4118802b02250016002803a80eb1f74948923b27623e02015c0ab022e02d41a880d1013500162488075059e005403a802b000a08bc00180cd022e028423b810302b63554981808a8207354c0eb8d5081430afc1679493029e3e0408480a102b6040c110827d2271040e636884118b5028624882cf1f02042490780c10142088489c824900124dbc1598b32819b01d40158005045e000c06684770206056c0458b1b06e60acc97f8d3e820711dc58c82b3272a31443f882130e090336117800300ea0b3c90793910fb902860e58c6a80eb00ac2488005045e000c03a86c70daa11eca4984a70fea1fdc82a87c901420334081910f081a32741208ca70222436c0f582f88207172c82c8acf184e307c15d83090dba30842ba8102819b32f46158ca106e60b7c655811120c618fc28440a1892201d423d84a70fee41643fa9055292600ac1c6822f00060b7419987dd25224e5c31f8513021202845678919183e0aec2c1821b01f501d6015800500ea03340eb8cbb260630a4a239492819b32fc0ad8cbc80eb00ac002807508ee511c99b8c9c80eb524c03a402b892203341e680cd0d1a1fdc82c87d508f6524c0158005045e000c08b80fd02b2058430a831928ea2b3c2068ae882c3172c34687f520aa307c2068c97271e436a0accaf30b563282066c02b09220014117800302b20afc08b80fd07c212f4084810f02c211dc066808b026a10346aa40cd8e2a4dbc62a8d41049203320b0c491097a043c1f082cf0012483c15980c1039605ac56f840d164505660158005045e000c15f811702b211dca2387151941056607e84912926129c3fb87f90faa1d3c0ac8c29197e10349d98ca882b303f415f86cd0e2a4dbc0c38c2b19421834314823f04920b7c904830504e219e4655402b845e000c16e8269005611ec34694a91f024a443fb81090c7e41640508acf183e18542c1402b84d24db42488005045e000c01582bf022e03f425e810902b211dc0b087f10e0a084c58d936f04920334589416184d20b742488ad5056648dc42e94130ffa30fa0acc491097a042413482dd24764a4400480c10c7e0acc05081cb15bd00ae002822f00060afc08b807508ee511c60f8c970d9a4dbc0c382df044218a4124802b060901d616e822f00063e0491d92910212030431f807501430b7c3284075839630a2002c03b022e0afc03a8005045e000c0ac80a108f6524c00582df044209f48c582f504a244e498185090212440438c863f048e52540cc914902de2aa2050c159022e0afc03a8005014208bc00182df044209f48c582f504a244e498185090212440438c863f048e52540cc914902de2aaa0acc075000a08bc0018373014211ec25940a1892232dc63387751661022e2488477288e2c6c3ba8c5280eb00ec2418005030e08bc00182c10c5a12ec2c784a3022e03f4248807508c6002a03ac00b0d0a326a002c005007500ae33c90c4800b00141178003015601d415f80bb016a10641a880d104420e3404d8205089e3bd478d8fb5011605640b08561206e14447c78197042a0d943b381b70e8a039c050802b1d9505860688205052609ec03e85250355056616f918b0156112c43c85d10cf209e203ac00502b2048c117800301560afc20c835101a202d404d817b01a201d20acc22f000602ac15f841906a202d4002815905c6500424f85cd0dda004c117800301a200141c6809b089e05cc03e816f01d206bc269816082e7113c0b94159845e000c05582bf08320d4406880b5000a0e340bf818d00fa1314102844f20fa41ec0ac8ef51e363b2c7da9041011600ac28d86cb0ed202820bfc22f000602ac15f841906a2034405a800502f70a2404d8113889e3f8a04dc3e701350146055802d07ce03a40688051004d02ae0e080cf01550116068919e800b0a9411780030e360b8c0bf817b008a044c13d8061231200120bdc71d02fe08bc001871b05c60a9422483130582061c11a82eb017602d420c863d02f603f412481c109760dc40688651220201cc1718e93040a03a437e83e7033a29741f08a6e82ff08bc001871b054a048c0e7871d05c60b040c380bb016a0fdc17492d7038207f40bf84c500eb085403a41cf845e000c38d871d0626120c0c38289016a073a125d45d21d2092a0e7c2c105c6073c9cd82ad0c520704174869302fd0a9611780030e360bbc38e41f785c61bec33680f2830f12fc26081f681630f9c0588085076a106c1bc400585c608840c3819f0526044c0e08005260d0a5631a84d684db088431e800104a101d603e807484bb4e641bd418f867a404a0b0c18f1f3e3c6c81d8ef503a60582070d44b25e9010e07380e11f7202c4073804284973a34780824b1db508d62418221092e4e6a0e7c2a7044a0ba410141cb858209b49b741c583760af492341b79e3640641e090288087010c1d9419d8b420ea4375945c82e70a247f14165852a041208bc2bf0831040e24283f1082a4c0c387812302223dac28e8447016a0592001c00300aa045c081813b00760eb4973413ba88e024a08bc00300aa)) (q (ReplayFast.packedGroup 6 0x55c176409b811e000c68c8bf308ee045202ec039007612440048243192610043a584390fee0bec0e587d50e5e2f3200fc0390922151c0dc401585b2000c004801f002a301423b923b01962fea00fc2d90012328423b836b1929005616c849100120ac4252879f28361f6c06584011a41003e02a8b7101462d9a004c005001e023c04d801f0076017424882cf002a1244007800918161c042068acb07462f2202ec00f00122f645e8847b081a015a00fc00900aa124406482cd0136002402e847b110a007a02ec49101920b3404d8009003e032c02e920e8193026c0048bd908f60b64004923b01962f3204dc1d5001d015ea498bbe801f00140048bf7091a015c00783cd182d017623b8c02801f00ec007800917ee123402b809315920acc97f83df0746302408480f480af00245ea4031821a03240a2401f802a2fe2007c00f0006002402a8bf70196483c009c47717fd003e004800317a9002602b80090076004c0ca809b001e0b3ca41879f0fb60ac40048031003e076c24681c880af14bc0074013801e0ac4081801300ba187a021c2c306ee06ec85485d8803f007c68f4031826a0452009c00f007612141c680b505620024117870b058e20a417b93af211e0c0c02582550992198407e883d023e11dc69e849f111e22fc1788013213a46541e282c90882110c3e5846d08de0a4402181931f8a0eac7af80570061047e00781158562187a081c253001d00ae23b850707e20da200dc2e10f4d003e007803b001208bc00d83e91082065438781db0412050416481148037006c0518c9a803732dc004800f00760b1c44784910205003e004800f288e124425387f720b200ac8218c97011e326a007c03b0e160b1c00d8829001e3292004c11f056200ec00480b5058e106407e82cf038a504c23780c1025f0f5c934411f80120b1c01d841901fa05c4117849103461fe43a7812f0212528c0a88ca5033603d600588b10cee127c1638419107a02d408f80f50452430c26385a129364c5c233419b807600240b88c9b02c2426c2004151845e0024163803b083220f407e8171016a10549d98111089244dc3a6874f1eae41543fc828b21b6114406084c5039d047e171867704f1002608f8009014614bc64e411f89be00260cd811f056200240a882cf29061e7c3ed8491039310041d18c5280130b3ca41879920aa0ac4004822d0c3d00262468009102a02b20cdc11f09220ac412982cf026a002208fc02b093e12440cd8b7105c6054408f863f0a760f520cdc2d9288e0722015cca9005632da09dc06b0241047e4058c288207106407e8102822b045408f81310d8e04ec40a8755041a41649f1821d183e295c0cd881282772d3c3218b66826330a43218c9e823f2b3c3218ae6822b30743218c888163069c11985f4807b170c098400f858e106407e80030916105408182c7083220f489b92050b1e482c27d82770c4a4a1c02580b5071a121c36682e122820a5c8ca841b104e430c13a800f007a02c413f87cb01a650c41254103a946002a076c66126c5024e05b85a7058a41ba047c48b0076026c002808f03aa040c23d84a70fee4164076814f01260a3402a86db014e21ca076c48b01da040e04781d50136001401d8bd925fe0f8415787d8811f026c002848b011e11ec25387f520aa040c2c38bda8207122c076c47b0951023e04d80050076023c5ed8bd926da10e45eb408f8136001401d848b011e10e460c811128e60ccc8a3875720aa114c84487f5083a11441df8bf8811f00ec04d800501da306497f808f0c2503b604d8005066611dc9b68c00813700ec1f4848b082a08bc015847b057203b405a84a70fee416436e8575203a026c3879365060e0a0c09181111ebd026e01d80b500560ae423d848b094e1fdc82c86dd0aea1fd482a811f01da0e34129809301362dba076c02b0a6a07ac015847b066500ce7778404805700ec01581d50066029c129813b16e100ce01581d504a632ec0ee8c9e805700ec015843903da00ec0818701005610e411783e9091604541298c2915e2075c08882dd029e161c0768a67228e114c3ab815d211200cc20e83bf1925040e015803b087207b4015803b0872094c0818b7083bb122c20084770c32459c9f4402b805607740f6c253197d0776129936d197500ae01d859b0e961e9417d860d005607740f5c25319410776129936d193905061f4859f26ca05020ebc7010aa609fc0d6820b1e521a9a0eac1710075073e64783dd18e9072e12d8c90839309cc91d41c589220b3ca0d41c185be479a0dbc49b096906be1f481d48357165c0f640ed828203b20cec4c305e503de23f80f6815f02bc0e24199892211e20b6c4c902d9061e02a8b44800708bc001417f85864b9c77081dc82f70b3430741779dde00ca0bac6471f3905ce0b981d31dc505ce0bb8f9a82e30b1c38a40a78e1e0fa42e58f090cb6029a0b7d05510a21d220b5c10907bd058645e8b6c82b7172c07f870f014213cc416415985c209e2089c675034d040e01c8c92819b1c3c8f440bf859e162a050c5cb0e1e17d204dc5cb19060fa4303901d0be60ed429d84f7050e10fc8c1408b893e14ec32785cb0be615340fb40458e2e3f8a015c4770a0e0fc48c6402785be1c92002c00500561b3c117800305c6088c01d8175016e02ac0e28045004d00ae01d8005057a) (q (ReplayFast.packedGroup 6 0xe260118130870f0d3415a8019075e1c7497f844b04810bce179838584620b3ca11813086770a9c89c418fa86e063c19d8eb687030ae487b86dd0c2e1204175437b90c608ac0904375859e193c784823f0c7e11ac12d43718b62172c064882102e90dbe2a1854e86db07b4026828d0c120b1a16dc2cf026a0b6c081436b813608cc15480a30bfe04321b4c44f1fbd0d9e38b8313207d0d9636486c7019101ee159807b05cd0d860ee8821023d0cee19d8ec2831f0d1c0c7435f826a04fc18082e5056a13c219ac2e1050e1944403425784ae088414440ef80c20cba014c335081203bc014434387260cf6421905503150cd6204833d06860cd475c433d9d620cf47f9434f859e0b6409a434d80320bca130c27f04c10ccea1a888c865b00640eb429382020f820b1c2210b9644e4149840d02c60814a3d9372865715540d84325902a05d2191cb7b0651090ea118242863b196c31390d7044a1aec14c855301c1062e09a881502ad02de05b859f07d20ed2061c0fd0315000600080c2863300049a140498002012218bc00107a1006600080188627000426e430f80020f8a186c00118ad0c2600093e4830300040c043058002424a181c00115750c060008bae85ef000447142f38002359a178c0011ad50bbe0008d0885db000467542eb8002341a174c0011a750b960008b5885af00045e242cd800230d2164c00118590b1e0008c22858b000463042c18002318a15bc00118c90aa60008cce854b000467a429180023132146c001193109de0008b9884e700046a2425b8002351a12ac0011a9109460008b1c8497000466a42498002328a121c0011ab109060008d56847f00046ad4235800231fa119c00118e508c60008cac845b0004657422380022b1a10dc00117d1082e0008bfc83ef000460341ed80022f4a0f5c001182507760008c1483b7000456c41d780022caa0eac001161507460008afe839f000457541cb80022c520e4c001153107160008a528373000452441a3800228ea0cdc00114b106560008a6283270004551418380022a920bdc001152105de0008a7c82eb00046984173800234b20b8c0011a3505860008c4282af0004646415180022a220a7c001170505160008ba0828300045d5413f80022e3a09ac00116d504ce0008bac826300046a1412f8002359208fc00117e904560008d2e821b000466e4103800232ca07dc0011ad103d60008d0a819300046b740bf80022ec2056c0011659028e0008cde813f0004663409d8002336a04dc00117bd024e0008b78811f00046074075893a0b3c087939521da0a3c9c3407385024aaa02ec07300d60de202bc05d278a01d4161805680eb017416f93c500be093c94e8047062e08a4437405f8b324f4a02ec0d70f09015e0dd93d120dd01563399328809b0004658404b849e0a7c10340478da21b4c0a940438532460201dc63b03a2074c76f403380022d641078ad8805f4014a1a903a8057000469893f117e9007e2af92bc802b00547f08fe4802b18343f98fe11fcd004e04f801320460d0c8004013868e5192007c49910110026000809d16d500160008d32800719ac1384001801e00140098033000200140078acb0c3e0052000c005001e004c0198009027e02d424280030002007c16482df0aea00bc015403388ee11ec601402f802a003c002929f0fee4164023843c805700540078005001214dc60c4013801204fc05a800f000a000c049804b0026023c2cd8439009a11240b98ac48027003c002802b002602fc00a402b801204fc0018093001e00145644015801e001400a8bd908f600245ed813f016a000c0158ac1159603ec5ea857507d22f3402f80328057002409f848500020b7c02b4015801e001400a8477179d0056002800f001204fc5ed833317a201345ea400f8006003c2868009027e0054248800f056248dc3cf87db0802094c0028d41009a14bc6aa40158922003c15883a30016005400182df001e12441588009027e0b3ca0d80c1016a48dc3cc879f0fb61e743a7800327820a7420c80fd08a204bc09940158012003c24882b1246e1e7c3ed84011a9d003e00782b9002a03ec2ba848f08f6129c3fa8003001204fc01587010146001457380b507d21a9c7948c8902de05da00fc2c320dd003e015801f0262000c004813f0e02005400282c70b364dbc21c804b001e002409f804d0075007e00a848f003e327c20087f500060054247850a801f001490e860d00121054007856508922b9c64e81750c8e0744017401f805600540478009027e0014026801f192d00ae0158c250c86326a01dc361192d00ae64d8015003f0b74001847700e9005600480150146328200ac005001204fc00a808f197e01346554015801232e2000c5c10002010a007c1010055000e00a800300aa028c2978b668007007c00a82dd000600ec02e800f08ee02b40648b96801f0b7402e8491000600ec04d800f173a03260268b9a801f124402e809b00aa000c01d84010aee1fd40079055009a058204dc0550aee2da202ec055029e094c23b8b66803f0054004805509222dcc252879f0fb610045cf4015802a007c001847b007201740bd8bcc80bb0024051852f0485007e00a803905b21244001803b003e017404d804d045a15dc5fc404d87d202d42cd874b058e10e412a936f107a013490e913b0306) (ReplayFast.packedGroup 6 0x74e0e9839903a10ce6142844906263faa19bc21f02190cce0c3832b841e088a192c24704f10c8e080861d0ea246a20e2c1c502f617fc0c9425f838a05dc0a8817b0326068c0e4849308fa187412f431d85620ae402642a19d3e3ef41508fc286373e3c0cb853c862f407c1478ed484af095c14542fd857e484c3b6942c85f704fc13b814f055204247df42f982a2060c01c81b885df415400f42eb90f622c2165c28f1d510116227804485770a340848234841b073c1068194847b033418040fb81f60c020c0c14f041e04b2089c8490fae172c363861507e20604205845f05f614ec3ca8113076905f6344820503860a7c1b785f10bee13fc0be4225879607220a4c213065a0f2c128408f847a023a076c5cb0e1e4c52047c0b70df21c3c07683e90292023c7a1412d846a04b417541438d8e058408f821d0572050a070c2250c4e0382139c24f0d1104c60988132846f09cc08482ea825b0aec09682cd0596508c152412d85760744096802700ce053c1088176825b0b3c10d861701660ad43439483025a1e6c23a877f20b20ddc1c080fd279608da15dc01905dd057615d815d0202187439a80f683e70c340f942f38e2e194a0f9c2f303e607bc7a742f39dfa07c4781416582220592030c12300c244dc27242f1845a0924769810285a709dc1fe817085930fc40b28156829708b40e78135051a055c124861508fe0b640cc80cb02220fc40a581790eaa08d43ea937708310b0615193a70085024e1a58092855f0d1404942a987b2024a150c33f01250a3e19c809284cb0cdc049424d868e024a045c5310125015602a808a84631c3c18e400385be000a0b2c49b02c9087e8ff8332810f021c1954031893600c2076c70f01d90676268819c80ab127c02a420985ba0e3a0a1c2d3028507e60218874818b0aec062402b8056210400541a582f6008c0e24189823a034410f404983421e3a015c0190056013402481eb059e0c040ba8019009a0ac4930402b831201240668189056a0b3c00c804903f249843cd90590055062602481ed051a0cf4821414da0860a32066c141030d012624f934f00920a0400584cd0e1e03340d2814d04121adc22185c305320a8c0a9818903cb04640ca8135041a073a0c4c7e304d6079208cc317060608440d1404980160124387814d0412046498640498092110c132404980921c3c0054049a69e198c0a691f504120a8414c828f0462012428f919502a615bc2f283ed03120394242931f278501260a6866323ea1aec1268119035a0122147d44b25d908c6104829905420534049934f0cc60a3c35d91ef046104662668118851f147ca2581530b86002a132c1a50015098e0f3850904e20a6c456403b838e117401d425f87e205e2125d2dd050909062f9800a802f10c421a83a48023004400b8088803b007400b80d28027004c1bf8092846742d419142319fae3f141a08fe884030c6c04941e9859e11ba025c62f0c4e012a03cc0790125063e1be818f012500a61bc802901250436a2e809282130bf404940a3843a0b3c1588142813f0afc0f4409da16a0ca42918e9a8127024c119409b8b1a170c2fa40938032043415a81090552027c04980a300320434011809b013a09f41c2409d859e508c04e409f8592006408682b50746126c04f40938032043415a809302134bfc125409384020064086809f0072024c15a9395059219ac24e86ef07be0424256836a8403006408682d1013a508c1544037806e4b22035c12300c201ac13f808883eb14fc33485c90a5503ae0758fb280f70b4403d418187e2210c424900705f105e636383830ef6450a0b9c3eb0dc905060118276826304d4167942304ed02c6116825f051902be15a82bb039d02960dd80df01ca13540218200811f435c0584075815e002c00c804d0582043c04780a500ea050414081730602020c09841738032172c42080cd1e1205d42ae823f024610cc086831b1ea5050600c81930422084c180931303ad01d6052801905820134064865520aa1e6408782cb00320b9c9a28075228e0acc11f85b103e2075c9a7830102f20c42052c01905820bc405282690191029600c804d06ea0064178804d05820c0410781d70166085c12d805b047e029483480fb8422064a047c019009a07ac15882c1043a043c165800b01f6520c1ef808f0f3211640fa830081f7006402681eb05620b049ca80c8815f002c00c804d0582043c07d82f10e1e03249ca8075268a451c15782b1056608fc2d881eb03ae07c49a780b301060c041fd906f040a02bc29f8559064217b47d180cf01a20d8c08694d30112004a07dc0190582013400586870e2e023c18080fb0263083c0eb40fb8032013416086870e2e023c18082cb01f604be930817481f70064160808f0602043c165828f056207ac059825b00b608fc24f80fb0f1a1d6c19240fb85820994131863f03024cac83485df2645023e04782b326260cb2047c0190746126c0ba400b8462023c0058798811f0d3404788648017023c0059055071a43b2047c08f04620bcc097834d056a03ec97f824081f704c41c280fb06e6050401c817285e700641794385857e067c33b81e6811f0d340478389046104c61a68131070a04ba098c231070e0d3407d827d011e17fc098438784620d3415a838702120f7c1c6c49b02e50e1e1c3808f069a)))) (q (q (ReplayFast.packedGroup 6 0x4c4180402985a60952010c01503da0a3408185870eaa00643ea80f700990056010801b07d600a438780152606111c18681231ed500a600d80e700360fa400a803507d61114010802900b6088413d82fd007a01e404e810d07363b2a01ec225032900d6010801b07d60fa4a278015088a3f047f185ef1fb209941578fc9216a3a8a00dc021003600d401f805f0e1e08c42fa85f90b8e00f201fc03f006a0184050805a80c3008402f8281011d017e02d803f806a008400d80290daa005415f9303007e09ec02f85cb0be61a4c15f822105c2462c2e5815504f64c0c1a880610a76117c04f80d704090186143846109f2095a01fc01500424c0c15f822105c2006c01486d5007e017c2e58155271601841a8947080bf04640a5403f80424c0c00a84491fa20afc1108035003600a40b1814b007e021c075403f9fb61a9c7e08395030100d6010801b0052005401f8099006a0a742b6930308923f44040816302960b3c04892c702e63f8c11985df026e017a040c01500520264010801b260600d414e822105c200fc36a9371010245940a580b5090a172c0aa938b013d026601f8015061a048c04c84491ead026601f8021003608c404c870f0aa617dc3d8873b0171026604780679e3e15b40ad403f8042019c14082bf007e023c171918b02b5023e00d808f023204d2047c01b0232083201fc021057e006c014806704fa005418682810d8e0a9c11d8f1f083200fc08c828d01320652033c57500ce023c02dc0150052066400d80af061a0f7c1468249045a016c163408f803600a40578021002a09ec040828d0492073c0ab822d033211fc1f8861502f21b7c11a80b5022502060a4822480cf008415f801500520d3c00d80af00ce052a01ac2bf033d008600d8029002a008401a910f011e02040e5820f04ed020619982930102083c128408f851a09240f68157026a044423f861d27d2076408240358daa0c4c31b8449006a0a3412481ed022204047b483591e7d00d601a83cb05d100d616783cb0485008601486d5002a0ce400a8123061a006c01486d50e1e008414180330232172c0538f1f0aba097c0e1807902b6039c7454033851a09240f681cf02ba0652010c01b00520054010808f006600d40c3408f851a07b41638199099500d6019832a80431c3c2a9801b00521b5400a85cb01da029c2ae8021088e00d436140338d8e020405180328103094c0a240358e1e154c2e580ed014e3c2407f855d286a1a8c3af80b08037005401486c7006a4c4c047803f00360c34040809904220a3204cc2110135020600a80290d8e00d4989808f007e006c1a7830d0132020201fc03f0269026604c809b84920b2411a40998d8e066425c81010132020c0e48151024a05da04cc6c7028607dc092821a810300d4989801b00521b1c1468277052205ec0518083041500fe0a28277029e049409f4035802a006c186844902463d5c142828902ce3d340c6822f0052071c0598edb006a057c3b1877704320ad40cc83de803b026c05c83108037007401f801b038e00a400a82c307f21064146824902ae04d409683f102c9007600a803f0892006c01486d507f20074116828d02ae04d406586151e321e04786403f803600a43638015060e4c0c047815708be1224146824903da08d41c1837708fe1874061401b802a02640b68081060e1994981845f06ee20f489b801b06aa09ac1148158803702641fc808126060c1c22f8377107a45d40698015226e05b4198905f0b86023c059821f088e038c16a80e902a600fc044827f0035038e2f280b181ce043204cc70f01030fe404c8028803b0fe405e801c80cf0204032401d87f2007400680b305860b8408392fd00ce085c98883348053005403a8029003202c412d823f07f2006414981eb00ce03ea014c029016300640264029802a006411f825b065a0b3c03a820f04260c040c9829308d60d240f54015802a01d422588b1081a1c3418285df060200a4107832c80530c0416780b301f604bc99582b103d500560158029002a02661678065056a0206930805e80cb09dca11813280bf05c4a11811480ab0b3c8354015805200ac00a82bf093e0a34116813508fe185416c80550166085c0c587590eae4d243b887310aea4cac0f18043032a06d40df843f0e121a3c2d881570196065c0fd4055815e00a4146802b068608b2014c02b002a127c1c8853b015e18fc0588015072202bc206802b059e0b9c3cc905500520a44980817080530b3c0579423058a0e8c24d8114802b1b5401583130c6e0054206828506da0da415a83eb00aa15d407186d8802b1b5401583130c6e005414280291e1e04c40f78fa88053003400e810726d23cdc7ae812b01b63a9a00ac44b1162171c2f182eb05c21b5401583130c6e1b3c014801500be113c78c9027206a0c3c12690171f223b1a02fc173010204e403280b3052d005633b802b0c6e0c4c1458fe506d23f54787830f1f9a224c7d4842b002a0c6a014c02b0daa0c4c31b82eb1162112c2f185df0b8e1cac2e1815305c21b3c006801d01b6041c02f802905164d4404bc1a50329017e2278239031d00a606b805f00520c2c04c402983fa036c06b8097027a074c095833d0052021a0e9cf3b1e82074c76b413d9d063b040e98ed08053099c3db82ad1dc204f4009842100510cf676e8f651ede) (ReplayFast.packedGroup 6 0xbe007810300ca00fc017806100f215ca017c03b005e002a01dc00f02060b1c134822c805f003c08180650cf600fc0078103008a009c00c803b00aa08d4154911700a611cc0e78575005d01562a98007016e015201dc553000e00fc0078103008a009c01d81af00ab01cc1638019015e073c36e810b0aea0d7c12080550b6207b410e80c4807708d410f803a80a7120488b86dd039e0ae403d403f801e040c022803f0016001c04085b109320b1c184802704d2195411687550eb6110c2a8855d20b2216c12086f50aea18fc02982350902445c36e86d7039e0ae430680b30b8206ec0f686bf048a05fc9a7889c80a70b1c32a875b10b61d5482c8269045a1544003859f015e01d201fc00f00ca451c081403ba22e073a007c053004e0ad40228071093200ec0078060807700641098211011600be270835e801f0114038849900a6009c15a8019005e022c270800f06bd00be01382b5007600fc017403b8032083c1af807100a6002c0038027056a011405a80770076208414285b10aa6090202ac0ab090a02d404f828100fa06c2029c04500e212640438027056a006402a808b00a6083c1af405380e2009c03b805305ae17fc148405380a6009a045c3a303b501de0558485016a002c0038027056a045c04f80fd01a203a403b81e880ab15d402a40878aea002c2cf8055804e0ad4017848100aa1b72022c04502ad01ee04181ec80eb1bdc2d882410aea1b74039c47f051901c6013810300a60ada032c10f058d011601382b500890186013819b032a1ecc0c1405f81b6004a013c07500320134064817500c200e418080270fe2017c19640638cd61b02030c01902ea0324030801903d60c7406486970099018601c830080a70ad4029405b8bbe4ff435c405782ae0aa411a404b853e09ca01fd117007e0b1c03d82b6807f213c3d0884320aa4cf432a8102805f014c1664007802a001c01f802f00ea02bc02581cf00a6076a025c015007e00bc0038075015e01141f483eb07ae012c029805b0469014e2af83a280970a4402b82cc808b00140ab939502c100fe00a801907d2001c1f583d7008a00fc240804b0b02445c421884b10a21f0c01481091ee204fc1078156809702b40ea8039060501160eb804d041e0c0201fc14f03a2083c11a402f802a00641f483eb009600bc38b844f008a40dc1b3827b04420bf48028237011600fa017c3e90032005400383eb00c200bc0e581d7015a02bc2ff822304fa0822017c3eb07d20064003801500c200bc2f3805280af042402b405385660b3c173879920aa4e3c00f402f87d60fa400c8007002a012c03083d7005e014c2f89245249a05f402fc2130325014e00c83d707d60fa400a804b000e018401782b306e100be159802f0aea16042f882ed01ea16c4410402f856600bc07a82a508fe1b740118843043609f49fc402f805e01ec02f402f890200bc0298170805f018c011802f023e0dcc22340638902014a030c3d7039e055c11a804d00b70aec02bc4810b02014e1c181fe80970fa400a800700320fac1eb852d0bd617bc38380530aa6015c03c804b039e055c11a804d057612042c08383073a1f043dc809280af05dc0c9803f06a6068a025c0070032012c10981cb03ae008c111404b87d60fa438385ef0bca0b7c110827d271642b4031853f0bca001c06e808d040e012c97c4053889e0114802836720760aec13d805b007e084c0e8400781ce001a01ec1bf048e079a003c00707d60fa4052801900a60c0409a82cf0282061c10f8065007a3e9413e835e80a7001c1f583e900f2014c108821f05763a62029c00707d20f5c1088157042208d41c181f1036d001e1f4800702ee05441c180a503720f5c00a81830b7a06da003c01501ca001c2f082c303c606f415384e107d207840b483eb06b6010c07381df0bca0f5c038886f0a4e14940d880e300a609fc0fc88790899014e03a82b50abe0e8c172816100720ada01ac36103d9001e073801500c2154c039803507d20fac19b83e900c2154c00c83d700ae001c13f86b500ea0b3c2f882b50aea0b9c3cc879b20aa416436e848105da4c04166400780c2154c01a83e907d6014c15080071d420994752405786da015c03840538ac60fac1ad831500a606ca040c10302ae16f409a40618032005438b803507d20fac10f80e7089e401408680611d95018e7e782cb1f8900d600c806301ce00d40d88553010100d6031803504fe029406f80190ca60d7a038c1350206055c2398234806b039c01a92db02ce17ac05981e0806b018c00c83e9050a015c01a808702da01c2043c3eb0652096417582f280e3037c179406381ce037c1f585ef036200641028071018e018c13f81f306bd01c60d8801900e21c5c458824a80e308140d880190d6a09fc783835e80c70fac2f680190e2e105c01a806301b201c434180432711018e1f585ed1e0e451407280430e1210948c84061838e06341f5828f055e018400c85ef0aa6018c040c357040a194c01a40638bde071c0c683eb051e0abc0308077062e444c7d64007838e06341f5828f055e018400c80630e2e01dc0d886b51f62001c8194063a08a444c7db406187d6179c2f2903720361c8c8a282391eda411c7db8f1d00c607bc8d6405f84aa042407a405b8212096c2c081ca807f05ec0848176807b053c0848276806b)) (q (ReplayFast.packedGroup 6 0xc000800f002a0064002823d0422071200ec0070089004e38782d5003900060038045003e0af40078023000e0884981827d261e00ac0008551007a00b4009916b0c4e197c120802504e900b6011800f260609f40038669007209d2009c01f04d600a2000c02b003e008c13e80412606088498782bd003e000c0118007011201a4036803d0fc60004009402b803e008c13e8041000600ac197872c8057008c9a7801f04fa08849879303057a1544031800f000e00c403f80230886007c00780d301aa02540f187e326aa227200fc00f00060792006c089001a00c200bc29b04e1004e003824902ae015c1008fc6801f008c003800f0142004c00b8373005d005e01180170aa2001c00780a1005e000c013801f032a07b403c828d06460fe40e7401f8046001c00780a1004e0b3c15a801e802f008c003800f0142009c01782410b620fe40578035007e009c08191bb10aa41640a640138046001c00780a1005e008c0078013000e028400b827d044200ac00080cf01a20afc12e402b8026005c1248023000e003c050810305ba09f415f828d04da11ac31f81e6802f005c1fc8023000e003c05082cf004e02bc00fc2e70f32415400080c1003d005e0118007001e028401383f9000600ca009c00f0046001c0508013005e003c01585c50b62008c00380a105ea009c0f682b50069004e00983f9002d00ae01180070bea1a9412040178046001c00780a1045e006418e80170d2e001200bc0030046001c00780a10066009a009c023000e003c050802e801f008c007800700ce00ba007c023001e09f400180170b9200dc88785b10bba177c2b5804b00260624918802b0d5e1cac13591a1052a009c00180968057008c13e8003000e063c9d0802a802700dc011910f001e005c2d8856b0bba012c13e82df000e0064221805b045209e408d804700260214024802c808f008c13e80030032430c93c8f4300a20fe492640378046443c00780170b62177c2b585dd0096172413e82df000e1284026804f02a6011c1148279004a18143578037074a4b22012c22b06f604ec037802500b9013e0018023000e006416a81ab09fe0a5412f404d8046443c00780170b62177c2b585dd0096172416f8007042a111c35c818f09f601ac0a982290649012e0118003000e1a8c12384ff0057061401f8194802f003c0118007002e1a8434e85f6802f005c10282df04060a9c011800f000e09e4015804b0bee1ad4354872b053e13f402f404b85be1ab4395804a805708140688203054e008c8e7812101f200ac356860b009500ae1538023000e17dc35a86a9031e182c03592cb053d005e10280d105be080c155829d054e41fc011800f003219a40fa924509b2005c89b8418802f008c003853f0bee1ad400b805e801f008c00786690b920702007c02305be00ec025802b001e19ac0e0404b8a961774079400f80460b7c01d8007005617dc10181c1001e0a7c34d92ca8077197c9e3402b8b62008c88780270aea000c13581a7049e02bc27f856903060c7c0bb400f842a0b7c0018023000e17dc10181c106761a6c077818e8007008c2a9803b001e09fc015838b033a000c10a81ad03ea13fc025402b8056005401382b5000a0b3c01d857505ce1e643cd905927da11fc2ad8276801f00ac003801b001d00ae003802b008b006c017402b804609fc2a9802b04420afc02282df23164ab4130404580320134011802b051a11fc04180af2606040c01d85750352008c0159303010100ae00c804d007615d40f6802b0492441c146402b8046000c011802b001100ee011800726ca1c3c017803b008a040c00181350cd609fc0938156800719ac13f8003280e089c3d781a0808b008c00393650e1e154c12085b1007d00ee011800726ca1c3c2a982410b6200ec01fc00506ba000201dc10304de092201cc0bd00630024000c001000900a605981e28047001c00d802f0052008c00c804d045a02bc018884307260a32018c023002a040c00c8717045a01340038851237616c42fa85f70aea14b401c803103d900e601180150206415493380c1000e006438b8851237616c42fa85f709e64a8431f82dd05e200a400482df02aa06240278351022e16ba018c617039a43da014c0070036008c1fc80088047001c011801b0009008e3778027056a0b44003800105ce03041778798800b001401480bf004e0ad4167802f05ce1e6482a801f01821e140118183042602b2011c02f000a00a405f82df0abe009c15a802304f605ac9a5402383ba008c12a40298a06009a000c00b0abe009c15a885d005200ec01382b5005e16c4000803122e209042ba803f04fa011401c827708fe064436e4045827e05c49528822807f006411e8039041e0752018c0190aa60be40188211047900c62a88553057e09f405d81af2356038402c86a6800316c401f8481000204fc952820f27da07542ba80b30086078412085f501d21a642848128800300fc24085b10abe0ad4167801906ca16e42d9838300720bdc066827d04ee011412085750dba210c425905510a205bc3c887c3003e051c01892a11ee21804078800105fd01162a8870705f500fe0a7803905d900a62af803b004e0ad416780190e2e0b9c42e87990f3616c418c885120b217d42ba93ed08fe00a201dc027056a1a5a017c00f058e040c01793450491) (q (ReplayFast.packedGroup 3 0x6f413c811b10f202a48c240158052007a006c2c3003d000e13a81e7023a046c05481e30086005a000c00d003a008c3358011003e000c003827503ce047408d80a9000209ac120804304c50006001801f0002008c003853f04824e842df400d8006007c0078023000e004400986b3048209ac19383210019004600e8001003e000c01182290cbe0054002886300221aa400c40118cbe08a443180070bee15743568011007609d414c811d01520b0200cc019000600049d0801d0046130c00f803d0b7d006600a8003003a008c32f8001003e001c12086b304c604a494b4015802a003c8b54005800200140108248800b) (ReplayFast.packedGroup 2 0xb000e006c007802705b6000c15a8f97000203041774003801e0022000c001003e001c46040018046007c003801100020c442d88013001e00fc0044001800a007400f80230cd600042ef80030d6a003400a811d1089005600e80230cd6007c00a82a70546)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33943 : (runProg 6 (evenMask 217) (s33943,get4 s33943 0) p33943).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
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
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h24 h28 h44 h56 h64 h72 h76 h78 h80 h83 h88 h103 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33943 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R Z7748 u44 44),(R u1 Z3 1)⟩,⟨(R (R Z1195 u83 83) u88 88),(R Z4698 u112 112),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨Z2145,(R Z5635 u106 106),Z2145,Z2145⟩,⟨(R u49 Z2907 49),(R Z6428 u83 83),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z177,(R Z4300 u56 56),Z177,Z177⟩,⟨Z1454,Z5387,Z1454,Z1454⟩,⟨(R u45 Z2337 45),(R (R Z5721 u56 56) u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3049,Z6726,Z3049,Z3049⟩⟩,⟨⟨(R u12 Z475 12),(R Z4426 u96 96),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1730,(R Z5477 u56 56),Z1730,Z1730⟩,⟨(R u113 Z2556 113),Z5805,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3258,(R Z7061 u44 44),Z3258,Z3258⟩⟩,⟨⟨Z941,Z4556,Z941,Z941⟩,⟨Z1871,(R Z5552 u106 106),Z1871,Z1871⟩,⟨Z2754,Z5996,Z2754,Z2754⟩,⟨Z3566,(R Z7516 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3821,(R Z7795 u64 64),(R u65 Z30 65)⟩,⟨(R u93 Z1281 93),(R Z4719 u56 56),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2217,(R Z5657 u96 96),Z2217,Z2217⟩,⟨Z2968,Z6536,Z2968,Z2968⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4340 u103 103),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u93 Z1489 93),(R (R Z5408 u56 56) u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R Z5737 u96 96) u106 106),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3087,(R Z6830 u28 28),Z3087,Z3087⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4474,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1799,Z5496,Z1799,Z1799⟩,⟨(R u113 Z2603 113),(R (R Z5822 u103 103) u106 106),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3318,(R Z7169 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4602 u112 112),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1948,(R Z5572 u112 112),Z1948,Z1948⟩,⟨Z2777,Z6068,Z2777,Z2777⟩,⟨Z3619,(R Z7556 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R (R Z7832 u44 44) u64 64),(R u65 Z64 65)⟩,⟨Z1344,Z5330,Z1344,Z1344⟩,⟨Z2241,(R Z5681 u103 103),Z2241,Z2241⟩,⟨Z3000,Z6592,Z3000,Z3000⟩⟩,⟨⟨Z300,Z4366,Z300,Z300⟩,⟨(R u93 Z1533 93),(R Z5432 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2507 113),(R Z5753 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3103,Z6860,Z3103,Z3103⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4506,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1830,(R Z5514 u106 106),Z1830,Z1830⟩,⟨Z2660,(R Z5842 u106 106),Z2660,Z2660⟩,⟨Z3366,Z7284,Z3366,Z3366⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4632 u103 103) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1984,Z5589,Z1984,Z1984⟩,⟨(R Z2810 u56 56),Z6148,(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3674,(R (R Z7690 u28 28) u44 44),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3930 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1380,(R (R Z5365 u96 96) u103 103),Z1380,Z1380⟩,⟨(R u109 Z2314 109),(R Z5699 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3030,Z6656,Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4400,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1592 93),Z5453,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2524 49),(R Z5784 u56 56),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3195,Z6951,Z3195,Z3195⟩⟩,⟨⟨Z906,(R (R Z4534 u96 96) u112 112),Z906,Z906⟩,⟨Z1855,Z5531,Z1855,Z1855⟩,⟨Z2679,(R Z5859 u56 56),Z2679,Z2679⟩,⟨Z3489,Z7362,Z3489,Z3489⟩⟩,⟨⟨(R Z1144 u88 88),(R Z4666 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5613 u56 56),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2869,(R Z6232 u64 64),Z2869,Z2869⟩,⟨Z3719,(R (R Z7716 u28 28) u44 44),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3773,(R Z7762 u64 64),(R u1 Z10 1)⟩,⟨(R (R Z1199 u83 83) u88 88),(R Z4703 u112 112),(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨Z2156,(R Z5639 u56 56),Z2156,Z2156⟩,⟨(R u113 Z2933 113),(R Z6444 u83 83),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z191 u76 76),Z4312,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1464 u76 76) u96 96),(R (R Z5392 u103 103) u112 112),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨Z2382,(R (R (R Z5725 u96 96) u103 103) u106 106),Z2382,Z2382⟩,⟨Z3054,Z6742,Z3054,Z3054⟩⟩,⟨⟨Z512,(R Z4442 u106 106),Z512,Z512⟩,⟨Z1736,(R Z5482 u103 103),Z1736,Z1736⟩,⟨Z2575,(R Z5809 u112 112),Z2575,Z2575⟩,⟨Z3263,(R Z7101 u83 83),Z3263,Z3263⟩⟩,⟨⟨Z960,(R Z4572 u112 112),Z960,Z960⟩,⟨(R u109 Z1906 109),Z5558,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2762,Z6008,Z2762,Z2762⟩,⟨Z3574,Z7531,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R (R Z7802 u44 44) u64 64),Z35⟩,⟨(R u93 Z1293 93),Z4726,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2223,(R Z5661 u96 96),Z2223,Z2223⟩,⟨Z2979,Z6552,Z2979,Z2979⟩⟩,⟨⟨(R u72 Z276 72),Z4345,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1495 93),(R Z5414 u56 56),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5741 u96 96),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3091,(R (R Z6838 u28 28) u64 64),Z3091,Z3091⟩⟩,⟨⟨(R Z564 u79 79),Z4490,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R Z1812 u103 103),(R Z5500 u112 112),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2615 113),(R Z5826 u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3325,Z7207,Z3325,Z3325⟩⟩,⟨⟨Z1035,(R Z4608 u56 56),Z1035,Z1035⟩,⟨Z1962,Z5576,Z1962,Z1962⟩,⟨Z2781,Z6084,Z2781,Z2781⟩,⟨Z3635,(R (R Z7585 u28 28) u83 83),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,Z7844,(R u65 Z68 65)⟩,⟨Z1349,(R Z5335 u112 112),Z1349,Z1349⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5685 u103 103),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3006,Z6608,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z318 15),Z4373,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1553,(R Z5439 u56 56),Z1553,Z1553⟩,⟨(R u113 Z2511 113),(R (R Z5764 u56 56) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6867 u44 44),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R Z4514 u96 96),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R Z1839 u44 44),Z5518,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2664,(R (R Z5846 u106 106) u112 112),Z2664,Z2664⟩,⟨Z3382,(R Z7309 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u24 Z1096 24),(R Z4643 u103 103),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1993,Z5596,Z1993,Z1993⟩,⟨Z2820,(R Z6168 u64 64),Z2820,Z2820⟩,⟨Z3684,(R (R Z7698 u28 28) u44 44),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4254,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1392,Z5373,Z1392,Z1392⟩,⟨(R u109 Z2319 109),(R Z5704 u56 56),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3034,(R Z6672 u64 64),Z3034,Z3034⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4404 u112 112),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1659,(R Z5458 u96 96),Z1659,Z1659⟩,⟨(R u49 Z2528 49),(R (R Z5789 u103 103) u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3207,(R (R Z6991 u28 28) u64 64),Z3207,Z3207⟩⟩,⟨⟨Z921,(R (R Z4538 u56 56) u96 96),Z921,Z921⟩,⟨Z1859,(R Z5536 u96 96),Z1859,Z1859⟩,⟨Z2705,(R (R Z5865 u56 56) u112 112),Z2705,Z2705⟩,⟨Z3501,(R Z7380 u44 44),Z3501,Z3501⟩⟩,⟨⟨Z1148,(R Z4671 u106 106),Z1148,Z1148⟩,⟨(R u72 Z2072 72),(R Z5620 u112 112),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2877,Z6260,Z2877,Z2877⟩,⟨Z3735,(R (R Z7722 u28 28) u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3795,(R Z7775 u64 64),(R u65 Z21 65)⟩,⟨(R u24 Z1206 24),(R Z4708 u112 112),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2160 u44 44),(R Z5644 u112 112),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2952,(R Z6504 u28 28),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z226 65),Z4321,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1472 29),(R (R Z5398 u106 106) u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R Z5729 u96 96) u103 103),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3079,Z6798,Z3079,Z3079⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4452 u112 112),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R Z1760 u106 106),(R Z5487 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2579 49),(R Z5813 u56 56),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3301,(R (R Z7127 u28 28) u64 64),Z3301,Z3301⟩⟩,⟨⟨Z992,Z4586,Z992,Z992⟩,⟨Z1930,(R (R Z5562 u56 56) u103 103),Z1930,Z1930⟩,⟨Z2769,Z6024,Z2769,Z2769⟩,⟨Z3591,Z7542,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R Z7814 u64 64),(R u1 Z39 1)⟩,⟨Z1327,Z5313,Z1327,Z1327⟩,⟨Z2230,(R Z5673 u106 106),Z2230,Z2230⟩,⟨Z2990,(R Z6567 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u72 Z286 72),(R Z4351 u112 112),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1501 29),(R Z5420 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2491 49),(R (R Z5745 u96 96) u112 112),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3095,Z6842,Z3095,Z3095⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z4496 u112 112),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R Z1817 u103 103),(R Z5504 u56 56),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2648,(R (R Z5830 u103 103) u112 112),Z2648,Z2648⟩,⟨Z3333,(R Z7240 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z1040 u83 83) u88 88),Z4619,(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨Z1971,(R Z5580 u112 112),Z1971,Z1971⟩,⟨Z2787,(R Z6100 u64 64),Z2787,Z2787⟩,⟨Z3644,(R (R Z7612 u44 44) u83 83),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,⟨Z1355,Z5343,Z1355,Z1355⟩,⟨(R u45 Z2297 45),(R Z5690 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3012,Z6624,Z3012,Z3012⟩⟩,⟨⟨(R u72 Z332 72),(R Z4380 u96 96),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1557 29),Z5445,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),(R (R Z5770 u56 56) u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6875,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4521 u96 96) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1847,Z5523,Z1847,Z1847⟩,⟨Z2671,(R Z5850 u106 106),Z2671,Z2671⟩,⟨Z3437,(R Z7343 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u24 Z1108 24),(R Z4652 u106 106),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1999,(R Z5602 u96 96),Z1999,Z1999⟩,⟨(R Z2834 u103 103),Z6200,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3699,(R (R Z7705 u28 28) u44 44),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4276,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1408 u83 83),(R Z5377 u112 112),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u109 Z2325 109),(R (R Z5709 u96 96) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3041,Z6684,Z3041,Z3041⟩⟩,⟨⟨(R u1 Z421 1),Z4410,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5462 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),(R Z5795 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3228,(R Z7015 u64 64),Z3228,Z3228⟩⟩,⟨⟨Z926,(R Z4544 u96 96),Z926,Z926⟩,⟨Z1863,(R Z5540 u96 96),Z1863,Z1863⟩,⟨(R u113 Z2720 113),(R Z5869 u56 56),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3540,Z7390,Z3540,Z3540⟩⟩,⟨⟨(R u24 Z1155 24),(R Z4679 u56 56),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u45 Z2084 45),Z5624,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2888 u88 88),Z6276,(R Z2888 u88 88),(R Z2888 u88 88)⟩,⟨Z3741,(R Z7734 u44 44),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3811,(R (R Z7781 u44 44) u64 64),(R u65 Z26 65)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R Z4714 u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨Z2206,Z5652,Z2206,Z2206⟩,⟨Z2962,(R Z6520 u28 28),Z2962,Z2962⟩⟩,⟨⟨(R Z244 u77 77),Z4330,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1484 93),(R Z5403 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2396 45),(R (R (R Z5733 u96 96) u106 106) u112 112),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3083,(R Z6808 u83 83),Z3083,Z3083⟩⟩,⟨⟨(R u15 Z531 15),(R Z4469 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1765,(R Z5491 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R (R Z5817 u103 103) u106 106),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7155 u44 44),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z999,(R Z4595 u106 106),Z999,Z999⟩,⟨Z1940,(R (R Z5567 u106 106) u112 112),Z1940,Z1940⟩,⟨Z2773,Z6040,Z2773,Z2773⟩,⟨Z3614,(R Z7546 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R Z7825 u44 44),(R u1 Z44 1)⟩,⟨Z1335,(R Z5320 u106 106),Z1335,Z1335⟩,⟨Z2237,Z5677,Z2237,Z2237⟩,⟨(R Z2996 u106 106),(R Z6576 u44 44),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4356 u56 56),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u29 Z1507 29),Z5425,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2496 49),(R (R Z5749 u56 56) u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3099,Z6850,Z3099,Z3099⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4500 u56 56),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1822,(R Z5510 u96 96),Z1822,Z1822⟩,⟨Z2652,(R Z5837 u103 103),Z2652,Z2652⟩,⟨Z3352,Z7257,Z3352,Z3352⟩⟩,⟨⟨Z1065,(R Z4627 u103 103),Z1065,Z1065⟩,⟨Z1975,Z5584,Z1975,Z1975⟩,⟨Z2804,Z6132,Z2804,Z2804⟩,⟨Z3654,(R Z7625 u83 83),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1359,(R Z5358 u112 112),Z1359,Z1359⟩,⟨(R u45 Z2304 45),(R Z5694 u56 56),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3023,(R Z6640 u44 44),Z3023,Z3023⟩⟩,⟨⟨(R u72 Z383 72),Z4386,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5449 u112 112),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2519 113),(R (R Z5779 u56 56) u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3180 u64 64),(R Z6921 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4527 u96 96) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1851,(R Z5527 u112 112),Z1851,Z1851⟩,⟨Z2675,(R Z5854 u112 112),Z2675,Z2675⟩,⟨Z3464,(R Z7347 u28 28),Z3464,Z3464⟩⟩,⟨⟨Z1139,(R (R Z4659 u56 56) u106 106),Z1139,Z1139⟩,⟨Z2031,(R Z5606 u96 96),Z2031,Z2031⟩,⟨(R Z2838 u103 103),Z6216,(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3712,(R (R Z7712 u28 28) u44 44),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4293 u112 112),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1412 u83 83),Z5381,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u45 Z2331 45),(R (R Z5717 u96 96) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3045,(R Z6700 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u65 Z447 65),Z4415,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5473 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R Z5799 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3237,(R Z7035 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z931,(R Z4548 u96 96),Z931,Z931⟩,⟨Z1867,(R Z5546 u112 112),Z1867,Z1867⟩,⟨Z2743,Z5968,Z2743,Z2743⟩,⟨Z3555,(R (R Z7500 u64 64) u83 83),Z3555,Z3555⟩⟩,⟨⟨Z1167,Z4692,Z1167,Z1167⟩,⟨(R u109 Z2121 109),(R Z5630 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2892 u88 88),(R Z6412 u83 83),(R Z2892 u88 88),(R Z2892 u88 88)⟩,⟨Z3760,(R Z7741 u44 44),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R Z7749 u44 44),(R u1 Z4 1)⟩,⟨(R (R Z1196 u83 83) u88 88),(R Z4699 u112 112),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨Z2146,(R Z5636 u106 106),Z2146,Z2146⟩,⟨(R u113 Z2921 113),(R Z6432 u83 83),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z179 72),Z4304,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R (R Z1460 u76 76) u96 96),Z5388,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u109 Z2363 109),(R Z5722 u96 96),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3050,Z6728,Z3050,Z3050⟩⟩,⟨⟨(R u78 Z491 78),(R Z4428 u96 96),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1733,Z5478,Z1733,Z1733⟩,⟨(R u113 Z2557 113),Z5806,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3259,Z7064,Z3259,Z3259⟩⟩,⟨⟨Z957,(R Z4560 u103 103),Z957,Z957⟩,⟨(R u45 Z1873 45),(R Z5554 u112 112),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2755 u56 56),Z6000,(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3569,(R Z7517 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3822,(R Z7797 u44 44),(R u65 Z31 65)⟩,⟨(R u93 Z1286 93),(R Z4720 u56 56),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2219,(R (R Z5658 u96 96) u112 112),Z2219,Z2219⟩,⟨Z2970,Z6540,Z2970,Z2970⟩⟩,⟨⟨(R Z270 u8 8),(R Z4342 u106 106),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1490 93),(R Z5410 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z5738 u96 96) u112 112),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3088,(R (R Z6832 u28 28) u44 44),Z3088,Z3088⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4476,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1800,Z5497,Z1800,Z1800⟩,⟨(R u113 Z2604 113),(R (R Z5823 u103 103) u112 112),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3319,(R Z7171 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z1029,(R Z4603 u112 112),Z1029,Z1029⟩,⟨Z1951,(R Z5573 u56 56),Z1951,Z1951⟩,⟨Z2778,Z6072,Z2778,Z2778⟩,⟨Z3620,Z7559,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,Z7835,(R u65 Z65 65)⟩,⟨Z1346,Z5331,Z1346,Z1346⟩,⟨Z2276,(R (R Z5682 u103 103) u112 112),Z2276,Z2276⟩,⟨Z3002,Z6596,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z314 15),Z4368,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5434,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2508 113),(R Z5754 u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3104,(R Z6863 u44 44),Z3104,Z3104⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4508,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1831,Z5515,Z1831,Z1831⟩,⟨Z2661,(R (R (R Z5843 u56 56) u106 106) u112 112),Z2661,Z2661⟩,⟨Z3372,Z7285,Z3372,Z3372⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4636 u56 56) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1987,Z5592,Z1987,Z1987⟩,⟨Z2815,Z6152,Z2815,Z2815⟩,⟨Z3675,(R Z7691 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3946 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1381 u28 28),(R (R Z5368 u96 96) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2315 109),(R Z5700 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3031,Z6660,Z3031,Z3031⟩⟩,⟨⟨(R u72 Z392 72),(R Z4401 u112 112),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1594 93),(R Z5455 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2525 49),(R Z5785 u56 56),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3198,(R Z6952 u44 44),Z3198,Z3198⟩⟩,⟨⟨Z907,(R (R Z4535 u96 96) u112 112),Z907,Z907⟩,⟨Z1856,(R Z5533 u96 96),Z1856,Z1856⟩,⟨Z2680,Z5862,Z2680,Z2680⟩,⟨Z3491,(R Z7363 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R Z1145 u88 88),(R Z4667 u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5617 u103 103),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2871,(R Z6244 u83 83),Z2871,Z2871⟩,⟨Z3722,(R (R (R Z7717 u28 28) u44 44) u64 64),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R Z7767 u64 64),(R u1 Z18 1)⟩,⟨(R Z1200 u83 83),(R Z4704 u112 112),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R Z2157 u44 44),Z5641,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2942,(R (R Z6448 u64 64) u83 83),Z2942,Z2942⟩⟩,⟨⟨(R u1 Z195 1),Z4313,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1465 u76 76) u96 96),(R (R Z5393 u56 56) u103 103),(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u45 Z2383 45),(R (R Z5726 u96 96) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z6768 u28 28),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4444 u106 106),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1750,(R (R Z5483 u103 103) u112 112),Z1750,Z1750⟩,⟨(R u49 Z2576 49),(R Z5810 u112 112),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3291,(R (R Z7106 u64 64) u83 83),Z3291,Z3291⟩⟩,⟨⟨Z962,(R Z4576 u56 56),Z962,Z962⟩,⟨(R Z1920 u103 103),(R (R Z5559 u103 103) u106 106),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2763,Z6012,Z2763,Z2763⟩,⟨Z3575,(R Z7539 u44 44),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3843,(R Z7807 u64 64),(R u1 Z36 1)⟩,⟨(R u93 Z1299 93),Z4728,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2224,(R Z5662 u96 96),Z2224,Z2224⟩,⟨Z2983,Z6556,Z2983,Z2983⟩⟩,⟨⟨(R u78 Z282 78),Z4346,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u93 Z1497 93),Z5417,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z5742 u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3092,Z6839,Z3092,Z3092⟩⟩,⟨⟨(R u12 Z567 12),Z4492,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1813 u103 103),(R Z5501 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2626 u83 83),(R Z5827 u103 103),(R Z2626 u83 83),(R Z2626 u83 83)⟩,⟨Z3326,Z7212,Z3326,Z3326⟩⟩,⟨⟨(R (R Z1036 u83 83) u88 88),Z4612,(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨Z1963,(R (R Z5577 u56 56) u112 112),Z1963,Z1963⟩,⟨Z2782,Z6088,Z2782,Z2782⟩,⟨Z3639,(R (R (R Z7587 u28 28) u64 64) u83 83),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,Z7846,(R u65 Z69 65)⟩,⟨Z1350,(R Z5336 u56 56),Z1350,Z1350⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5686 u103 103),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3007,Z6612,Z3007,Z3007⟩⟩,⟨⟨(R u15 Z320 15),Z4376,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u29 Z1554 29),Z5441,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),(R Z5766 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6868 u44 44) u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z4516 u96 96),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R Z1844 u44 44),Z5519,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2665,(R (R Z5847 u56 56) u106 106),Z2665,Z2665⟩,⟨Z3385,Z7312,Z3385,Z3385⟩⟩,⟨⟨(R u24 Z1099 24),(R Z4644 u103 103),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1995,(R Z5599 u96 96),Z1995,Z1995⟩,⟨Z2822,(R Z6184 u83 83),Z2822,Z2822⟩,⟨Z3689,(R Z7699 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4258,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1396,(R Z5374 u103 103),Z1396,Z1396⟩,⟨(R u109 Z2320 109),Z5705,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3035,Z6676,Z3035,Z3035⟩⟩,⟨⟨(R u1 Z408 1),(R Z4405 u56 56),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5459 u96 96) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2529 49),(R (R Z5791 u103 103) u112 112),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3208,(R Z6994 u44 44),Z3208,Z3208⟩⟩,⟨⟨Z922,(R (R Z4539 u56 56) u96 96),Z922,Z922⟩,⟨Z1860,(R (R Z5537 u96 96) u112 112),Z1860,Z1860⟩,⟨(R u113 Z2708 113),(R Z5866 u112 112),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3505,(R (R Z7382 u44 44) u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u24 Z1149 24),(R Z4672 u106 106),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u72 Z2075 72),(R Z5621 u56 56),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2878,Z6264,Z2878,Z2878⟩,⟨Z3737,(R Z7725 u28 28),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R Z7776 u44 44),(R u65 Z22 65)⟩,⟨(R u24 Z1212 24),(R Z4709 u56 56),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2162 u44 44),(R Z5645 u112 112),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2953,(R (R Z6508 u28 28) u44 44),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z227 65),Z4322,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1473 29),(R (R Z5399 u56 56) u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2393 45),(R (R Z5730 u96 96) u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3080,(R Z6799 u44 44),Z3080,Z3080⟩⟩,⟨⟨(R u12 Z521 12),(R Z4456 u56 56),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1761,(R Z5488 u106 106),Z1761,Z1761⟩,⟨(R u49 Z2586 49),Z5814,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R Z3311 u112 112),(R Z7138 u44 44),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z993,Z4587,Z993,Z993⟩,⟨Z1935,(R Z5564 u103 103),Z1935,Z1935⟩,⟨Z2770,(R Z6028 u64 64),Z2770,Z2770⟩,⟨Z3594,Z7543,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3855,(R Z7819 u44 44),(R u1 Z40 1)⟩,⟨(R Z1328 u28 28),Z5317,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2232,Z5674,Z2232,Z2232⟩,⟨(R Z2993 u106 106),(R Z6568 u64 64),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z4352 u112 112),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨(R u29 Z1502 29),Z5422,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2493 49),(R (R Z5746 u96 96) u112 112),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3096,Z6843,Z3096,Z3096⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z4497 u56 56),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z1818,Z5506,Z1818,Z1818⟩,⟨(R Z2649 u56 56),(R (R Z5831 u103 103) u112 112),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3335,(R (R Z7241 u28 28) u44 44),Z3335,Z3335⟩⟩,⟨⟨(R Z1041 u88 88),Z4620,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1972,(R Z5581 u56 56),Z1972,Z1972⟩,⟨Z2801,Z6108,Z2801,Z2801⟩,⟨Z3645,(R (R Z7614 u44 44) u83 83),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z1356,(R Z5347 u112 112),Z1356,Z1356⟩,⟨(R u45 Z2298 45),(R Z5691 u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3015,(R Z6628 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4382,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1564 29),(R Z5446 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2516 113),(R Z5772 u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6876,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4522 u96 96) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1848,(R Z5524 u103 103),Z1848,Z1848⟩,⟨Z2672,(R Z5851 u106 106),Z2672,Z2672⟩,⟨Z3460,(R Z7344 u28 28),Z3460,Z3460⟩⟩,⟨⟨(R u24 Z1111 24),(R (R Z4654 u106 106) u112 112),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2001,(R (R Z5603 u96 96) u112 112),Z2001,Z2001⟩,⟨Z2835,Z6204,Z2835,Z2835⟩,⟨Z3707,(R Z7706 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4280,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1409,(R Z5378 u56 56),Z1409,Z1409⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z5712 u96 96) u112 112),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3042,(R Z6688 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z434 65),Z4412,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5463 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),(R Z5796 u106 106),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3232 u64 64),(R Z7017 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z927,(R Z4545 u96 96),Z927,Z927⟩,⟨Z1864,(R Z5541 u96 96),Z1864,Z1864⟩,⟨Z2731,Z5956,Z2731,Z2731⟩,⟨Z3545,(R (R Z7490 u28 28) u83 83),Z3545,Z3545⟩⟩,⟨⟨(R u24 Z1158 24),(R Z4680 u56 56),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u45 Z2089 45),(R Z5626 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2889 u88 88),Z6280,(R Z2889 u88 88),(R Z2889 u88 88)⟩,⟨Z3756,Z7735,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R Z7786 u64 64),(R u65 Z27 65)⟩,⟨Z1254,(R Z4715 u56 56),Z1254,Z1254⟩,⟨Z2209,(R Z5654 u96 96),Z2209,Z2209⟩,⟨Z2963,(R Z6524 u28 28),Z2963,Z2963⟩⟩,⟨⟨Z247,Z4332,Z247,Z247⟩,⟨(R u93 Z1485 93),(R Z5404 u56 56),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u15 Z2397 15) 45),(R (R (R Z5734 u56 56) u96 96) u106 106),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3084,(R (R Z6811 u44 44) u83 83),Z3084,Z3084⟩⟩,⟨⟨Z554,(R Z4470 u96 96),Z554,Z554⟩,⟨Z1770,(R Z5492 u106 106),Z1770,Z1770⟩,⟨(R u49 Z2590 49),(R (R (R Z5818 u103 103) u106 106) u112 112),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R (R Z3315 u96 96) u112 112),(R (R Z7157 u44 44) u64 64),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4596 u106 106),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1943,(R (R Z5568 u56 56) u106 106),Z1943,Z1943⟩,⟨Z2774,(R Z6052 u83 83),Z2774,Z2774⟩,⟨Z3615,(R Z7547 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R (R Z7826 u44 44) u64 64),(R u1 Z45 1)⟩,⟨Z1336,(R Z5322 u112 112),Z1336,Z1336⟩,⟨Z2238,Z5678,Z2238,Z2238⟩,⟨(R Z2997 u106 106),Z6580,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u78 Z291 78),Z4358,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u29 Z1509 29),(R Z5426 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2502 49),(R Z5750 u96 96),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3100,(R Z6856 u44 44),Z3100,Z3100⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4501,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1824,Z5511,Z1824,Z1824⟩,⟨(R Z2653 u56 56),(R (R Z5838 u106 106) u112 112),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3353,Z7269,Z3353,Z3353⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4628 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1976,Z5585,Z1976,Z1976⟩,⟨Z2805,Z6136,Z2805,Z2805⟩,⟨Z3656,(R (R Z7629 u64 64) u83 83),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1360,(R Z5359 u56 56),Z1360,Z1360⟩,⟨(R u45 Z2306 45),Z5696,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3026,(R Z6644 u44 44),Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4392 u103 103),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1568 29),(R Z5450 u56 56),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2521 113),(R Z5780 u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3181 u64 64),(R Z6925 u44 44),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z883,(R (R Z4528 u96 96) u106 106),Z883,Z883⟩,⟨Z1852,(R Z5528 u56 56),Z1852,Z1852⟩,⟨Z2676,(R Z5855 u112 112),Z2676,Z2676⟩,⟨Z3465,(R Z7349 u28 28),Z3465,Z3465⟩⟩,⟨⟨Z1140,(R (R Z4660 u56 56) u106 106),Z1140,Z1140⟩,⟨Z2032,(R Z5607 u96 96),Z2032,Z2032⟩,⟨(R Z2839 u103 103),Z6220,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3713,(R (R Z7713 u28 28) u44 44),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4295 u112 112),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1441,(R Z5383 u106 106),Z1441,Z1441⟩,⟨(R u45 Z2332 45),(R (R Z5718 u96 96) u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3046,Z6704,Z3046,Z3046⟩⟩,⟨⟨(R Z455 u77 77),Z4416,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1712,(R Z5474 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2553 113),(R Z5800 u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3242,(R Z7042 u28 28),Z3242,Z3242⟩⟩,⟨⟨Z932,(R Z4550 u96 96),Z932,Z932⟩,⟨Z1868,(R Z5547 u56 56),Z1868,Z1868⟩,⟨Z2744,(R Z5980 u83 83),Z2744,Z2744⟩,⟨Z3559,(R Z7512 u28 28),Z3559,Z3559⟩⟩,⟨⟨Z1174,(R (R Z4694 u56 56) u112 112),Z1174,Z1174⟩,⟨(R u109 Z2122 109),(R Z5631 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2893,(R Z6416 u83 83),Z2893,Z2893⟩,⟨Z3761,Z7742,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3767,(R (R Z7753 u44 44) u64 64),(R u1 Z6 1)⟩,⟨(R (R Z1197 u83 83) u88 88),(R Z4700 u112 112),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨Z2153,(R Z5637 u106 106),Z2153,Z2153⟩,⟨(R u113 Z2927 113),(R Z6436 u83 83),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z180 72),Z4308,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R (R Z1462 u76 76) u96 96),Z5389,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5723 u96 96),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3051,(R Z6735 u83 83),Z3051,Z3051⟩⟩,⟨⟨(R u78 Z502 78),Z4432,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1734,Z5479,Z1734,Z1734⟩,⟨(R u113 Z2558 113),(R (R Z5807 u56 56) u112 112),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3260,Z7087,Z3260,Z3260⟩⟩,⟨⟨Z958,(R Z4564 u106 106),Z958,Z958⟩,⟨(R u45 Z1886 45),(R Z5555 u56 56),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2756 u56 56),(R Z6003 u44 44),(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3570,(R (R Z7521 u28 28) u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R Z7798 u44 44),(R u65 Z32 65)⟩,⟨(R u93 Z1287 93),Z4722,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2220,(R (R Z5659 u56 56) u96 96),Z2220,Z2220⟩,⟨Z2973,(R Z6544 u44 44),Z2973,Z2973⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4343 u106 106),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u93 Z1492 93),(R Z5411 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z5739 u56 56) u96 96),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3089,(R Z6833 u28 28),Z3089,Z3089⟩⟩,⟨⟨(R Z562 u76 76),(R Z4486 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1801,Z5498,Z1801,Z1801⟩,⟨(R u113 Z2612 113),(R (R Z5824 u56 56) u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3320,Z7180,Z3320,Z3320⟩⟩,⟨⟨Z1030,(R Z4604 u112 112),Z1030,Z1030⟩,⟨Z1956,Z5574,Z1956,Z1956⟩,⟨Z2779,(R Z6076 u44 44),Z2779,Z2779⟩,⟨Z3632,(R (R Z7578 u28 28) u83 83),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R Z7839 u64 64),(R u65 Z66 65)⟩,⟨Z1347,(R Z5333 u106 106),Z1347,Z1347⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z5683 u56 56) u103 103),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3004,(R Z6600 u64 64),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z315 15),Z4369,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u93 Z1535 93),Z5437,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),(R Z5757 u56 56),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3105,(R Z6865 u44 44),Z3105,Z3105⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4512,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1834,(R Z5516 u112 112),Z1834,Z1834⟩,⟨Z2662,(R (R Z5844 u106 106) u112 112),Z2662,Z2662⟩,⟨Z3373,(R Z7286 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z1091,(R Z4638 u103 103),Z1091,Z1091⟩,⟨Z1989,(R Z5593 u112 112),Z1989,Z1989⟩,⟨Z2817,Z6156,Z2817,Z2817⟩,⟨Z3677,(R (R Z7696 u28 28) u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3950,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1383 u28 28),(R Z5370 u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2316 109),(R Z5701 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3032,Z6664,Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4402 u112 112),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5456 u96 96) u103 103),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2526 49),Z5786,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3205,(R (R Z6985 u28 28) u44 44),Z3205,Z3205⟩⟩,⟨⟨Z908,(R (R Z4536 u96 96) u112 112),Z908,Z908⟩,⟨Z1857,(R (R Z5534 u96 96) u103 103),Z1857,Z1857⟩,⟨Z2681,(R (R Z5863 u56 56) u112 112),Z2681,Z2681⟩,⟨Z3498,Z7374,Z3498,Z3498⟩⟩,⟨⟨Z1146,(R Z4668 u106 106),Z1146,Z1146⟩,⟨Z2068,(R Z5618 u106 106),Z2068,Z2068⟩,⟨Z2872,(R Z6252 u28 28),Z2872,Z2872⟩,⟨Z3724,(R Z7720 u28 28),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R Z7769 u44 44),(R u65 Z19 65)⟩,⟨(R u24 Z1202 24),(R Z4706 u112 112),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2158 u44 44),Z5642,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2946,(R Z6496 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R Z218 u13 13),Z4314,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u29 Z1468 29),(R Z5395 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2384 45),(R (R (R Z5727 u96 96) u103 103) u112 112),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z6772 u44 44),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z4450 u112 112),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1751,(R (R Z5484 u56 56) u103 103),Z1751,Z1751⟩,⟨(R u49 Z2577 49),(R Z5811 u56 56),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3292,(R (R Z7121 u28 28) u44 44),Z3292,Z3292⟩⟩,⟨⟨Z989,Z4578,Z989,Z989⟩,⟨Z1924,(R Z5560 u103 103),Z1924,Z1924⟩,⟨Z2764,Z6016,Z2764,Z2764⟩,⟨Z3578,Z7540,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3848,Z7810,(R u1 Z37 1)⟩,⟨Z1304,Z4731,Z1304,Z1304⟩,⟨Z2225,(R Z5667 u112 112),Z2225,Z2225⟩,⟨Z2985,Z6560,Z2985,Z2985⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z4348,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5418,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z5743 u56 56) u96 96) u112 112),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3093,Z6840,Z3093,Z3093⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4494 u112 112),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R Z1814 u103 103),(R Z5502 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2628,(R (R (R Z5828 u56 56) u103 103) u112 112),Z2628,Z2628⟩,⟨Z3327,(R Z7224 u83 83),Z3327,Z3327⟩⟩,⟨⟨(R (R Z1037 u83 83) u88 88),Z4616,(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨Z1967,(R Z5578 u112 112),Z1967,Z1967⟩,⟨Z2783,Z6092,Z2783,Z2783⟩,⟨Z3641,(R (R Z7604 u64 64) u83 83),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R Z7847 u64 64),(R u65 Z70 65)⟩,⟨Z1353,Z5339,Z1353,Z1353⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z5688 u106 106) u112 112),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3009,Z6616,Z3009,Z3009⟩⟩,⟨⟨(R Z323 u8 8),(R Z4377 u96 96),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 Z1555 29),Z5442,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),(R Z5767 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6869,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4518 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1845,Z5520,Z1845,Z1845⟩,⟨Z2666,(R (R Z5848 u56 56) u106 106),Z2666,Z2666⟩,⟨Z3432,(R Z7313 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R u24 Z1106 24),(R Z4648 u103 103),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1996,(R (R Z5600 u96 96) u103 103),Z1996,Z1996⟩,⟨Z2828,(R Z6192 u28 28),Z2828,Z2828⟩,⟨Z3690,(R Z7702 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4270 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1402,(R Z5375 u106 106),Z1402,Z1402⟩,⟨(R u109 Z2322 109),Z5707,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3037,Z6680,Z3037,Z3037⟩⟩,⟨⟨(R u1 Z414 1),(R Z4406 u56 56),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5460 u56 56) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z5792 u56 56) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3209,(R Z7009 u44 44),Z3209,Z3209⟩⟩,⟨⟨Z923,(R (R Z4540 u56 56) u96 96),Z923,Z923⟩,⟨Z1861,(R (R Z5538 u56 56) u96 96),Z1861,Z1861⟩,⟨(R u113 Z2714 113),(R Z5867 u112 112),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3506,(R Z7387 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u24 Z1151 24),(R Z4675 u112 112),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R Z2077 u103 103) u112 112),Z5622,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z2880,(R Z6268 u44 44),Z2880,Z2880⟩,⟨Z3738,(R (R Z7732 u28 28) u64 64),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R Z7778 u44 44),(R u65 Z23 65)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),(R Z4712 u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨Z2189,(R Z5646 u112 112),Z2189,Z2189⟩,⟨Z2958,(R Z6512 u28 28),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z232 65),(R Z4326 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1476 29),(R Z5401 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2394 45),(R (R Z5731 u96 96) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3081,(R Z6805 u64 64),Z3081,Z3081⟩⟩,⟨⟨(R u12 Z522 12),Z4458,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1762 u106 106),(R (R Z5489 u106 106) u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2587 49),Z5815,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R Z3312 u96 96),(R Z7145 u44 44),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨(R u24 Z995 24),Z4588,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1936,(R Z5565 u103 103),Z1936,Z1936⟩,⟨Z2771,Z6032,Z2771,Z2771⟩,⟨Z3595,Z7544,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3857,(R Z7820 u44 44),(R u1 Z41 1)⟩,⟨(R Z1330 u28 28),Z5318,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2233,(R Z5675 u112 112),Z2233,Z2233⟩,⟨Z2994,Z6571,Z2994,Z2994⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R Z4353 u56 56),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨(R u29 Z1504 29),(R Z5423 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2494 49),(R (R Z5747 u56 56) u96 96),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3097,Z6848,Z3097,Z3097⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4498 u56 56),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1819,Z5507,Z1819,Z1819⟩,⟨(R Z2650 u56 56),(R (R Z5833 u56 56) u103 103),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3339,(R Z7242 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z1042,(R (R Z4623 u103 103) u106 106),Z1042,Z1042⟩,⟨Z1973,(R Z5582 u56 56),Z1973,Z1973⟩,⟨Z2802,(R Z6120 u83 83),Z2802,Z2802⟩,⟨Z3649,(R (R (R Z7617 u44 44) u64 64) u83 83),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1357,(R Z5348 u56 56),Z1357,Z1357⟩,⟨(R u45 Z2299 45),(R Z5692 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3017,(R Z6632 u44 44),Z3017,Z3017⟩⟩,⟨⟨(R u72 Z380 72),Z4384,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5447 u106 106),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2517 113),(R Z5774 u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3158,(R Z6880 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4524 u96 96) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1849,(R Z5525 u106 106),Z1849,Z1849⟩,⟨Z2673,(R Z5852 u106 106),Z2673,Z2673⟩,⟨Z3462,(R Z7345 u28 28),Z3462,Z3462⟩⟩,⟨⟨Z1128,(R (R Z4655 u106 106) u112 112),Z1128,Z1128⟩,⟨Z2003,(R (R Z5604 u56 56) u96 96),Z2003,Z2003⟩,⟨(R Z2836 u103 103),(R Z6208 u44 44),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3708,(R Z7709 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),(R Z4284 u103 103),(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R Z1410 u83 83),Z5379,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨Z2329,(R (R Z5713 u56 56) u96 96),Z2329,Z2329⟩,⟨Z3043,Z6692,Z3043,Z3043⟩⟩,⟨⟨(R u65 Z440 65),Z4413,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5464,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z5797 u106 106) u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3234 u64 64),(R (R Z7021 u44 44) u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z929,(R Z4546 u96 96),Z929,Z929⟩,⟨Z1865,Z5542,Z1865,Z1865⟩,⟨Z2734,Z5960,Z2734,Z2734⟩,⟨Z3546,(R Z7493 u83 83),Z3546,Z3546⟩⟩,⟨⟨Z1160,Z4687,Z1160,Z1160⟩,⟨(R u45 Z2095 45),(R (R Z5627 u103 103) u112 112),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2890 u88 88),Z6288,(R Z2890 u88 88),(R Z2890 u88 88)⟩,⟨Z3758,Z7736,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3816,Z7789,(R u65 Z28 65)⟩,⟨(R u29 Z1255 29),(R Z4716 u56 56),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2211 u44 44),(R (R Z5655 u96 96) u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2965,(R Z6528 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z266,Z4336,Z266,Z266⟩,⟨(R u93 Z1486 93),Z5406,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R (R Z5735 u96 96) u106 106),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3085,(R (R Z6817 u64 64) u83 83),Z3085,Z3085⟩⟩,⟨⟨Z558,(R Z4471 u96 96),Z558,Z558⟩,⟨Z1788,(R Z5494 u112 112),Z1788,Z1788⟩,⟨(R u49 Z2591 49),(R (R (R Z5819 u56 56) u103 103) u106 106),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7162 u64 64),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u24 Z1002 24),Z4599,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1945,(R Z5570 u106 106),Z1945,Z1945⟩,⟨Z2775,(R Z6060 u28 28),Z2775,Z2775⟩,⟨Z3616,(R Z7550 u44 44),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3864,(R (R Z7829 u44 44) u64 64),(R u65 Z62 65)⟩,⟨Z1341,(R Z5323 u56 56),Z1341,Z1341⟩,⟨Z2239,Z5679,Z2239,Z2239⟩,⟨(R Z2998 u106 106),Z6584,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z292,Z4360,Z292,Z292⟩,⟨(R u93 Z1531 93),Z5429,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),(R Z5751 u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3101,Z6857,Z3101,Z3101⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4502,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨Z1825,Z5512,Z1825,Z1825⟩,⟨(R Z2654 u56 56),(R (R Z5839 u56 56) u106 106),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3357,(R Z7271 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4630 u103 103) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1978,Z5586,Z1978,Z1978⟩,⟨Z2807,Z6140,Z2807,Z2807⟩,⟨Z3671,(R Z7688 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3886,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1374,(R Z5363 u96 96),Z1374,Z1374⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5697,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3028,(R Z6648 u44 44),Z3028,Z3028⟩⟩,⟨⟨(R u72 Z386 72),(R Z4395 u106 106),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5451,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2522,(R Z5781 u112 112),Z2522,Z2522⟩,⟨(R Z3182 u64 64),Z6929,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z894,(R Z4531 u96 96),Z894,Z894⟩,⟨Z1853,Z5529,Z1853,Z1853⟩,⟨Z2677,(R Z5856 u112 112),Z2677,Z2677⟩,⟨Z3467,(R Z7350 u28 28),Z3467,Z3467⟩⟩,⟨⟨(R Z1142 u88 88),(R Z4662 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2035,(R Z5609 u103 103),Z2035,Z2035⟩,⟨Z2867,Z6224,Z2867,Z2867⟩,⟨Z3715,(R (R Z7714 u28 28) u44 44),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4296 u112 112),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1443,(R Z5385 u112 112),Z1443,Z1443⟩,⟨(R u45 Z2334 45),(R Z5719 u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3047,(R Z6708 u64 64),Z3047,Z3047⟩⟩,⟨⟨Z459,Z4418,Z459,Z459⟩,⟨Z1723,Z5475,Z1723,Z1723⟩,⟨(R u113 Z2554 113),(R Z5801 u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3245,(R Z7055 u83 83),Z3245,Z3245⟩⟩,⟨⟨Z933,(R Z4551 u96 96),Z933,Z933⟩,⟨Z1869,Z5549,Z1869,Z1869⟩,⟨Z2751,(R Z5988 u28 28),Z2751,Z2751⟩,⟨Z3563,(R Z7514 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z1190,(R (R Z4695 u56 56) u112 112),Z1190,Z1190⟩,⟨(R u109 Z2128 109),(R (R Z5633 u106 106) u112 112),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2895 49),(R Z6420 u83 83),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3762,Z7743,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3771,Z7761,(R u1 Z8 1)⟩,⟨(R Z1198 u88 88),(R Z4702 u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2154,(R Z5638 u112 112),Z2154,Z2154⟩,⟨(R u113 Z2928 113),(R Z6440 u83 83),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z186 72),Z4310,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1463 u76 76),(R (R Z5390 u103 103) u106 106),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z5724 u96 96),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3052,Z6740,Z3052,Z3052⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4436,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1735,Z5480,Z1735,Z1735⟩,⟨Z2574,(R Z5808 u112 112),Z2574,Z2574⟩,⟨Z3261,(R (R Z7100 u44 44) u83 83),Z3261,Z3261⟩⟩,⟨⟨Z959,Z4568,Z959,Z959⟩,⟨(R u109 Z1905 109),Z5557,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2757 u56 56),(R Z6004 u44 44),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3572,Z7523,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R Z7800 u44 44),(R u65 Z34 65)⟩,⟨(R u93 Z1292 93),Z4724,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2222,(R Z5660 u96 96),Z2222,Z2222⟩,⟨Z2976,Z6548,Z2976,Z2976⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z4344 u106 106),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨(R u93 Z1493 93),(R Z5412 u56 56),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z5740 u96 96),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3090,(R Z6836 u28 28),Z3090,Z3090⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4488 u106 106),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1811,(R (R Z5499 u56 56) u112 112),Z1811,Z1811⟩,⟨(R u113 Z2613 113),(R Z5825 u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3321,(R Z7204 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z1031,(R Z4606 u56 56),Z1031,Z1031⟩,⟨Z1961,Z5575,Z1961,Z1961⟩,⟨Z2780,Z6080,Z2780,Z2780⟩,⟨Z3633,(R (R Z7582 u28 28) u83 83),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R Z7842 u64 64),(R u65 Z67 65)⟩,⟨Z1348,Z5334,Z1348,Z1348⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5684 u103 103),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3005,(R Z6604 u44 44),Z3005,Z3005⟩⟩,⟨⟨Z316,Z4372,Z316,Z316⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5438 u112 112),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2510 113),(R (R Z5763 u103 103) u112 112),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6866 u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R Z4513 u96 96),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1837,(R Z5517 u56 56),Z1837,Z1837⟩,⟨Z2663,(R (R Z5845 u106 106) u112 112),Z2663,Z2663⟩,⟨Z3375,(R Z7291 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z1095,(R Z4640 u103 103),Z1095,Z1095⟩,⟨Z1990,(R Z5594 u56 56),Z1990,Z1990⟩,⟨Z2818,Z6164,Z2818,Z2818⟩,⟨Z3680,(R Z7697 u28 28),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3958 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1389,(R Z5371 u96 96),Z1389,Z1389⟩,⟨(R u109 Z2318 109),(R Z5703 u56 56),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3033,Z6668,Z3033,Z3033⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4403 u112 112),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z5457 u96 96) u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2527 49),Z5787,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3206,(R Z6987 u28 28),Z3206,Z3206⟩⟩,⟨⟨Z920,(R (R Z4537 u56 56) u96 96),Z920,Z920⟩,⟨Z1858,(R (R Z5535 u96 96) u106 106),Z1858,Z1858⟩,⟨(R u49 Z2682 49),(R (R Z5864 u56 56) u112 112),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3500,(R Z7379 u44 44),Z3500,Z3500⟩⟩,⟨⟨(R Z1147 u88 88),(R Z4670 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u72 Z2069 72),Z5619,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2874,Z6256,Z2874,Z2874⟩,⟨Z3733,(R Z7721 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,Z7770,(R u65 Z20 65)⟩,⟨(R u24 Z1203 24),(R Z4707 u112 112),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2159 u44 44),(R (R Z5643 u56 56) u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2947,(R Z6500 u28 28),Z2947,Z2947⟩⟩,⟨⟨(R u65 Z221 65),Z4318,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1469 29),(R Z5396 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2385 45),(R (R (R Z5728 u56 56) u96 96) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R Z6795 u28 28),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4451 u112 112),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z1759 u106 106),(R Z5486 u103 103),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2578 49),(R Z5812 u56 56),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3295,(R Z7125 u28 28),Z3295,Z3295⟩⟩,⟨⟨(R u24 Z990 24),Z4584,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1928,(R (R Z5561 u103 103) u112 112),Z1928,Z1928⟩,⟨Z2768,Z6020,Z2768,Z2768⟩,⟨Z3589,Z7541,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3852,(R Z7811 u64 64),(R u1 Z38 1)⟩,⟨Z1307,Z4732,Z1307,Z1307⟩,⟨Z2229,(R Z5672 u103 103),Z2229,Z2229⟩,⟨Z2987,Z6564,Z2987,Z2987⟩⟩,⟨⟨(R u72 Z285 72),(R Z4350 u112 112),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1500,Z5419,Z1500,Z1500⟩,⟨(R u49 Z2490 49),(R (R Z5744 u96 96) u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3094,(R Z6841 u44 44),Z3094,Z3094⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z4495 u112 112),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1815,(R Z5503 u56 56),Z1815,Z1815⟩,⟨Z2642,(R (R Z5829 u103 103) u112 112),Z2642,Z2642⟩,⟨Z3331,(R Z7239 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R (R Z1038 u83 83) u88 88),Z4618,(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨Z1969,(R Z5579 u112 112),Z1969,Z1969⟩,⟨Z2785,Z6096,Z2785,Z2785⟩,⟨Z3642,(R (R Z7611 u64 64) u83 83),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R Z7848 u64 64),(R u65 Z71 65)⟩,⟨Z1354,Z5342,Z1354,Z1354⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z5689 u56 56) u106 106),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3011,Z6620,Z3011,Z3011⟩⟩,⟨⟨(R u72 Z329 72),(R Z4378 u96 96),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5443 u96 96),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2514 113),(R (R Z5769 u106 106) u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6871,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4520 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1846,(R Z5521 u96 96),Z1846,Z1846⟩,⟨Z2667,(R (R Z5849 u56 56) u106 106),Z2667,Z2667⟩,⟨Z3434,(R Z7328 u83 83),Z3434,Z3434⟩⟩,⟨⟨(R u24 Z1107 24),(R Z4651 u106 106),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1998,(R (R Z5601 u96 96) u106 106),Z1998,Z1998⟩,⟨Z2831,Z6196,Z2831,Z2831⟩,⟨Z3691,(R (R Z7704 u28 28) u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4272 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1407 u83 83),Z5376,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u109 Z2323 109),(R Z5708 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3038,Z6683,Z3038,Z3038⟩⟩,⟨⟨(R u1 Z415 1),(R Z4408 u56 56),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5461 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),(R Z5794 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3211,Z7011,Z3211,Z3211⟩⟩,⟨⟨Z924,(R Z4542 u96 96),Z924,Z924⟩,⟨Z1862,(R Z5539 u96 96),Z1862,Z1862⟩,⟨(R u113 Z2719 113),(R Z5868 u112 112),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3525,Z7389,Z3525,Z3525⟩⟩,⟨⟨(R u24 Z1154 24),(R Z4676 u112 112),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2083,Z5623,Z2083,Z2083⟩,⟨Z2883,Z6272,Z2883,Z2883⟩,⟨Z3739,Z7733,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R Z7779 u44 44),(R u65 Z25 65)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R Z4713 u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨Z2203,(R Z5648 u56 56),Z2203,Z2203⟩,⟨Z2959,(R Z6516 u28 28),Z2959,Z2959⟩⟩,⟨⟨(R u65 Z233 65),(R Z4328 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5402 u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z5732 u96 96) u106 106),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3082,(R (R Z6807 u28 28) u83 83),Z3082,Z3082⟩⟩,⟨⟨Z528,Z4462,Z528,Z528⟩,⟨(R Z1763 u106 106),(R (R Z5490 u56 56) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2588 49),Z5816,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7154 u44 44),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u24 Z996 24),(R Z4592 u103 103),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1937,(R Z5566 u106 106),Z1937,Z1937⟩,⟨Z2772,Z6036,Z2772,Z2772⟩,⟨Z3613,(R Z7545 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R (R Z7822 u44 44) u64 64),(R u1 Z42 1)⟩,⟨(R Z1333 u28 28),(R Z5319 u103 103),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2236,(R Z5676 u56 56),Z2236,Z2236⟩,⟨(R Z2995 u106 106),Z6572,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4354 u56 56),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1505 29),(R Z5424 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2495 49),(R (R Z5748 u56 56) u96 96),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3098,(R Z6849 u44 44),Z3098,Z3098⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4499 u56 56),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1821,Z5508,Z1821,Z1821⟩,⟨(R Z2651 u56 56),(R (R Z5834 u56 56) u103 103),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3351,(R Z7245 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4624 u103 103) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1974,(R Z5583 u56 56),Z1974,Z1974⟩,⟨Z2803,(R Z6128 u28 28),Z2803,Z2803⟩,⟨Z3651,(R (R Z7622 u64 64) u83 83),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1358,(R Z5352 u96 96),Z1358,Z1358⟩,⟨(R u45 Z2302 45),(R Z5693 u112 112),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3018,(R Z6636 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4385,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1566 29),Z5448,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2518 113),(R Z5775 u56 56),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3179 u64 64),Z6914,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4526 u96 96) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1850,Z5526,Z1850,Z1850⟩,⟨Z2674,(R (R Z5853 u56 56) u112 112),Z2674,Z2674⟩,⟨Z3463,(R (R Z7346 u28 28) u44 44),Z3463,Z3463⟩⟩,⟨⟨Z1131,(R (R Z4656 u106 106) u112 112),Z1131,Z1131⟩,⟨Z2030,(R Z5605 u96 96),Z2030,Z2030⟩,⟨(R Z2837 u103 103),Z6212,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3710,(R (R Z7711 u28 28) u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R Z4288 u106 106),Z141,Z141⟩,⟨(R Z1411 u83 83),Z5380,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u45 Z2330 45),(R Z5716 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3044,Z6696,Z3044,Z3044⟩⟩,⟨⟨(R u65 Z446 65),Z4414,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5465 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z5798 u56 56) u106 106),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3235 u64 64),Z7029,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z930,(R Z4547 u96 96),Z930,Z930⟩,⟨Z1866,(R Z5543 u103 103),Z1866,Z1866⟩,⟨Z2742,Z5964,Z2742,Z2742⟩,⟨Z3547,(R (R Z7494 u44 44) u83 83),Z3547,Z3547⟩⟩,⟨⟨Z1165,Z4688,Z1165,Z1165⟩,⟨Z2107,(R (R Z5628 u56 56) u103 103),Z2107,Z2107⟩,⟨(R Z2891 u88 88),(R (R Z6408 u28 28) u83 83),(R Z2891 u88 88),(R Z2891 u88 88)⟩,⟨Z3759,(R Z7740 u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3818,(R Z7793 u64 64),(R u65 Z29 65)⟩,⟨Z1278,(R Z4717 u56 56),Z1278,Z1278⟩,⟨(R Z2212 u44 44),(R (R Z5656 u96 96) u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2967,(R (R Z6532 u28 28) u64 64),Z2967,Z2967⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4338 u103 103),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u93 Z1488 93),Z5407,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2420 109),(R (R Z5736 u96 96) u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3086,(R Z6829 u28 28),Z3086,Z3086⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4472 u96 96),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1789,(R Z5495 u56 56),Z1789,Z1789⟩,⟨(R u113 Z2602 113),(R (R Z5821 u103 103) u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3317,Z7165,Z3317,Z3317⟩⟩,⟨⟨Z1005,Z4600,Z1005,Z1005⟩,⟨Z1946,(R Z5571 u106 106),Z1946,Z1946⟩,⟨Z2776,Z6064,Z2776,Z2776⟩,⟨Z3618,(R (R Z7551 u44 44) u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,(R (R Z7831 u44 44) u64 64),(R u65 Z63 65)⟩,⟨Z1343,Z5328,Z1343,Z1343⟩,⟨Z2240,(R (R Z5680 u103 103) u106 106),Z2240,Z2240⟩,⟨Z2999,Z6588,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z293 78),Z4362,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5430,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2506 113),(R Z5752 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3102,Z6858,Z3102,Z3102⟩⟩,⟨⟨(R u78 Z715 78),Z4505,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1828,(R Z5513 u103 103),Z1828,Z1828⟩,⟨Z2659,(R Z5841 u106 106),Z2659,Z2659⟩,⟨Z3359,(R Z7275 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4631 u103 103) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1983,(R Z5587 u96 96),Z1983,Z1983⟩,⟨(R Z2809 u56 56),(R Z6144 u44 44),(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨Z3672,(R Z7689 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3910,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1377,(R Z5364 u96 96),Z1377,Z1377⟩,⟨(R u109 Z2313 109),(R (R Z5698 u56 56) u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3029,(R (R Z6652 u44 44) u64 64),Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4396 u106 106),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1590 93),Z5452,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),(R Z5782 u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3183,(R Z6948 u28 28),Z3183,Z3183⟩⟩,⟨⟨Z904,(R Z4532 u96 96),Z904,Z904⟩,⟨Z1854,Z5530,Z1854,Z1854⟩,⟨Z2678,(R Z5858 u56 56),Z2678,Z2678⟩,⟨Z3488,(R (R Z7352 u28 28) u64 64),Z3488,Z3488⟩⟩,⟨⟨(R Z1143 u88 88),(R Z4664 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2041,(R Z5612 u112 112),Z2041,Z2041⟩,⟨Z2868,Z6228,Z2868,Z2868⟩,⟨Z3716,(R (R Z7715 u28 28) u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4298 u56 56),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1448,(R Z5386 u56 56),Z1448,Z1448⟩,⟨(R u45 Z2335 45),(R (R Z5720 u96 96) u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3048,(R Z6712 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R u12 Z462 12),Z4420,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1729,(R Z5476 u112 112),Z1729,Z1729⟩,⟨(R u113 Z2555 113),(R Z5803 u56 56),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3254,Z7060,Z3254,Z3254⟩⟩,⟨⟨Z934,(R Z4552 u96 96),Z934,Z934⟩,⟨Z1870,(R Z5551 u103 103),Z1870,Z1870⟩,⟨Z2753,Z5992,Z2753,Z2753⟩,⟨Z3564,(R (R Z7515 u28 28) u44 44),Z3564,Z3564⟩⟩,⟨⟨Z1194,(R (R Z4696 u56 56) u112 112),Z1194,Z1194⟩,⟨Z2144,(R (R Z5634 u56 56) u106 106),Z2144,Z2144⟩,⟨(R u49 Z2901 49),(R (R Z6424 u44 44) u83 83),(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨Z3763,(R Z7747 u64 64),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33943 ok33943)
