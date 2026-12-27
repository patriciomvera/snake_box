import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s18341 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963865989312004140) (lf 90117) (lf 90117)) (lf 29140480991253) (lf 16443547813) (lf 3416479)) (node (node (lf 24740957921293) (lf 15034024000) (lf 24740957921293) (lf 24740957921293)) (lf 2056381) (lf 1957999) (lf 92369916002344)) (node (node (lf 10478164998020038606860) (lf 16846340214) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 13490512007) (lf 1144050111280234678) (lf 139651399835774)) (node (node (lf 128105521160357) (lf 134150351650836) (lf 128105521160357) (lf 128105521160357)) (lf 135804116066455) (lf 3440925) (lf 14361919504))) (node (node (node (lf 4630585349) (lf 1135030262943416364) (lf 4630585349) (lf 4630585349)) (lf 134702591025317) (lf 15638257831) (lf 95662008287248)) (node (node (lf 1171595) (lf 138551887888460) (lf 1171595) (lf 1171595)) (lf 8389107757) (lf 9372026984762366017710) (lf 1144008871808360492)) (node (node (lf 1368227) (lf 76974940848136) (lf 1368227) (lf 1368227)) (lf 1044945627757707400) (lf 14020088513050675347548) (lf 139652339359870)) (node (node (lf 8633859947400709554314) (lf 1044936279626416164) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 2056413) (lf 3457325) (lf 900814493943431196))) (node (node (node (lf 2617368583) (lf 1080987067549089838) (lf 2617368583) (lf 2617368583)) (lf 11437512780695877238806) (lf 1080992019110461640) (lf 15033982992)) (node (node (lf 945853788350218387) (lf 139653010866302) (lf 945853788350218387) (lf 945853788350218387)) (lf 12819292335) (lf 1085498367919587536) (lf 1080962877555081268)) (node (node (lf 8412490009117514285188) (lf 140749837500424) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 16040681671) (lf 115457101795695841518534718) (lf 117658213384208)) (node (node (lf 1062952877763674252) (lf 17181474884) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 17248821469) (lf 3522881) (lf 117658213679132))) (node (node (node (lf 110512261111941) (lf 1144037462735044660) (lf 110512261111941) (lf 110512261111941)) (lf 9076653869361651925142) (lf 68727060930605) (lf 109961632309276)) (node (node (lf 12282159239) (lf 16845553686) (lf 12282159239) (lf 12282159239)) (lf 1614019) (lf 139104664461493) (lf 15032909859)) (node (node (lf 6715398561535624495238) (lf 1062950676525318156) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1522279351784587282) (lf 3195139) (lf 123157382332432)) (node (node (lf 1071961176664260774) (lf 140750777417798) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1990851) (lf 3309923) (lf 1008900885805629480)))) (node (node (node (node (lf 1204357) (lf 1008906383632285740) (lf 1204357) (lf 1204357)) (lf 11363716799950764785684) (lf 7986815079) (lf 3539325)) (node (node (lf 95118293049483) (lf 14361919552) (lf 95118293049483) (lf 95118293049483)) (lf 1466539) (lf 16175194347) (lf 783720904101576748)) (node (node (lf 12684861581) (lf 138002669437008) (lf 12684861581) (lf 12684861581)) (lf 15503777927) (lf 974965) (lf 15033720908)) (node (node (lf 1044928033423917192) (lf 8707800032884510294036) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 135254360244374) (lf 3178789) (lf 131955757547536))) (node (node (node (lf 9463472261) (lf 1008906383766503470) (lf 9463472261) (lf 9463472261)) (lf 6936804533563976614036) (lf 16577781959) (lf 100060054863888)) (node (node (lf 1433743) (lf 139653010751614) (lf 1433743) (lf 1433743)) (lf 16980091061) (lf 1657386792662171752) (lf 95668450983982)) (node (node (lf 29140078370853) (lf 1153002877594271752) (lf 29140078370853) (lf 29140078370853)) (lf 59928820162635) (lf 114852565098911132447113276) (lf 138553498501187)) (node (node (lf 11068316684945203691532) (lf 17181229094) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 137453719142602) (lf 3391797) (lf 8855211860285916020764))) (node (node (node (lf 10134560903) (lf 109963242897460) (lf 10134560903) (lf 10134560903)) (lf 135802102669491) (lf 1080992018976014504) (lf 139648916504592)) (node (node (lf 99516339626131) (lf 1144052858850623612) (lf 99516339626131) (lf 99516339626131)) (lf 17114325167) (lf 7986913395) (lf 100060658950198)) (node (node (lf 30239724216359) (lf 81373255860236) (lf 30239724216359) (lf 30239724216359)) (lf 130855844004038) (lf 1153061709118554302) (lf 123156576927760)) (node (node (lf 61026049810471) (lf 134154378182736) (lf 61026049810471) (lf 61026049810471)) (lf 1892581) (lf 3162439) (lf 123158725361692))) (node (node (node (lf 109962438189188) (lf 109963377213494) (lf 109962438189188) (lf 109962438189188)) (lf 12416630952) (lf 132507057873069) (lf 117658684194844)) (node (node (lf 1543675913) (lf 16845684774) (lf 1543675913) (lf 1543675913)) (lf 1459221259950268482) (lf 2023543) (lf 131952334995520)) (node (node (lf 8486322024707295297670) (lf 9002947933666353479692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16309215443) (lf 3482023) (lf 123157516566544)) (node (node (lf 8781505959233624260750) (lf 140751448506448) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7047258181) (lf 3375473) (lf 117659018985512)))) (node (node (node (node (lf 1335431) (lf 109962706124844) (lf 1335431) (lf 1335431)) (lf 134702591025331) (lf 7449927751) (lf 3441023)) (node (node (lf 94567463469188) (lf 131955757547584) (lf 94567463469188) (lf 94567463469188)) (lf 4362575925) (lf 140203907735727) (lf 109964250415148)) (node (node (lf 1564823) (lf 17181925560) (lf 1564823) (lf 1564823)) (lf 128106595147913) (lf 1024123) (lf 138549404860492)) (node (node (lf 1400875) (lf 140749837615126) (lf 1400875) (lf 1400875)) (lf 761883) (lf 3211559) (lf 138553498501136))) (node (node (node (lf 10000375941) (lf 1080973873409556526) (lf 10000375941) (lf 10000375941)) (lf 9002857884217955877012) (lf 1908841) (lf 13423370256)) (node (node (lf 44531361882121) (lf 139652339056716) (lf 44531361882121) (lf 44531361882121)) (lf 1135011022027194524) (lf 132507192107241) (lf 98966985769012)) (node (node (lf 88255274378863047984037892) (lf 828753600028393480) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 59928820162573) (lf 9445872513900345131228) (lf 139653010145347)) (node (node (lf 11068532865973856010252) (lf 13154844740) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 8389369885) (lf 3359035) (lf 963865988238262300))) (node (node (node (lf 11208417415) (lf 109963242995764) (lf 11208417415) (lf 11208417415)) (lf 135802102669479) (lf 15906726059) (lf 783715955829489692)) (node (node (lf 10537312389) (lf 140754333794312) (lf 10537312389) (lf 10537312389)) (lf 175926223028284) (lf 16577880243) (lf 1144014371850010678)) (node (node (lf 88859811084653856798556166) (lf 828753600296828940) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 130855441318030) (lf 141304358904033) (lf 1080958476085461008)) (node (node (lf 11142328850567594852390) (lf 134156257230956) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1876131) (lf 3457357) (lf 117658213777436))) (node (node (node (lf 13624254603) (lf 123157516746806) (lf 13624254603) (lf 13624254603)) (lf 499755) (lf 139104396091565) (lf 123158389817372)) (node (node (lf 153933104447496) (lf 16845930564) (lf 153933104447496) (lf 153933104447496)) (lf 13490495621) (lf 140204310421687) (lf 139648916504640)) (node (node (lf 57727112241161) (lf 1153002877996924942) (lf 57727112241161) (lf 57727112241161)) (lf 120960373522580) (lf 3244303) (lf 15032909840)) (node (node (lf 3691405331) (lf 140753864425588) (lf 3691405331) (lf 3691405331)) (lf 15906709733) (lf 3359091) (lf 1144024267790204968)))) (node (node (node (node (lf 1597579) (lf 123159665016876) (lf 1597579) (lf 1597579)) (lf 103916265447589) (lf 6912794663) (lf 92369915805712)) (node (node (lf 25839664226315) (lf 138553498501184) (lf 25839664226315) (lf 25839664226315)) (lf 4094074925) (lf 17114718439) (lf 123156846370860)) (node (node (lf 1835164) (lf 1130531063778312272) (lf 1835164) (lf 1835164)) (lf 128107132035209) (lf 2089211) (lf 15034138659)) (node (node (lf 11611234443) (lf 108862657576996) (lf 11611234443) (lf 11611234443)) (lf 679963) (lf 3457321) (lf 963862689703329820))) (node (node (node (lf 13221666949) (lf 123156979875886) (lf 13221666949) (lf 13221666949)) (lf 65424633159703) (lf 132506789404841) (lf 14362632208)) (node (node (lf 1225023080250834952) (lf 1135039055815114828) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 8523358271) (lf 132507057856721) (lf 117659825102900)) (node (node (lf 99517145063557) (lf 127552476479496) (lf 99517145063557) (lf 99517145063557)) (lf 100344827939109294114947084) (lf 2089087) (lf 1144046255204073539)) (node (node (lf 130303739076749) (lf 15839199340) (lf 130303739076749) (lf 130303739076749)) (lf 2072797) (lf 3408193) (lf 8855247889082935050268))) (node (node (node (lf 1122313) (lf 1080962874132234292) (lf 1122313) (lf 1122313)) (lf 105015642742935) (lf 9224444023324234301610) (lf 819740898585133084)) (node (node (lf 1237015) (lf 1130533258238197772) (lf 1237015) (lf 1237015)) (lf 565315) (lf 8389566517) (lf 10939367488)) (node (node (lf 127005338443943) (lf 129751768203276) (lf 127005338443943) (lf 127005338443943)) (lf 16174948553) (lf 1157564759124345056) (lf 123156979630096)) (node (node (lf 131403384971431) (lf 17181868148) (lf 131403384971431) (lf 131403384971431)) (lf 1892515) (lf 3318163) (lf 1080981568782991388))) (node (node (node (lf 909820592747806859) (lf 1135030263614505014) (lf 909820592747806859) (lf 909820592747806859)) (lf 94905178124558540946620442) (lf 1080994218402152620) (lf 1134992876326379548)) (node (node (lf 1286173) (lf 16846258284) (lf 1286173) (lf 1286173)) (lf 1468229558381068294) (lf 140204310192311) (lf 15034024003)) (node (node (lf 101716168335525) (lf 140749837549582) (lf 101716168335525) (lf 101716168335525)) (lf 134155184144532) (lf 3277079) (lf 15034023952)) (node (node (lf 12282388627) (lf 9076897076931306881104) (lf 12282388627) (lf 12282388627)) (lf 16443613413) (lf 3187075) (lf 1080987067146436648))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008901985585709100) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 64324987412517) (lf 15369543845) (lf 3441021)) (node (node (lf 42333143965709) (lf 131954818023488) (lf 42333143965709) (lf 42333143965709)) (lf 1564851) (lf 69826572574767) (lf 123156577935400)) (node (node (lf 10537312397) (lf 2097179) (lf 10537312397) (lf 10537312397)) (lf 127008023060679) (lf 1112522164304265398) (lf 139651399532611)) (node (node (lf 128105521160329) (lf 17181081620) (lf 128105521160329) (lf 128105521160329)) (lf 135254360342726) (lf 3473693) (lf 15033008144))) (node (node (node (lf 4630618117) (lf 1144037462198173740) (lf 4630618117) (lf 4630618117)) (lf 134702591025301) (lf 16577847527) (lf 98966985670672)) (node (node (lf 11745222795) (lf 139651399532620) (lf 11745222795) (lf 11745222795)) (lf 8389107741) (lf 1974385) (lf 819750800632234030)) (node (node (lf 1400995) (lf 9076428662987640897544) (lf 1400995) (lf 1400995)) (lf 1044949476249747592) (lf 14020088513050675347516) (lf 131956429316208)) (node (node (lf 1417261) (lf 12349390886) (lf 1417261) (lf 1417261)) (lf 1728715) (lf 3359023) (lf 774704902915325980))) (node (node (node (lf 2617434119) (lf 1135030263077634094) (lf 2617434119) (lf 2617434119)) (lf 11437512784544503480342) (lf 1080992019110461608) (lf 131948912074768)) (node (node (lf 1220629) (lf 1144046261109768304) (lf 1220629) (lf 1220629)) (lf 1564855) (lf 1153054011731837136) (lf 100066497396790)) (node (node (lf 8412526037914533249156) (lf 1153030365385375752) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13624729743) (lf 141304358953199) (lf 123155771523088)) (node (node (lf 8707709974640019669132) (lf 129755660517446) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 17248821457) (lf 3547567) (lf 123155771818012))) (node (node (node (lf 92368171745412) (lf 109963377115190) (lf 92368171745412) (lf 92368171745412)) (lf 9076653868811560468630) (lf 62129722466349) (lf 109964250284060)) (node (node (lf 14429642887) (lf 16845668388) (lf 14429642887) (lf 14429642887)) (lf 1630403) (lf 16980549813) (lf 15033720896)) (node (node (lf 8486322024707362447522) (lf 1107986672799105036) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1761491) (lf 3219847) (lf 1080962874132037648)) (node (node (lf 1071952929991475342) (lf 1044949475108126800) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1990819) (lf 3178857) (lf 900815594260381736)))) (node (node (node (node (lf 1335429) (lf 109962706026540) (lf 1335429) (lf 1335429)) (lf 11363716799950764670996) (lf 7047274567) (lf 3359103)) (node (node (lf 95118293049477) (lf 15033008192) (lf 95118293049477) (lf 95118293049477)) (lf 2056363) (lf 16175194343) (lf 810742501865848876)) (node (node (lf 14832345229) (lf 138004280049768) (lf 14832345229) (lf 14832345229)) (lf 8486466154191170060422) (lf 974953) (lf 15033983052)) (node (node (lf 8560118005452542083208) (lf 1153052356423565332) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1108003719927611542) (lf 3195173) (lf 138552827412496))) (node (node (node (lf 10000343173) (lf 117659421638702) (lf 10000343173) (lf 10000343173)) (lf 9002857885867424759972) (lf 16577781927) (lf 10939269136)) (node (node (lf 9346855575561) (lf 15034138700) (lf 9346855575561) (lf 9346855575561)) (lf 12684992669) (lf 1657386792662171728) (lf 95662612439086)) (node (node (lf 29140078338053) (lf 90169080578056) (lf 29140078338053) (lf 29140078338053)) (lf 59928551710733) (lf 141304224719085) (lf 138553499082876)) (node (node (lf 11068532865973856059428) (lf 1044936279760633894) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1810525) (lf 3424565) (lf 9297933718055750565916))) (node (node (node (lf 11208302727) (lf 117659824291892) (lf 11208302727) (lf 11208302727)) (lf 105015777091751) (lf 7449976939) (lf 139646432993296)) (node (node (lf 10537312403) (lf 16845438984) (lf 10537312403) (lf 10537312403)) (lf 2089151) (lf 111830139851395719213236274) (lf 123157517459510)) (node (node (lf 30239724199943) (lf 82472767504396) (lf 30239724199943) (lf 30239724199943)) (lf 114362766901390) (lf 1148555360443678910) (lf 109962705862672)) (node (node (lf 61027123585063) (lf 135253889826896) (lf 61027123585063) (lf 61027123585063)) (lf 1925349) (lf 3211591) (lf 1080973872201596956))) (node (node (node (lf 80396297311661228071944203) (lf 123158725574710) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 12416614568) (lf 139104127639725) (lf 117658213703708)) (node (node (lf 188437) (lf 1507355) (lf 188437) (lf 188437)) (lf 11953940561512599404548) (lf 8523800691) (lf 131948912074816)) (node (node (lf 1384489) (lf 9076734909961325903884) (lf 1384489) (lf 1384489)) (lf 14430134419) (lf 3514795) (lf 1080963973643681808)) (node (node (lf 1466419) (lf 140753059119208) (lf 1466419) (lf 1466419)) (lf 7047258149) (lf 3408241) (lf 123156577124392)))) (node (node (node (node (lf 1597575) (lf 123158725492780) (lf 1597575) (lf 1597575)) (lf 99517816152213) (lf 7449927719) (lf 3473791)) (node (node (lf 94568470126730) (lf 138552827412544) (lf 94568470126730) (lf 94568470126730)) (lf 4362575917) (lf 16175194287) (lf 94568939356204)) (node (node (lf 1564815) (lf 1130517868833275972) (lf 1564815) (lf 1564815)) (lf 128107132035269) (lf 1040507) (lf 138546787221571)) (node (node (lf 3154485291) (lf 91270471270436) (lf 3154485291) (lf 3154485291)) (lf 778315) (lf 3227943) (lf 139653010145296))) (node (node (node (lf 11074117765) (lf 1135017068938100782) (lf 11074117765) (lf 11074117765)) (lf 9002857885867424645268) (lf 7584161833) (lf 10939367440)) (node (node (lf 1224988445433233416) (lf 131956428636236) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1564735) (lf 141303419363565) (lf 98960543318068)) (node (node (lf 88255274414891845003001860) (lf 1153012773199069192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 59928551661581) (lf 9445872513900345000124) (lf 139653010710654)) (node (node (lf 95119232770189) (lf 13289062470) (lf 95119232770189) (lf 95119232770189)) (lf 1843421) (lf 3391803) (lf 900818891990007836))) (node (node (node (lf 13355901063) (lf 123158725558324) (lf 13355901063) (lf 13355901063)) (lf 135802102669463) (lf 16040943819) (lf 810737553593761820)) (node (node (lf 12147990677) (lf 16845471756) (lf 12147990677) (lf 12147990677)) (lf 175926223028284) (lf 2007157) (lf 13423108160)) (node (node (lf 88859811120682653817520134) (lf 12349177868) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1712209) (lf 141304224686305) (lf 819750793317302288)) (node (node (lf 11142328842320922066958) (lf 17181802604) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1925351) (lf 3490125) (lf 123155771916316))) (node (node (node (lf 11476787339) (lf 1080963973643862070) (lf 11476787339) (lf 11476787339)) (lf 516147) (lf 139104127590573) (lf 1080953531236483100)) (node (node (lf 237595) (lf 16845946950) (lf 237595) (lf 237595)) (lf 125907571875973) (lf 135805995245751) (lf 13422395459)) (node (node (lf 57727112224777) (lf 12349194254) (lf 57727112224777) (lf 57727112224777)) (lf 134155184259220) (lf 3408145) (lf 131948912050192)) (node (node (lf 12282405043) (lf 140753998643318) (lf 12282405043) (lf 12282405043)) (lf 16443580645) (lf 3252619) (lf 117659019083816)))) (node (node (node (node (lf 1335443) (lf 1080981569856733228) (lf 1335443) (lf 1335443)) (lf 103916265447573) (lf 16040927463) (lf 94568939094032)) (node (node (lf 25839664226311) (lf 139653010145344) (lf 25839664226311) (lf 25839664226311)) (lf 4094074909) (lf 140203773452463) (lf 123158389948460)) (node (node (lf 303139) (lf 1130537660848177232) (lf 303139) (lf 303139)) (lf 1044949476249747652) (lf 2056435) (lf 15034138691)) (node (node (lf 15772000427) (lf 127554355527716) (lf 15772000427) (lf 15772000427)) (lf 104576584825608356753915930) (lf 3375405) (lf 6641602571436743295004))) (node (node (node (lf 13221798021) (lf 123159665033262) (lf 13221798021) (lf 13221798021)) (lf 11437260579116744491030) (lf 132506789388489) (lf 14361845776)) (node (node (lf 1543675923) (lf 1144046255204073548) (lf 1543675923) (lf 1543675923)) (lf 4228309039) (lf 141303419347153) (lf 123157383241780)) (node (node (lf 99517413499013) (lf 17180983304) (lf 99517413499013) (lf 99517413499013)) (lf 14027415751) (lf 14093884496544902529086) (lf 1144052854756982908)) (node (node (lf 846771849111306380) (lf 15973417070) (lf 846771849111306380) (lf 846771849111306380)) (lf 1810589) (lf 3440961) (lf 900819991501651996))) (node (node (node (lf 1140924423) (lf 123159665082420) (lf 1140924423) (lf 1140924423)) (lf 135801968320663) (lf 1941613) (lf 89620667170844)) (node (node (lf 1252030384766599174) (lf 16845488142) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 581699) (lf 16980549875) (lf 5100822592)) (node (node (lf 100616656707719) (lf 134149814779916) (lf 100616656707719) (lf 100616656707719)) (lf 16175079633) (lf 141304291786976) (lf 1144009971319816208)) (node (node (lf 131403384971407) (lf 17181884534) (lf 131403384971407) (lf 131403384971407)) (lf 1990891) (lf 3514795) (lf 1135024764311535644))) (node (node (node (lf 1155085) (lf 1144037462869262390) (lf 1155085) (lf 1155085)) (lf 1564861) (lf 1135039063399415980) (lf 1144003926019784732)) (node (node (lf 10478020865789331144716) (lf 16846274670) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1468229558381068294) (lf 135805189939383) (lf 131954818023491)) (node (node (lf 101716168335497) (lf 90169885884436) (lf 101716168335497) (lf 101716168335497)) (lf 135804116164807) (lf 3424537) (lf 131954818023440)) (node (lf 16308953267) (lf 15906676933) (lf 3219847) (lf 1135030262674980904))))) (node (node (node (node (node (lf 1106053) (lf 1008905284120641580) (lf 1106053) (lf 1106053)) (lf 11363464594523139899412) (lf 9003074085041038983332) (lf 3473789)) (node (node (lf 42334217707533) (lf 138551887888448) (lf 42334217707533) (lf 42334217707533)) (lf 1564843) (lf 69826438324271) (lf 123158389915688)) (node (node (lf 12684861589) (lf 2097275) (lf 12684861589) (lf 12684861589)) (lf 15503909063) (lf 1144050110474928310) (lf 14362632268)) (node (node (lf 828755251310133384) (lf 140749837598740) (lf 828755251310133384) (lf 828755251310133384)) (lf 118211594469526) (lf 3490077) (lf 131948912148496))) (node (node (node (lf 2483200005) (lf 900818893197967406) (lf 2483200005) (lf 2483200005)) (lf 134702859460757) (lf 16040911047) (lf 98960543219728)) (node (node (lf 11745222791) (lf 15034138824) (lf 11745222791) (lf 11745222791)) (lf 12685058221) (lf 62129856946281) (lf 95668450885678)) (node (node (lf 1466531) (lf 78074452492296) (lf 1466531) (lf 1466531)) (lf 1925323) (lf 14020088513050675216444) (lf 138553498501155)) (node (node (lf 24741897609229) (lf 127554489745446) (lf 24741897609229) (lf 24741897609229)) (lf 2056403) (lf 3457327) (lf 963864888726618140))) (node (node (node (lf 4765048839) (lf 1144037462332391470) (lf 4765048839) (lf 4765048839)) (lf 101717107957927) (lf 1049465172316979368) (lf 138549404860432)) (node (node (lf 1946329107) (lf 1135039062526099568) (lf 1946329107) (lf 1946329107)) (lf 17114325175) (lf 1153054011731804368) (lf 109963377139766)) (node (node (lf 8412526040113556504708) (lf 1153052355618258952) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 16040681615) (lf 1153061709118619886) (lf 1080949679992307728)) (node (node (lf 1062952877763625100) (lf 17181491270) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 140752589652176) (lf 3195205) (lf 109961632383004))) (node (node (node (lf 109960357789828) (lf 117659958509622) (lf 109960357789828) (lf 109960357789828)) (lf 101717107974313) (lf 68726792233005) (lf 89620667269148)) (node (node (lf 14429905047) (lf 1130512369127571492) (lf 14429905047) (lf 14429905047)) (lf 1663171) (lf 16443547829) (lf 15032934464)) (node (node (lf 8486285992611741450374) (lf 140749837533196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1990867) (lf 3293443) (lf 109963377033232)) (node (node (lf 1071961176664260750) (lf 1098992670636671056) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 8929278100447367282850) (lf 3211625) (lf 1008901985317273640)))) (node (node (node (node (lf 1597573) (lf 117659287420972) (lf 1597573) (lf 1597573)) (lf 101716973740197) (lf 7047274535) (lf 3383707)) (node (node (lf 774704907278172292) (lf 131948912148544) (lf 774704907278172292) (lf 774704907278172292)) (lf 1126004373065187498) (lf 132507192058031) (lf 819749701120606252)) (node (node (lf 990895282651824268) (lf 138005085356148) (lf 990895282651824268) (lf 990895282651824268)) (lf 128106595147973) (lf 958569) (lf 131952334995532)) (node (node (lf 1044936279962468488) (lf 134150485868566) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 778333) (lf 3309861) (lf 139652339056656))) (node (node (node (lf 11074084997) (lf 123156979777582) (lf 11074084997) (lf 11074084997)) (lf 9002857885867424759956) (lf 15503777959) (lf 4496818192)) (node (node (lf 44531361898509) (lf 131955757547596) (lf 44531361898509) (lf 44531361898509)) (lf 16980091053) (lf 1657386792662138960) (lf 1080959575597277230)) (node (node (lf 55528894341157) (lf 828752500516749320) (lf 55528894341157) (lf 55528894341157)) (lf 59928820162629) (lf 141304224719037) (lf 139653010145315)) (node (node (lf 11068532857727317475340) (lf 1107986674543935526) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 8389369933) (lf 3359031) (lf 9371720694350722990108))) (node (node (node (lf 13355786375) (lf 123157382430772) (lf 13355786375) (lf 13355786375)) (lf 135802505339063) (lf 16040960235) (lf 756694358065217564)) (node (node (lf 12147925139) (lf 138001058430984) (lf 12147925139) (lf 12147925139)) (lf 175926223028284) (lf 16577896691) (lf 123157516673078)) (node (node (lf 56628540203047) (lf 90169349013516) (lf 56628540203047) (lf 56628540203047)) (lf 130855844003982) (lf 141304359002353) (lf 117659287257104)) (node (node (lf 61026049777679) (lf 17181573200) (lf 61026049777679) (lf 61026049777679)) (lf 1990885) (lf 3293511) (lf 1135017067730141212))) (node (node (node (lf 9597722763) (lf 1144024268729729078) (lf 9597722763) (lf 9597722763)) (lf 516157) (lf 139104396091621) (lf 123156242333724)) (node (node (lf 188425) (lf 1507451) (lf 188425) (lf 188425)) (lf 1459221259480481796) (lf 8523800631) (lf 138549404860480)) (node (node (lf 22542605918217) (lf 1153035863212032012) (lf 22542605918217) (lf 22542605918217)) (lf 16443285653) (lf 3547567) (lf 13422297104)) (node (node (lf 3691421747) (lf 140753327554668) (lf 3691421747) (lf 3691421747)) (lf 7315693605) (lf 3457393) (lf 123158725460008)))) (node (node (node (node (lf 1204363) (lf 117659287519276) (lf 1204363) (lf 1204363)) (lf 134702322573477) (lf 7986798663) (lf 89620666875920)) (node (node (lf 94568470126724) (lf 139652339056704) (lf 94568470126724) (lf 94568470126724)) (lf 4362575901) (lf 17114718443) (lf 94563100811308)) (node (node (lf 12751913102) (lf 140754334285892) (lf 12751913102) (lf 12751913102)) (lf 114912455598217) (lf 1007731) (lf 139648916504652)) (node (node (lf 3020251147) (lf 828753601907441700) (lf 3020251147) (lf 3020251147)) (lf 1007711) (lf 3260711) (lf 1135039055815114768))) (node (node (node (lf 13221601413) (lf 1144024268192858158) (lf 13221601413) (lf 13221601413)) (lf 1499191) (lf 13282160193960349040680) (lf 5100822544)) (node (node (lf 1225023080250851340) (lf 138553498501196) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 4362592311) (lf 141303419363561) (lf 98966985867316)) (node (node (lf 99517413531813) (lf 12349145096) (lf 99517413531813) (lf 99517413531813)) (lf 100344827939109294114947140) (lf 9445872513899808129212) (lf 1135039055815114819)) (node (node (lf 130303739125925) (lf 13960151120) (lf 130303739125925) (lf 130303739125925)) (lf 16980386013) (lf 3473723) (lf 963869286773194780))) (node (node (node (lf 13356032135) (lf 117659824390196) (lf 13356032135) (lf 13356032135)) (lf 100617327796375) (lf 16040943787) (lf 810733699330375708)) (node (node (lf 12147925125) (lf 101164465217548) (lf 12147925125) (lf 12147925125)) (lf 21475369022) (lf 8389566579) (lf 13422321728)) (node (node (lf 100617059377319) (lf 108861046964236) (lf 100617059377319) (lf 100617059377319)) (lf 62127843418129) (lf 141304291885296) (lf 109962840096784)) (node (node (lf 11142328850567594852366) (lf 134156391448686) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1990887) (lf 3277139) (lf 1080949679992700956))) (node (node (node (lf 13624270987) (lf 123159665098806) (lf 13624270987) (lf 13624270987)) (lf 516139) (lf 1135039063399416036) (lf 1080949679992627228)) (node (node (lf 221203) (lf 16846028880) (lf 221203) (lf 221203)) (lf 15369543813) (lf 140204310323415) (lf 13423370316)) (node (node (lf 1333122667058085896) (lf 114358739402766) (lf 1333122667058085896) (lf 1333122667058085896)) (lf 134154513055892) (lf 3457297) (lf 13422395408)) (node (node (lf 12148170899) (lf 7674737355146901635140) (lf 12148170899) (lf 12148170899)) (lf 15638241477) (lf 3424633) (lf 123156577222696)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144031964640034860) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 134702859493557) (lf 16577798375) (lf 94562496643088)) (node (node (lf 1215997189164187654) (lf 14362935372) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 8389107765) (lf 16040911023) (lf 1080958476085649452)) (node (node (lf 319523) (lf 1130538760359821392) (lf 319523) (lf 319523)) (lf 936859236700815496) (lf 2056427) (lf 131955757547587)) (node (node (lf 11745452171) (lf 134151425392676) (lf 11745452171) (lf 11745452171)) (lf 1810643) (lf 3391789) (lf 6715389547731715719196))) (node (node (node (lf 2617319431) (lf 1080981569990950958) (lf 2617319431) (lf 2617319431)) (lf 11437512784544503578662) (lf 132506789388457) (lf 15033720848)) (node (node (lf 10134659219) (lf 131956429471856) (lf 10134659219) (lf 10134659219)) (lf 8523341879) (lf 141303419314385) (lf 123157382455348)) (node (node (lf 125906229502117) (lf 936849886690279432) (lf 125906229502117) (lf 125906229502117)) (lf 14027415695) (lf 14093884496544902398014) (lf 1144052852273938499)) (node (node (lf 1062952877763674276) (lf 16376070260) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 16980353181) (lf 3473729) (lf 963870386284838940))) (node (node (node (lf 2751602697) (lf 1080987067951743028) (lf 2751602697) (lf 2751602697)) (lf 7010591510958326464662) (lf 68726792478797) (lf 85766403784732)) (node (node (lf 12282159251) (lf 9933119508) (lf 12282159251) (lf 12282159251)) (lf 614467) (lf 139104664576181) (lf 14362632256)) (node (node (lf 127005875314855) (lf 135249326424076) (lf 127005875314855) (lf 127005875314855)) (lf 132506252353737) (lf 141304157569248) (lf 109963242799120)) (node (node (lf 131403384938639) (lf 936856486981271620) (lf 131403384938639) (lf 131403384938639)) (lf 1925315) (lf 3195235) (lf 1144031963566293020))) (node (node (node (lf 24740152582155) (lf 13422395456) (lf 24740152582155) (lf 24740152582155)) (lf 1548467) (lf 1135037413930598572) (lf 1144000075715338268)) (node (node (lf 10478164980977407000588) (lf 16375513115) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 14430052551) (lf 1144050111280365782) (lf 138551887888451)) (node (node (lf 128105521160359) (lf 1153012774004375572) (lf 128105521160359) (lf 128105521160359)) (lf 118211661586583) (lf 3375389) (lf 138551887888400)) (node (lf 8929043885775664726162) (lf 15906676901) (lf 3375485) (lf 1144037461929738280))))) (node (node (node (node (node (lf 1138821) (lf 9297969755648862617644) (lf 1138821) (lf 1138821)) (lf 11363716799950764785700) (lf 7449944167) (lf 3506557)) (node (node (lf 42334217805837) (lf 139651399532608) (lf 42334217805837) (lf 42334217805837)) (lf 2056383) (lf 69826438291503) (lf 1144006675268616232)) (node (node (lf 14832345237) (lf 2097403) (lf 14832345237) (lf 14832345237)) (lf 14430036103) (lf 7986913385) (lf 14361919555)) (node (node (lf 1044936279962468516) (lf 1153030366190682132) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 135254360342678) (lf 3522845) (lf 15034138640))) (node (node (node (lf 4630814725) (lf 1008905284254859310) (lf 4630814725) (lf 4630814725)) (lf 134702322458773) (lf 16040911015) (lf 100066497314832)) (node (node (lf 1171591) (lf 138553499123836) (lf 1171591) (lf 1171591)) (lf 12685058205) (lf 62129856913489) (lf 109964250431534)) (node (node (lf 1351717) (lf 1152999579059339272) (lf 1351717) (lf 1351717)) (lf 1663115) (lf 14020088513050138345532) (lf 138553498820732)) (node (node (lf 59926403915789) (lf 134151559610406) (lf 59926403915789) (lf 59926403915789)) (lf 2056395) (lf 3375413) (lf 1008900885000323100))) (node (node (node (lf 9597689991) (lf 1008906384169156660) (lf 9597689991) (lf 9597689991)) (lf 101717107957911) (lf 1080992019110232232) (lf 138546787147792)) (node (node (lf 3557007381) (lf 1144046261780856944) (lf 3557007381) (lf 3557007381)) (lf 1564847) (lf 1153054011597586640) (lf 100066497495094)) (node (node (lf 1368103) (lf 78074720927756) (lf 1368103) (lf 1368103)) (lf 16040648847) (lf 1153061709118619838) (lf 109962437394448)) (node (node (lf 1433647) (lf 127557308317776) (lf 1433647) (lf 1433647)) (lf 106994141370981130044981282) (lf 3293509) (lf 117661167222812))) (node (node (node (lf 109962438189190) (lf 123157516648502) (lf 109962438189190) (lf 109962438189190)) (lf 12416630964) (lf 139104396091627) (lf 85767007789084)) (node (node (lf 963870385950048390) (lf 1130538757407031332) (lf 963870385950048390) (lf 963870385950048390)) (lf 1728707) (lf 1135041812513980596) (lf 15033983040)) (node (node (lf 8486322021408760414342) (lf 8707800028486463782924) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1728659) (lf 3449251) (lf 117659958427664)) (node (node (lf 1071961176664227982) (lf 1107999869891428432) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1876069) (lf 3285391) (lf 1008905283852206120)))) (node (node (node (node (lf 1138823) (lf 123156845559852) (lf 1138823) (lf 1138823)) (lf 101716973740181) (lf 7986864231) (lf 3408255)) (node (node (lf 85771370446980) (lf 15034138688) (lf 85771370446980) (lf 85771370446980)) (lf 1548349) (lf 17114734831) (lf 94568939257900)) (node (node (lf 1237135) (lf 17181376539) (lf 1237135) (lf 1237135)) (lf 110514274869385) (lf 206716105818216) (lf 131948912148547)) (node (node (lf 1044936279962452104) (lf 17181098006) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1007709) (lf 3162407) (lf 131956428636176))) (node (node (node (lf 13221568645) (lf 123158725509166) (lf 13221568645) (lf 13221568645)) (lf 9002839869819446395028) (lf 9076870068535266164902) (lf 13422321680)) (node (node (lf 44531361898505) (lf 138552827412556) (lf 44531361898505) (lf 44531361898505)) (lf 16980091037) (lf 1657386792527921232) (lf 1144009971319988270)) (node (node (lf 88255274414894044227608610) (lf 91268592222216) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 44535388872717) (lf 141304224653501) (lf 139653010448510)) (node (node (lf 11068532865973856059404) (lf 140749837746214) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 6241755165) (lf 3424567) (lf 900815593455075356))) (node (node (node (lf 11208351879) (lf 1080962874132135988) (lf 11208351879) (lf 11208351879)) (lf 101717107859607) (lf 15906726091) (lf 774708756574732316)) (node (node (lf 99516339626117) (lf 1130538755527983112) (lf 99516339626117) (lf 99516339626117)) (lf 175926223028284) (lf 16443662515) (lf 1135007172595253302)) (node (node (lf 88859811120685952419553314) (lf 91268860657676) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 130855843971214) (lf 141304359002337) (lf 123156845395984)) (node (node (lf 11142112669538808283150) (lf 17181769832) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1876163) (lf 3391821) (lf 1144024266984898588))) (node (node (node (lf 11476770955) (lf 117659958607926) (lf 11476770955) (lf 11476770955)) (lf 499763) (lf 132507057823917) (lf 123155771842588)) (node (node (lf 172041) (lf 2056376) (lf 172041) (lf 172041)) (lf 15369576645) (lf 140204310421719) (lf 138546787147840)) (node (node (lf 57727112241189) (lf 9076870017950147264524) (lf 57727112241189) (lf 57727112241189)) (lf 134155184259268) (lf 3358987) (lf 14361821200)) (node (node (lf 3557187603) (lf 140753461772398) (lf 3557187603) (lf 3557187603)) (lf 6778560549) (lf 3482023) (lf 1080973873006903336)))) (node (node (node (node (lf 1335435) (lf 123156845658156) (lf 1335435) (lf 1335435)) (lf 134702322573461) (lf 7986798631) (lf 85766403489808)) (node (node (lf 1171471) (lf 131956428636224) (lf 1171471) (lf 1171471)) (lf 8389140541) (lf 16040943791) (lf 117659288231980)) (node (node (lf 1843357) (lf 140754334302278) (lf 1843357) (lf 1843357)) (lf 128106595131529) (lf 2072827) (lf 139646433067075)) (node (node (lf 11745468587) (lf 12349374500) (lf 11745468587) (lf 11745468587)) (lf 778267) (lf 3309863) (lf 1144046255204073488))) (node (node (node (lf 11074183301) (lf 117659421737006) (lf 11074183301) (lf 11074183301)) (lf 65424633258023) (lf 132506789404873) (lf 14361583632)) (node (node (lf 1225023080250851336) (lf 139653010145356) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 4362592303) (lf 141303419347177) (lf 98961147322420)) (node (node (lf 125905692598437) (lf 114358336749576) (lf 125905692598437) (lf 125905692598437)) (lf 100344237589254090412032012) (lf 9335178535360133824700) (lf 1144046257687216240)) (node (node (lf 130303739125901) (lf 15570763880) (lf 130303739125901) (lf 130303739125901)) (lf 15101304989) (lf 3375425) (lf 1008905283046899740))) (node (node (node (lf 7305658333200028598407) (lf 123157382529076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 135801968418967) (lf 15772246187) (lf 819744752848519196)) (node (node (lf 810733704834072708) (lf 101164466003980) (lf 810733704834072708) (lf 810733704834072708)) (lf 21475369020) (lf 8389566565) (lf 13423370304)) (node (node (lf 96218610196615) (lf 114358605185036) (lf 96218610196615) (lf 96218610196615)) (lf 15101206729) (lf 141304291885280) (lf 117659421491216)) (node (node (lf 11142328850567594819598) (lf 17181818990) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1892547) (lf 3391835) (lf 123159664885788))) (node (node (node (lf 13624500363) (lf 1080987068085960758) (lf 13624500363) (lf 13624500363)) (lf 417835) (lf 9298240007368016167084) (lf 1134996726765027356)) (node (node (lf 221195) (lf 16846225512) (lf 221195) (lf 221195)) (lf 1026930679425286276) (lf 140204310323383) (lf 14362935459)) (node (node (lf 1333122667058069512) (lf 17181032462) (lf 1333122667058069512) (lf 1333122667058069512)) (lf 1098999269451923604) (lf 3490065) (lf 14362935312)) (node (node (lf 16308936883) (lf 1153035866970128452) (lf 16308936883) (lf 16308936883)) (lf 15638241445) (lf 3449251) (lf 123159664984104)))) (node (node (node (node (lf 2483101701) (lf 1080987067414872108) (lf 2483101701) (lf 2483101701)) (lf 101716973625493) (lf 15638257863) (lf 95668450738192)) (node (node (lf 11745222795) (lf 15034024012) (lf 11745222795) (lf 11745222795)) (lf 4094009373) (lf 17114718383) (lf 1144008874291871788)) (node (node (lf 1351843) (lf 140754334580840) (lf 1351843) (lf 1351843)) (lf 8560226109437932765320) (lf 2072701) (lf 138552827732092)) (node (node (lf 15772016811) (lf 17181212708) (lf 15772016811) (lf 15772016811)) (lf 1810635) (lf 3440941) (lf 774704902110019612))) (node (node (node (lf 4764803079) (lf 1144031964774252590) (lf 4764803079) (lf 4764803079)) (lf 11437512784544503578646) (lf 132506789159081) (lf 15032934416)) (node (node (lf 12013723795) (lf 138553499238524) (lf 12013723795) (lf 12013723795)) (lf 8523341871) (lf 1153054011731837160) (lf 123158390014004)) (node (node (lf 125906229436549) (lf 1044936277747367944) (lf 125906229436549) (lf 125906229436549)) (lf 16040730767) (lf 14093884496544365527102) (lf 109961631989776)) (node (node (lf 1062944631225090188) (lf 2097336) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 15101305041) (lf 3506497) (lf 109961632284700))) (node (node (node (lf 110512261111943) (lf 1135030263480287284) (lf 110512261111943) (lf 110512261111943)) (lf 9076653869361651925158) (lf 68727060930637) (lf 109962102800412)) (node (node (lf 14429642899) (lf 138001058529300) (lf 14429642899) (lf 14429642899)) (lf 680003) (lf 16980549861) (lf 14361845824)) (node (node (lf 100617059360903) (lf 17181016076) (lf 100617059360903) (lf 100617059360903)) (lf 131956429430984) (lf 3162371) (lf 117659824193552)) (node (node (lf 855780147877691534) (lf 140750643200068) (lf 855780147877691534) (lf 855780147877691534)) (lf 1925283) (lf 3260771) (lf 1144037461124431900))) (node (node (node (lf 24740152582149) (lf 14362935360) (lf 24740152582149) (lf 24740152582149)) (lf 1548459) (lf 1135039063399366828) (lf 774711505823563816)) (node (node (lf 10478164998020038606868) (lf 16846323828) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 15503794375) (lf 1144050111280365750) (lf 138551888470140)) (node (node (lf 101716168319113) (lf 12349243412) (lf 101716168319113) (lf 101716168319113)) (lf 135804116164759) (lf 3391773) (lf 139651399532560)) (node (lf 1482805) (lf 16443547845) (lf 3391869) (lf 900815594528817196))))))
set_option maxRecDepth 524288 in
private def p18341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd2a2f8c42702c917be1cf834a817b02f454b4071801e01c22f3c2e1148d17862158a848a6b144429a441188222ab22efc2a10c09176e0908a628bb314741d445d780a22b3220ac2e108290bee02282fa8ac714442b145d58a2e29da2e9c551149d03fe07980fe8a531444294412f823604ba099c11b02650406079810081f703cc07d40fd81e603f2174c2d905d1054608e8150829f04740a7453b8a2614ea2a0c5130a8114f6289853c8ba3144450e45c38a222902292c5110a49149e28885268a7f144c29f45878b86161a2e7c5db0ba5000e2ec80028b6b17bc2e845998bde16622bac5ef0ae916ae2fb85aa873718041cd45658c0215922d9c6010b9d132e30684ca80d7183403545ad8c1a16b21b0c5e706c1132e2f884ca878f17841e3456f8bbe0f1a1cdc5d707350d862ea836084f316d413c45658b6609e2035c56f00d5000e2b2800295a301245604aaf808a2aba54ec519153929fe0228a7e8343048c0d045458a3215122a3c5190a8d152628c854882cb04840b241638242058a0a2c11f0289050e08f81428283047c0a041618242058222cc51d08b114ce28b85328a63145c29841fd824a07f229bc5170a6d28361518a0c85ef0b8417b4a6180a22982185c429061529be0288a6e94eb0b1453a40958a320252528c05514a129a61708a68959f0d8c1c14a67870210a41298a66838b085c14641bf837e09fc0e24abb87f62aea50dc2c114352b3605e825b01cd0916122828c89fb108c27e45f98bf210d2530c12104b62982565c3a307152b2609082510856058a559c12115652ad651482cc82a704740a94aad823a2ad40e68aac89fb150c27e416980a2048412d8168958f028c00e4ab388562aca562c1b705192b0e24f8a7086170b8c02983810615291e01c82f68b6318342d8827886f30484523437586ea0e741bc45fb8056018a2e5c41d088517162e285fb008a172a560c02900c52afe0148064957b0e8c1c14abb85c200d417b4ab984a609a255bc21b041e0a32553c3b307890bee16d823905f62abc2e6caa70b990bb616c82ec956b104417c45dd8bf617741e341678242059a222c41f061a0fd422245cb8b9629fa559c25102cd2ac60cf828c955f047420c815294df10845374aad8b9a2a9c0a84aab9492172a554c103011d2a9e2ec8596954b011c024811495470f6c2504aa186c60e1a20ac4cd07fe0f9217dc41505f517ce0148a8c8af30fcc22245718be615c2119c5e70af108be119827d045d2a7e17e8382948f01545234a9d891e1512529c2c914a5201e14b82910526201a23fc0bd01ad11ee23f83cb08f52a6e140827b0a9e1522302c511075a02142b18465035e18142d0c5ef0b412a6626683ff09cd2a5e06e80bf0462099a54ac46306aa02144b34a9385820972548c3c9079612824f2c50d13c92a3e069822c951b01b404845058a32145c2ab45018a020f542824a8b824205a621581688b5f17dc2d74a898a320a32543c1bd038a06640474a8589fe13f412d8384938f01b404745898b12271a541c12303320072540c01107c929fe20c82f985b60be24e4c121084e0f922fcc58f0bc516264e485071395157e00185890bf2157a53ec2790b6e18342d845f5856e0b3a2b3c5670be90bae16c82ea8b9317e42e44131823604c2291c5110a451486288852094f7144414e852294f30b641f482ea94ef138c299409585961522049c093000e025253ac51909f2151a4f3c2b713cd281e26f84db07c9158e15084650a4d14d61d6845f140d01a628b85330a6a13341fc83e480cf01a400280668ac3000c2b1856080e3005403880e714e70dfc1d4457b8bee15ea538c2c90a9529be090824f02fa059a0fdc1fb0519279e14b82d293c7278c28589e694db02f4073454b8a32152a535c36307510df619d837d075129a6201803b05ed171e2ec85c68b1717ec2c54a67899a140a532c1ff04cd298e28c8169084e10ac2a54a618856059a52fc12102d1297624f8a5b81520792065c0d10196007252cc3db09cd295e0548a55832e0792529c519093e1522528c121085a05a2527c54d11312936526854f0aa222e2526c8b30a9a22d2525c5170a6929262fd85c4948f10b40b3459d8c021672522c5c70bb21632521c5ab0bee1602520c4d9053a149251fc4330252266a51ec44d08ed182e30584aa947716ac2fb86029473065c0f04449879213fa223c4470792112251bc1bb051a049c0f58206946b0b5c3034a33884613fa305c60b0c1a17a22f6c4ab0ad315a42f64a1d853e2872516c29b145928c60918125051907060cb81c0945f025c0f44a0d8a222832516c511076213642924a2b856a283a514c5b90aff18042bf457794220b3a2b5c56b0aed289e09a82a5037516a630085a8944b0b9417383a89447083450b4a218a1a12ba50fc0c309a60dca50ec3b108c2149a50dc1f3142d286614b82950f99285e0cb82a50519285607983b101fd284e28884d9059e148c508c5ff0b71283e0f6823e941b0ec4292458f8bf2163a2e0c2cf0adb15b42e045a58bde16922d1c60d0b45282e1b18372941304e40c54a078956149c2f585ff8c0217fa502c60d0c15280e03d81c094030a940de49ff85a61616305860d0b6d15ce14a80f305a602042df810105af15ac2c242d58afe18042b9426d85ae09b416a49fd856a0b524fdc3250691) (ReplayFast.packedGroup 6 0x17fc2de85990aea0eb42938aef174e10c421f84bd096a26d44dd87e70662017405981cd02e92e9e24787b786b21302124c24909220b2414b826d0b7215fc2ff8857032e1aec35f83ad0cfe14943db84d305560eec0e0808b00da040c1b383728ffb217c2ae884d10ba0a5c52988270ffa279a5d2c48109592e8e1b2836e971311945c4413790be1f7c09b845b109a2e8614b826d0b7217fc29383ad10ad2e4e15a8576826f217c4268297026e21743fe826c826f213409b8249900a2e6442b413790ae213414b8b93104e279c2dc85ff0afe1aec35f8519075a19fc29287b709a60aac1358267174210fc27b84f104920934146819b07ca04dc17784049743099c1628b9d891e152a5c9c491032e0b240f08b0117262acc5384b93832e05540bc8847037a0ad4155885705a21edc2dc857f0cfd1ff62dc85ff172a215a3efc89b1192218414b87fd0fbe2e4a5ccc2970ac6177c30482750b811f7e2bf88b70cfe0eec3ef4b9185860a323fec8c91136155c3fe8b91172716e41364b9188b6226c14b85ff1722149a3fec9bf1732226c14b826d0b7216f42bf85ff0b322e843ef8b9d086210fc5c982a701a61ff4134805d03e605dc0938230973b226c14b8b9904da16e42bf85ff17421f7c5ce88230ac622da5d0c67f116d2e76152889b052e09b42dc85ff0b7a15d406988b7021a0eb429284d3173a2e7e152813504fa08c25cec07b0ffa017405c8353098d2e6e304856d04d92e66463889b052e09b42dc85ff172f22dc5cac45f164d2e4e269852517230eb445b4b8f87622cfa5c6c5d1076228d459f4b8b8512070a5c4c085035d122e08182288913122424583e4970f043403d80b2970b0d642624b0d832e06f257bc08516812b9e15f8b0c94f30a6c5734a41854a2bda28ac03114f104c60138130899702fc52043618a2a132a16fc2df06c101ae07b806a97070a7c5aa4b7185462dc258dc2a11635284e14b8a128a670ef42994b818592126c0ac8a3896ab0ebc5aa4abb94d22aec0dd4b7f87860d7a5bec0d102192a8e15183b10afe17fc07f8aa314192a4e0aa8a9296f70a4c166467f875e19fa5bcc2c701520452246c48d07ca146c0fb8a16891b05642468a3896ef15745294b7581ca287211bca050a7e14ec1cb82370b612b761608adc96e70b2c2a34aef891e025213ec28904fa04d40de406d83c207940368aee96e30ec40804b6f8f7e020c43e4b6d86aa02d25b5c1010b0e18242934b6986b60f1233fc0830201102e11483e981922a0a176c2cb0229090e1fc867e8043102c01083e905f20bb2120c24304e609022fcc5f902a1104602284109503004c54043fd80660ff25afc3f116bd2d9e01a831e96cb13e413143fd87fa06e40a0442d87620a8c293405580aa10b25b1c5a10b792d86171834896bf12dc2214b5d8eea1cfc043874a94b3296423b4b37806e2cda5adc4b308ed11fe01c847e8cff11344e4464d8cfe1934040861896b31d2c3d0808310212d5e017802b06e10bae2e382ea861f0c3c18681888bab0ee415485d496ab021c0804b5387f60fe41b7460d86b20bf4054860c96a30b445a7c5af0b752d3628e845388a60ea25a5c1230242077a5a4c0df01c600725a3c36306e12cde1138b36968b06740f24b4389ba13841f24b4180ba02e20d8c3a3070d06b60d8827103592b2e5658350967f0a7c0408100967b0b2c2ad4b3b82aa078a299c2af0a652c661de8b1896730a4c58e4b37880205120f3c49f03c7079c14281e2966b10c40c74b338aa212441648548966313b44314b2f8856058a596c1930bbd2cae027816096530de41a74af3864e01e2551c0c315e50f561ea8aa2964f0eb42934b2583262b6a591c4830a752c86185834e963f10041fe8536963b064c0d74b1b88ca0eb42944b19855e292a2b1c3ad0ac50c26184834e962f09dc104415f82be2a4a58ac003078d2c4e27884f7162311bc23483e4961f0ae429e43398b6612ac1c983390bd52bae1568aea961b120c29f4b0b83e608b2584c5770a49173e1678a110a4d0cd62e78334960f07b451dc29d14761492575c3b515d52c160b18a5109320d3a581c42702c52c0624882c903c2013c0f24aff83f22bf61b380c0934b05b44d24aeb8aa62baa57dc433095d2be615183b108b6149a57bc13504552bd61b1838495e7134c1164af1818608ba577c04f00392bb61aa853495d711c452545b38c1614fa19cc5b306712ba6502853c95cf031c07f4a3b94760822572c2bd09da14f2571c2030b612b8619b85b50b05173e2e7860688eb06ec0cd847495bf0dcc1b780390c012b760aa81de959b2b3414641dd809e07722e2c3550b8917c602785f095b716c42cd81ae95b300cc0a04a6594ca04ca2e2c5c505d5133e26781fc95af059450d816695ab01441278166828700dc200822702852b4e0d0828c959b11540d04aaf86860ea210fc21f028510b62168164948b0cf4535413187de04c452282ec955b100c0a14aab804e0bb20eec1dd084e297a2f8c1dd0be12aa606e801c94c711445314a97820608ba542c19f07c929e61938aa894ef1154531c06f034112c620d83f10962110a527c04d00c5291e02480629483091c073432f819a0302011c023065d287616181148c1b124c1a7460583ea030217ccaab05f1173653f85cd155d0cbe1978a788c030fec17b45f78746)) (q (ReplayFast.packedGroup 6 0x17c3f5814906b229544d1405f859610fc02f4b05824e08a252acb2b160928e651a8a0c886f16842c1430186021f7c09b806d177628e408c848f17520d641658519054e10dc52a828d164e10a417e8bbd0a052c9e4fd858d069d29561658829052e0b442db848f1752176c1ac851103d6295417e834f0692043c1d18384886f20a414b82d10b7217fc2db82cb091e2ea42ed83590e1214445e08bbf086e0a5c260805f165a116c5934bbf8a320a9c1468a31177d2f160698228977f066c2478359177a2c445df83e497830a9c5e04bc3811600725e0c1eb05961464518848f1752176c4148bc109ea295652a883a978307dc14483590e12140c58882fd037a27ec09e83e4977b13345474b0189a6149252ac9bb11d6268c0e485b092b31194042895889170a940d9848a9473123c5d484f906b21c2421d8469977a206221dc2c503e614641528a31051a11a40cd8249080b10ec09e84048c1b0324067801c86032eec09b87df0a320b242488bc115860d6452b80718c1a02a45bc834d069e04641cf8301054e034c073810d001201c24e3c49117520b2428c82a5032e285c52a8a3914622c040fb842b15ae10fc09a8a2704fa063c5888061144a042c4e34bc197761f7c0368137027f0d642488709158607cc16480a916f20d3412d80e101ba046419381e9054e13c4091801d019e04fc1144bbf887613025decb9911552a3e1538a8e977701b45dcc55d137d2ede0698118976b028400e45db82d2176c02782ec80bf04d40c3818f00be176a0eec1dd0bb62d9e0288114965b21c441c87f514cf05244d147e1851209fc5424141845608b401b81408fa70b2452b4459864a1162186c1f500390ba61528a17146207dc1f2406d826e1f7c174816300da203c18685d7905a132e596888a861b203c150888b06b2158c30382d716aa1f0c1538491175202a43068b79069e078c0298a6709962ae42eb8179046101b63ef813705d2058c186806d08b60a5c13685b90b3a17fc29383ab075a0ec441c88170fa6034c59c82a70be701ec08645bf87fa08c227bc4d30461092627b8248863f055c05281e280db046424885bf05921464153806d04ca10fc06983bb021a29c4038806102720c7a036c2c90a320a9c518849100da12dc529406d854e116c14b826d0b7216742ff85270a460eac1d684d30e16205c069810d00f60ff40d78231032207cc0fa81e103ca01b41bc85f316cd16fe24884bb012915ae2b585be861b1f7c09b82e902c6123c1ac84c104da1f842dd856701a60eec18684e917510c36218850f09a60dd41b9830d151b0e8c1a44a2383c22c4c0f244f1854e07cc278431f806a288c18f407181222a340388114863f2d1c18f84290a0513c6164851909ee13c4542ca31150a0a32414c2b710512ec604b82ed16c3078c06c814704812c4e0278166956728a413647e1852e09b42dc857f0fc21f4c5c788168fc317fc2bf85630cfe1e9a261c7e117321fd20b1c4c302c62aca234c48f058a2c4c2a5416382c612dc24783590dc61b9c15282cb0a9611a45898269026a046456282ed069e0bf41808a67099629b41184ac58142029c0878a8b158911a624782cb0a9614642348a5482c7123c1ac8a530a92131441682c5087e10dc433816317621faa57ec19103852ace26186e30dce0d6424784c1087610fc21b851905962d82261c4c3091e0d6438482a50a320b2c577854b096e2acc08a834f04a62ae417e830114ce04d45da4ab3854a28c405080a70152043c5598265026a2a2c08c8ac58312018400e81f501922bf2559c45b052e0a9413685b90bfe149c1d583ad07621f4c0698269021a07cc5624829856a20a2511c1f7099a1236069823088d30a94518846f08d2288c51c80a51566123408c810b144929561648a54976b02f407344e583ee0a32202c2ef09ca10125d6c3cd0792140a3dbcb8b0461130e24784c30f6e10ec21f8437097a1c241528519059628c45b0c5cb0a96066c1f284f104d11c261728b608b970a945d644c386b2130a29aca25150512c600a80e685d30ba4384855d112e294c416845b11160d54258826510ce0aec1658b73012a13a42408535095609c413785e90b4616b42a2c1d5047e025c06c81148963225c3f58433139e0fc425885cb0a892ece02382ec8e130ba42ae8708976305244d44709912e222c22f89d287d3012c0b042e985d2157423d845b052e09b42dc85ff0a46149c26983ab075a0fa4132813502320a94384870b01a608c45b9809503ee108c226850307ca0fec5a343e9854a1464134811903e60b145b9828d144a2ae40da81150462029c06783e89447065c1528a2303750ba614b855d05d209b42dc85ff13a62e845ca8baf88c2205a5d0c81f173222ca2e3ca530a3209a408c81f3058a0a9c5b98095051a2ae422a81150b1b01cc0d042e9852e09b42dc85ff14a62e8409a816b054a068c13e89d3037e06f44cf81190206048c0cd83ed16e60254118812f0846134c20a858d0a4a27042e383ad05d12e865d08269046a0b145b98095157204541a380a7138a173402e893b1582018c09d81be975b06f45d5c20d05192ea6165854a974f034c0864ba193522b245b9485f820608c23fec20d038504de42f884d026e116c5d047e79736149a124c4f107c904de42f87df026e1ff442b884d052e092441389e70b72) (ReplayFast.packedGroup 6 0x8a408c80cf03b905960608947009e04d43098924809f2aec02781f30dc61b9c0b2842b14b609824a3c0c1128e219c0f9825d0dc61b9c5e04947928e04d40c286138c26030437186e702322a940eec135054a07724a3c0c1105a299c3f5440b938e04520eec1dd144e0a242054925831e10840278a5e816324944a380b112e92ed61cf835096cf12f425a834e809f013c5b34937924a248405689368d0b012c3424a41826a0a941518bb5148208a426980c3141a28d450a4bb587620a8c144827d144e116c5da4c01883a152a5ffc05d12692fee17e83488d0b0a942fd8ac100c604ec11482890375184e09a82a5005600a45fd45a583e61a1413145458576120c59184ed0c1e184430985ff0b5e16945fe827104de15125fecb9511152fe614683a700f12fde215804f02c92fbe2f882ec978b12041a74bc3809e04525e0c0e114b7037452d8118957705845958b6694b70a9452d8a83003a0a3404483a7021e01e252dc2a50276033c1144a55829224c20eec08b03b90f5621183d509fd22d606088988feb065c05481de8baf002407343198a360ba20eec2a50206022418682288393289c0448bc282eb00ac11740c18392077406088c502ea09b42db8a0504ca21e415a8319119213b4591853b108612042e2c197058e296a18cc1dd0aba294c060831900b207740ba81c90aba025424088c504da16f42b48265026a2fa445a818906aa10c4256431983ba0304462826d0b7a15d408c82a5116a0d545ff43018e561c9c06180cf01922954078417583ba03043fd805d118a09b42de85990aba24ec2198067139e05d40bb831706220c644e089c5139a0fbc01385c4839307745dc40c18182065c14b82a503920ae418082d10b6e16e450285ff17de04d413281bd08b62f12180c1c905720a5c08c83010aee034c2eb468595a22e9a180c29703920ae40ee82d30b7217fc29c855901820464180868500ba2502342c2a5174e2b445bc4301852e1fd20e4c0c1032e046415281ff06021a1409a81bd15762f02060c29703ba04641528bf905720b4c2db85b9140a17fc5fb80c1026a09940e48b9517fa20e25ffcbc901712ff65ca8b2310e107262d68a0505720a5c288884110ee2b9427680d3071a0e5c29d85250392134c2d881eb046103060608bf897ef07745fc853917c715644df4bc58a4e0e341d6853d09da21c25e0c2a5037a116c14b826d0b7217fc29180d309a60dd20eec1dd165b065c204c2c717c50fa6072826083bb2f1442182b7094604640d181ff04da16dc2de8a050aea0fa40b5813503ba14e42ab89bf04ca21e4276853b165a2eec0be8408965b120449d817b030626a426281cd1659077609a872b0e4e0a945e088c903ba07cc13282c5051a26fc114848b0332033c0648a71003a12dc0ad818683bb04d43958727054a0b2c0ee88bf114e0eec0698ba706c62d1c044808b061e2d241c24bbb80b2062421f88a687d32f1413685bd0aea046415287fb00ba2eec29c8557117e0fa45ba809701662f2603d8ba687d309a41f4894097772f144648bbb0fee22fa5ddc8c9177609a45e489a2978b2fe429c855705722fbc09a816b052e128c08c81a303fe2f145fb82d1087e16dc5028409933e273c1f5812f0b16179421a8409080e14ea5fdca27051208a25fccbef02322fe45e2c265054a04d40f98bc497f307fc1808bf782322fbc414829705a216e42ff80d317ee0eb444f4bf78a4e149422d84d3173d2fbe34280c18a7203045f781190aae01745fb893a974f0eec5d34bf785860a941dd8b9d81a604345688ac11603011c08a468584da16e42ff81ff06022fbc34281188fef0b1427c8b9c8d0b07cc14b82a511521464162828d0776034c086889f03660eb4580823081832fbc08c86830d0a07cc15283bb01a61fdc08680e516ea0d8c04580c1138d2fbe1348bee97db2c0c5f64bf5875a0cc42934bf1800a05825f7cbf117dd2fce2fb838497e314e45634bef83fe0c041348067126a01743f64bed94a22cac1a74beb856a0b4227bc0c309ed2fa616581dc97772eec43c47df8fbe22a25f3c2970a492f961cb853c8917122c1464be38926296a5f0c95f015625da5efcab501f52c8e2768b2297bb0d5424184aa97b7072429d4bd986a602e25ebc15903c12c1658281a894e304d40df43e990f22eec1f489ae8937126c5384bd588c622d25e9c08511690c2624e801d00e20c225e8c35511552a365468384831710740c54b6396f62d8c59c431d85fa0c7222ac4550b192f3e55a867e9447289403449bb9586288c21581e0894b0aa44dc85371686126c4dd8ba9094a10744db4bcd824e08aa5e5c2c9093607842158ba88bb701ec0e141dd8bb607745d44bc985962c0c2ed8ba8978f0a140e14bc18a32145c4644bbf891e15225dec2950cfd2eee3fd814910852d861c6853c8ff302a45b08b788feb1fe45ca87f4976b01ec5b547d3893e1f4a596c353016d2c9e28e819b051908de11b81d0958f155c4df456b8ad602da2ebc2a5026a175a52ac0d905da271e0538bb48baf08a4117827d09a6116c29141c984ee072411e413f83ea285a09bc3b1054628e407f4071814a2b1a02fc30100da04dc3ef805f00e204fc21d407186021f7c09b806d00be1464165843b092229c41ac80708877175c407405f80be1b9c247843b1751017e4e38867105a))) (q (q (ReplayFast.packedGroup 6 0x1f9430181930bbe21c408c86030fca064c2ef82a10a220b242ab81ad04d2012c481888b04da16dc2dc8a05046e16c42ff8481090607ac5d082a715ca0e34292852709a6116c25f818109191f96301804b12560eec4de46038096210c2e9c803105a2e6441c41ad8ba604643018119054e174c28b87e50596012c4df854d077a27ec417853708b6288c149882916f616e42de88eb11da16742ba8569122207ac2b28193108206b441c4a23877a285e0698a159416223a4fdc3bd09c626f60698a0b103101d61618a31091601d44e3836b07511f9608c82a7137e1f942e9482f89c6174a3f2c3bd0ab6138c29b84b7137a14344db460383e6138c54741ad810a118c1aa81ad168202e425781270fca016459a45d397722b1c4df882f142a174c15b804b10420a4c16985b9032604642e98293091e2ea446b8bd30c05235e2478727114e22fc1dd80d306b20bf45a384f513f61052301c59d0352049c301822f0206235a50ac82f158e14e40ff805f1392064c2ef889e9393012c409482f958e14e40ff884300be20ba4d2c08516d9266e4c98ad90451264e1148401045924be1a78349022601d246ac483125e2a444eb46038b3a0a9c30181a911aa049c54b49758bbe222a029c05301cd24e65d382a700f6040c582492f88c2120c4e98a3d13ad24ae269880f10420a5c4f385b90bfe14941d68816925307cc5c846038b3a180c2b2491184560a340938191035522d62bd80f090bf01743fd47f5854e2f223e1c437035d08de15f85a3046d1a1615c82d2829b05340a58b148c270aec50285ad17b616c2301c1eb179a06a22f6c04700c5157e5088a0c87d307cc1f445358abe04ca245c0e502290ba621484fe85930aec15f887a842710ac27f41658b0e059203ac3a700ea0c9456941b9874a0e841b8404b854a012c28b821302320ef424585330a6e11cc238846b0372156c1648b81144a0ba20dcc04b054a04641de848b0a6e11ac23884730a66084c09a8517037209942ad8be9167a2894518848d026a0a940fb81f5041e0f940868459011602240c489470039122e271804a88b3106c600438994e200c4543433986aa0afc24183388487090c4cd89a51271090e121817102e6264a06ec0e101ba14d210ac2fd0709084e0dc804b0a2e0a94134811903e60b0c1468213036e2e9a109c04b02320ef415285208373012c22c81190372145c1de82130a5626fa109c2a50426122c14482150379084e15281bf044e04320dcc3bd0a2e0a9429b85ed051206e41c4822e83730a9410981b88bdb0a9414681b50455172e28b8b73012a108c51145458bda16f222cc4590a8a2cf22d2c0ab126915160258119077a0a94238852189c614da22cc2850506012c1528119077a14cc58c8459071208a222cc2a5044e06e60dc810c86330aec591426f84460432130ca471602018a12ec93b135205b44cf4243925605bc497416181b22de207ec00f02c1030604180fc8097012c16380c082c7022403c410b854619fa060c04b0596012c1428283116a030444d810b028e090c125886704ba04d40bd855709da0a940de845b03760464081888b04620eb426985210bfa16b40b1824084bb29445648b0316560584028825c8487012c1428283054a090c09a82290232040c513425d9596223a121c0c102161fac3428bfe83930a8c50a4163844609820abc2ff069d042e060889b105a012c1598285050622d415282c310ce055c09a8a27023206f42ab810308b613b4118888b09a60eb429085fd0c0628142b38b230a1e225c2188881021606220abc82d0fd605242ab89a8809f2c4422c83e48097055c02780c10dc61b9c0258197054a058c213854506322de41e6813d15aa014408c81bd03760724121885e82c7295c0254157818222d4025804f02c6146437186e704ba285c0ab81c914821f0a0b1c04b02c6286c282891082c7012c0cb84090182226c43382bd009e051c0258197116a225c0b181e5090213b429d860f0c2217fc2d78bfd04de08f22a2c51d089a172a1c4c10303750c6618c89c884bb065c28c8bcb14362b5c589805105d9058e054804a825f0d1c1c4405583e60972027c7f500970304027812f054a012c132886717d2226c2ab84ed00aa2f0c54589da80ab05a44ed404b80aa2b2455d824f0096226c5f78ba880971fac02e85390aae24ec08c804b111e17ec560838b073a0432097c0c1105a013c097816302d60a944d4814910ce046402e893b0b4a094c58086130231058e060804f116a155c2ae8163110109f627c8ba8825f03043f5827d009e20b445a81ff025e01b4440412f8fd6099443381350a8a225c0978189087b10fc440412f8fd609944338135030604ba085c10b0a7612045c2410b8c1e17fc290845b037e131c447810b062a2d1a097c1a303fe26a44e7899f029a0fac097858b0bca10d213ec135054a155c2ae89290232251c0c48439087a12d425b8ba904fa06fc593810315021334118494780922eca494c0c1009e155c45a855d02c604d437186e7054a04640e48b271252062421c843d096a12dc1f28ba9037e13340818b9e92530a940328029174d072614481f5039124964c180e9131d184e1528ac1174d14a615183b116d5098607680eb1251077651c8b7082cb1824294415b97c224ea027c0c1054a1b9c3718947009e04d40b281f302b6) (ReplayFast.packedGroup 6 0x14e0c8848103c901462698af08003012c028800104ca014c42f81f100ed014e02580510002099403980530b8e15742488ba904a20502029c0510002012c13280730582155c49d8b7902960984568802d005e11ec4af899f1382274c0d38333102d000602880730232000443c88a700da294c2ae8491175209a415380a911ae05041ac817900a501b6025882111320ad45bd85b70b5a281403981ff0fbe13b429d84810ff10006028811903fe00042ae85570a7201b4039849117520b1c153804b01522de45a2830b07762e9c069809106a200d41d183708003046400080d301de260a000c11900e600042ae855709222ea4274813310f222644fe85b70b7a16b42ba87f5176202ca099c0010aae01cc2ae85390232014402581ff00da04cc13685bd0aea01cc2488ba9054e02a45bc830b174e0d3c03d8bd88267203c204888b0322177a000c05104d205ac03981ff127605ec0bf81831352267c4e7840d07d6071c0548977008205442c885930b1615c40998001013905060548140829710240548b790926067c0f18a6f15aa12fc1e4847c8283124c0f141079652078a02fc3db07a6140a028c07300960464153805103e60b045638519051a26fc0ec814a80ab01540f9805f05820a9c11680cf0192041c081818d079e0504549810f15ba0a2c512418d803a01c40ce8bf88297052c2134055858204845a5810f00a9057e2ab890680bf03840af405197720144144840900e5014624e8119054e012c028882110f2226415a829311de2dec14685b90322167449c4051893a04641538073158e14642488a31051a067402f822d019e03240838a2500e20074176805103c5017e039849117520a9c28c828d033a28c40ff853900be012c266818d079e0f244c98503019e03245a48071022906362668519054e0eec213848d144a12a422c842b031913064ff853e895323bc542449d858e01ca0ecc54303b1125e0ce8af288af0c94535443f9372265c0d38952884f0a9c5d3837f81a6266a180c2a7015607840ac83e484df147455841d983b2097a107c497093a0f92106c465116506b60708aa881330a240548b790132059e02881de82972a4c0878b3a816313b44b140ab8a361392018c031006608ba04cc1e503be109c0b3407780ba1faa039c099055204645d380990a2e02c416582a9023201cc0f9828d00960ef4531852080e7026405882a90232145c1658a31017a15340a583bd009606b413782b704da16dc2de85a30ad2083408680c30446083c29b828d08b6064422881a1001e01cc03b82ed07520364536837f0a9612040ea8301015602bc5b184ab103d0c0613688b50b7508360d68099055204640588517059628c405e804b04de09b42de856902960adc1348be90a9a0ef403d843f00b20c0429b845b14c62d8c146881f041a062421884af06aa205a180c43f00b201ec0d68099055204640588517059628c405e804b04de09b42de857504d22fa42a683bd144a088426e84e104220c040c4828d05da11642208a77012e2d0c2a580b508ae140c1a98bfa887f01ec0d68099055204640588517059628c405e804b04de09b42de85690aea16dc2d6814b056e15341de80b3012e0bb406c83010a6e116c5318b63051a202440f81eb047e08ec28581cd09510c06154851709ba0844146806f14ee06842a583d308ae29cc281426f81320aa408c8ba7013204641de84e30206285211bc2cb0a960bb41c0834e8163026408c83bd00960aa428b81ad046e07cc13282c3051a09bc2ad843f0a6e12ec5318451021a068400780730bf624dc05880ab015e255a164c097091509be1de82a9163214cc531826e846f08dc0a582c9013204641de82a9060210fc29b845b17922d8a21fc4e301310c061de84e3142d08de0d6826902960b2404c8119077a012c154869b0d32208c407880904da13b42db8819140a14ec18c84e30902207c2998537097612dc40982fd17f624bc1a783a3041a043c562838a8297026408c83bd09c6034c505883a817b0ef458c85cb089a025204cc1ad0096046404c8265058602f4410884311321fec15b829300ba0b342de85750fea02cc04b848b117d02f602581ad013209940ff80bd0a72171c036855d0fee229205ec04b023206b404c8265058607cc1538557120e0a340c880bd029624ec0f8c05d0985052e1dd82c304ca0a9c5ce40bd92ea203a04cc119046e132c45381ad00962084421819311320a4c41482cd0b7216740f888790b6e09a45f482a702960262029c2ed069e02f417e80528297208444c82931086064c0a58bbb0ab907c60938bd30351052e2d182cb0a3202544818905090216c40ea81eb012e0a3453b8be08133012c44c882105260b342db85bb0af616f42ba85b90b3a210c04c855d087e1fd405c8b3906a6116c24784c08133168c421804b1042064c394872502d606b40ff80951276240c4d48905090205fc0c185b102960754180899f139e07c404c898307d6009429a44cb835a08dc29c804b03fe01b42e984cb105227240c982a1059a16e42ce8b89113d1236153848d019e00a408644cb809608dc29c81ad03fe01b42e984cb139112364a38064846f012c0d682690aae180c164848d1042232444c88790326144c14982cd0b6e281411b8319118a1204453843f1709123608c86030fca064c2ef88b70232)) (q (ReplayFast.packedGroup 6 0xae4000885d052222f403a81c7137e099c11a815501ca26a44c7814d029e010c2ca823301b607bc05d820880eb240c15c826d0b6e22f4000885d0522207c39185b908b6144c420827116c610dc0f5807b10ee2df403a4053804a0464000805304da057c5f185b70b7228142d185ff03a2065c15582c7051a099c1238b7883a307440008267046a0b0c1068843090622fc4eb848b068e025c4e285cd03a5083614b8b9510ae0a5c10641d18002217446282910d0a16e42ff81d0841b2e5441c83010b8507462e183ad1165014e012800104da16dc2dc8a0517c608f40e88267100e014c5bc80e510b5074615c800103a2209c1a2880503260b0c11f41d183a208344e941d1842e07444ec89d709b2120c421423d97422312116c4611425014e16082b90bfe144c116805302fe2062106c20d17aa208204ec5930ae20272029c4610152149c291838d072206ac029853e845b22fc0bfc0e516f1053620984170a7504b6502851317ca184a02bc0e3060e015a07bc29105a5009608c800100e208b4012817f0a662c6423381410dc61b9c13b402590ce226c276884d03da0af428986e50dc220b40bf85331632134c22d84711116203c14c808503262b6c0d78397073203d407b859b0b3e0d8450285ad0b56150411e820704121214012812d029905fe433889b09da213444c84d904ce05fa1e9ca05086e0e5c572417f93e627c41af84cd02fd0b261dd8a6a845b0464038822d0dc61b9c16485331632119c23684db140e122421c83d309890b2644c843d05861b8c373843b059211bc44780e509160f4c2628489068e0da4279838a87a70d6444042c9887e2dd4447427782b2281a138c193053215920f8c4d90a45067e226819f145d051e535832508f1027e0f8834c80e304640a38b1908b614cc000889b112e09dc445835500e2219c276809f058e065c1fe826713e5027e44b882d0906182c18c40718232051c13b888b0dc61b9c58c845b0a66134c15783bd0a2e0b0c1388197051a2b740fc809f014a01c4065808b021909c6161889706aa0004426889b023220b414184830b6612ac1c685e90bd60ce444785a30b5201ec245810d012e030c0ea8271162d09de08c81470002226c58c853307f209dc433826709da27cc1af83d308f109de1de851704ee2de4072888e84ef0b0c44b889b105a120c4eb8277111d051e0a38118840713644ec41ab8b3a159410181aa83a328f422681d0828f000444d88990592131c42684d9058e065c155829d0a2602a456e886704ce0af40f6890f028e1242263c899109a0a7444b889b105a120c576888a85932264000884d053a225c44d880f08c2131c26c85230bfa18242d6856d16f2036444780e510ce0af427682c8898f203c44c889711362354416420d841a117c5d7420d841a207a261cab314f11306156828c897f049c57e44bb8596146451884bb1495124614e85a70bfa081c2488a7a897711ac2e544a9948629e20c6c2a30319129615c84c0893b241c518449188b6049c586448d832e11ee0548adc88b30a44342443783da10da22ac295179d10fe263833f097d0f562bb8a2c87932ad453c4187823e04840c3434590c2211c276882710ba120c1ea427789160d1453541d18792128204dc27703de07540e8809b015a15842568591081a054a21bc51309da184a1eac9d707aa276a213c2b5057221ea1fec4cd09fe28cc5eb43db945203ea1bfc45b09a614da1afc4cd09fd0c7e20f83e486030e3457342d78a9a2bba164c2cd141e219a141c2b7057e226a127cb1d086e2d5211fc4830b460754164885a84770ad45bd41db83b61152116c1550281051e2d685b103222de405480d903be051c11d421787f22962107c0c7041107de0fc828c83af120c4f741d383ae09d40e9414b8762052c51641e5876229e20cec1ed0c1e18442d485af041203ac11f418d821628d45ca417f8792139a0bdc03b155905e61f984e682cb157c166414b8c0e0b5c53c410787620a8c0b28b7081c3005c005808e80e713b4460404b852606aa000c001055204640258ba680ab254c2d289728097000408c814b0096038402a807700e6156c083828902a30b1c52e41078a2e0aa41638106826704cc2eb809081c3015403b811900020aa428b8073058e28c41de804b01c214dc236846709660c7c0a88107021a033c064818d07c205fa083c103020d0546163828903ea0794180800d02f5041e1468231033a04e404840e1800201cc02a81190a2e0ef426e84e102fd02665028b0e80ab01dc08c80010552145c03982c714620ef402a809903e6156c51281510a6e041c08680cf019205ec0c680e105d9054628b83bd144a0aa416381f304de28c42708b4309e2126a04cc00100ee01cc08c82a9009601545d382a9077a054429b82c70132041a0a8c2a90a2e0b1c51883bd0a56156c1348a2502f204340a88217103e09bc25241798a2e0ef451282a9058e28c40bc4107820616fa02ac077000204641de82a900e6012c0548b790926052c29b84bb03c6041c127805483e30d4417e835e82ff28940bf41d9852606ba0bcc3bd05520dfc0ec81790a6d07660fb8289050613842ad820f137505fe1638409028205643f0417b944a01c20bcc10307fa08ba0a8c10d166e10fa0a5c4e3000104ce0078005012101de2ea800080db0aa427183b90a6d) (ReplayFast.packedGroup 6 0xa7c05d41bd852e2e52010c021043e1b9c39581bd048a0eb4385424589b20a5c2e18a3b0c1209cc2e04021848a00843384245848a1cac28b82e505ce0ee41d441bd818606f41dd80c3079e0f8417082e70c8200041bb802109cd06f633880c7037a1afa140c2af021906f61a282e105ce138c1dc83768373156c012417b829226b2010c517077a289200cca2901fd004e14b8bea801b0ecc010800d06ba06e2006c17b0042004c00682e505ce006417184b90c621bd41d4851705020a2c01686ff037a1a440488465010a2362171c17b037300840098709096a0f12010c1b906ae2a9c0dc83570e120b8c172834b07ba0f5c01080a9094106e618a801282870ed42a783c4804314640dc401385c60b8400983570635004e36b82e3002600341db835307860cd40a18917123e019401088d0876f045c17182e50696198c3188295021e2de435383b70cfe1bd21dbc2b7156905ee1da83b70dfe05ec3314391938626640d38954868b05ec395433585ca0b9c1df83a8862b0f5c1e78440862708d427f427784ee2e0a125c3b1066a10b20bdc17b048b052c10f422181062b820a1c22107860efc0a1422185c227dc48981b8843f190400086be83730f04512417b85c20b9c1d9817b06e204de26980c3026d05ee17082e70689050e1708915144901de125824480b30fac21a402d805a01640dc839100ee05ec484822112361434284891d083a246202cc077037205ec02c82210286237c10f807703720c54033421f81de233202cc07703720164201821f074208b61d2837280b306e42178313080100ee1518577085900b602c88cb06a600b40dc807700760e9c2f6834a80b301641a981b9072210c41fb822d064610ba116c41b045910c602c835303720e44218842f05fe0c8a217ca69037108b61a9822c805b01dc0168a4e84a3146c28c842b04a213fa20bc5170a320f0c2ac421f806e087a0dcc1b9074a0e841b741b980ee050c0dc43f791ee047c1fb831e8803242c286890c85d3129c47d41818a361464174407791de060403b850d11fd01de28d8517044201da0c0c8ef030223da18fc51d0a360b8c18f43fd91f60e6625388f48723147428d811f05c2100c1f24383881a17e21bdc57f03910d864ff8b0e868b0ecc1b7433f8252265a197c3a3073e0dba186c3b314150c0615281350f6d093e15282890ff903065fb824e807f0ebc0604021807e0082160c0a3092d0a0e14a8ab5020109de51a856284df2a8c5b882891405066e5308382809f0f940cd804e83c7078c0d0425787460e7c1b9424f94c228745974247864e0d2a11fcabd06a1085e08f8216847b0ef429b423382e223a2116c3a70691089e1538ba683eb0d9c0fa421988e201b210bc1230379083614b868483fb03b447041f9857205720e3c03b038d05a60b48382830b047c0c241f785ee002c1f241f583ea0cba0f8c3d107be11f20e9ca6906e2089c1b74185824206120e8c219175505ce0e881d302de05cc49841d3925a05c44ca41d1934226ac0b6893e838f0a9401a80390f6d06de144827f0461067e4d1893502e226da0cac37b155d057e518830d0519057614b8b0882ab17fc2b1414f87460d420a6c93501de25fa0a3c56b04d9036e00784b0817b2e0c5148b7a8177021c231824e80e301c408a40778802139a038c07d0519005600a81f91599009603b807100ee014c0b58235004a02545b989bf04a2094c04ec9a905da0d1c2e689c481370b2c28c82af146202f203ec25700f901fe1a3833f063501f605f84d103f901d650885f4804b0094000807184d626fa025c3bb0556022c5be4025804a000402940258232012c0388001004a231c13685bd0ad216e42ff8075119214cc58c88b708b611ac1aa84af095610c4454848100fa057417f842f09f6230203ec72f0e66281a03ac86105222e5a025c11900e200040128861118e0a4413685b90bfe208c03a88c90a662c64025805304da0b1c1fc85bd0aea055441188c7116e11e40cf89a480eb11840f8404b804a208c0b5807100022184463826d0b7a15a42dc859d0b6e168c148872f0e661cb43988119108a064c1418907120624142b281eb03da21ec161822d11920abc2998b19051a0fe422d84db08a2012c03a8b1d07ca1634095809b02ba25dc021c1cd135100960b5800100860094246805384ce26fa012c0530086046458c8533055e0ef428b8025000226fc13381190002116c13685bd0ad201f4161849d144a01fc04e848b014e02ec086808b036e07dc4e340bb852209b42dc85a909a604640818a370332032a04ec83b17ba22aa03fc1190586127413685bd0aea22f4072848b012e0284053807f124a2e1a03fc0cb023101f6413885d17ba215a021c025137e0ae408c80531632010c13685b90b3a16dc5028533055e0ef428b800104ce01fc0aa809d100a0a4c03e409d804a26fc000811904ce014c28b83bd055e14cc58c804300fe055415c826d0b7216742db8a05052201f203fc9bf0002099c11a890308b60fe40a3881910b609b42de85690b7216742db85a3052201d415c851310761c6438d848304e22d8c03f809a80fb08d416381c708b60fe45bc80a901ca206403a807d048e09bc23c407d935e25e40a6814f0082027203ac19500fa06ba021c02504da16e42d485b7140a04640298b190a66134c15783bd0a2e)))) (q (q (q (ReplayFast.packedGroup 6 0x3ac0838105176e086c06183d900160f8c00b8109022e13fc04680990526078432b826d01020f6a0f0c293022e086c08480c3047616e42bf81e10cf6020407d41e1822e13b44ae81cb81020c4a04cc68d0c9e1a7c15a829509da0b4400c85b7071a02620c2c55316d10416075800101d6002c092811f002e0414118830d054e0aa434b871f011a07c44ac8704820b0ecc1e8800b020a1bdc1b182f706e1041607584e3008a087426983b3020e02740058017020a1a5c0c283a514620acc5bd85b90bfe072c08b808c8397089c38280bd163619da0c2c09d003603ac00880e707b20f8c28184e302d60484005811f002e0dc4187809103e20e443828085129e252c17d895c821314641658a30820b0ecc1ec812102460f8c092811f06c604145a34107808a03ac04e800b002e1a3c37186dd0da6042418684d309c6024436c86ed044e021423281070cb504261b183b307b2048409183e3024a047c111821b06de04161878acf070a13fc0888a8881d702741338044813b01141e8812102460f8c132809d0d1e1ac4075820305860c2437684e709b2041435281e10212048c092811f11fe0614188410987be0f445ad41058a220c2414c83df07a204840918125023e064c4d3899d11fa23fc1468109020a0d4c188898114f611dc25982010bfa27540e585b084070b0c35883d107c60c2437684e7040503ae358868f0016006c00b808d0cb6035c04080c712910276022826502d604840918125058608b428c828d01d604641588a9b0a9e02745b940eb82460b0c0928519051a045c184810504e203ac2ae431186a62742075c3d107c6139c2478ba904a60cd44c680eb130109c60908b73013a0252116c04504ca0b0c188837d04da16e41ef83d10246049408f822d063e241c4cf828d04e20c24084847712be069c4e94271920a047c4cf89030016006c00b808d01ae257c4c180810cf6194c32882b9040209c218fc3df07b20c44022826506fa08b425082c307a2048400581230036049408f855b0aaa045c1e1851701ae0a34296825706ea0bdc1878348845b0b0c1e8800b00360f8c18f8399022e154c1e080d709ce0ac41168a30873304641848556863f0b0c1e883e3063e046418484e7066a276218fc12305860494483828d0016005c08b808d0562257c040831e86fb1a2c14882c30d120adc16685b7140a0484092837d0d3e1a5c072826309d22c3c34c838d022e0c2c327437d86fa13e434b4383861204621bec2c30242049413180e50d2d027611a82530a860272188c12308f50be61498187810207da0c2c109051901160c281870242002c008811f00ca0c5c18889b11366265c4d183ef0832011417c8aaa86f70ef4140437789da1b3a1a9c95b034e26720b6c121023e253c490816d12990d164cb893502da268a19ac6bb09b21c9a11fc37d047d0cb632280430b7215fc5de8710863f2bac18ac64f06270214332430b85360f22184c517055e28c2175c68b018e193a007c00f000a023a174c4f509de00f2173c2970b9d028e0cb808901462bca171c45b00d9006614a801900850b86061837a85ab0dcc23f836e853f0ae4143c29107a909461ab83c480830ed42a380410a91092624c8495007908ce2718a0a83fb2acc59f40418846292c226804083ef031c55980fa820302cc16a8100801b00340fb404f801a013a0afc00d02bd077e006860c835b00340d64183801a12220c0c00d081505f600689c682f30034184416f801a1f820aac00d049104760068b48819700340654069801a2a0a02cc00d140d01060068068807b00341f2401d801a0072013cabf0219008e54c8370803f23bc00f89070786141200fc02d02f2007c1f588e2803f010408e802702aa05e4119803d11d208d4016802300b217942f1858b0b9205bc00f88e682df00b40c08a7f11ca007e00f8a6480b310341fe8434808f29f41674023823a009c0bc8041046600f4011802d0a3213b40c487f0807b009c08e815511f601040bc802d00b200f402388e280b304744744047880e054c2c785e307320162020c8cb004705e4013811d02aa008c01688e911ea238c47d88db05d20fac0b781cd00820e0a011c047005a23a447a88e3081a0ba40b7805900ca17940178029149223c401188d282f3009c47b415591ee00b447188e902de055447985cd11ee146c28c82351466142c4804155805a238c474816f081a1474145851b050e14641a3842503be236c2508041094601642f1850b0b1e24041898152823b009c47b850b04a2240208dc1550b71009e00689070a3a146c08e8121084205f412883e5088e2d7c2bc83e707ea12d425e802d11ea238c47d88f911e223fc480811b004e112c19682d9081e132417583c6823b241c28e828b050e1464171811d083e0d1c25a81df0941047620f83a1074a0a7c28b851905c2060c0b5802d0a3223a447188fb119623e4209803d08960fb40fe830b120205e408e850909da23fc38083f3063d047608e81530d8a21b42c884eb0bb905e628d851704ca05e428488fe85cb00b447488e302da232a171c9070a2e146417184b50aa90b8e48383a7069212f420b42e1896e155214fc4450af20dba139c36306dd00d6086837106e600d41ff82f6848b0a545f542198baa08642ad4043852a1a12010c9770086275a006c00d0041087e15c82828177) (ReplayFast.packedGroup 6 0x4408f81248037008400d811880430a1402282ab0036008404781090aad023e14280450556006c1ec812107c6042448389a904e20b0c08884ff131e276c11c86ca8043006c010863c8037045c08f8123050a011400d82ad01c206ea00dc3d107c6023c273825d0dda1ac415081170016006c08280d7018e2602047c285008a002c0918017144e045c04742a189b21ac2142c2850d020974341428580421862140c96513d20cc44f64105820a196a139c3ad05cd09c61558a3084bf0ecc1ae83c484bb045c006425989b205720a3c097028d095622f83ad05720b9a129c121023e0d12128c2f5065d066e1bc819a849b096412a828c847b17bc11dc10f070908ce1ba84d303b908b6157823c8013002400280e684530a843f34223835a2de210ec1090b95086e1dc8232842f0ecc12842038056291a100c3b304e505be142816e83570a640d5412d857604b2099c0db0265013e0c1804e82f30f640bc41d185422e22016c02d03a1015e053805683e30ab425d416f851605ba0e5c2e90a8d01062a780408387145c260416d810614a204ec3af050501561ec83d10885008628b8055055a28c416382c30222044c0e1816d07be0f64250809d07c6156c27f81211352263c4ed802104721a8a0e1c055055a11c410b41b189da04b20b6c055055a042202ac0550016005c048413786c6085204cc29b0cfd015600580110132018c1dc8099013a0154140813702da1a0a02ac09d03620464184811300a906c604e820080ab004404c85fb00a9057e1118266813b045c0af809d0cb606c4070895e8363020c36c413785c20c5204ec15f013a0ed45b4412580c6097202ac26900a9027609b8125055a0aa4133809d04d5049609b80e10a2e048c092811f051a0b0c13481bb008904de0af851707be0f6409181250362042414682c7094204dc4f741b181c2002c00d82ad0552035c4c2896503960baa0afc3c30a9e154c28b800b003603840af81b114620a3c15682a90a5e035c0e18673152a193a0e1c67f0afe16e413686e90d1e1ac41aa8463018e26220d8c3df07b20f8c15982c70586044c08884a109fe0d340d886690106115437881f10d8613b44b7415f8a9e154c28b800b0036199436c87150572057c51882a901ae070a0afc2c70586057a0e1c2950246047c38286b503ee0b8415681c30a560c320f8c6e90d4a120c378413785660b1c161813702bf0a5416985b70b7228142bf8bbd0d521c3436383190e2904de3288673090619ea097c295075e03fa028c12f1751003611d8105001a07c40af82fb0242049408f8051026e080c13d825f09f20ac2101c11f04061a3413b86c684070a5415a8beb045205920afc23b07a2002c00d83e305ee07c400682cf0209003611d83d10016006c1f182f7020a08ec00684e90246080c0af85190596042455b822c840709c4274837703c30394550415f8246047c39d8649076207f434f82a51542080c01d815f0505003611d83d10016006c1f182f7020a08ec0f881e1001a0d8c1c3824d04070ad415c80e50da1078614a82d102ca16e4269857f03c107c611d810504060ae415a873b03e21b3a083c4d3020d080e32284550e21057e22d85da801b08ec082800b003600340af821d01ae086c08483d907c613fc1298202843b0f441f1830d09ce0874084832d0e75057e11d810507a2002c00d83e305ee057c126c30f0211057e1ec83e30aaa13fc126826502be09c6138830f843608b610e830c82bf0f641e884430016048c00880170d0e1cdc11684330d3e247c152815e801b08ec1ec83e3001a13fc12982fb061e0874101caf50246080c494430f8476041418680c3061e1cec15c8043003216dc1c68ae8861f2acc0e442fb84760f44005801b07c60bde27380d70619003611d84f90aa2099c17b83df07b20f441f183b304e600341e242f787be0f641e883e304460ecc1b183c506e200361ae800c85c302040418692859f0a9409b423b8476041438f81090296054416782a50d82188c0a5818d0d690b3e082823b0e3e054413685b90afe2dc41ec83d10242002c008811f008a110c03182430c9908be5cd85d0845702040b6422989a616e4170822e826f049408f822b026e08a2158c22d0d3d014615c829507620142138c2b9052a049408f83b102ca13dc00c405182ca014400c423b820a1c7c39082b9052a049408f83b102ca006426984d901861ae411882a50d2e07f431c422d876207f432441058cd219b41d98363020a03945ba8385155e080e17e801e820b04141ec83e309fe2b3c17e865e820b19b408281518aa22bba082c1510cee0a5c3398105059d05463368677052e0adc3288b330ce609b4082c5b90bfe2e5433240eb852e2e4c292404581320114315861b01d609943138105045a1852082c099040503ae075804507a20f8c08284e704ce0b0c1844105813203ac02286150016188c1e8812300360f8c09280d7018e139c133851705860a34296898281d7026400581230036005c0828203047603ac04686150c46031c06b827105720adc32481510c3d09c6079861b023e0b344a4897b11ba26042db81a515c508ee04c8203020a0114132861b0c2a189c116c2b5017a18ca101c1170c790806161838283e30b0c090812501ca2d920f0c1c9020f030c1864105813218aa075c29105261a2a04cc045013a)) (q (ReplayFast.packedGroup 6 0x3163c380c5076a1dbc0d6878d0596153c020811703e20a3c15487410e9a1d7c0fb80870f0106b63c381ad0ede0ae414282710e990a16062876f052a0a143c482a10eae0b1c0cb82ad0a2e010c2db84a5140a120458784ed01522de43b3824d849a07a2150c2b913fe2b9a142c0c50f0e2bac3a6876f057209c605e8780818b1e1c0d6878b0f0e1dbc139874d018a1e3412ec2850f121f4c138825c850b154412f8776818b03143c482710509031601782730e9a2cb43ab82b905460ec407985110c6e1e04021821f0b72059401d8019094a135c26a845d06560314243856f05be0e6a114c15104521e22142c5b9041909ce13b878084e30a8c2ff8b950f0109763ab85b913cd092e14b8ae50b0a2faa0d6c1170e8100be01780f90359002e13d8549169a002a124c3630772145c2988a4b09be09ec00584530a9108e619285d881c30adc22a402f805e038438d41498aba0092070c02f0df20384398866f077614641b183a9047200bc09b86f881c300bc33782db0492052428b83bd0a662c642ea84db0e361be41b183a901c20c0c57a89e101ca099a0a4c02f0e3600bc394824b0dca0ae414b814905a21af42db85b909b228142ff8b6117cd0926017866f04921ca429c871b0df2086c372855b0d7a0ae422c85b7140a092c29d848106b20bf403f8253821e0d3a125c02f09d213b455080e50d99092629c802f0a3e155a121c0210229014602882ec84830fcc1f8822c847b0c1c1c24239864e04961dd80e300420074092422988c208a2117c3bb141508ae1b18a9e844f13ec00b4223955e0e2a110c3bd1415086e069821a825f153458c812f0a6507f61b182cb00422ea408a8347071507d62a6809a83bf0b2c27c83e88397123c5d441b38a8e152c247855c80eb01d42b140c986d6037c0648604835b00bc08c4149805e000431f40a582920902017c0a5005e1b520d0c54f14a5060e2748aa0820f17fc2bf81c9020e2832052c02f014a1bca0c0c5530ba9048e00f83a8814b02940a8812282fb0d6c553412382fa048c1d983c50aa602920bec35b0149050e1d7830a824700bc08b86fd005e1c0c33083ad0302048a052c0a5005e1bea097c3f908ce024454e4123857219ac22a863a814b029401781170cc104860618182814b0294017862e807f2e6c516402f86ae00fc0178123076a145c16c82db022e0f1430b86670aa619d41aa866b024227d45358af505e20c9c0104123822e19e2017c02f007e048c3238517076a050c32580430c7616e41b1857f075218d417e8327025e2bd40618021024b0bc45a34123805e04941da8143078a154c09187390e1e055615c8454824700bc09180a50e2d048e01782950572115416985b7140a1c1c1b182fd153e2bd4274810f0a7612040914125954e00bc01f871302aa020c1d783550e6a154410f873c814b0d540aa403f82fa0294017803f022e19f414b81a0814b00bc0be8aa7076200fc0528717029614642a881fd0d6e049434a82b5056e1b2450d86aa82ef10cc02e812702ed06861d983c50aa219d413685b90bfe2e5433340a58a3e02945cc8bbd0afe16e44f381a10aa21abc59686a08343155435687d30d3901fe17e8385151a2fcc1b4836b096a01fc02c82f3008900fe01782b9007e045c33584550e0d00fe01782b9052e06841c683b105a216dc5028ae5161e13a45508117007d068601782b9052e060416885b70b7228142ff852509a6170c10082f1061a00bc15c81170caa03340228b750cb213b429d81211789060615c82970032041c0b2417d805e0a5c0be864b0572045c30b83b1076618ec00c816506c6287a0bec17d022e185a0bec519005e0ecc1e285510c86052c312822f0c3a05f401d845f0c6905f615a82b70c52286c310402f8c5a0d5c01781170cba050c37783b3078a154437580a50db500fe0728658805f00fc0178555042d029616c82dd06aa0292017c6df06ae0bf40be8af5021e0d2c5b3832706360c8c017802082fb0f141ce823c807f06040be86eb007e160c2da81a1075e1b6a0d0c2d905ba1b6c1aa8083066d00fe36d803f0132030c35986df0307138c18641818aa6097a0bec1170cb9055616c82dd177a0ebc110412585460594168803b09a616e42bf81c901860c3438e845f0e0d048e1a782fd0e0d048617e866a823b117c21640a588be092a037c06f058607cc11880330366023408e81f5079600340d080a50229047e000879080ab07d402a411d83e62c2c118826515b1011e15c851303260a4c02341098522031c5ef410588be09ca070c3f9089e0042005c00b0395035e00582228197002c124409180160ba2020c00b0081013e005804e811f002c0ef408d801606b202cc00b030501560058180808b002c0be403d80160552010c00b0239007600580ca8037002c20a401780160162008c00b0079003600e800b8042006c0b5811f0242002c0088063048601540478553011e023400d816b0042047c090800b0022018c121826b07b22d7c02283d9003605ac010808d023e0484005801100c6090c5af812304d628040068016811f023400d816b0242002c008806304d60b94047812302320a9c494408f811a006c0b58268811b002c008801b02d6018c12940178016005c046801b0d1e18ac115865a808b047c0918a010016005c04882268043006c0b581210016) (ReplayFast.packedGroup 6 0xd5402c87c101060ebc05d805b10960a6c04c857d0b06160450285750b6a15a42d580b9018e0174573853b07260ac419b81310415016e1d78083008e2254171833880b3045c0014047876a153c04d81f10f8202ec40640038232223c05188ab007600b40fa88c10572000c59680a9092620640428b7b0b721674452835902ae0d341928017045a102422d819103b1000e01681f511820ae41de82af115600ec000885b05221c6441d8127103202140c98b7b0b6e16e42de859d0aea2ce40d4845b025604a4452853706b201cc05a832909be136c02c80470006025c09640038b4602cc0ea81cf00d6016c24381530006165a023c0f503de011a05ac359016a025c26f84db00b204b60ab834d064a005a093c03b107600b40fa88c10572000442d829105a616dc2dc85a9024e01cc43a8089011602341de8103028e058a039c07303da04b2093c02d055e0ef4238853709a600ec000885b06f6030c1058127037d059e40a85730fa1051e57f80448217022c00640e782f22a0206ec43315f60dfc28740a38076028c447800110b6206414c80dd030e1f5a06ec03b037200ec45e8bd1007600b428b80a3117a000440c885b0532223c13685b90b3a16f42ba8569055e22ac165808508c602fc05a84ab0322025c240828081af2d4c23c40bf810a118c0d740a3823200b406e80a3032e0b1c0e180a916f202fc0b380e68147028c02580d681db099c4da401188e611ac00840dd807606e401d888f117a00b406e803b117a2f44447800110b620ec15b80ed10e9040602e8afb066602e206ecbd1077a09b42de8575055a012c13880dd05d903b613685bd0ad216dc2d68101141e03640768146820313a42858ba5175103c615c8272818b00ec049806f12bd02de2bf826e816322c4276886e80df01bc04280830f4901be40a80810fa100b6016803b112622bc14287db00ab2acc5de403f80ce05ca016c06f005a096401d8117007e2acc114402f8a3607ea016c02d032e102412c802d00de00ec08b87d3005e06b42aa82b908aa0302017c7d10fb209543ee402d80de00ec12c8101005a015411485830afe16842dc8151005e279c41b402f816e02c4106881c800700bc001405584b201bc02a8100816f2e644004055805a074401d8b99022e1e9201fc7d117321e92016c0b700760ec41ad8151018a20dc45882b7007e087c0fc82e70032215403d84d308b6030c1528a7101e20b0c0f98b0b046204ec016805503320232078c7f3116220dc280817b10dd03165de857f0b720384021883e816f0744085815106b60eb40e6803b052e279c0ae82e70b7216f42dd84d308b617fc2ba857b02ee045c06283b3038e1e6402e8203058602dc04b811501b203c4061828f05e20dd205bc0b717ea02ca101c7990fba14043de817b97da09a4276817a82ef045c3e3410180de00ec12c810102ee080c40a8b8d03a2080e1d6845f17320b9c15b880082ef22b45cc881a8203080c01d8101076200ec127818d13ce130c15b85b90b7a21540ae82e70afe1664269845b0506072403d80c306021fcc0bb81be8407080c08b87d88407073414b82d30b7217fc5ca81d1822e1f420e6c2b70217045c3d84101915a038441e40c1842e2272037c28504b201bc15540b183260742037c7c1111209dc4068b2d0f8200ec444810b0b0e182450684d3010614a422d8277101a095c0e387e900ba00ec3e08151112a22244158277101a020c294845b0216161c3048a0d09a6095c0e382a50afa28141ad85810af60a8c1d88101012e02c40078ac101820734161811501b203c428480c3119e01bc49441cd8fd220ac4328bed04d22952060c097057e13a428080c10a760b0c0e68115157224c20e3c2a5056502c604b803b02a222544158257021615f450285870c12283426980830a52116c13b880d14e20b3c05882c3022a071c2848922838f098410181c7046502c6432826901610b3e04b82bf09d21404060853b0586073408a8ab912a10ace5cf813507110aae142803b0f820aac44842b18a0e12b2155c18d11110a7e1628551177d0a1608b82598076096444788bf050a2cb42344285911e22fc14b88bd04da16e42ff8284828f051c1764259917e00ec41d888f0002216c15b88ab075a0962147c37506e60bbc1b28367009e01640228156850b2e5445541638586045406ec0dd011a0e9c1458162850301c45d44273856e20fa138c3bb012e029c05080b5003a17ca06ec08d01ba0c9c0b1425d827e286c07342578296212a127c83d031a20da114cb8f021620520d6c8c3031a22c2062c5c30f6900ee062838d0ede00ec1658787035a045c02087410552130c3af41ad80761dbc3c3878b035a1d04114825d0e9908a63c5803b0ede1e1c062838d0451081e1cb83950b6212fc103403b80761e2c3b7878d057203141c68787022e1d04185875f049e01b4271801901860ed41e1837506e60fec1b383650f0202f43a6846b0eee004417882ff008a17da127c0c50f1a1e1c01d878b022e1d043b782b9071a0c2c2ea875e80771e340d6803b0e8105962dc824480771e0406287870ede09cc3a6829705720e3414f875f02ca00ec00c828309a6116c22f83310666030c03d878907660d6c127837506e6095c0e3836706ca01141a684fd096a1622127c2a5050227dc12f824f14d208c20d6c1170f0d))) (q (q (ReplayFast.packedGroup 6 0x16e42d485b7055a027400c807b01860c3426984e30a5604b409f4145818e1e5c3c7803d0f2a1dcc15c85d5022e04fc0a1874482831e3c3b9829501a9035e06b80ab007503fe15c836081571e3c01e8795076a145c5ba80e50155035e3b587510f1e1dcc3c281170e8a2e0c2bf8164818f1e3c01e8795076a153c16581f100821dcc08b8751027e1d1406b80c70ed5035e3c7803d0f2a153c53a803a81ab045c3a2403d8ee61e3c08b874501fe00f43b5803b00d2041c3cb85b9008500f63c78773022e1d1412285b9020e00ea003c519007a06dc003408b8f4a022c3ce8b7501ca1e9c06b87ab076a145c055caa1032a2bd2045c23501561e7c06a81410f5a036422c84ed011502ae3d3814115422bd4055842906be0c3410082fd0bcd035e06a81410f5a1e7c15c80f70b7217fc2db8a050b860e341258b0f0f3a13a40f040d5828a1e6c3d3814701aa1eac2a987a500da0d8c05c80d681ab1e7c3d3814502821eb415c879b0a3e0a5c2aa82d10b7217fc3d287a3075a2f9c269830d01aa00b43d04147828a0f043d341458f3605142ea87aa828b05143d4879f02821eb415c81050f4505160be87a682831e9c0a087a90f3e09b42dc85ff028a153c3d581bd0f4505163d082170f4d05060a887a6827f217409f884f0ec609b42dc857f177a216209fc1170f7104f6227821c81ff03fc3b1413989ea126a098c81310a60cfc3f6412b82561e42096c1ed040d04ae07587688253157408541278aaa2762085c0250ee10406164800281ff052c3a2404d87720dcc026836e80df0eec037409f864e027a07ec2f506e103ee11281c4801300244a040f5827205d2034c2cb16ea09f40ef84f901ca01a413285f081e7067429e40c7856a0a4c16685b901e6031c0f685a90afe03fc07d820504120e3c0d381a5035500ae15783bd163e00aa076c36301e902d607685b680830aa402040a587660dca04bc097051202d2046cb510149022e5a78a2a80e705640a04007854a24a2002c007000a022c060403d826a1464152892903320b140f98b27027a04ec01e808d175201cc17640f587722d4c124408788c60a4c05e82751706021c3e140dd8a2e0b2419383b901720c14183801701b9013601c804c806b0e8c01a40f188de1012049c29b012503b615d81b0806b0e7c01a40e9856e0ae43ad40e781ca04da06ec01d0441036e118845b171503160728b750142029c1de851706c6007405c8223044e088205bc2a5016d01d614b80748183023c1bd402b828a00dc019837a805300a4015405181ca014205dca5101760e1205bc5ff016d028e178831c80c72cac051404980922d5c03140b795f202da051cb7501fa028a05dca5102d102e628e8456816b0fe411840b38a2e0ee453540b18a320ea202ec11501be090c193805c81570f3422440a396ea2fc4121406586c62d5c0248064809b18041b68536809301240268af481370d441938242813327ac4a08171135d00260048990812f11d40df409383da083a044c2b5056e1d4a028c4f900a100b61ac82fd005a008403fc0a1048d004615683b906c613bc27a80110472005c29b407985e60c82039c5f100d101be5a38a99045d01ae0878af480d307cc131405d81c60084034807880b3022402c405b808a0dac557838480b3022c010402b80560dea02ac14f0709011e044810a805b0d6403f400981d22612001c003001200b4007c3b5030900260078003005a00ec02381a10012230c45682b900b2016a004c02d0006011c007803b022e015406081a10a2e0b1c5bc80a90786017442a82a900da116c03581971436097409f846b08e602ac00480db01cd01ae3e8829511620ae416985b90b3a16dc502806f102a059c0d7838d03222c3c49480b080bb1f4414a88b105720b4c2db8a050a2e130c0fb838d00de129458782ad032e120412680b080ab00ec0168003001e011c08b835500aa0ae422a805d0f8e0d5c4e6405d807600b400180550572115429c8355076a09b42de85bb015215d42b4856707861f1c03580730f322bdc02e82ad0f4901ce01d835500e6024c037895680e7065c56e80ec80d7138c036845b095e2bec285850d13ca1e644fc82650a0101560358a5300a901ae2a7805580aa1f7202ec35502d6017408080dd04d624f44ee84e9062e278a023c00f000600ec02388ad107a0adc08b805b88aa1f62023c03b001e00b4001804700b203043e88295106e0adc28b854f05a622c42db85b9054228142bf838d063203fc0b3886f01860ab41858855125207cc03684e3036a08c2023c03b001e00b400183b506aa016402d806b0572031422a82ad0f62292c241845b008d01ae007802d00060ed401d80c503e203c422a87dc80b7153c07884550fba1ec4241835504da16dc2de8a050ad214ec28584ac808f1514136400f808e224401d8003111202a45bc81170f82020c1aa805b001e024c035896c801f000c5bc80a9007600b444481a106aa003c035c35710fd016e01d802d000622240d081170f82020c1aa83c3001e024c40684631706259c2c1852b0ad228844b4400f807622240168003058e045c3e08517055a065c14681eb001e212c038829b0132031c2c085ab041214244e5400f912a00ec44487c1010600b428b8a1b04ba2194280800f09da25aa023c891105600b40018889008e225424182bf0076) (ReplayFast.packedGroup 6 0x3943d78483030614ea007c7c9001a003c3e6402380261f3c3df82b901ee16dc2d6829109da0f4c51581610f5d004e00687cd0f92153c00587c6801b1efc3e3800d0f9e004c15a80510039004e00687cf0f9205443e581050f8900363e487c7003e004c00e824b071a03ac26984d907660d8c0128065061a00243d9802301760c9c06680570019008e0118013003a0ae439f851f14322fac2db8a050a7612043e285c51732022a011c01309da0072009c7c7002605fc3d740138f8e2dd400f82b90f92279c2db8a05004613a429d848100260ecc0ca402383c21f1a00ec8630eca21ac434826d0b7215fc5de81170f75006e2548092802f00040014011834600445ae80810f890016002801302220152009c113000b001400980a1008a00841b583848027026c002c001159e002426683b315ea03941b18b57000a09fc087834f06ae0d6c1e1809506be178420e81e900260dc4534818904d20532009c00907660d8c5678039006e057c0138013003900261008039061900160048004802300445ae4009802e00041e18094800b000400b800901ca0014145802302d60f0c08783bf06a2053c11f8327064a090c5ab802700720c3400d842b005203bc4b88987131610444be4029924e250c4a284111265009e5ab83710402057c01b835f0856062a011c00901ca09a40114025876629aa011c009000a008c072810f06a2053c0cd8327064a078a011c001002e0d5c1ad844700ce00240728005032e018c1e1819f003b1fbc3f881d70fc5005e1298009800200245538001022a001414583bf1489001600283a5074e08ec1a8400580d60004002828d16ea0d441a7814f022a2ed41938abd07860d5c1ad80df01c6003403e84d1012a005c05d84ff083a0074011802501f60dc2012c031004a019c04c815b0e8d009607a8a0880470844093850d139d007601c830d042226fa00bcb75042607a200acb31110d00160028001002a0d3c08780090ba90056000800507861752009c16b007d0016002828c80130f0c5464005959e01f457a400182320d8c00480b3064e0004068801d004208f2000c0150012046411083bb0172005c1bd80130002031413380b3064e00141638b790272090c0928059037200cc0398130802b002408c822106f602cc19380c5055e145c1dd80b90002008c09b80148047037c0888059099e2b4a00ac00902320abc01a80b28027046400480dd00d5002608c83bb06c6001400081490026048c1938023060e0d0c19d8341003a2dd400a823704ce04542ab800904f6009a011c11906c60eec00281490026048c19380b900460cf40128557059606cc048824301a203f2012c11900020d8c1dd80050292004c0918023067a2dd4029402386c60e1400ac11906c60eec00281490026048c19380b9000203940718267003a008400a82cb036602440118250802b155c4f4810f12f202bc0568941157e2592009c2fd026e0d6403f81248023020c042808a800b1e0c0028791075a00143c880010ec2170c304856d09b21dc414e8025025605fc3ac4005823202cc1938779024a04da000c0010f0600a40098011002a000401d80050e9e021c10d8742802700440028029002a2ddc00087910e9e1d6403a878280230014014806905ae005400087690f221d3c3c1811b002500160148005039613bc27a8001009e03c43bc4005800a028405380110232032402380c08023046401487d300d20044000808900761e0c0828790800b00a417682cb0232016402e80cf000a04ec04b40298056000408c87710f0605fc2138b7901c600bc02580590e9e00a4149811b05a1012e0008783054e04341bd83ab023e0a5c16885b90bfe149c2b1845b03821d3a017c1030582023a015c11901a600043b887590f2603a43bc8363026e2a7c3c180d901ca13a401587690e9e0a9410c811f052e012c04681eb005e1d22025c013052e02d2017c77100561d3c09a821904621e4426983ad01d500ae05e80750e8600a610d8790804b17d43b84015823200463b88001109a004444b812f03961fdc44c886709b2222c1d68b07018601ba008c015101e128c01285190aba0404008804b064e07f200ac4a30ee206e401487710002213400a886703da0a640d184a304ce222c0428463005623b4063402b96f22b0c099805f175a0352014c2cb0a3204643b880010946042c2ae82af005e04540158ac3093e04e404f838100e213bc11b816f04862dfc120802900f100ae3b88001109a0054433826703da0a64015402f8ee20004426801510ce099c0f68299015200ae4168193057623b447582790b4202fc4454015894604a43b884a3037200545ba8002802b145c0d187710002046406b82af0586036c00a802b109a076c022802f0052032c1208a3f0fd6063c03b818881b709f400140d796f202a4561825b03cd035623c8960818f20b447582bb1649025e15281bf012e06ea058c2a502ba0b9c26980da815709ec5e3403d911a00643ea81171165006601e88b9116622b405588bb0572010c2db8a0501622c3c1c6830b0032048409f40b189d213b455080e510e502ae01e88b9115a22cc526800b876a0d8c12480ed0162002c09e403d915a22cc08385b90086004c45d805110e500ee3c7803d0f2a1dcc06b8141018e1e5c01d80ab0ed613b407f8785028a03541c682b905a2)) (q (ReplayFast.packedGroup 5 0x24154800709a601341b1887e8013003c00485390aa9003e00080091106004442485d5001d002600980011102007c00888490302221400384d3076600c4006887d04ee202c43f8363061a002401281d3019a1454055804500b9004e0008881002221240c088850eda00c4006845b02da21f2007c00f110900460008013110a145c0ff800709a622041d9803100220d8c004804d05aa016c13d811480271364003c001000e221428b8881076614e40088363075200640098015109200440008881000e221428b83b306c60ea400c801d0062003414d801b071a0af4079401981ca2dd41a18af48023000443f400f800200c43b6887d031a0032003c00100621db45b781dd001900060088019000e20d415b877f000200d445140078046128c01382b7005200c40068a1905a616e42bf800f1142009c15b8023005200c450c82d30b7217fc006842d08b62834269857f0392030c5b8807b145a1744251800f1022001c42840298002153c0058002804f000401780190eaa008c013883304da16e42ff857f0ba22dc40e481e5141a10b43ff807b01862094269845b000f001c1808269016d009e165801900020ed42a7811703e2010400687ff05f22092011c001005e008c013877d00321d543ba80750e960adc143875d075e00443bf80010076154404e89e705ce057403d85b908b60ccc269857f14e2072406180b1000e29a413489de804f00640118755056e000401d877515d602f43a540238046007400c8001004e00a4070829f106100a600c801101c220d2013c023003a004400088a3053e00f2011c011052a0ad416685b90afe2ef4451800102a200f200cc02300320002011c011004500665298b790152127c56183c316410046000802f002200cc000802f0002010c01585b88023000408b82b9001a00640088043043e16dc04e802880330004006802715d61dec0aa8018804f0ae400080270eea04143be8003005e0ae4000814300261d7201ac455005d00ce15c877d08aa2282018c1170001009e000826d0b6e16e42bf802f057203e422a8029004d000600088a4805f045c006402785720a5407c8bbd113e00bc01382d2805f2ef4018802f0b7100c610688a0805f228444f802b820e000a014ca05071a00a44518b0f09d213b400181e1003900a600683b111420eac44f854f0baa21440f880110211009e2dc857f001a2ef40018a7900262142011c023001a221c3bf826d0b7215fc5de88a28047045c454401180222d62007c67f0efa041401d400d8f8e1f2400687cd001e004e1da836309c62b7c036400f80261f3c3df82b90f6603dc2db8a05001e1f2c011801d02fe) (q (ReplayFast.packedGroup 3 0xd3a003c0090aa9001628b800d06c60ea4193822b042a001400b80210072001a002c22b05fa28cc002400f8022003c00580008013000c00480190001002600480010036018401640098012005200dc01d000600441b180488033002400d8018803b000400480190006006e051802c802f0d9426680a5002d006612f8016802b2a9c00b4013842e005a008c3b3002d003e1e28016801b0ed400b400b86ae005a004c3590001001e1dc84db174500060058031001a000400488850546001c4438881001e19fc2c38609023a0544441400f80021db2005c00110f900260008007110e22042a7800b10fd001e00080111092) (ReplayFast.packedGroup 1 0x78001000a002c001813704560bf40878008800b000400380050005001e0038012800b039c00240098a86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18341 : (runProg 6 (evenMask 217) (s18341,get4 s18341 0) p18341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h28 h44 h60 h64 h72 h76 h79 h80 h88 h96 h102 h103 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u60 (R u44 (R u12 Z2252 12) 44) 60)
  have u48 := (R u60 (R u44 (R u12 Z2261 12) 44) 60)
  have u36 := (R u60 (R u44 (R u12 Z2262 12) 44) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s18341 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5425 u43 43),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1315,(R u113 Z2557 113),Z3875⟩,⟨⟨Z261,(R (R (R Z5712 u36 36) u48 48) u96 96),Z261,Z261⟩,(R u93 Z1488 93),Z2787,(R Z4270 u96 96)⟩,⟨⟨(R Z695 u16 16),(R (R Z6488 u24 24) u88 88),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u103 Z1798 103),(R Z3048 u124 124),(R Z4586 u36 36)⟩,⟨⟨Z1030,(R (R Z7235 u24 24) u88 88),Z1030,Z1030⟩,Z2235,Z3454,(R (R (R Z4870 u43 43) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5501 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1348,(R u113 Z2605 113),(R Z3995 u72 72)⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R (R Z5759 u36 36) u102 102),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,(R u29 Z1509 29),Z2835,Z4367⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6719 u24 24) u88 88),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z1868 u108 108),(R Z3179 u64 64),(R Z4690 u43 43)⟩,⟨⟨Z1091,(R Z7516 u28 28),Z1091,Z1091⟩,(R u109 Z2316 109),Z3531,(R Z5092 u36 36)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5577 u48 48),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1384 u28 28),(R Z2675 u124 124),(R (R Z4032 u48 48) u72 72)⟩,⟨⟨(R Z455 u77 77),(R (R Z5856 u43 43) u48 48),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u93 Z1590 93),(R Z2889 u88 88),Z4454⟩,⟨⟨Z932,(R (R Z6838 u28 28) u64 64),Z932,Z932⟩,(R u103 Z2015 103),Z3237,(R (R Z4762 u43 43) u72 72)⟩,⟨⟨(R Z1145 u88 88),(R (R (R Z7651 u24 24) u64 64) u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u80 Z2477 80),Z3619,(R (R Z5142 u43 43) u96 96)⟩⟩,⟨⟨⟨Z183,(R Z5646 u48 48),Z183,Z183⟩,Z1409,Z2749,(R Z4151 u36 36)⟩,⟨⟨(R u79 Z555 79),(R (R Z6248 u24 24) u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u113 (R u65 Z1695 65) 113),Z2990,(R (R Z4533 u48 48) u96 96)⟩,⟨⟨Z983,(R Z6987 u28 28),Z983,Z983⟩,(R (R Z2107 u42 42) u43 43),Z3319,(R (R Z4833 u48 48) u72 72)⟩,⟨⟨(R Z1196 u88 88),(R (R Z7704 u28 28) u64 64),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u113 Z2518 113),Z3773,(R Z5322 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5449 u48 48),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1330 u28 28),(R u49 Z2577 49),Z3879⟩,⟨⟨Z281,(R (R (R Z5719 u43 43) u96 96) u102 102),Z281,Z281⟩,(R u93 Z1493 93),(R u103 Z2816 103),Z4314⟩,⟨⟨(R u80 Z711 80),(R Z6504 u28 28),(R u80 Z711 80),(R u80 Z711 80)⟩,(R u103 Z1810 103),(R u60 (R u44 Z3055 44) 60),(R (R Z4602 u48 48) u102 102)⟩,⟨⟨(R Z1038 u88 88),Z7267,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R (R Z2240 u108 108) u111 111),Z3488,(R (R Z4890 u43 43) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5527 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1354,(R u113 Z2615 113),(R Z4003 u72 72)⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R Z5782 u36 36) u48 48),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,(R u93 Z1533 93),(R (R Z2862 u24 24) u64 64),(R Z4386 u102 102)⟩,⟨⟨Z894,(R Z6763 u64 64),Z894,Z894⟩,Z1927,Z3183,(R Z4703 u48 48)⟩,⟨⟨(R Z1116 u24 24),(R (R (R Z7577 u24 24) u64 64) u88 88),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R (R u109 (R Z2328 u77 77) 109) u111 111),Z3564,Z5098⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5598 u36 36) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1390,(R Z2680 u124 124),(R Z4046 u72 72)⟩,⟨⟨Z491,(R Z5868 u48 48),Z491,Z491⟩,(R u93 Z1594 93),(R u49 Z2895 49),(R Z4479 u102 102)⟩,⟨⟨Z941,(R (R Z6905 u24 24) u88 88),Z941,Z941⟩,(R (R u103 Z2024 103) u111 111),(R Z3261 u111 111),(R (R Z4794 u48 48) u72 72)⟩,⟨⟨Z1161,(R (R Z7664 u24 24) u88 88),Z1161,Z1161⟩,(R u113 Z2506 113),Z3642,(R (R Z5152 u36 36) u48 48)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z5663 u36 36) u102 102),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,(R (R (R Z1464 u76 76) u96 96) u124 124),Z2764,(R Z4166 u43 43)⟩,⟨⟨(R u12 Z567 12),(R (R Z6404 u24 24) u88 88),(R u12 Z567 12),(R u12 Z567 12)⟩,(R (R Z1733 u36 36) u42 42),Z2999,(R Z4538 u96 96)⟩,⟨⟨Z988,Z7013,Z988,Z988⟩,(R u109 Z2121 109),Z3335,(R (R Z4844 u48 48) u72 72)⟩,⟨⟨Z1200,(R (R Z7711 u28 28) u64 64),Z1200,Z1200⟩,(R u49 Z2525 49),Z3826,(R (R Z5367 u43 43) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5464 u36 36) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1337,(R u49 Z2587 49),Z3883⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z5739 u43 43) u96 96),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,(R u29 Z1501 29),Z2822,(R Z4332 u36 36)⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z6532 u28 28) u64 64),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,Z1854,(R u45 (R u29 Z3115 29) 45),(R Z4614 u102 102)⟩,⟨⟨Z1042,(R (R Z7352 u28 28) u64 64),Z1042,Z1042⟩,(R u45 Z2301 45),Z3500,(R (R Z4896 u48 48) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5547 u36 36),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1358,Z2628,(R (R Z4012 u36 36) u72 72)⟩,⟨⟨Z366,(R (R Z5806 u43 43) u102 102),Z366,Z366⟩,(R Z1552 u96 96),Z2867,(R Z4426 u96 96)⟩,⟨⟨Z906,(R Z6807 u28 28),Z906,Z906⟩,Z1940,Z3205,(R Z4707 u48 48)⟩,⟨⟨(R Z1121 u24 24),(R (R (R Z7633 u24 24) u28 28) u88 88),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u45 Z2339 45),Z3589,(R Z5109 u43 43)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5608 u36 36) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1395,(R u113 Z2714 113),Z4134⟩,⟨⟨(R u106 Z503 106),(R Z6028 u64 64),(R u106 Z503 106),(R u106 Z503 106)⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u113 Z2934 113),Z4510⟩,⟨⟨Z959,(R Z6960 u28 28),Z959,Z959⟩,(R (R u103 Z2029 103) u111 111),Z3298,(R Z4809 u72 72)⟩,⟨⟨(R Z1170 u24 24),(R (R Z7679 u24 24) u88 88),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u113 Z2510 113),Z3675,(R (R Z5159 u43 43) u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5675 u48 48) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u29 Z1470 29),Z2775,(R Z4172 u48 48)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z6456 u24 24) u88 88),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,(R u106 Z1753 106),Z3038,(R Z4550 u96 96)⟩,⟨⟨Z999,(R Z7052 u64 64),Z999,Z999⟩,(R (R u106 Z2184 106) u108 108),Z3385,(R (R (R Z4854 u48 48) u72 72) u96 96)⟩,⟨⟨(R u29 Z1266 29),(R (R Z7731 u28 28) u64 64),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u113 Z2549 113),Z3833,(R Z5381 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5494 u43 43) u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1344,(R u49 Z2591 49),(R Z3986 u72 72)⟩,⟨⟨Z303,(R (R Z5745 u48 48) u96 96),Z303,Z303⟩,(R u29 Z1505 29),(R u103 Z2830 103),(R Z4350 u48 48)⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z6608,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,Z1863,(R u109 (R u93 Z3147 93) 109),(R (R Z4673 u43 43) u48 48)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7503 u24 24) u88 88),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u45 Z2308 45),Z3512,(R Z5082 u43 43)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5554 u48 48) u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1380,Z2661,(R (R Z4026 u43 43) u72 72)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z5812 u102 102),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R u29 Z1557 29),Z2878,(R Z4446 u43 43)⟩,⟨⟨Z923,(R (R Z6823 u24 24) u88 88),Z923,Z923⟩,Z1948,Z3211,Z4719⟩,⟨⟨Z1140,(R (R (R Z7638 u24 24) u28 28) u88 88),Z1140,Z1140⟩,(R u109 (R u106 Z2361 106) 109),Z3615,Z5123⟩⟩,⟨⟨⟨Z141,(R Z5621 u102 102),Z141,Z141⟩,Z1403,Z2731,Z4143⟩,⟨⟨Z512,Z6084,Z512,Z512⟩,(R u49 (R u1 Z1669 1) 49),(R u60 Z2959 60),(R (R Z4518 u96 96) u102 102)⟩,⟨⟨Z969,(R (R Z6977 u24 24) u88 88),Z969,Z969⟩,(R u103 Z2062 103),(R Z3314 u96 96),(R (R Z4821 u48 48) u72 72)⟩,⟨⟨Z1187,(R (R (R Z7686 u24 24) u64 64) u88 88),Z1187,Z1187⟩,(R u113 Z2514 113),Z3756,(R Z5179 u43 43)⟩⟩,⟨⟨⟨(R Z244 u77 77),(R Z5700 u48 48),(R Z244 u77 77),(R Z244 u77 77)⟩,(R u29 Z1483 29),(R Z2783 u102 102),Z4183⟩,⟨⟨Z671,(R (R Z6476 u24 24) u88 88),Z671,Z671⟩,(R (R Z1788 u36 36) u39 39),Z3044,(R (R Z4571 u36 36) u48 48)⟩,⟨⟨Z1017,(R (R Z7127 u28 28) u64 64),Z1017,Z1017⟩,(R (R u106 Z2188 106) u108 108),Z3427,(R (R (R Z4863 u36 36) u48 48) u72 72)⟩,⟨⟨(R u93 Z1292 93),Z7815,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2553 113),Z3866,(R Z5408 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5426 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1316,(R u113 Z2558 113),Z3876⟩,⟨⟨Z262,(R (R Z5713 u36 36) u96 96),Z262,Z262⟩,(R u93 Z1489 93),Z2796,(R Z4294 u48 48)⟩,⟨⟨(R u80 Z708 80),(R (R (R Z6489 u24 24) u64 64) u88 88),(R u80 Z708 80),(R u80 Z708 80)⟩,Z1799,(R Z3049 u124 124),(R Z4587 u36 36)⟩,⟨⟨Z1035,(R (R (R Z7237 u24 24) u64 64) u88 88),Z1035,Z1035⟩,(R (R Z2236 u108 108) u111 111),Z3455,(R (R (R Z4871 u48 48) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5502 u48 48),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1349,(R u113 Z2612 113),(R Z3998 u72 72)⟩,⟨⟨(R u103 Z342 103),(R (R Z5760 u36 36) u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,(R u29 Z1510 29),Z2840,Z4374⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6729,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R Z1869 u108 108),(R Z3180 u64 64),(R Z4696 u48 48)⟩,⟨⟨Z1095,(R (R (R Z7567 u24 24) u28 28) u88 88),Z1095,Z1095⟩,(R u109 Z2322 109),Z3536,(R Z5093 u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5579 u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1385 u28 28),(R Z2676 u124 124),(R Z4035 u72 72)⟩,⟨⟨Z459,(R Z5859 u43 43),Z459,Z459⟩,(R u93 (R u79 Z1591 79) 93),(R Z2890 u88 88),(R Z4470 u96 96)⟩,⟨⟨Z933,(R Z6855 u64 64),Z933,Z933⟩,(R u103 Z2016 103),Z3242,(R (R Z4763 u48 48) u72 72)⟩,⟨⟨Z1146,(R (R Z7655 u24 24) u88 88),Z1146,Z1146⟩,(R u80 Z2481 80),Z3620,(R (R Z5143 u48 48) u96 96)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z5653 u36 36) u96 96),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,Z1412,Z2750,(R Z4152 u36 36)⟩,⟨⟨(R u79 Z556 79),(R (R Z6356 u24 24) u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u113 (R u65 Z1701 65) 113),(R u106 Z2991 106),(R (R Z4534 u48 48) u96 96)⟩,⟨⟨Z984,(R Z6990 u28 28),Z984,Z984⟩,(R u109 (R u106 Z2110 106) 109),Z3320,(R Z4834 u72 72)⟩,⟨⟨(R Z1197 u88 88),(R Z7706 u28 28),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u113 Z2519 113),Z3793,(R Z5330 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5454 u36 36) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1333 u28 28),(R u49 Z2578 49),Z3880⟩,⟨⟨Z290,(R (R (R Z5720 u48 48) u96 96) u102 102),Z290,Z290⟩,(R u93 Z1497 93),(R u103 Z2819 103),Z4318⟩,⟨⟨(R u80 Z712 80),(R Z6512 u28 28),(R u80 Z712 80),(R u80 Z712 80)⟩,Z1815,(R u60 (R u44 Z3060 44) 60),(R (R Z4604 u48 48) u102 102)⟩,⟨⟨Z1039,(R Z7289 u64 64),Z1039,Z1039⟩,(R Z2241 u111 111),Z3489,(R (R Z4892 u43 43) u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5536 u43 43) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1355,(R u113 Z2616 113),(R (R Z4006 u72 72) u96 96)⟩,⟨⟨Z354,(R (R (R Z5802 u43 43) u48 48) u102 102),Z354,Z354⟩,(R u93 Z1534 93),(R (R Z2864 u24 24) u64 64),(R Z4387 u102 102)⟩,⟨⟨Z900,(R (R Z6794 u24 24) u88 88),Z900,Z900⟩,Z1934,Z3195,(R Z4704 u48 48)⟩,⟨⟨(R Z1117 u24 24),(R Z7582 u28 28),(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2329,Z3566,Z5100⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5602 u43 43) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1391,(R u49 Z2682 49),(R Z4047 u72 72)⟩,⟨⟨(R u106 Z492 106),(R (R Z5984 u24 24) u88 88),(R u106 Z492 106),(R u106 Z492 106)⟩,(R u93 (R u79 Z1595 79) 93),Z2916,(R Z4494 u48 48)⟩,⟨⟨Z953,(R (R Z6920 u24 24) u88 88),Z953,Z953⟩,(R (R u103 Z2025 103) u111 111),(R Z3263 u111 111),(R (R Z4803 u36 36) u72 72)⟩,⟨⟨Z1166,(R (R Z7665 u24 24) u88 88),Z1166,Z1166⟩,(R u113 Z2507 113),Z3644,(R Z5153 u36 36)⟩⟩,⟨⟨⟨Z218,(R (R Z5667 u36 36) u48 48),Z218,Z218⟩,(R (R (R Z1465 u76 76) u96 96) u124 124),Z2769,(R Z4167 u43 43)⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R (R (R Z6449 u24 24) u28 28) u88 88),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,(R Z1735 u36 36),(R u60 Z3000 60),(R Z4539 u96 96)⟩,⟨⟨Z989,Z7014,Z989,Z989⟩,(R u109 Z2122 109),Z3337,(R Z4845 u72 72)⟩,⟨⟨Z1254,(R (R Z7722 u28 28) u64 64),Z1254,Z1254⟩,(R u49 Z2526 49),Z3827,(R (R Z5368 u48 48) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5468 u36 36) u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1341,(R u49 Z2588 49),Z3884⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z5741 u43 43) u96 96),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,(R u29 Z1502 29),(R u103 Z2823 103),(R Z4334 u102 102)⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z6540,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,Z1856,(R u45 (R u29 Z3121 29) 45),(R Z4615 u102 102)⟩,⟨⟨(R u29 Z1044 29),(R (R Z7489 u24 24) u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u45 Z2303 45),Z3501,(R (R Z4897 u48 48) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5549 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1359,(R u60 Z2646 60),(R (R Z4014 u72 72) u102 102)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5807 u48 48) u102 102),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,Z1553,Z2868,(R Z4427 u96 96)⟩,⟨⟨Z907,(R Z6817 u64 64),Z907,Z907⟩,Z1943,Z3207,(R Z4708 u48 48)⟩,⟨⟨Z1127,(R (R (R Z7634 u24 24) u28 28) u88 88),Z1127,Z1127⟩,(R u109 (R u106 Z2356 106) 109),Z3591,(R Z5117 u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5612 u36 36) u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1396,(R u113 Z2719 113),Z4138⟩,⟨⟨(R u106 Z504 106),(R (R Z6056 u24 24) u88 88),(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),Z2946,(R (R Z4514 u36 36) u96 96)⟩,⟨⟨Z960,(R (R (R Z6971 u24 24) u28 28) u88 88),Z960,Z960⟩,Z2030,Z3304,(R Z4814 u72 72)⟩,⟨⟨(R Z1171 u24 24),(R (R (R Z7681 u24 24) u64 64) u88 88),(R Z1171 u24 24),(R Z1171 u24 24)⟩,(R u113 Z2511 113),Z3677,(R (R Z5160 u48 48) u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5676 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u29 Z1473 29),Z2778,Z4174⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6460 u24 24) u88 88),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z1754,Z3041,(R (R Z4555 u36 36) u102 102)⟩,⟨⟨Z1005,(R (R (R Z7107 u24 24) u28 28) u88 88),Z1005,Z1005⟩,(R (R u106 Z2185 106) u108 108),Z3393,(R (R Z4855 u72 72) u96 96)⟩,⟨⟨(R u93 Z1281 93),(R (R Z7732 u28 28) u64 64),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u113 Z2550 113),Z3854,(R (R Z5384 u43 43) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5495 u43 43),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1345,(R u113 Z2602 113),(R Z3990 u72 72)⟩,⟨⟨Z306,(R (R Z5746 u48 48) u96 96),Z306,Z306⟩,(R u29 Z1506 29),Z2831,(R Z4352 u48 48)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6620,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1865 u108 108),(R u109 (R u93 Z3150 93) 109),(R (R Z4675 u43 43) u48 48)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7506 u24 24) u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u45 Z2312 45),Z3527,Z5089⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5572 u43 43) u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1381 u28 28),Z2666,(R (R Z4027 u43 43) u72 72)⟩,⟨⟨(R u1 Z408 1),(R Z5813 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u29 Z1564 29),Z2880,(R Z4450 u48 48)⟩,⟨⟨Z926,(R (R (R Z6828 u24 24) u64 64) u88 88),Z926,Z926⟩,(R u103 Z2004 103),(R Z3233 u64 64),Z4730⟩,⟨⟨(R Z1142 u88 88),(R (R (R Z7639 u24 24) u28 28) u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u109 (R u106 Z2362 106) 109),Z3616,(R Z5128 u36 36)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z5638 u43 43) u48 48),(R u12 Z146 12),(R u12 Z146 12)⟩,Z1406,Z2734,(R Z4146 u96 96)⟩,⟨⟨(R (R Z538 u15 15) u43 43),(R (R Z6124 u24 24) u88 88),(R (R Z538 u15 15) u43 43),(R (R Z538 u15 15) u43 43)⟩,(R u49 (R u1 Z1675 1) 49),(R u106 Z2978 106),(R (R Z4519 u96 96) u102 102)⟩,⟨⟨Z970,(R (R Z6979 u24 24) u88 88),Z970,Z970⟩,(R u103 Z2064 103),(R (R Z3315 u96 96) u124 124),(R Z4825 u72 72)⟩,⟨⟨Z1190,(R (R (R Z7687 u24 24) u64 64) u88 88),Z1190,Z1190⟩,(R u113 Z2515 113),Z3763,(R Z5181 u43 43)⟩⟩,⟨⟨⟨Z247,(R Z5701 u48 48),Z247,Z247⟩,(R u93 Z1484 93),(R Z2784 u102 102),Z4186⟩,⟨⟨(R Z692 u16 16),(R (R Z6480 u24 24) u88 88),(R Z692 u16 16),(R Z692 u16 16)⟩,(R (R Z1789 u36 36) u43 43),Z3045,(R Z4575 u36 36)⟩,⟨⟨Z1023,(R (R Z7203 u24 24) u88 88),Z1023,Z1023⟩,Z2229,Z3434,(R (R Z4864 u36 36) u72 72)⟩,⟨(R u93 Z1293 93),(R u113 Z2554 113),Z3868,(R Z5410 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5438 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1328 u28 28),Z2574,Z3877⟩,⟨⟨Z263,(R (R Z5715 u36 36) u96 96),Z263,Z263⟩,(R u93 Z1490 93),Z2802,(R Z4296 u48 48)⟩,⟨⟨(R u80 Z709 80),(R (R (R Z6491 u24 24) u64 64) u88 88),(R u80 Z709 80),(R u80 Z709 80)⟩,(R u103 Z1808 103),(R Z3050 u124 124),(R (R Z4598 u43 43) u102 102)⟩,⟨⟨(R Z1036 u88 88),(R (R Z7247 u28 28) u64 64),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R (R Z2237 u108 108) u111 111),Z3456,(R (R Z4872 u72 72) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5511 u36 36),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1352,(R u113 Z2613 113),(R Z3999 u72 72)⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5774 u36 36) u43 43) u48 48),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u93 Z1531 93),Z2841,(R Z4378 u96 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6736 u24 24) u88 88),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 (R u103 Z1911 103) 109),(R Z3181 u64 64),(R Z4701 u48 48)⟩,⟨⟨Z1101,(R (R Z7572 u24 24) u88 88),Z1101,Z1101⟩,(R u109 Z2323 109),Z3540,(R Z5096 u43 43)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5580 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1388,(R Z2678 u124 124),(R Z4042 u72 72)⟩,⟨⟨(R u12 Z460 12),(R Z5864 u48 48),(R u12 Z460 12),(R u12 Z460 12)⟩,(R u93 Z1592 93),(R Z2891 u88 88),(R Z4475 u36 36)⟩,⟨⟨Z934,(R Z6880 u64 64),Z934,Z934⟩,(R u103 Z2019 103),(R Z3258 u111 111),(R Z4764 u72 72)⟩,⟨⟨(R Z1147 u88 88),(R (R (R Z7659 u24 24) u64 64) u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R (R Z2482 u108 108) u111 111),Z3633,(R (R Z5148 u36 36) u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z5657 u43 43) u96 96),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,Z1441,Z2754,(R Z4154 u102 102)⟩,⟨⟨(R u79 Z557 79),Z6368,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u113 (R u65 Z1704 65) 113),(R u106 Z2992 106),(R (R Z4535 u48 48) u96 96)⟩,⟨⟨Z985,(R (R Z6991 u28 28) u64 64),Z985,Z985⟩,(R u109 (R u106 Z2115 106) 109),Z3325,(R (R Z4839 u36 36) u72 72)⟩,⟨⟨(R Z1198 u88 88),(R Z7709 u28 28),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u113 Z2521 113),Z3794,(R Z5335 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5458 u43 43) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1335,(R u49 Z2579 49),Z3881⟩,⟨⟨(R Z294 u72 72),(R (R Z5721 u96 96) u102 102),(R Z294 u72 72),(R Z294 u72 72)⟩,(R u93 (R Z1499 u77 77) 93),Z2820,Z4322⟩,⟨⟨(R Z722 u77 77),(R Z6524 u28 28),(R Z722 u77 77),(R Z722 u77 77)⟩,Z1847,(R u60 (R u44 Z3066 44) 60),(R Z4606 u102 102)⟩,⟨⟨(R Z1040 u88 88),(R (R Z7340 u24 24) u88 88),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u45 Z2297 45),Z3495,(R (R Z4893 u43 43) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5537 u48 48) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1356,(R u113 Z2617 113),(R (R Z4007 u72 72) u96 96)⟩,⟨⟨Z357,(R (R Z5803 u43 43) u102 102),Z357,Z357⟩,(R u93 Z1535 93),(R (R Z2865 u24 24) u64 64),Z4407⟩,⟨⟨Z901,(R Z6795 u28 28),Z901,Z901⟩,Z1936,Z3197,(R Z4705 u48 48)⟩,⟨⟨(R Z1118 u24 24),(R Z7586 u28 28),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u45 Z2337 45),Z3572,Z5101⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5603 u48 48) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1393,(R u113 Z2708 113),Z4126⟩,⟨⟨(R u106 Z495 106),(R Z5988 u28 28),(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R (R Z1627 u16 16) u24 24) u28 28),(R u113 Z2921 113),(R Z4495 u48 48)⟩,⟨⟨Z954,(R (R Z6947 u24 24) u88 88),Z954,Z954⟩,(R (R u103 Z2027 103) u111 111),Z3292,(R (R Z4807 u43 43) u72 72)⟩,⟨⟨Z1167,(R (R (R Z7666 u24 24) u64 64) u88 88),Z1167,Z1167⟩,(R u113 Z2508 113),Z3649,(R Z5155 u36 36)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5671 u36 36),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u29 Z1468 29),Z2771,(R Z4170 u48 48)⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R (R (R Z6451 u24 24) u28 28) u88 88),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,(R (R Z1736 u36 36) u42 42),(R u60 Z3006 60),(R Z4546 u96 96)⟩,⟨⟨Z992,(R Z7015 u64 64),Z992,Z992⟩,(R u106 Z2182 106),Z3339,(R (R (R Z4849 u36 36) u72 72) u96 96)⟩,⟨⟨(R u29 Z1255 29),(R (R Z7726 u28 28) u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2529 49),Z3829,(R (R Z5377 u36 36) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5475 u43 43) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1342,(R u49 Z2589 49),(R Z3978 u72 72)⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z5742 u43 43) u96 96),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,(R u29 Z1503 29),(R u103 Z2827 103),(R Z4335 u102 102)⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z6568 u64 64),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,Z1857,(R u45 (R u29 Z3124 29) 45),(R Z4618 u102 102)⟩,⟨⟨(R u29 Z1050 29),(R Z7490 u28 28),(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R u45 Z2304 45),Z3503,(R Z4899 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5550 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1360,(R Z2651 u36 36),(R (R Z4015 u72 72) u102 102)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5809 u48 48) u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R u29 Z1554 29),Z2871,(R Z4434 u102 102)⟩,⟨⟨Z920,(R (R (R Z6818 u24 24) u28 28) u88 88),Z920,Z920⟩,Z1945,Z3208,Z4715⟩,⟨⟨Z1128,(R (R (R Z7635 u24 24) u28 28) u88 88),Z1128,Z1128⟩,(R u109 Z2358 109),Z3594,(R Z5121 u43 43)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5619 u43 43) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1400,(R u113 Z2720 113),Z4139⟩,⟨⟨(R u106 Z505 106),(R Z6057 u28 28),(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R u60 Z2947 60),(R (R Z4515 u36 36) u96 96)⟩,⟨⟨Z967,(R (R Z6973 u24 24) u88 88),Z967,Z967⟩,Z2046,(R (R Z3312 u96 96) u124 124),(R (R Z4816 u36 36) u72 72)⟩,⟨⟨(R Z1172 u24 24),(R (R Z7682 u24 24) u88 88),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u113 Z2512 113),Z3703,(R Z5161 u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5693 u43 43) u48 48),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u29 Z1474 29),(R Z2781 u102 102),Z4175⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z6464 u24 24) u88 88),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R u106 Z1758 106),Z3042,(R (R Z4556 u36 36) u102 102)⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (R Z7110 u24 24) u88 88),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,(R (R u106 Z2186 106) u108 108),Z3395,(R (R (R Z4859 u36 36) u72 72) u102 102)⟩,⟨⟨(R u93 Z1286 93),Z7733,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2551 113),Z3860,(R (R Z5385 u48 48) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5498 u43 43),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1346,(R u113 Z2603 113),(R Z3991 u72 72)⟩,⟨⟨(R (R Z326 u15 15) u39 39),(R (R (R Z5755 u36 36) u43 43) u102 102),(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,(R u29 Z1507 29),(R u103 Z2832 103),Z4355⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6624,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1866 u108 108),(R u109 (R u93 Z3151 93) 109),(R Z4679 u43 43)⟩,⟨⟨(R u93 Z1082 93),(R (R Z7509 u24 24) u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 Z2314 109),Z3528,Z5090⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5573 u43 43),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1382 u28 28),Z2667,(R (R Z4030 u48 48) u72 72)⟩,⟨⟨(R u65 Z434 65),(R (R Z5853 u43 43) u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 Z1566 29),Z2883,(R Z4451 u48 48)⟩,⟨⟨Z927,(R Z6831 u28 28),Z927,Z927⟩,(R u103 Z2007 103),(R Z3234 u64 64),Z4731⟩,⟨⟨(R Z1143 u88 88),(R (R (R Z7640 u24 24) u28 28) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u109 Z2365 109),Z3617,(R Z5132 u43 43)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5643 u48 48),(R u12 Z158 12),(R u12 Z158 12)⟩,Z1407,Z2742,(R Z4147 u96 96)⟩,⟨⟨(R u79 Z550 79),(R (R Z6187 u24 24) u88 88),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u49 (R u1 Z1678 1) 49),Z2979,(R (R Z4530 u43 43) u96 96)⟩,⟨⟨Z971,(R (R Z6980 u24 24) u88 88),Z971,Z971⟩,Z2073,(R (R Z3316 u96 96) u124 124),(R (R Z4828 u36 36) u72 72)⟩,⟨⟨Z1193,(R Z7689 u28 28),Z1193,Z1193⟩,(R u113 Z2516 113),Z3767,(R Z5182 u43 43)⟩⟩,⟨⟨⟨Z250,(R (R (R Z5708 u36 36) u96 96) u102 102),Z250,Z250⟩,(R u93 Z1485 93),(R Z2785 u102 102),Z4187⟩,⟨⟨(R Z693 u16 16),(R (R Z6481 u24 24) u88 88),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u103 Z1796 103),(R Z3046 u124 124),(R Z4583 u36 36)⟩,⟨⟨Z1024,(R Z7226 u64 64),Z1024,Z1024⟩,Z2230,Z3451,(R (R Z4866 u36 36) u72 72)⟩,⟨Z1304,(R u113 Z2555 113),Z3873,(R Z5411 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5441,(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1329 u28 28),(R u49 Z2576 49),Z3878⟩,⟨⟨Z267,(R (R Z5716 u36 36) u96 96),Z267,Z267⟩,(R u93 Z1492 93),Z2805,Z4310⟩,⟨⟨(R u80 Z710 80),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u80 Z710 80),(R u80 Z710 80)⟩,(R u103 Z1809 103),(R u60 Z3054 60),(R (R Z4599 u43 43) u102 102)⟩,⟨⟨(R Z1037 u88 88),(R Z7264 u64 64),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R (R Z2238 u108 108) u111 111),Z3458,(R (R (R Z4889 u43 43) u48 48) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5516 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1353,(R u113 Z2614 113),(R Z4002 u72 72)⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R (R Z5781 u36 36) u48 48),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,(R u93 Z1532 93),Z2846,(R Z4384 u36 36)⟩,⟨⟨Z883,(R Z6747 u64 64),Z883,Z883⟩,(R u109 (R u103 Z1912 103) 109),(R Z3182 u64 64),(R Z4702 u48 48)⟩,⟨⟨Z1114,(R (R Z7575 u24 24) u88 88),Z1114,Z1114⟩,(R u109 Z2325 109),Z3563,(R Z5097 u48 48)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5593 u48 48),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1389,(R Z2679 u124 124),(R Z4043 u72 72)⟩,⟨⟨(R u12 Z471 12),(R Z5865 u48 48),(R u12 Z471 12),(R u12 Z471 12)⟩,(R u93 (R u79 Z1593 79) 93),(R Z2892 u88 88),(R Z4478 u102 102)⟩,⟨⟨Z936,(R (R Z6889 u24 24) u88 88),Z936,Z936⟩,(R u103 Z2022 103),(R Z3260 u111 111),(R (R Z4789 u36 36) u72 72)⟩,⟨⟨Z1148,(R (R Z7661 u24 24) u88 88),Z1148,Z1148⟩,(R u49 Z2505 49),Z3639,(R (R Z5151 u36 36) u43 43)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R Z5658 u48 48) u96 96),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,(R (R (R Z1462 u76 76) u96 96) u124 124),Z2762,(R Z4155 u102 102)⟩,⟨⟨(R Z562 u76 76),Z6396,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u113 (R u65 Z1705 65) 113),(R Z2994 u124 124),(R (R Z4536 u48 48) u96 96)⟩,⟨⟨Z986,Z7011,Z986,Z986⟩,(R u109 (R u106 Z2116 106) 109),Z3333,(R (R Z4843 u43 43) u72 72)⟩,⟨⟨(R Z1199 u88 88),(R Z7710 u28 28),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2522,Z3823,(R Z5347 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5459 u48 48) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1336,(R u49 Z2586 49),Z3882⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R (R Z5738 u43 43) u48 48) u96 96),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,Z1500,(R u103 Z2821 103),(R Z4326 u96 96)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R (R Z6529 u28 28) u64 64),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,Z1848,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z4607 u102 102)⟩,⟨⟨(R Z1041 u88 88),(R (R (R Z7342 u24 24) u64 64) u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u45 Z2300 45),Z3498,(R (R Z4894 u48 48) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5546 u36 36) u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1357,Z2626,(R (R Z4011 u36 36) u72 72)⟩,⟨⟨Z360,(R (R Z5805 u43 43) u102 102),Z360,Z360⟩,(R u93 Z1536 93),(R (R Z2866 u24 24) u64 64),Z4419⟩,⟨⟨Z905,(R (R Z6806 u24 24) u88 88),Z905,Z905⟩,Z1937,Z3199,(R Z4706 u48 48)⟩,⟨⟨(R Z1119 u24 24),(R (R Z7587 u28 28) u64 64),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u45 Z2338 45),Z3575,(R Z5105 u36 36)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5604 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1394,(R u113 Z2713 113),Z4130⟩,⟨⟨Z502,Z6024,Z502,Z502⟩,(R (R (R Z1628 u24 24) u28 28) u64 64),(R u113 Z2928 113),Z4506⟩,⟨⟨Z958,(R (R Z6959 u24 24) u88 88),Z958,Z958⟩,(R (R u103 Z2028 103) u111 111),Z3293,(R (R Z4808 u48 48) u72 72)⟩,⟨⟨(R Z1169 u24 24),(R (R (R Z7677 u24 24) u64 64) u88 88),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R u113 Z2509 113),Z3672,(R Z5156 u36 36)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5674 u43 43) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u29 Z1469 29),Z2773,(R Z4171 u48 48)⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R (R Z6452 u24 24) u28 28) u88 88),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,(R u106 Z1752 106),Z3037,(R Z4547 u96 96)⟩,⟨⟨Z993,Z7032,Z993,Z993⟩,(R (R u106 Z2183 106) u108 108),Z3361,(R (R (R Z4853 u43 43) u72 72) u96 96)⟩,⟨⟨(R u29 Z1260 29),(R (R Z7729 u28 28) u64 64),(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u49 Z2532 49),Z3830,(R Z5378 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5476 u48 48) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1343,(R u49 Z2590 49),(R Z3979 u72 72)⟩,⟨⟨Z300,(R (R Z5743 u48 48) u96 96),Z300,Z300⟩,(R u29 Z1504 29),(R u103 Z2829 103),(R Z4346 u43 43)⟩,⟨⟨(R u80 (R u79 Z807 79) 80),(R Z6600 u64 64),(R u80 (R u79 Z807 79) 80),(R u80 (R u79 Z807 79) 80)⟩,Z1860,(R u109 (R u93 Z3141 93) 109),(R Z4619 u102 102)⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z7501 u24 24) u28 28) u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u45 Z2305 45),Z3505,(R Z4900 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5553 u43 43) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1375,Z2660,(R (R Z4025 u43 43) u72 72)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5810 u48 48) u102 102),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R u29 Z1555 29),Z2877,(R Z4435 u102 102)⟩,⟨⟨Z922,(R (R Z6821 u24 24) u88 88),Z922,Z922⟩,Z1946,Z3209,Z4718⟩,⟨⟨Z1131,(R (R (R Z7637 u24 24) u28 28) u88 88),Z1131,Z1131⟩,(R u109 Z2359 109),Z3614,(R Z5122 u48 48)⟩⟩,⟨⟨⟨Z139,(R (R Z5620 u48 48) u102 102),Z139,Z139⟩,Z1402,(R u113 Z2726 113),Z4142⟩,⟨⟨(R Z506 u76 76),(R Z6059 u28 28),(R Z506 u76 76),(R Z506 u76 76)⟩,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R u60 Z2957 60),(R (R Z4516 u36 36) u96 96)⟩,⟨⟨Z968,(R (R Z6974 u24 24) u88 88),Z968,Z968⟩,(R u103 Z2061 103),(R (R Z3313 u96 96) u124 124),(R (R Z4820 u43 43) u72 72)⟩,⟨⟨(R Z1173 u24 24),(R (R (R Z7684 u24 24) u64 64) u88 88),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u113 Z2513 113),Z3735,(R (R Z5178 u43 43) u48 48)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5698 u48 48),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u29 Z1477 29),Z2782,Z4182⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z6472 u24 24) u88 88),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,(R Z1761 u102 102),Z3043,(R (R Z4566 u36 36) u43 43)⟩,⟨⟨(R (R Z1015 u24 24) u28 28),(R (R (R Z7117 u24 24) u64 64) u88 88),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,(R u106 Z2187 106),Z3397,(R (R (R Z4862 u36 36) u43 43) u72 72)⟩,⟨⟨(R u93 Z1287 93),(R Z7747 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u113 Z2552 113),Z3861,(R (R Z5403 u43 43) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5499 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1347,(R u113 Z2604 113),(R Z3994 u72 72)⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5756 u36 36) u48 48) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u29 Z1508 29),(R u103 Z2833 103),Z4366⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6672 u64 64),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1867,Z3158,(R Z4686 u43 43)⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 Z2315 109),Z3530,(R Z5091 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5576 u43 43),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1383 u28 28),Z2673,(R (R Z4031 u48 48) u72 72)⟩,⟨⟨(R u65 Z446 65),(R (R Z5855 u43 43) u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u29 Z1568 29),(R Z2888 u88 88),(R Z4452 u48 48)⟩,⟨⟨Z929,(R Z6833 u28 28),Z929,Z929⟩,(R u103 Z2013 103),(R Z3235 u64 64),(R (R Z4758 u36 36) u72 72)⟩,⟨⟨(R Z1144 u88 88),(R (R (R (R Z7642 u24 24) u28 28) u64 64) u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u80 Z2476 80),Z3618,(R (R Z5138 u36 36) u96 96)⟩⟩,⟨⟨⟨Z177,(R Z5645 u48 48),Z177,Z177⟩,Z1408,Z2748,(R Z4150 u36 36)⟩,⟨⟨(R u79 Z551 79),(R Z6192 u28 28),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u49 (R u1 Z1679 1) 49),(R u106 Z2989 106),(R (R Z4531 u43 43) u96 96)⟩,⟨⟨Z979,(R (R (R Z6981 u24 24) u64 64) u88 88),Z979,Z979⟩,(R (R Z2082 u72 72) u102 102),Z3317,(R (R Z4832 u43 43) u72 72)⟩,⟨⟨(R Z1195 u88 88),(R (R Z7696 u28 28) u64 64),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u113 Z2517 113),Z3771,(R Z5186 u48 48)⟩⟩,⟨⟨⟨Z259,(R (R (R Z5711 u36 36) u43 43) u96 96),Z259,Z259⟩,(R u93 Z1486 93),(R Z2786 u102 102),Z4254⟩,⟨⟨(R Z694 u16 16),(R (R Z6484 u24 24) u88 88),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u103 Z1797 103),(R Z3047 u124 124),(R Z4584 u36 36)⟩,⟨⟨Z1029,(R (R (R Z7227 u24 24) u28 28) u88 88),Z1029,Z1029⟩,Z2231,Z3452,(R (R Z4867 u36 36) u72 72)⟩,⟨Z1307,(R u113 Z2556 113),Z3874,(R Z5421 u36 36)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18341 ok18341)
