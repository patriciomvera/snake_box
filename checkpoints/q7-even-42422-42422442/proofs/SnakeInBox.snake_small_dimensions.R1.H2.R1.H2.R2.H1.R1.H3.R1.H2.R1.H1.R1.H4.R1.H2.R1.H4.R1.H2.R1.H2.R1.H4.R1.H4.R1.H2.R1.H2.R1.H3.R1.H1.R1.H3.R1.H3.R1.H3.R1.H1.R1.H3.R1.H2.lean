import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s27691 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918844280247222307) (lf 90117) (lf 90117)) (node (lf 9002857885867424645268) (lf 963864884029276204) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061472918) (lf 114354578554907) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 113039213249465437307715638)) (node (node (lf 46732801187861) (lf 105564793733166) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107765) (lf 9371909871923351961676) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 7674584199774221926408) (lf 14832738461) (lf 14832738461)) (lf 3350935)) (node (node (lf 88255274414891845003001860) (lf 6641539521041959993372) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 126458200129735) (lf 1130533258238197772) (lf 126458200129735) (lf 126458200129735)) (node (lf 7986798631) (lf 6493992585651732906004) (lf 7986798631) (lf 7986798631)) (lf 3440961)) (node (node (lf 26941189316623) (lf 819749693805658152) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028197556239) (lf 1130517866685792292) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040960233) (lf 7674638259462424887334) (lf 16040960233) (lf 16040960233)) (lf 3285391))) (node (node (node (lf 1368207) (lf 112160655638556) (lf 1368207) (lf 1368207)) (node (lf 135802102669463) (lf 7896107279136445759534) (lf 135802102669463) (lf 135802102669463)) (node (lf 794713) (lf 1044943975603830854) (lf 794713) (lf 794713)) (lf 7986815065)) (node (node (lf 118209782210711) (lf 123157382692916) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 698140414741495816) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 972852292208853000) (lf 14967038111) (lf 14967038111)) (lf 3244303)) (node (node (lf 15503646887) (lf 9371756723147742019612) (lf 15503646887) (lf 15503646887)) (node (lf 48933166948361) (lf 1130517865209397262) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241481) (lf 936849887629803542) (lf 15638241481) (lf 15638241481)) (lf 3293515)) (node (node (lf 131404458746023) (lf 954863182198259752) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432137) (lf 891803996086911014) (lf 14027432137) (lf 14027432137)) (node (lf 1908913) (lf 8560262124484747264048) (lf 1908913) (lf 1908913)) (lf 3416479))) (node (node (node (lf 9887652997285959254020) (lf 116558836432926) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 516157) (lf 9298077846437966217268) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 1107999867945271376) (lf 1827037) (lf 1827037)) (lf 14020088513050675347548)) (node (node (lf 1286173) (lf 117660629778496) (lf 1286173) (lf 1286173)) (node (lf 1441187619047702576) (lf 972862740790706184) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843843) (lf 8781388846397831544844) (lf 843843) (lf 843843)) (lf 3195173)) (node (node (lf 11745468587) (lf 900806791724859422) (lf 11745468587) (lf 11745468587)) (node (lf 972891882211819656) (lf 1130517865612050452) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 13429720636300764741676) (lf 7969786163542802956324) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3424599)) (node (node (lf 11879702701) (lf 963886874261880872) (lf 11879702701) (lf 11879702701)) (node (lf 64327135043605) (lf 138000521003056) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415253) (lf 972886377069330500) (lf 68727329415253) (lf 68727329415253)) (lf 13422362659))) (node (node (node (lf 1216014783430770703) (lf 16912449576) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1564843) (lf 1144019866924728384) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 1130534364192292972) (lf 6510321741) (lf 6510321741)) (lf 17114833089)) (node (node (lf 12953313437) (lf 139651667968076) (lf 12953313437) (lf 12953313437)) (node (lf 46734412161093) (lf 1130493675819008012) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 7969732108252646506510) (lf 15906709733) (lf 15906709733)) (lf 3309873)) (node (node (lf 97318390292621) (lf 7527091324072197799966) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162573) (lf 1062934734277804054) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 8560181053094384680996) (lf 1957999) (lf 1957999)) (lf 3162467)) (node (node (lf 101716973740197) (lf 9297969755648862617644) (lf 101716973740197) (lf 101716973740197)) (node (lf 65427317907527) (lf 114361558589520) (lf 65427317907527) (lf 65427317907527)) (lf 1135041812513980596) (lf 1134992876326379548)))) (node (node (node (node (lf 2483101701) (lf 954875276826345507) (lf 2483101701) (lf 2483101701)) (node (lf 11437260579116744491030) (lf 9298122878036193493036) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973401685) (lf 138003205521476) (lf 5973401685) (lf 5973401685)) (lf 140204310323415)) (node (node (lf 116560313417877) (lf 116559910174766) (lf 116560313417877) (lf 116560313417877)) (node (lf 12953559221) (lf 9298122900026426048596) (lf 12953559221) (lf 12953559221)) (node (lf 8523620447) (lf 7674593206973476683784) (lf 8523620447) (lf 8523620447)) (lf 3514795)) (node (node (lf 15302295717) (lf 1144000075715117084) (lf 15302295717) (lf 15302295717)) (node (lf 57729259987013) (lf 1130538755796418572) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 7969732111551181389844) (lf 15638257863) (lf 15638257863)) (lf 3547567)) (node (node (lf 34637770711055) (lf 963864884028997672) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465358) (lf 1062939682415673380) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958121) (lf 1098979475289178150) (lf 1958121) (lf 1958121)) (lf 3252619))) (node (node (node (lf 1630375) (lf 123155772080156) (lf 1630375) (lf 1630375)) (node (lf 135801968320663) (lf 9298077843139431333934) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509769) (lf 1071965573368102982) (lf 123709622509769) (lf 123709622509769)) (lf 206716105719896)) (node (node (lf 5972877333) (lf 109963377180726) (lf 5972877333) (lf 5972877333)) (node (lf 8523341871) (lf 747682759421771784) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600517712) (lf 7969930263337716285448) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375389)) (node (node (lf 57727112241189) (lf 9297978754052024352796) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 1071941932995690510) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 9076861016248450646038) (lf 16040960235) (lf 16040960235)) (lf 3457359)) (node (node (lf 8781505959783715651726) (lf 954873077803057192) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 1130522264866586662) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 1098987173078532166) (lf 7986913395) (lf 7986913395)) (lf 3359103))) (node (node (node (lf 112711552966797) (lf 139648580960286) (lf 112711552966797) (lf 112711552966797)) (node (lf 516147) (lf 864791189248278582) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 1130533263338471512) (lf 1827027) (lf 1827027)) (lf 114852565098911132447113276)) (node (node (lf 12684861589) (lf 112163608428616) (lf 12684861589) (lf 12684861589)) (node (lf 175926223028272) (lf 1062934733338279944) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990885) (lf 7969930265536739541004) (lf 1990885) (lf 1990885)) (lf 3211559)) (node (node (lf 1417261) (lf 774706002561171486) (lf 1417261) (lf 1417261)) (node (lf 1044953874766045320) (lf 1062934734143586324) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 139104127639757) (lf 101166076166180) (lf 139104127639757) (lf 139104127639757)) (lf 3391835)) (node (node (lf 1466419) (lf 1144037459110920232) (lf 1466419) (lf 1466419)) (node (lf 102762974708232082422267924) (lf 1130517867491098672) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389566517) (lf 1044953867785797700) (lf 8389566517) (lf 8389566517)) (lf 639043))) (node (node (node (lf 3422724115) (lf 100067101294636) (lf 3422724115) (lf 3422724115)) (node (lf 1466523) (lf 7822338331533634011208) (lf 1466523) (lf 1466523)) (node (lf 8389369941) (lf 1108015261108060268) (lf 8389369941) (lf 8389369941)) (lf 2072801)) (node (node (lf 12886196380) (lf 16912449614) (lf 12886196380) (lf 12886196380)) (node (lf 97926681115941660810297348) (lf 1130500272888872972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 9002749776382260445198) (lf 15906676901) (lf 15906676901)) (lf 3391797)) (node (node (lf 130304007577765) (lf 7822320294045380313118) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 1130538756467507222) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438291535) (lf 9076689887159191650340) (lf 69826438291535) (lf 69826438291535)) (lf 3309923)) (node (node (lf 134702322573477) (lf 7822239236948668891180) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151126) (lf 127555698122856) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1135041811574325428) (lf 100059182333987)))) (node (node (node (node (lf 4630618117) (lf 139646433083459) (lf 4630618117) (lf 4630618117)) (node (lf 11437512784544503480342) (lf 9297978763947629002798) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973401673) (lf 138004547862596) (lf 5973401673) (lf 5973401673)) (lf 1144050111280365782)) (node (node (lf 3691241495) (lf 139649654702126) (lf 3691241495) (lf 3691241495)) (node (lf 16980091061) (lf 16845832219) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 7674638242969750470664) (lf 6376054815) (lf 6376054815)) (lf 3211529)) (node (node (lf 56628540203047) (lf 6715398554930970476572) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453641) (lf 747682759824424974) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 7969930269934786052116) (lf 16040911015) (lf 16040911015)) (lf 3293509)) (node (node (lf 91277957943850287122169870) (lf 918829986595848232) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750412361) (lf 1130537657895387172) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958065) (lf 972878686393663536) (lf 1958065) (lf 1958065)) (lf 3424633))) (node (node (node (lf 1188989886728839172) (lf 94568603549726) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 9076626847213796245654) (lf 1135002771931119662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866687688) (lf 1130522267685158992) (lf 123159866687688) (lf 123159866687688)) (lf 1040507)) (node (node (lf 153937533648916) (lf 117659958689846) (lf 153937533648916) (lf 153937533648916)) (node (lf 12953575583) (lf 101165472743432) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401323098192) (lf 6051171644292049518604) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3522845)) (node (node (lf 26940786647049) (lf 7896125283639350624284) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668906183) (lf 1130485979774369812) (lf 128107668906183) (lf 128107668906183)) (node (lf 15772246187) (lf 7305658340891777351716) (lf 15772246187) (lf 15772246187)) (lf 3195219)) (node (node (lf 26941189365801) (lf 1144024264971190312) (lf 26941189365801) (lf 26941189365801)) (node (lf 16309199059) (lf 1130533259983028262) (lf 16309199059) (lf 16309199059)) (node (lf 16443662547) (lf 1098992670636671056) (lf 16443662547) (lf 16443662547)) (lf 3473791))) (node (node (node (lf 112161730035853) (lf 12214255656) (lf 112161730035853) (lf 112161730035853)) (node (lf 417835) (lf 9371864823832450269238) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 1130538760896692312) (lf 1728715) (lf 1728715)) (lf 69826975227967)) (node (node (lf 1302559) (lf 123158724870216) (lf 1302559) (lf 1302559)) (node (lf 12953526449) (lf 1098963530357309448) (lf 12953526449) (lf 12953526449)) (node (lf 7315726437) (lf 6051207674188580175886) (lf 7315726437) (lf 7315726437)) (lf 3391789)) (node (node (lf 26941055082509) (lf 9371720695450234617886) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772262603) (lf 738675561106538518) (lf 15772262603) (lf 15772262603)) (node (lf 15906676909) (lf 1062950678135930916) (lf 15906676909) (lf 15906676909)) (lf 3539291)) (node (node (lf 16308936883) (lf 7084333445201925619756) (lf 16308936883) (lf 16308936883)) (node (lf 990910679573217428) (lf 1062946279485440048) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 139104664576213) (lf 9076861042636729712710) (lf 139104664576213) (lf 139104664576213)) (lf 15033172003))) (node (node (node (lf 1946329107) (lf 11543363628) (lf 1946329107) (lf 1946329107)) (node (lf 2056347) (lf 963880277192065096) (lf 2056347) (lf 2056347)) (node (lf 8389369885) (lf 1130538762373087342) (lf 8389369885) (lf 8389369885)) (lf 139654889996480)) (node (node (lf 15033958556) (lf 138552693194836) (lf 15033958556) (lf 15033958556)) (node (lf 12027664488512367419458) (lf 137998105083916) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 7449944167) (lf 936849887092932622) (lf 7449944167) (lf 7449944167)) (lf 3506487)) (node (node (lf 130303739076749) (lf 9371864810638310735902) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 1130500274499485732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718443) (lf 8781587017975575740452) (lf 17114718443) (lf 17114718443)) (lf 3228009)) (node (node (lf 134702591025317) (lf 864785691690139692) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653084887) (lf 130854233006190) (lf 135804653084887) (lf 135804653084887)) (lf 8523800679) (lf 810742495423397932)))) (node (node (node (node (lf 1237129) (lf 98966515908636) (lf 1237129) (lf 1237129)) (node (lf 105015777091735) (lf 9298023799943902789678) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288981) (lf 138005219033156) (lf 6510288981) (lf 6510288981)) (lf 1144050110474928310)) (node (node (lf 47830836371475) (lf 112162266251316) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362592311) (lf 698136016694919176) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 972878683709308936) (lf 15101321431) (lf 15101321431)) (lf 3195149)) (node (node (lf 10847144912193109418018) (lf 9371729701549977747484) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933703852101) (lf 85221681168398) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266164902) (lf 828752501456273430) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227975)) (node (node (lf 97318524477583) (lf 918833285130780712) (lf 97318524477583) (lf 97318524477583)) (node (lf 1513254010252525640) (lf 101166211096614) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1941713) (lf 972874282441408560) (lf 1941713) (lf 1941713)) (lf 3187075))) (node (node (node (lf 1155085) (lf 105563719991326) (lf 1155085) (lf 1155085)) (node (lf 105565532897460) (lf 9297978767246163886132) (lf 105565532897460) (lf 105565532897460)) (node (lf 1007709) (lf 1130533262801600592) (lf 1007709) (lf 1007709)) (lf 2089211)) (node (node (lf 237595) (lf 109964048269376) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 891797947497889800) (lf 12819226783) (lf 12819226783)) (node (lf 1843417) (lf 7305649320498383061004) (lf 1843417) (lf 1843417)) (lf 3473695)) (node (node (lf 1400875) (lf 1144000075715428380) (lf 1400875) (lf 1400875)) (node (lf 119311039013001) (lf 101165472841748) (lf 119311039013001) (lf 119311039013001)) (node (lf 68726792478765) (lf 828759099465662500) (lf 68726792478765) (lf 68726792478765)) (lf 3424597)) (node (node (lf 1369121227842879528) (lf 1135019264605519912) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 51133264076869) (lf 1130538757541249062) (lf 51133264076869) (lf 51133264076869)) (node (lf 9224480056519836713138) (lf 1108015263054217324) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 10603749406))) (node (node (node (lf 43433863667727) (lf 639016) (lf 43433863667727) (lf 43433863667727)) (node (lf 1548459) (lf 9298077853035035983936) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 1130534363923857512) (lf 1663131) (lf 1663131)) (lf 17114783983)) (node (node (lf 10551960982613777399822) (lf 116561923440716) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 698136016963354636) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 828752500919402510) (lf 7315693637) (lf 7315693637)) (lf 3506479)) (node (node (lf 90671650296583557193433100) (lf 7527082316872943042590) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551710733) (lf 138001058545686) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590605) (lf 1044925280483311652) (lf 139104127590605) (lf 139104127590605)) (lf 3440993)) (node (node (lf 64324987412517) (lf 9297942734051098345516) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 1130537658700693552) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461493) (lf 9076861061328427384936) (lf 139104664461493) (lf 139104664461493)) (lf 810733699330375708))) (node (node (node (lf 3557007381) (lf 138550008840236) (lf 3557007381) (lf 3557007381)) (node (lf 4362575901) (lf 1144026463994495052) (lf 4362575901) (lf 4362575901)) (node (lf 14832804045) (lf 7674521149379438624776) (lf 14832804045) (lf 14832804045)) (lf 3219847)) (node (node (lf 417827) (lf 139652339056726) (lf 417827) (lf 417827)) (node (lf 127008023060679) (lf 1130517865075179532) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986864231) (lf 8781587005880947834894) (lf 7986864231) (lf 7986864231)) (lf 3522875)) (node (node (lf 8707709976289488486540) (lf 9371900839435329765406) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61028331806791) (lf 137999715696676) (lf 61028331806791) (lf 61028331806791)) (node (lf 17114718383) (lf 8707836070477622345764) (lf 17114718383) (lf 17114718383)) (lf 3244397)) (node (node (lf 9002857885867424759972) (lf 9298059827641410191404) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798002144061571270) (lf 138005219573878) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 69826975260759) (lf 954862082686738484))))) (node (node (node (node (node (lf 9518817198302440800260) (lf 918844280247222339) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1499191) (lf 1135001672419491884) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 114359611818052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140204310421719)) (node (node (lf 117110136348821) (lf 109962840309806) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094009373) (lf 9372081008709192351820) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 7969732104954111623176) (lf 16980353181) (lf 16980353181)) (lf 3416479)) (node (node (lf 125906229502117) (lf 711654508266242076) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 1071941932861472780) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 828752501322055700) (lf 6912794663) (lf 6912794663)) (lf 3473729)) (node (node (lf 61026184060967) (lf 864785690750451752) (lf 61026184060967) (lf 61026184060967)) (node (lf 52232104501263) (lf 1130522264732368932) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958125) (lf 7969786164642314584102) (lf 1958125) (lf 1958125)) (lf 3309935))) (node (node (node (lf 1630351) (lf 10469621788) (lf 1630351) (lf 1630351)) (node (lf 135801968418983) (lf 918829986730311726) (lf 135801968418983) (lf 135801968418983)) (node (lf 729161) (lf 1130531063107223622) (lf 729161) (lf 729161)) (lf 7852597337)) (node (node (lf 14429905047) (lf 138550545711156) (lf 14429905047) (lf 14429905047)) (node (lf 4228309023) (lf 1130485978969063432) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 1044909887320522760) (lf 17114587295) (lf 17114587295)) (lf 3293455)) (node (node (lf 126456052433063) (lf 7084369465202851627036) (lf 126456052433063) (lf 126456052433063)) (node (lf 57729259970569) (lf 1044920335231418382) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 1098979474215436310) (lf 128108541542600) (lf 128108541542600)) (lf 3391821)) (node (node (lf 7010555477762724118670) (lf 1144014369366392872) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15101206729) (lf 1130512369261789222) (lf 15101206729) (lf 15101206729)) (node (lf 15638077617) (lf 9076861030542101807152) (lf 15638077617) (lf 15638077617)) (lf 3441021))) (node (node (node (lf 9887797112474035109892) (lf 117658348077086) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 499763) (lf 9371864822732938641460) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 1130538760359821392) (lf 1810635) (lf 1810635)) (lf 14020088513050675347516)) (node (node (lf 10478164998020038606868) (lf 123158187999296) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1441187619047702576) (lf 1130522262853320712) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 106994141370981130044981282) (lf 101164465553420) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309861)) (node (node (lf 15772000427) (lf 86866653413406) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249747592) (lf 1130522263658627092) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16980484331) (lf 8560081973902582349860) (lf 16980484331) (lf 16980484331)) (lf 3490135)) (node (node (lf 12953460911) (lf 1144030862041055272) (lf 12953460911) (lf 12953460911)) (node (lf 102762974726248130400632900) (lf 891809493645049904) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329415221) (lf 1044943972181000260) (lf 68727329415221) (lf 68727329415221)) (lf 13422362691))) (node (node (node (lf 11745353871) (lf 17046683688) (lf 11745353871) (lf 11745353871)) (node (lf 1564827) (lf 9298113881832055013440) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 1099008061853302892) (lf 8389402717) (lf 8389402717)) (lf 2089185)) (node (node (lf 15100797085) (lf 14227767374) (lf 15100797085) (lf 15100797085)) (node (lf 97926681115943860034904130) (lf 747682759690207244) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443580645) (lf 8560027918612425900046) (lf 16443580645) (lf 16443580645)) (lf 3277107)) (node (node (lf 95119232770189) (lf 819741998834958366) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 1071941933532561430) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438324303) (lf 8707755005684329529380) (lf 69826438324303) (lf 69826438324303)) (lf 3195235)) (node (node (lf 101716973740181) (lf 7084369473998944649260) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426780905495) (lf 138002669437008) (lf 65426780905495) (lf 65426780905495)) (lf 1135041812513849524) (lf 1144000075715338268)))) (node (node (node (node (lf 4630585349) (lf 954875276826345539) (lf 4630585349) (lf 4630585349)) (node (lf 11437512784544503578662) (lf 7527091332868290822190) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973401685) (lf 127553751547972) (lf 5973401685) (lf 5973401685)) (lf 140204310323383)) (node (node (lf 14228553877) (lf 117659421818926) (lf 14228553877) (lf 14228553877)) (node (lf 12953559213) (lf 9372081013107238862932) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 7969741112153366380552) (lf 6510338079) (lf 6510338079)) (lf 3547567)) (node (node (lf 125356406571173) (lf 6420241642551826022428) (lf 125356406571173) (lf 125356406571173)) (node (lf 40136939708425) (lf 698140415144149006) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 8560027921910960783380) (lf 15638257831) (lf 15638257831)) (lf 3178821)) (node (node (lf 61026049777679) (lf 1144008871808172072) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 1130533259848810532) (lf 1712209) (lf 1712209)) (node (lf 16040927441) (lf 8781587019075087368230) (lf 16040927441) (lf 16040927441)) (lf 3309943))) (node (node (node (lf 891803995751956616) (lf 138548935098396) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 7010591510958326464662) (lf 9371864819434403758126) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493385) (lf 1130534361642156102) (lf 123709622493385) (lf 123709622493385)) (lf 206715971502168)) (node (node (lf 5972877321) (lf 112162400469046) (lf 5972877321) (lf 5972877321)) (node (lf 8523341855) (lf 1130494775062216712) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348696) (lf 8560226073697495678984) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391773)) (node (node (lf 26940786663433) (lf 7527136358968959959068) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333745161) (lf 1130534357884059662) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726059) (lf 6494001601647080685604) (lf 15906726059) (lf 15906726059)) (lf 3178833)) (node (node (lf 8781505959783715618958) (lf 963880277192015912) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839151123) (lf 1044926383417786406) (lf 5839151123) (lf 5839151123)) (node (lf 7852679219) (lf 972891881070067792) (lf 7852679219) (lf 7852679219)) (lf 3383707))) (node (node (node (lf 11544002701) (lf 11543085096) (lf 11544002701) (lf 11544002701)) (node (lf 516139) (lf 9298023804341949300790) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 1071975468972752984) (lf 1827019) (lf 1827019)) (lf 16980549869)) (node (node (lf 14832345237) (lf 13422411848) (lf 14832345237) (lf 14832345237)) (node (lf 175926223011888) (lf 1130533257969762312) (lf 175926223011888) (lf 175926223011888)) (node (lf 1990887) (lf 9076861010750892507148) (lf 1990887) (lf 1990887)) (lf 3227943)) (node (node (lf 59926672416811) (lf 7822194193255813709854) (lf 59926672416811) (lf 59926672416811)) (node (lf 1663051) (lf 1130533258775068692) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 891813892295540772) (lf 130307900154029) (lf 130307900154029)) (lf 3440987)) (node (node (lf 3691421747) (lf 1144052852273938472) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400518164) (lf 1130522265537675312) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852433461) (lf 1108015258624950340) (lf 7852433461) (lf 7852433461)) (lf 14227767363))) (node (node (node (lf 5570207763) (lf 105564659515436) (lf 5570207763) (lf 5570207763)) (node (lf 2056371) (lf 9298077857433082495048) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 1108015258960576620) (lf 6241820701) (lf 6241820701)) (lf 2072769)) (node (node (lf 15033680028) (lf 17046683726) (lf 15033680028) (lf 15033680028)) (node (lf 1630279) (lf 101165472776204) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 9076536752677232869390) (lf 16443547813) (lf 16443547813)) (lf 3424565)) (node (node (lf 103915728511117) (lf 918821190637289502) (lf 103915728511117) (lf 103915728511117)) (node (lf 1062970472298815690) (lf 747687708499165220) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826438291503) (lf 7969930278730879074340) (lf 69826438291503) (lf 69826438291503)) (lf 3342691)) (node (node (lf 103916265447589) (lf 7896026213243641315372) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511405016791359471638) (lf 138004280049768) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2023543) (lf 109955994943523)))) (node (node (node (node (lf 4630683653) (lf 10469310492) (lf 4630683653) (lf 4630683653)) (node (lf 101717107957927) (lf 9371765740242601426990) (lf 101717107957927) (lf 101717107957927)) (node (lf 729175) (lf 130852286480452) (lf 729175) (lf 729175)) (lf 1144050111280365750)) (node (node (lf 5838725143) (lf 100067638165556) (lf 5838725143) (lf 5838725143)) (node (lf 12684992669) (lf 129752774959212) (lf 12684992669) (lf 12684992669)) (node (lf 8523604047) (lf 7969786148149640167432) (lf 8523604047) (lf 8523604047)) (lf 3227913)) (node (node (lf 10846928735012546469922) (lf 7527055294175667142684) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 57730333745223) (lf 1130494775464869902) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 9076861015148939018260) (lf 16577781959) (lf 16577781959)) (lf 3342661)) (node (node (lf 91277957943849737030778894) (lf 95662746484776) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750395977) (lf 1130538757407031332) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040730801) (lf 1044936280431722544) (lf 16040730801) (lf 16040730801)) (lf 3449251))) (node (node (node (lf 1638537) (lf 95668115193886) (lf 1638537) (lf 1638537)) (node (lf 9076653869361651826838) (lf 1144009971320078382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866671304) (lf 1044949473161969744) (lf 123159866671304) (lf 123159866671304)) (lf 1007731)) (node (node (lf 153937533648904) (lf 123157516910646) (lf 153937533648904) (lf 153937533648904)) (node (lf 12819292335) (lf 138001058430984) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 6125057699778824273932) (lf 1843423) (lf 1843423)) (lf 3359007)) (node (node (lf 57727649128485) (lf 9298077833243826683932) (lf 57727649128485) (lf 57727649128485)) (node (lf 119310502125705) (lf 1130493676355878932) (lf 119310502125705) (lf 119310502125705)) (node (lf 9224444023324234301610) (lf 7674593222366639472676) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277139)) (node (node (lf 35737416622125) (lf 112155421147176) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309215443) (lf 1071947981182058534) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 1107999869891428432) (lf 16443662515) (lf 16443662515)) (lf 3506559))) (node (node (node (lf 112161730035853) (lf 12885426216) (lf 112161730035853) (lf 112161730035853)) (node (lf 94905178124558540946620442) (lf 918839882334961728) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 1062977065811017832) (lf 2056403) (lf 2056403)) (lf 14093884496544902529118)) (node (node (lf 10551816850382935736334) (lf 138551887888456) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953526449) (lf 1130537656016338952) (lf 12953526449) (lf 12953526449)) (node (lf 7852597349) (lf 7674521152677973508110) (lf 7852597349) (lf 7852597349)) (lf 3457325)) (node (node (lf 59926672416805) (lf 783713201815928862) (lf 59926672416805) (lf 59926672416805)) (node (lf 15705145547) (lf 747682760361295894) (lf 15705145547) (lf 15705145547)) (node (lf 16980484301) (lf 891802890871013412) (lf 16980484301) (lf 16980484301)) (lf 3318163)) (node (node (lf 16308953267) (lf 783720898397323308) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406036) (lf 1130533260654116912) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576181) (lf 8560262142076933308496) (lf 139104664576181) (lf 139104664576181)) (lf 15033172035))) (node (node (node (lf 3556941843) (lf 116559775957036) (lf 3556941843) (lf 3556941843)) (node (lf 9224227824150015983770) (lf 9298113886230101524552) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 1130538762775740532) (lf 15101305045) (lf 15101305045)) (lf 3162371)) (node (node (lf 303139) (lf 139652204838996) (lf 303139) (lf 303139)) (node (lf 12027736546106405347394) (lf 891797947766325260) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 7986815079) (lf 7674737325460087685134) (lf 7986815079) (lf 7986815079)) (lf 3359035)) (node (node (lf 6936768500368374268044) (lf 963857187447881758) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472097464460) (lf 101166076878884) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943791) (lf 9002947946860493013028) (lf 16040943791) (lf 16040943791)) (lf 3309929)) (node (node (lf 134702591025301) (lf 9371810775139363586092) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 138004682702958) (lf 135804250415303) (lf 135804250415303)) (lf 8523800663) (lf 95662746656814)))) (node (node (node (node (lf 1368201) (lf 100066027552796) (lf 1368201) (lf 1368201)) (node (lf 135802505339063) (lf 7527172397661583638574) (lf 135802505339063) (lf 135802505339063)) (node (lf 729173) (lf 936857584546742342) (lf 729173) (lf 729173)) (lf 9372058511608756486326)) (node (node (lf 47832447049751) (lf 12080234548) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592303) (lf 1130481580922486792) (lf 4362592303) (lf 4362592303)) (node (lf 17114603743) (lf 1044936277747367944) (lf 17114603743) (lf 17114603743)) (lf 3244301)) (node (node (lf 12282355879) (lf 6715425576528734748700) (lf 12282355879) (lf 12282355879)) (node (lf 57729796874309) (lf 891797947900542990) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 7305649325995941199894) (lf 1908841) (lf 1908841)) (lf 3293511)) (node (node (lf 131403519221927) (lf 900819985864507432) (lf 131403519221927) (lf 131403519221927)) (node (lf 1513262256791076936) (lf 138001058676774) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1941681) (lf 7969930285327948841008) (lf 1941681) (lf 1941681)) (lf 3219847))) (node (node (node (lf 24740957888523) (lf 109961766567966) (lf 24740957888523) (lf 24740957888523)) (node (lf 12416630964) (lf 7527136372163099492404) (lf 12416630964) (lf 12416630964)) (node (lf 761883) (lf 1071971070926241872) (lf 761883) (lf 761883)) (lf 2056435)) (node (node (lf 253979) (lf 112163071557696) (lf 253979) (lf 253979)) (node (lf 17114325167) (lf 1130512367248523272) (lf 17114325167) (lf 17114325167)) (node (lf 1843409) (lf 7674584201973245181964) (lf 1843409) (lf 1843409)) (lf 3490079)) (node (node (lf 3154485291) (lf 9298113862040845713436) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035209) (lf 138001058529300) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792429613) (lf 792723698934480932) (lf 68726792429613) (lf 68726792429613)) (lf 3490133)) (node (node (lf 1369129474381430828) (lf 1144026463994478632) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 64327403610181) (lf 101166882185264) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 1099009163311087726) (lf 2007157) (lf 2007157)) (lf 12080144436))) (node (node (node (lf 1215997190170861578) (lf 14227767336) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 1548443) (lf 9371864829330008408128) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 1130537662458789992) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9408965512754617893054)) (node (node (lf 10671546511) (lf 117661435084876) (lf 10671546511) (lf 10671546511)) (node (lf 581699) (lf 698139315498287116) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 738668408778031118) (lf 7315693605) (lf 7315693605)) (lf 3178801)) (node (node (lf 90673421238059478307651620) (lf 810734799580200990) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132727140421) (lf 936833944711200790) (lf 51132727140421) (lf 51132727140421)) (node (lf 130307497500845) (lf 1071946878650187812) (lf 130307497500845) (lf 130307497500845)) (lf 3490145)) (node (node (lf 11363716799950764785700) (lf 9371729710346070769708) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 48934106488855) (lf 1130538758212337712) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664330421) (lf 9076870070726705397868) (lf 139104664330421) (lf 139104664330421)) (lf 819740898585133084))) (node (node (node (lf 5704491029) (lf 139649520484396) (lf 5704491029) (lf 5704491029)) (node (lf 8389140541) (lf 9298113888429124780108) (lf 8389140541) (lf 8389140541)) (node (lf 16980353237) (lf 6493992579054663139336) (lf 16980353237) (lf 16980353237)) (lf 3227907)) (node (node (lf 1351717) (lf 138553498501216) (lf 1351717) (lf 1351717)) (node (lf 14430052551) (lf 1044920335097200652) (lf 14430052551) (lf 14430052551)) (node (lf 7449927751) (lf 9076861011850404134926) (lf 7449927751) (lf 7449927751)) (lf 3350935)) (node (node (lf 8707709974640019669132) (lf 9372080983420424912926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 891802896575283236) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203773485231) (lf 8707908128071660404772) (lf 140203773485231) (lf 140203773485231)) (lf 3309933)) (node (node (lf 9002857885867424759956) (lf 7822338316140471222316) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8191327264458147414166) (lf 108856349327387) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 65428660084791) (lf 918839882200670272))))) (node (node (node (node (node (lf 872488965) (lf 112155421147171) (lf 872488965) (lf 872488965)) (node (lf 65424633258007) (lf 1144008871808450604) (lf 65424633258007) (lf 65424633258007)) (node (lf 1777753) (lf 138002668585028) (lf 1777753) (lf 1777753)) (lf 140204310421687)) (node (node (lf 12080873621) (lf 112161863598126) (lf 12080873621) (lf 12080873621)) (node (lf 8389107757) (lf 1144052852273938510) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 828753600028393480) (lf 6510338135) (lf 6510338135)) (lf 3449251)) (node (node (lf 12081004709) (lf 819740897712603164) (lf 12081004709) (lf 12081004709)) (node (lf 44535120453701) (lf 1130534357749841932) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 7305649324896429572116) (lf 16040927463) (lf 16040927463)) (lf 3506497)) (node (node (lf 61026184060943) (lf 900814488306286632) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028197523471) (lf 1044925283906158628) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040960209) (lf 936849888703545382) (lf 16040960209) (lf 16040960209)) (lf 3482023))) (node (node (node (lf 1368215) (lf 116558702215196) (lf 1368215) (lf 1368215)) (node (lf 135801968418967) (lf 7822338317239982850094) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622509781) (lf 1062958374113345606) (lf 123709622509781) (lf 123709622509781)) (lf 1693418338862825560)) (node (node (lf 117659959279767) (lf 139650057355316) (lf 117659959279767) (lf 117659959279767)) (node (lf 8523341879) (lf 738675560167014408) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 7674737322161552801800) (lf 1843297) (lf 1843297)) (lf 3424537)) (node (node (lf 26940786663461) (lf 7527091322972686172188) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333810761) (lf 1130531059349127182) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 1107986673470193686) (lf 7449976939) (lf 7449976939)) (lf 3457357)) (node (node (lf 8781505959783715651750) (lf 918844280247222312) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123159329734856) (lf 936839992360697894) (lf 123159329734856) (lf 123159329734856)) (node (lf 1712305) (lf 114361557975108) (lf 1712305) (lf 1712305)) (lf 3506557))) (node (node (node (lf 9887797121270128132100) (lf 123155906297886) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 499739) (lf 9372080995515052818484) (lf 499739) (lf 499739)) (node (lf 2056413) (lf 1130531064315183192) (lf 2056413) (lf 2056413)) (lf 14020088513050675216444)) (node (node (lf 10478164998020038606860) (lf 138551351017536) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 175926223028284) (lf 1044920334828765192) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892581) (lf 936849886958714892) (lf 1892581) (lf 1892581)) (lf 3326245)) (node (node (lf 15772016811) (lf 6641602572536254922782) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296258696) (lf 1044920335634071572) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906726093) (lf 9002803831672416895012) (lf 15906726093) (lf 15906726093)) (lf 3539287)) (node (node (lf 12953460909) (lf 1008923970718318632) (lf 12953460909) (lf 12953460909)) (node (lf 102762089264516544363790356) (lf 1130512369932877872) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566565) (lf 972891874627551300) (lf 8389566565) (lf 8389566565)) (lf 13690830915))) (node (node (node (lf 11678236815) (lf 95669054717996) (lf 11678236815) (lf 11678236815)) (node (lf 2056383) (lf 9371909865326282195008) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 1130537662727225452) (lf 6510321693) (lf 6510321693)) (lf 2089153)) (node (node (lf 15101075615) (lf 14362001486) (lf 15101075615) (lf 15101075615)) (node (lf 97926090784102505085681668) (lf 1130494775330652172) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241445) (lf 8707601871202370748430) (lf 15638241445) (lf 15638241445)) (lf 3326259)) (node (node (lf 103915728511141) (lf 7527136360068471586846) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947140) (lf 1130534358420930582) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438324271) (lf 8781541981979301953572) (lf 69826438324271) (lf 69826438324271)) (lf 3228003)) (node (node (lf 134702591025331) (lf 7527091331768779194412) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151174) (lf 118759605100632) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1103514964915290292) (lf 918821190502998046)))) (node (node (node (node (lf 1409392645) (lf 116553870327875) (lf 1409392645) (lf 1409392645)) (node (lf 11437512784544503578646) (lf 819750794927980590) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288983) (lf 138004279394372) (lf 6510288983) (lf 6510288983)) (lf 140204310192311)) (node (node (lf 1237015) (lf 123156980039726) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 85221547401228) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 828759097586614280) (lf 6376054863) (lf 6376054863)) (lf 3383707)) (node (node (lf 1368103) (lf 6641602571436743295004) (lf 1368103) (lf 1368103)) (node (lf 48933703852103) (lf 738675560569667598) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847527) (lf 936849887495585812) (lf 16577847527) (lf 16577847527)) (lf 3195205)) (node (node (lf 91276186993368266130636814) (lf 819750793317302312) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535523156041) (lf 1071946881670430756) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040927409) (lf 8560262118987189125158) (lf 16040927409) (lf 16040927409)) (lf 3375481))) (node (node (node (lf 1122313) (lf 139648446742556) (lf 1122313) (lf 1122313)) (node (lf 9076653869361651925158) (lf 954858784151945262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905638600) (lf 1130537660177088582) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 2056315)) (node (node (lf 5972860937) (lf 12214452278) (lf 5972860937) (lf 5972860937)) (node (lf 12953575607) (lf 792718755695558664) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348688) (lf 8560262102494514708488) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440925)) (node (node (lf 57727649128487) (lf 9371810766343270563868) (lf 57727649128487) (lf 57727649128487)) (node (lf 119311039013063) (lf 1098963530759962638) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040943819) (lf 828753601907441700) (lf 16040943819) (lf 16040943819)) (lf 3211601)) (node (node (lf 8781505959233624260750) (lf 1008916274136809512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438002440724053245970) (lf 1130531060959739942) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896979) (lf 1044949475108126800) (lf 7986896979) (lf 7986896979)) (lf 3408255))) (node (node (node (lf 13691486349) (lf 11677319208) (lf 13691486349) (lf 13691486349)) (node (lf 516123) (lf 7896125297933001785398) (lf 516123) (lf 516123)) (node (lf 2056415) (lf 1130534362850115672) (lf 2056415) (lf 2056415)) (lf 9335178535360133824700)) (node (node (lf 14832345229) (lf 116561655005256) (lf 14832345229) (lf 14832345229)) (node (lf 106115691389105) (lf 1071941932593037320) (lf 106115691389105) (lf 106115691389105)) (node (lf 133056612319460) (lf 6051198666989325418510) (lf 133056612319460) (lf 133056612319460)) (lf 3309863)) (node (node (lf 59926403964965) (lf 7895981169550786134046) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302231115) (lf 1130534358286712852) (lf 5302231115) (lf 5302231115)) (node (lf 16980484325) (lf 936849888569327652) (lf 16980484325) (lf 16980484325)) (lf 3473755)) (node (node (lf 92487031301390908245950482) (lf 6641611587432091074604) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704738771093) (lf 1044931880975925296) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329300533) (lf 7969930297422576746566) (lf 68727329300533) (lf 68727329300533)) (lf 14362001443))) (node (node (node (lf 3422740499) (lf 109962706092076) (lf 3422740499) (lf 3422740499)) (node (lf 1400987) (lf 9371864833728054919240) (lf 1400987) (lf 1400987)) (node (lf 8389369933) (lf 1130538762238869612) (lf 8389369933) (lf 8389369933)) (lf 16980385985)) (node (node (lf 123158188507292) (lf 117661971955796) (lf 123158188507292) (lf 123158188507292)) (node (lf 47834058006599) (lf 138001058463756) (lf 47834058006599) (lf 47834058006599)) (node (lf 1099008067021611172) (lf 7674593210272011567118) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3359031)) (node (node (lf 130304007577741) (lf 7822338308443889827870) (lf 130304007577741) (lf 130304007577741)) (node (lf 990906280989769868) (lf 1130494776941264932) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826438094895) (lf 8560226089090658467876) (lf 69826438094895) (lf 69826438094895)) (lf 3178857)) (node (node (lf 103916265447573) (lf 9297978762848117375020) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215052822) (lf 129754721378412) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8523800691) (lf 123151745089571)))) (node (node (node (node (lf 4630814725) (lf 94568469331996) (lf 4630814725) (lf 4630814725)) (node (lf 135802102669491) (lf 7527136368864564609070) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287332425) (lf 138004682096708) (lf 53332287332425) (lf 53332287332425)) (lf 1144050111280234678)) (node (node (lf 5838921751) (lf 105565196386356) (lf 5838921751) (lf 5838921751)) (node (lf 16980091053) (lf 698134917183275016) (lf 16980091053) (lf 16980091053)) (node (lf 6375989279) (lf 8560081958509419560968) (lf 6375989279) (lf 6375989279)) (lf 3293449)) (node (node (lf 10847144907794660253730) (lf 783712102304301084) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 48933166964745) (lf 792718756098211854) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 6125057705276382412822) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 97318524510375) (lf 963865983540641832) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396644407632502292552) (lf 792724804284579878) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1941737) (lf 1098979475960266800) (lf 1941737) (lf 1941737)) (lf 3506553))) (node (node (node (lf 1006739467) (lf 98966650126366) (lf 1006739467) (lf 1006739467)) (node (lf 9076653868811560468630) (lf 9371900848231422787630) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 1130531063778312272) (lf 778333) (lf 778333)) (lf 1007723)) (node (node (lf 153937533632520) (lf 138550679928886) (lf 153937533632520) (lf 153937533632520)) (node (lf 12819292319) (lf 85221278515208) (lf 12819292319) (lf 12819292319)) (node (lf 15101272273) (lf 6493992581253686394892) (lf 15101272273) (lf 15101272273)) (lf 3408159)) (node (node (lf 57727112224777) (lf 9371864809538799108124) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 1130494775867523092) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 7969741127546529169444) (lf 1941613) (lf 1941613)) (lf 3375445)) (node (node (lf 35737416622121) (lf 954875276826345512) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 1130534359494672422) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 1044953873154637912) (lf 16577880275) (lf 16577880275)) (lf 3539327))) (node (node (node (lf 1171471) (lf 13422362664) (lf 1171471) (lf 1171471)) (node (lf 1564861) (lf 7822338327135587500096) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 1130533264412213352) (lf 1728667) (lf 1728667)) (lf 14093884496544902398014)) (node (node (lf 10551960965571011592206) (lf 139651399532616) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581241) (lf 1107970729612066824) (lf 1581241) (lf 1581241)) (node (lf 7047258181) (lf 6125057700878335901710) (lf 7047258181) (lf 7047258181)) (lf 3359023)) (node (node (lf 59926672416781) (lf 9297942726354516951070) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 792718756635082774) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 936838887815807012) (lf 16980484269) (lf 16980484269)) (lf 3375457)) (node (node (lf 133053122248883) (lf 7822203208151649861676) (lf 133053122248883) (lf 133053122248883)) (node (lf 1098999269653364884) (lf 1071953478740197424) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 134706483601589) (lf 9076861048134287851600) (lf 134706483601589) (lf 134706483601589)) (lf 16912449603))) (node (node (node (lf 29139004465171) (lf 117659287601196) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362575925) (lf 954875276826361932) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 7674485120582419595272) (lf 15101305037) (lf 15101305037)) (lf 3187075)) (node (node (lf 319523) (lf 123159664394326) (lf 319523) (lf 319523)) (node (lf 12027736550504451858498) (lf 1130512367516958732) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274567) (lf 7969930266636251168782) (lf 7047274567) (lf 7047274567)) (lf 3391803)) (node (node (lf 8707709976289488486564) (lf 1134993975838097438) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472298815628) (lf 138001058660388) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 17114718439) (lf 9076734923155465437220) (lf 17114718439) (lf 17114718439)) (lf 3342697)) (node (node (lf 134702322458773) (lf 7527172396562072010796) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 138005085356148) (lf 119311441649815) (lf 119311441649815)) (lf 8523800631) (lf 954858784151855150)))) (node (node (node (node (lf 1630345) (lf 105563585773596) (lf 1630345) (lf 1630345)) (node (lf 101717107859607) (lf 900815588220796974) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288969) (lf 1130517868967493702) (lf 6510288969) (lf 6510288969)) (lf 7986913385)) (node (node (lf 12282224791) (lf 116560312827956) (lf 12282224791) (lf 12282224791)) (node (lf 4362592287) (lf 698139315229851656) (lf 4362592287) (lf 4362592287)) (node (lf 15101321375) (lf 891787497708224520) (lf 15101321375) (lf 15101321375)) (lf 3162383)) (node (node (lf 127005875364007) (lf 7527082315773431414812) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 1130512367651176462) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 7674584207470803320854) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342663)) (node (node (lf 131403384971431) (lf 918834384642424872) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513262256791060552) (lf 91269867536422) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 15906513073) (lf 8560226095687728234544) (lf 15906513073) (lf 15906513073)) (lf 3375485))) (node (node (node (lf 42334217674763) (lf 112160789856286) (lf 42334217674763) (lf 42334217674763)) (node (lf 12886417590) (lf 7822320306140008218676) (lf 12886417590) (lf 12886417590)) (node (lf 778323) (lf 1130534362313244752) (lf 778323) (lf 778323)) (lf 2056427)) (node (node (lf 1286299) (lf 12885540928) (lf 1286299) (lf 1286299)) (node (lf 17114325151) (lf 936833943771676680) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 7969732107153134878732) (lf 843877) (lf 843877)) (lf 3522847)) (node (node (lf 3154468875) (lf 9372080982320913285148) (lf 3154468875) (lf 3154468875)) (node (lf 128107668906121) (lf 137998641954836) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792233005) (lf 7305703376888051138596) (lf 68726792233005) (lf 68726792233005)) (lf 3359063)) (node (node (lf 1369129474381430824) (lf 117653516173352) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 48933972254741) (lf 138001058758704) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566579) (lf 1108019661100728436) (lf 8389566579) (lf 8389566579)) (lf 12214362166))) (node (node (node (lf 1216014782356905994) (lf 14362001448) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 2056381) (lf 954868679756595264) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 1130538761970434152) (lf 1810525) (lf 1810525)) (lf 2089213)) (node (node (lf 14966579351) (lf 123158993305676) (lf 14966579351) (lf 14966579351)) (node (lf 614467) (lf 1130484879725854732) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 7305649321597894688782) (lf 7852564549) (lf 7852564549)) (lf 3211569)) (node (node (lf 90673421238059478307651596) (lf 9297969747952281223198) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928820162629) (lf 1044920335768289302) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 7674737337554715590692) (lf 139104127393965) (lf 139104127393965)) (lf 3514795)) (node (node (lf 11363716799950764785684) (lf 6715425585324827770924) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 65426781003847) (lf 16845832260) (lf 65426781003847) (lf 65426781003847)) (node (lf 134705544077493) (lf 9076897092324469669996) (lf 134705544077493) (lf 134705544077493)) (lf 864776894858919964))) (node (node (node (lf 5704687637) (lf 98967723868206) (lf 5704687637) (lf 5704687637)) (node (lf 4094074925) (lf 9371900864724097204300) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 828752500516749320) (lf 14832803997) (lf 14832803997)) (lf 3293443)) (node (node (lf 29140078370853) (lf 139653010145376) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503794375) (lf 1130531059214909452) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 7674521155976508391444) (lf 7449927719) (lf 7449927719)) (lf 3375425)) (node (node (lf 8707709976289488437388) (lf 783720896249823272) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61028331806735) (lf 1130512369127571492) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773452463) (lf 9076861023945032040484) (lf 140203773452463) (lf 140203773452463)) (lf 3162479)) (node (node (lf 9002839869819446395028) (lf 9298077842039919706156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 108862053597252) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 69826975162455) (lf 1135012667535679552))))) (node (node (node (node (node (lf 1409359877) (lf 112155421147203) (lf 1409359877) (lf 1409359877)) (node (lf 65424633159703) (lf 9298113870836938735660) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 118753161936923) (lf 53332287348821) (lf 53332287348821)) (lf 135805995245751)) (node (node (lf 14228357269) (lf 11677581358) (lf 14228357269) (lf 14228357269)) (node (lf 8389107741) (lf 8265105231896812109908) (lf 8389107741) (lf 8389107741)) (node (lf 6510338127) (lf 747672309497905160) (lf 6510338127) (lf 6510338127)) (lf 3482023)) (node (node (lf 15302230181) (lf 918820090991149084) (lf 15302230181) (lf 15302230181)) (node (lf 48933166964805) (lf 1130537656284774412) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 7674584206371291693076) (lf 16577798375) (lf 16577798375)) (lf 3522881)) (node (node (lf 61026049810447) (lf 94563234840616) (lf 61026049810447) (lf 61026049810447)) (node (lf 100948774286038799349235726) (lf 1130531060825522212) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960177) (lf 1044936279760633894) (lf 16040960177) (lf 16040960177)) (lf 3211639))) (node (node (node (lf 1630359) (lf 117658213859356) (lf 1630359) (lf 1630359)) (node (lf 135802505322663) (lf 7896125293534955274286) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441764553) (lf 1130533262130511942) (lf 119311441764553) (lf 119311441764553)) (lf 206716105818200)) (node (node (lf 1543675913) (lf 105565330604086) (lf 1543675913) (lf 1543675913)) (node (lf 4228243487) (lf 1130493675550572552) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517712) (lf 7969885227341442498568) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522841)) (node (node (lf 22542605918217) (lf 819740899323330588) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852041) (lf 1062934733740933134) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449960523) (lf 7969930271034297679894) (lf 7449960523) (lf 7449960523)) (lf 3359055)) (node (node (lf 8781442908838841073806) (lf 109956397858856) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 1130517866820010022) (lf 1728595) (lf 1728595)) (node (lf 1071986469257216176) (lf 129754720993348) (lf 1071986469257216176) (lf 1071986469257216176)) (lf 3539325))) (node (node (node (lf 81000834017453136196747268) (lf 138549069316126) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1007677) (lf 7527136373262611120182) (lf 1007677) (lf 1007677)) (node (lf 1810587) (lf 1062968269717995608) (lf 1810587) (lf 1810587)) (lf 14020088513050138345532)) (node (node (lf 10537312397) (lf 139650862661696) (lf 10537312397) (lf 10537312397)) (node (lf 1441187619047702576) (lf 1130531058946473992) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925349) (lf 1062950676525318156) (lf 1925349) (lf 1925349)) (lf 3162407)) (node (node (lf 128654538801323) (lf 7527046288075924013086) (lf 128654538801323) (lf 128654538801323)) (node (lf 8560262142083443769480) (lf 1130531059751780372) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726061) (lf 9076590807967389319204) (lf 15906726061) (lf 15906726061)) (lf 3359067)) (node (node (lf 105564995961004) (lf 1144031961552699432) (lf 105564995961004) (lf 105564995961004)) (node (lf 102762974726248130400632852) (lf 936845489918836784) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566549) (lf 1044949469739221060) (lf 8389566549) (lf 8389566549)) (lf 639011))) (node (node (node (lf 1543675923) (lf 98967589650476) (lf 1543675923) (lf 1543675923)) (node (lf 1466539) (lf 918844280381472840) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 1108015258624950299) (lf 6241820749) (lf 6241820749)) (lf 17114603713)) (node (node (lf 15101075613) (lf 15033172046) (lf 15101075613) (lf 15101075613)) (node (lf 97926681079912863791333380) (lf 792718755963994124) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 8781388847497343172622) (lf 16443613413) (lf 16443613413)) (lf 3375413)) (node (node (lf 97318390243469) (lf 864777995108745246) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 1130537656955863062) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 61030076637231) (lf 9002902910864219226148) (lf 61030076637231) (lf 61030076637231)) (lf 3260771)) (node (node (lf 99517816152213) (lf 819749695416352812) (lf 99517816152213) (lf 99517816152213)) (node (lf 103366625961301253300994070) (lf 138003206307928) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 9298262528114529304756) (lf 1134993975838007326)))) (node (node (node (node (lf 2483134469) (lf 117653516173347) (lf 2483134469) (lf 2483134469)) (node (lf 11437512780695877238806) (lf 7896026214343152943150) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510288983) (lf 129752774836292) (lf 6510288983) (lf 6510288983)) (lf 135805189939383)) (node (node (lf 2080563219) (lf 138550143057966) (lf 2080563219) (lf 2080563219)) (node (lf 12685058205) (lf 90170356359204) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 792708305771692040) (lf 8523604055) (lf 8523604055)) (lf 3178761)) (node (node (lf 30239724216359) (lf 7527046286976412385308) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874311) (lf 1130493675953225742) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 1098979474081218580) (lf 16040911047) (lf 16040911047)) (lf 3227973)) (node (node (lf 91277957943850287122169894) (lf 900815587817930792) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53331750412365) (lf 1130534359360454692) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958097) (lf 9076861025044543668262) (lf 1958097) (lf 1958097)) (lf 3408249))) (node (node (node (lf 4899282953) (lf 10603528222) (lf 4899282953) (lf 4899282953)) (node (lf 9076653869361651925142) (lf 963865983540903982) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159866687700) (lf 1130538759688732742) (lf 123159866687700) (lf 123159866687700)) (lf 1024123)) (node (node (lf 153933104447496) (lf 116560447045686) (lf 153933104447496) (lf 153933104447496)) (node (lf 12953575599) (lf 1130500272620437512) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457315920) (lf 9076861008551869251592) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490077)) (node (node (lf 57727112241161) (lf 7822338307344378200092) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 1107970730014720014) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943787) (lf 747687702660694052) (lf 16040943787) (lf 16040943787)) (lf 3244369)) (node (node (lf 1450033) (lf 1135017065582231592) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 1062940781927301158) (lf 14430150867) (lf 14430150867)) (node (lf 16577896691) (lf 1062963873617641552) (lf 16577896691) (lf 16577896691)) (lf 3441023))) (node (node (node (lf 13691617421) (lf 12080021544) (lf 13691617421) (lf 13691617421)) (node (lf 1007679) (lf 9298077847537477845046) (lf 1007679) (lf 1007679)) (node (lf 1826971) (lf 1130537661385048152) (lf 1826971) (lf 1826971)) (lf 2089087)) (node (node (lf 8117414155484147122316) (lf 117661166649416) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581247) (lf 1130534357481406472) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 7674512145478718750734) (lf 1876069) (lf 1876069)) (lf 3326247)) (node (node (lf 59926403964941) (lf 9297933719155262193694) (lf 59926403964941) (lf 59926403964941)) (node (lf 99740291179273090748661770) (lf 1130537656821645332) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676941) (lf 1044936279626416164) (lf 15906676941) (lf 15906676941)) (lf 3490139)) (node (node (lf 12282405043) (lf 6715398563727063498796) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269854716114) (lf 1130531061630828592) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727329169461) (lf 8560262136579375169606) (lf 68727329169461) (lf 68727329169461)) (lf 14362001475))) (node (node (node (lf 1220629) (lf 112161729380396) (lf 1220629) (lf 1220629)) (node (lf 2056363) (lf 954873077803106376) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 1130537662861443182) (lf 6241755165) (lf 6241755165)) (lf 1843393)) (node (node (lf 15033958558) (lf 123159530176596) (lf 15033958558) (lf 15033958558)) (node (lf 98531217821735768226848834) (lf 85221546950668) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892455) (lf 7674638246268285353998) (lf 1892455) (lf 1892455)) (lf 3424567)) (node (node (lf 103915460010125) (lf 9298077834343338311710) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027697804) (lf 792723704772952100) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13503516619794991923246) (lf 8707800041680603316260) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3211625)) (node (node (lf 101716973625493) (lf 7527136367765052981292) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415315) (lf 138004548485228) (lf 135804250415315) (lf 135804250415315)) (lf 7986896983) (lf 783720896249823267)))) (node (node (node (node (lf 1171593) (lf 95667980976156) (lf 1171593) (lf 1171593)) (node (lf 105015777091751) (lf 864786791201767470) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 138005084799044) (lf 6510288981) (lf 6510288981)) (lf 1112522164304265398)) (node (node (lf 30238650327059) (lf 109963242962996) (lf 30238650327059) (lf 30238650327059)) (node (lf 16980091037) (lf 1130480481410842632) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 936849886690279432) (lf 8523603999) (lf 8523603999)) (lf 3326217)) (node (node (lf 10847144912192706764834) (lf 7822203199355556839452) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729259986953) (lf 1130500273023090702) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 6493992586751244533782) (lf 15503777959) (lf 15503777959)) (lf 3211591)) (node (node (lf 105015240155303) (lf 900818886352863272) (lf 105015240155303) (lf 105015240155303)) (node (lf 12396644407632502292552) (lf 1130500274633703462) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 15906709681) (lf 936845484885573680) (lf 15906709681) (lf 15906709681)) (lf 3539321))) (node (node (node (lf 5033287691) (lf 100066161770526) (lf 5033287691) (lf 5033287691)) (node (lf 106115288719541) (lf 9372080992216517935150) (lf 106115288719541) (lf 106115288719541)) (node (lf 761939) (lf 1062963871671484496) (lf 761939) (lf 761939)) (lf 2072827)) (node (node (lf 1269787) (lf 139650191573046) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 137997836648456) (lf 17114325175) (lf 17114325175)) (node (lf 15101272273) (lf 828752500785184780) (lf 15101272273) (lf 15101272273)) (lf 3440927)) (node (node (lf 57727649128457) (lf 1134992876326469660) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668971721) (lf 792718756500865044) (lf 128107668971721) (lf 128107668971721)) (node (lf 68726792478797) (lf 8560036937906308562980) (lf 68726792478797) (lf 68726792478797)) (lf 3391829)) (node (node (lf 35737416605737) (lf 963882476215304232) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327135158341) (lf 1130537658029604902) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 1098997068683182168) (lf 16577880243) (lf 16577880243)) (lf 10469531676))) (node (node (node (lf 43433863536651) (lf 13690830888) (lf 43433863536651) (lf 43433863536651)) (node (lf 1548467) (lf 7896125303430559924288) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 1071984265065775208) (lf 2056395) (lf 2056395)) (lf 14093884496544365527102)) (node (node (lf 10551960982613777399830) (lf 13690847308) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581233) (lf 1130538755527983112) (lf 1581233) (lf 1581233)) (node (lf 7047258149) (lf 6493992582353198022670) (lf 7047258149) (lf 7047258149)) (lf 3457327)) (node (node (lf 59926403915789) (lf 9371729702649489375262) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 101165472858134) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906480301) (lf 972867685371641892) (lf 15906480301) (lf 15906480301)) (lf 3408225)) (node (node (lf 1482805) (lf 7895990184446622285868) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1130534360165761072) (lf 1761367) (lf 1761367)) (node (lf 139104664461525) (lf 9076861052532334362712) (lf 139104664461525) (lf 139104664461525)) (lf 17046683715))) (node (node (node (lf 1946329093) (lf 123156845821996) (lf 1946329093) (lf 1946329093)) (node (lf 4362575917) (lf 1135019264605536332) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 7674512142180183867400) (lf 15101304989) (lf 15101304989)) (lf 3195139)) (node (node (lf 352291) (lf 138552827412566) (lf 352291) (lf 352291)) (node (lf 12027736550504854511682) (lf 936833944040112140) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047274535) (lf 8560226076996030562318) (lf 7047274535) (lf 7047274535)) (lf 3506491)) (node (node (lf 8707655931444491223180) (lf 1144001175227056158) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523139655) (lf 90170355908644) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 8560262117887677497380) (lf 16040911023) (lf 16040911023)) (lf 3195245)) (node (node (lf 6936804533563976614036) (lf 7822320301741961707564) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 135252279517302) (lf 135804116066455) (lf 135804116066455)) (lf 7986667575) (lf 918833285130903604)))) (node (node (node (node (lf 1237135) (lf 109961632350236) (lf 1237135) (lf 1237135)) (node (lf 135802102669479) (lf 7822320302841473335342) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288969) (lf 1130522267014070342) (lf 6510288969) (lf 6510288969)) (lf 7986913369)) (node (node (lf 14429708439) (lf 117659824472116) (lf 14429708439) (lf 14429708439)) (node (lf 8523358271) (lf 1130484879457419272) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 936823494653018120) (lf 17114587351) (lf 17114587351)) (lf 3211535)) (node (node (lf 15503581351) (lf 9297969746852769595420) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745221) (lf 936833944174329870) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257865) (lf 8560027923010472411158) (lf 15638257865) (lf 15638257865)) (lf 3244363)) (node (node (lf 131403384971407) (lf 100060793061416) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709085556937) (lf 137999849914406) (lf 123709085556937) (lf 123709085556937)) (node (lf 1908945) (lf 8781587024572645507120) (lf 1908945) (lf 1908945)) (lf 3391869))) (node (node (node (lf 42334217805837) (lf 10603839518) (lf 42334217805837) (lf 42334217805837)) (node (lf 12886417588) (lf 7896125296833490157620) (lf 12886417588) (lf 12886417588)) (node (lf 104576584825608356753915930) (lf 1130537660848177232) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2072701)) (node (node (lf 1302683) (lf 116561118134336) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 1130517864806744072) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 8560027917512914272268) (lf 876647) (lf 876647)) (lf 3178789)) (node (node (lf 7181033515) (lf 774706000279437342) (lf 7181033515) (lf 7181033515)) (node (lf 1044953874766045382) (lf 1130512368053829652) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 13429788191944845590604) (lf 7674638258362913259556) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3408215)) (node (node (lf 106114751783085) (lf 139646433083432) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327403610133) (lf 96767425675312) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679221) (lf 936857579513495620) (lf 7852679221) (lf 7852679221)) (lf 12885450816))) (node (node (node (lf 1216014783430647818) (lf 15033172008) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 1564851) (lf 1135012667535769664) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 1071986464089030764) (lf 6510321749) (lf 6510321749)) (lf 17114833121)) (node (node (lf 8191210140077751713934) (lf 138552156323916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 680003) (lf 738675560435449868) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 7674584203072756809742) (lf 6778560549) (lf 6778560549)) (lf 3244337)) (node (node (lf 97318390292645) (lf 7379517371482252951582) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 1130531059885998102) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298226494919463764140) (lf 7969885242734605287460) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3539297)) (node (node (lf 11363716799950764670996) (lf 7527082324569524437036) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 65426781003799) (lf 138001998348358) (lf 65426781003799) (lf 65426781003799)) (lf 1135041812513980628) (lf 963856087936163868))) (node (node (node (lf 29139004465157) (lf 100067235512366) (lf 29139004465157) (lf 29139004465157)) (node (lf 4094074909) (lf 9298122895628379537484) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 738665110243147784) (lf 16980353229) (lf 16980353229)) (lf 3326211)) (node (node (lf 88255274378863047984037892) (lf 139654889193596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503909063) (lf 1062934733606715404) (lf 15503909063) (lf 15503909063)) (node (lf 7986798663) (lf 6125057704176870785044) (lf 7986798663) (lf 7986798663)) (lf 3408193)) (node (node (lf 1433647) (lf 810742494416699432) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 936838892849070116) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144045712696983726) (lf 828759099599880230) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3211631)) (node (node (lf 9002857884217955877012) (lf 9371864818334892130348) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 138001997414468) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 69826975031351) (lf 1144019866924638272))))))
set_option maxRecDepth 524288 in
private def p27691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3407a82d1047a080c76881188d8f006c699801719be34fc0c080191a3a140c07a82db040235ac1ed82f50e2e1c6c3cd87530e1a1b3408c8203047635540548d0703e635cc20083bb09ba00441718cbb06aa3ab2350c2d5047903266b68c811a9a03246998d5d0a061a843638d3f003e337c168823d0406140c07a8ed102321b3c37d871d1dee3b92768c18b1dc91b1e00f8cdf02561e2c76886c69da735c42928d6e8f1703d40958ed28d43320468e8ecd019235746998ee90062140c16d86970d2a1bec3a9871d0d9a0bd404a8ed6842b03d41018215046e04640bf81c683db16bc30840c99902009468e80c91dc1078e1c28ef31ded03260108cdf004a34746a6850b1aba3b340538d071d7a078c6b982db1702080c10f8d7504be16a438b878b0f36193c3868ed5010e022c06580c9046e12e433885950c99078e16d8b8116fe08ec11e812303c607b4157817f04e606746b883851dee1c5c38c879b0f121c343508ed500be021c01a80c719753b561138ed49def13ec1c282f29deb0f342194ef380be278438c41bd822a06f436dc6db0d8d089e1e682271aa93bc6110823c82c30b440b080c701d208fc11e82b503da078c1394eef8a4a150210ac215043605aa75cceb90e35089e26e8d728447088c11382729ddb00c40568ea71a9a341c06381f301093bae3cd876309851e2e27f82db04be0f8c38d86010ea61e2a774c12b1dcf168469f4ee58b1a35c20b0c0c702c2012a771c0c7010d3b860558d6a9dbf060c2b74edd85b2002c1744edb828a09ca741ce830e193b6600584009daf03d428181169dab0ed41748d549da7060408a4ed18f321a3c767c0311d9b002c6aa4ecb8e363ae408a4ec985b613fc1ec82f49d8f080c11e4ec5814e341a761c4b9085d05ae0b5816104e53b0625c84309d7f38a438b4ebd879a3aee0f9808a9d731d4c3664eb788960daa71fc2b51c7d3ad6735876c9d67060c08a440185b213741dd82e887ff0ffc22484009d630ebc1fe4eaf877a0ba2756c0c70099095e10382569d570b440744ea98c4635340f98d729d4f00240028cba84bf13fc1f182f484671d4c34a42318462097c1194ea589c6148a751c0350005095e07a82569d431b2c4f0c7890d41095e27b811684030cf401941fd8402095c0fe430187e60c022f4c27b04ea09dc4f045e38bd213242f146d38f0a1b4a74fc2b304553a7637d877481ff03cc007815701fd3a6e2d78e969d33020c0fd46198c7218dc33846158c2a132c30c4e51855e394237cc2530e121be2377c7930ddd3a5e28686590c2508a6309861104520fea74ac0bd00993a4e1d885b89d23140c179c2db05e53a3e16d82f49d1b073c1394e8b84b609b40b94e898a221332743c7070d1d3a1674288a30b8e2272742c5c90b9623c2360c0310d823a0e3cd86908dbf1e2436f4e818a3a045473fc7070ed91b6e3cc86da9cfb39ac3954e7b85b60bcc01887150f321a3a73cc141034539de1bd88ca9ceb171c5a74e7387861e8c39cc7930e7116d6266863b0b6a116a738c2530dfa1eac379479f85360b0a341c79f0d061d5c25547918f46189c342c6850f2139be13d86429cdb0b6417342ef85b60bba735c7990e2939a607980fe8c8718bc3214e678c5e0a0432145b18c7616c2732c2d909aa0c6c17345b18b62116a72ace550955398e23c836c9cc302ec151809101ad397e05d82a700b203626d9c29b1b6539762eb85d10999396e31885f30ca53966142853d0c8d395e2568e55858e394e3ad875d0e0939460a081bf0351393e1f48e4d9c461ada33cc4eb03e2042233bc0030cf219da296c52d06a5392e25686571c931ea43aa4e478f261a92721c4b707ea390a722c4d701fd390e19684309c83074c139422d839e08b26d9c27b058d36b66d58dad0c4236ca71fc4b901dd196e31c865a9c7b0ebc22d477d8f321df271dcb2b1652116a388c7530e2138e63cd86c09c6f036c0324e358b5e185a362c1d704711a0634086c4832b065c0ca82729c67387c17446b39c661aca35cc56103511a1e34386b88c8318bc3204e338f561d52718c47907a138be71284ac9c5b1c3c34dc7890d351c9e3d587268ef31e243bc4e2b8b5e177a714c79b0e19389e3bc87890e1d1cf63d5873c8e531aac3ab46878d0e1ca2368c7a10da138966f787568e871d743a14e238d0a1d02378c7430eba1bc2361c7110ea61b0a710c28b1c1d387e386879b0edd38762e482810c891bae37587930f45386e0a081a49c330b2c3d24e17807214d47074e158a1a184a709c7a90f39382e13f8e0a9c2308d413381ac9c1f05040bc4e0d8c6e0a542ae864c8ec318bc3b04e0b8c5e11c42e486449c1337dc1624e078dfe1aae3d086aa9c0b37dc16149f984f609dc4fc4e038dfe1ba63d086e89c0310241d483c69bff01bc2dd83d29bfb073c6fdc141051a09ca6fcc0b908e2030a6fbcdef0dfd37d6465805910751a36346873d07d137ce0e5820c8ec311c432247078f321b1a345c68b0e0d19d633a876109851b5e3c286d68dab1eac36a4df1875e0f4a6f7c7a10f3d37b637e8deb8f561aca6f4c7b30d771d7435d47a98f561ea26f3c03902f1379614681748d5f0b1c344c7a90f561bf2165c6890d5d0b2616582410591378e05c846504f2030a6f0c0bb09160a7406b44b186a20daa257c4b1086a12ba6efc2990591) (ReplayFast.packedGroup 6 0x1c6e3a9871a8d471d4c35147258f0a1c9237bc7a10ded1b8e3d086e28e471e8439147218f561c82376c7ab0dd91bd63c086f48cf71e0433d434f8f120d3a397c7890e5d0eb63cd83ac8d331e6c34c46738f3219ca261c76b09851d263b484c28e8f1d9c26147338eca130a21fc751087d1cc63a6843e8e431d1c21f471f8e9e10fa37bc749087d0eb639883ac8deb1ccc1d6434f8e3e0d3a372c721069d094e37b82528dc71bd412941cd8dca073233dc6e30399000e33d80028ce719cc001467d8cfa000a33fc67f00051d86281837b05e5136e31d8e9281ff136c07f470d892a397a2dcc63b0b71033e05e80ce8a6718f429940df817e037a326c6370c991b3e14387608d4b11fc70646958d3a1c2a1fbc3f70a26088471a417d876a3aea0bbc17704b205f2064c0c9003a1a522c3c43f04a63b2c3a742f580261c32173c0c7010908560968e80819335bc0648d5d0eea34743528d07015235ac6a682f51a7e0b4411e823f039e3b1410a8e3f0469085610a8cdf002e1a5210dcebf05e508565bf8b811a3a1a946838d4d05ea34fc168823f047a073c10d8ec51a6603d46aa80131d4e019c0648d5d09ea0b6c17386fb0cfe1b3c751821519750b9e6ae82db0e3a1c4c77b82e71ae232042c346a59d2e34fc3c986a51ad51e4e0648ea91d5e3532352ce971a7e1a546a6840500de00b416880b50d4a1e4c3808759095e0b2425c88c29d2f357406482f50eeb0c246aa42f59a3a03247628d331d2e3574064812d09ea0b6c3ba86fb0d9e3b5c04a82f50e361d4c3b98eb49bfb0acc6fe4ecb8eba1bda762c01b0d293ad606484f51d693b0e37d86ce9d7b196430a4eb5825a1472757c2d3047d35be00c86948b0f161c6b74ea781923a5e26a8d5499032e045bf835506c6320465d47158a1a1c523bac0c909ea1dd428e4e8181ea060c7404d739cfe1472640c16b009d267e75a851c8e6f19dc38b46958192320439b812f1a6600946408d1d1dc203246408737025e34cc68e899f1a0e353434a8d3f1d7a35cc1688ed3043e08f26bac21f0a2a048a6b6c08f00b9267e0538c808e6f32040648197064635521f8c75705d31e8439b419785d20fc40cb8d6b1dda3202386c2d909aa3aba174c3f107ae065c6b58c810192357416d84f505ea1c5c3cd870d0192355426a800b08360ba2325ce0705810fc66a681971ad6320406486210c4635d46b985af07e234cc27b80ab1a3a088471a8e970a2635c46ae8eb3003e337a1fac2db1ad90fc628a821f1c69087606382d701e1065e0648c81043a065c1f98d7507ea34746a6861d1ae600a469982570d921e6c38680a71a0e0f340f985e30112192c0638d551ade32ec75382d909aa0d8c173421d832e087477d422785b20ba210ec21d1a6632040538d07019213dc1138ec2843b00a40cb411781ea045a0cbcd5d1a9a032427a82db1d9e0f5c17a871b0ea61b3434a8d3f032e0b4c10e8d3301ea045425c80ef01b6337c0c585911ae1065e6408d4d01921a5469f8d1d032e35d430e8d7305a608fc0f98ec4832f34746408d5d1a9a032427a82db1d9e0f5c17a871b0ea61dcc36686951a7e0fc40cb8d3301ea045c10180a71a0e0b4411c81f31ae6250e269851c832f34746ae86951a7e2dfc10f8515024600840cb819b19be037c6b88385133e02444a1421d843a08f2759c0f51dee062c76547158cb2184234acc810d2a3acc1eb87151aba3bb606480ab1a3a0fdc77e471581920cac09b82db09ea0bd438a87990d1e188c7768d729d67320434a8eb301563bea77ec6211ae93ace0648c810d2a101428d8347019204dc1958413135535b61ed82f48e9703d475946959ada35ac6408d4d0d2a0fcc1fa8d751a3a029c77e8d068d2b35ac34a83031d811d061f2843f0e821e4c3a54efd819218746b98ee783e63b3616a823e8d2b35b464080291a66032409b8ecd0062032427b86950ea61b340118ee69df313dc3c54ef189aa3ba6278851c9adb35b46b54ee78f16337a772c2d51de13b4e30e8d749adb0324640851b068635b2767c0c90a360d0c7604e9d8ee638ce3a986950061089e06483b5044e355428e82d9001638ca6b6cec11d9a03246ae84f505b60c5c1eb82f50e2a1e6434781370061140634b8e9d0a390c0674e869681933b3c064801d190103267738d6d1dd23b3c77d80c91dce081c77c8d74819335b4767850901920c0c75285231ae6355426784e105b20c846b78d6b0602140469f43019dce03d46b68ecf0a120324181858d1ae20c0427e85251aea045c2d487638d9e130c37d876a8a033b3c0118cdf019235b46aa83211ad60c0c284852305b2133c7528d731dce03d477281811aea044c28085a90d921e6c3b18ed29df7009c68e4ef99dc23b966b68ecf0a123b940644ee79d9e00a4699477f8a4a15bc261877f0f361d8a772c3030601392e2448e4a9dab030415f80e89da7130c2c485951da51dde3cd87769d9f35740648ecf1ad60c1c6aa469d8f321a72767cd6d04023b3a768c15509b20d8c7774ecf990203241858d548db71b6c0dc46f382fe06e20dec0f503791b1e3d586f304a503266b680c90046337c00e8c81004e34740148d331dc23b9c198850902563b3c34a87530d9a1e2c28083011ae903266b68d5d05b6353406480190036005c68e8d3319be140c36382011ad60f6c17a871b0ea6)) (q (ReplayFast.packedGroup 6 0x7466e850319ae0c0c0b58ce319b605b43b384210b0233941ae84d9073a1cb43958e291cd60b8c2048e8e82db3a4438c872f07320d742ca8ce482d70c0c096816d02d61d9a0b6c78904061a8466c416b8c42188c0b5406180660c0c064817d06f6018410d8d35067a34dc69784f509aa0bcc38b87191c521cbc0b6839b073212941aa842f1d5a0e5a10dc0c900c205f41bd80191d2634520b6cc81073101860be8033060603243b0871d1d86140c10d81810232080c1bd871913c205b403080910d42346210dc17d0086032401980191a2e086c19e8d4107b608761bd88e4843700cc181817d01921d8438e8ec30e322784281837b05d6010c10d818100c204640b680910ed5086e0218033060605f406487611a861c6439787171c520dec10e8d411a76396426a8d3107360d542528ead085e086c680421d8066337c0be41bd894a03ba0b6c16d00c105f665c804300660c0c064801d02fa0cf46af8d53037a35742c08d6306ba1364210839d0e5a38a420d82e2808b136401a801102aa01147168e6c837b00cc19e821d1abd05f669e81810606358465d8e110f3206f438382bf0eda14743c984d319d2359c6a58621047e08f46b481f304423414054876a82db03443ad8118808700cc18180c90086335400e8cdd02fa338419e8ce319b60bc41af816d19610bc617885910ecd05f6019801d19ba140c5878b0d0606032466c8cdb003233441ed8e8f0e2e38a40548ccd02c205f465842f189aa34c4748416d86aa0d74027816d19c905ae72f8cea808700cc18180c902d60cf419a82f1006605ac19a833d0606032434a8d5f1aae0dec3b087170e3238a434c89e10e5e010c65e8e5b19663aa46844cb39c52004c73684d90b2e35e234ac033066a032410e858d1ab9087620988e482d700cc18180c90d2a0dec0b58d3709ea0bcc38b87191c521a644f0872f19be34d469784d5008632cc25c821d085e0e5e67f821b876a004c113416b81920dec01983030ec21c5c38c8e290d3227843978d1b02d635dc6ac8043197e0e5c6bd816d009e012c1aa80c71a16004c68182e482d70c0c06487610e3a3b0c28182eb04360b4411e823f0406073c08c817f0316071c19f8cc10b2205aa698c7190e5e1c5c71482e31a070e541da84a5085d05ae5c68b8f1c7e05aa660c2d10ec21c747618503047a080c08c818b0e321cbc4f087170d320dec68180431981340e2c88d5a84370c0c3b087171c520dec10d8d4909aa34c473282e300260ed47718d029a630d541ae8d51009d346e0198cdf85d63a0234ac695197300746984695819200cc75a80190d2a35841998d768d2b33a434a8eb906662dec5be8d1b1a960b447638d651a0a058465c8cdf011e3a826b2c4f705b203d4033801319be32e474b8e650e161c1c339805702311a5667483031d720ccc5bd8b7d1a36352c6b28d0502c21a5465c4d6580ce004c66f8cb91d2e35947324eb9803a357a75ac033080a3ace00e833e998316446604eaf86ba39926b2cd65073133a66ab83331aa505f6008835f08020b940be8ce885e32dac5b68d311a6a34bc1bd80191a2a0f6c17887170e321a644f0872f008632cc0548d2d02c233fa754c0c7010e012c1da816d05c613646bc4ea7856e09ca1cbc35d09b20b8c73683b500263b8c6854043806a00441af805d00860e5c06880c11d4712940754ea1806a1dd4008835f0e161c3c34e869b00b601140bf8149038d1a5634a808f19bd3a5e1aa835d009e05b46b14cdf85b203d466f4695806a1a543ba4e9387b623926a8c16d1aa13a06202833e9cff1db43c94d699ad21da46a34b7f96fe1e6273ec0c70111397e3c08ce89cb70d541ae804f02da35e266fc0350022337a65bce7d0731086e6a78cb70436352272ccd431a76086c65a477580221dd2722c4dd044d257e04a809312bd1dae68d837b0ed538d626a82149c3b060408a40038006017a708c4f70a063582706c1810ec9347e283852285ef024c17b476b9a2a346c68f8d17025a1daa6b8c50703d935be6a78d2d025a34e266fccdf0ee9000e4f080029ad70f44228836c843700443ba84f504353596397870e8e6f1cdc1794d5d86fa0dec6b24d5590b20e4442f4d4d8946037a69fcb7b16fa116a699c2b31c2134761af8e6c9a0f39b425e82f299cf01c433b4cdf8ce61c2a34ac69500b932ee6b08d31025a34f2640ccb306be34ba5c0ce1f0f252dfe73f87928f571bf416247a18f261354009876f1c52089a3cdc4f505e51e660c084f702291e4e26a851c8f133a443c2ceb91dad1e062d787148eeb0d7c732476b8a0606043aec75d1d211da63b0850303021d723b3c37b06f2339a3b2c05f1d4204523aec71d1d8604523adc203014908a628a8228842b13dc10a475389f63aca12fc2db04bd1d460798e448e9f18bc72c474d891e396a061c0b90185034e05d80d281b302ec06c46498c5e1922080c0f30201031605c80c485c70b6417142e585b20b9206bc0bb01ad035605d80d4823303d408c411381ea044a08ac0f50229195631886548ca718c432947098c5e3872322c62f0c890bc616d82f085ef0b6c17b46478c5e191a32bc6310cad0bd618f82f48d7b1c2435e46b18e121ac2353c7090d4d1c7e3ae871e8e771d743ad46fb8eba1cea0e6c6fb039919fe37d867e8d2f1bec34b46e58ea61b9233ec7530cf9) (ReplayFast.packedGroup 6 0x45c0c48057059a374202bc00700621a3c735869105b639ec747838300ae19dc033806b00d2083437883e883431e24657831719b237420b7c789195e001c0918d8f19f605840b78d7d024e337c6e885030342368c70e86cd046600c4188858b1ba906862c6816082df05840b7819d8b1a368a0b7c4e502c214143c48caf000e048c6c78cfb0256337c6e885030f16148c36683031c6505962d981d482bf135c007412382be368c0b081230b123762091c789195e04dc0b0851118da31a46dc8165024600a40d0819d1ba2084c6be816f04e6078410bc1d5099204220b2cdb90f1232bc09b811b02c9065637f82c482df1e2465782131afa05bc0ca8cca842713d418b8ce082cb084c10b8789195e00a46e8831709ea05946be8ce18012135c280416598da31a40b28195199605bc685419589ea1e2465783171a3a34da0b2c105020e07ac263814704e5057e0b085110f1232bc6368c6903360654091858d1bb204d46dc8d7d042e084c0b2827302be01820cac161032a16346ec41958f1232bc6a48195062e33820cac789195e34dc66581951afa0024018419598da31a40ca4d4982c21e246578cfb0d1e39ac0148dd1062e13d4179837b0b26375269bc005006134c60f7808a9a5f07d46684731800a13c4280c501006105863988dd90f1232bc0b083231b95346e1aa8e6c82c3346c3c48caf1bb61cc46ec84f102c200c468ec2330ee61e4c6e54d1b8f12346c6574d0b82c609ca66ac1ef010906560ca8db8997b1354392499f89e20de44cf442d896e10b23aec4df0eb91cc63c48caf1a16374465e8dcb1bb61e246578cd50b42368c0b0800b00621a3c383874b0042363a392c2271cda119c1d483670e4a1cc268dc00b1b95342e0118cd48e9713f43a54d09818e012a66ac5a11b46376c3c48caf19f633543838e6b1a12363c6858ce099ab36e468d8789195e16846d181611bb61a3c35f803119aa332c01a8d1d1a26337c0538dd11a5213ec1c280251c1a363a68eccd519960c0c3c48caf1b960c741908dd51bae12dc21983cd1bba13740078d191af9335668d8cd51ba2337c6898d191afa372c66a8dd119be344c26f810103ae0b9a68dc789195e00240038d7d1a2634662728d1583de0422685ccd51ded342627e878a9a0f137c7364ceb89fa00146754d0589be3472681c7071cd604541fa817f1c6e34a2299c3510a6533fe0e7822e99d7062c0188ce99d0e0452672c0ad1bad338e28483310a45337e3c48caf19b3029c166c0271a5105866ed8789195e058466582cd19b23764097831719c2363a66cccd91afa13941818789195e337c6d1812b1b1e142c2914cd98f1232bc09a8127026237646c78da319b233860148dd099bf1e2465785a31b960c746ea4cd98f1232bc18885a31ba90b363c48caf000a33646ec82cd1afa03cc0938d8f0042009467d8d29006a372c16c80291ba20e1477b87170e3219dc4f08d6c859b1e2465784e50212041c1468cdb1a5200946c7812b1b72368c0af8cdb1a5231b463481e104e60b3410cc2190479336e3c48caf014e36e40f78d1299b31e246578005025e04d46c78db91afa00a401280211ba234a467d80a7006a3bdc689871703de1a64082808502920304020416582ca07ac0824b7f82be09ca0b0c789195e2dfc6be81270262363c6d18db9004a34a43c48caf18da31a405381611a2533563c48caf197b0c2c6e54cb9812222b25bfc789195e36e45bf8d8f025e04ac6d18dd902ce33025bfc789195e31b4634819516fe368a0cac16f02ce041c08284c5098e07840ca8123028e085c1394b7f826e37642728025021234a40f780a71a2505be0f5816e8f1332f40198cd916fe1e242818cb88f1332f43c482011bb11e2665e87891b46335400d80171b1e33ec3cc87070eda336c66ec30f0a39336e65d8dd499b31e246d1833d1bb204b465c499f933e0bca66bce6d1c3e1472007c00f02a239a266ac4d51b9533462758108999b0a347074cc189ca041a65fc3bd044d32f600c8cbc82df05bc0824cbd96fe005c6eb82eb07fe00cc69483db19f61e246d18303197a376427a8e8f0e3a3b0c00d8d8f025a387265ecd2907b633ec19d821d1ba91e263c48cb899770ce40194cb98036363a587c167020d1e263c48b0f1bad32ce16881c6990338e43b7851c8f132e0400b8cfb0f12344c019833306720cf46e58dd11baa376400987610e2e38a471c8e650eea0d546658c81009d32c60808d7c990305240b38d7d02521d425c0c30300651e265bf801b1b1e00cc5878dd71b960cf46ec83391baa005c67d84f506060dec17987171c521dd46658db90f1204a46be816703de04123c4c7530f112c3e58780191a512c3e5878b7f803a3742587c01b1b1e140c6dc803306060fd438e8ec305a2005c67d8ec70232062c3c4c5911bb51dae00a84d70a3a1dbc7148e390ebb39b473483550292013a350c35f10ad1a5627b8b7e86eb13dc097811486df0dbc22183748813140c0c183790eb90e765c0877487370ad4117439780220d7c10d42f189561bdc3ab421b87321cb43958e291cd6341a0becef7030a3bca0b6c145099905ae7358e7e8087006c02140618a5e051a021c06119aa00cc021801d19ba140c66b830302d6338419e8ce319b604b43c9876d0e0e39ac08b8e8f00320254668416b80c2335406480330086))) (q (q (ReplayFast.packedGroup 6 0x2a742c281bb02f22b2436e81550fde0102366cec7079a0ed455a8ad100221374366870f0dbe06ee2c281bb02aa2b22366cab5044e3bec7544699843a2b0402a8aad04da098c55481a303021b32020c699001a19dc038804102aa161456446cd817a02fc07584b707a72af41dfc37b110d087620282eb089e11541df8aa9004a2a841fd83db07a6087455e43d3877e2aa40128aa107b61014227845505d60fec54a8aad04da096c05f83d3030a2b342c28179159205544a6805914010f4e1df8aa9004a2a84202844f08aa0bac1fd83d302361b341ed8a95155a09b412d80bf02f22b240aa89eb012225323c0c1511b722a92366c26d00aa098c2c281a887a7009455083db080a113c22a82eb07f6222a1dfc40500aa2ab41368263088e1154086818103461b345b5812d158a2ac42728d1902122a740f88ad107a60efc44446cd955a140c54a80351c3a3834366837b070a1c6c55e8acd19aa3a3c76483d715aa162c56286230f022b4266ac3131d512b6e05e80071dfa335456d46c3817a02fc78a4189802a137c36181889beb37d44414f1585aa03a2361c6c31cd93c4e187831b17f93c461bc83969e1f1164227844708aa2bcc0a88d3e9e1b2c8c0c08baa9e1713d4187839c872f0c141cb4f09814e2d72743c0311d0e1d2a783c0bd19a93c161858c0a97432b8c5d98ba102fa2c42781c00500162bba780c0bd017e03aa77fc4fb1cf53bf6004800515bd3bee55c830915693bce7798abd06362ad2779c3230652300a776cef11dee2c62770cbfd04262dda769cadf04262bca0bec035070a05f2767c58315993b3625d80ea9d9704d45dd8d1516dd3b1e05e80869d8b12e416a80ec9d7f3a846234ebb9d4230da75cc3d7085d3ad60998ea98b162b12750c0bd017e12dc0754e9f89a204dc18b84f50a013a5e7418030808b0d8c022477b8ef61c447364ddb8916376a749ce93030a06045d94e9388b2113c22384551622060c71d4e819d0e00c273fc29d05892dae5b5812502622aa25b5cb6b02562a92640c13319021d4206ac09301a9397e01f80c48a9f15142a784cc9cb7139c1e74e5988c638243234e4588ca332a71fc3a1069138161d0855308fe0ebc2138e05079e12c472e4e3787fe100c1d7843286cf11841b34e338a9a150c2664e2d8ba617642664e1189120d6c72484aa94cb12142448a6486b70a941ad4e058a3e0be419f4ddd88a2112c1fe4ddb81b21ace35984aa8a5b14b422d4ce184ee06cc6ed41ab8046100a0d3c1ab04c2069a3a7c46119c21d3a6edc13b02b9340e32a871f1a05376634486549baf17242e58a729bab03ec0ac4d6d88c61c223d1cd6d0f45374615584970cad372e13e80fd03bd36e6274810699f701bc67d46d98c4e1c7c32a46b980aa1ae20c8c1910d761b626d1c25103b5363e0e581da9afb117c20b84a686b712241ad46498a7a11b43244d7b88da1d3a6bcc24903b90d9e1a683669adb1ce41e34d6982363a7a33ec67d0e91359e2a885470999359614f8d1d891e34726b1c29f0ca935863d387889abf0a042e786449abb0b341f44d5b839e07ea6acce050c89355e24b83769aa70b0c6fb86469aa30d341b246eb85021bac3224d4b8dde1ada6a4c7a90cad1e5e34587969a5337bc3224d1d8be61952689c28708e214d43234d0b875e0fea681c5cb0c4d33ee2dd81fa99cb043c1054389869a0e22670c7a50e76129a343c6870711337e20684ae99b737a406c4cd98ada195a665c07901851bae37581dc99631eb4657cdef0e1131b60ff8c6b84ce05d2634c4690b8e1912633c49306ed1e262e386ce8e87189c38fc6850f5d1bc615781a88d8b0bb41f645b38bfe19522c3c09504190dde152835b8bea1952168c10d03490b363a187b284a702342f5822e8313137c007416f8a0604520afc6c1001d01ae00486c102bd015e02b802300d5058626b851c80d70b446e88161059a015c0108d8f0a0605bc3c48caf031235f4004806b18ce31ac73d80310d221a3c7148e390e0e39ac73481011dae0454747827d03960a8409d848d04a6084c6ec83371baa372c1bb8e6d044e0d6c1d4871e8773140c0048e7b00621a443478e291c721c1c7358e6d044e39a40808ed7022a3a3c1a683a9077209f40e582a1027612342c342d19bae374402b80211b1e140c0b78789195e06246be800900d600c4681868e82c306246be84d71bb216240b042cd82de01ac42a41a1878239120cec3c10f41062602b801f1a5236e466d8ecc80d7015c0108d8f02c21e24657812f025606746ec405780d636e40b78789195e33ec6e5800b00621a3c38381231b1e062470e81171b46080c0d08dd909aa015c168823880af36e40b78789195e372c00580310d2238e402b81d703de32c20d0c1231b1e1e24657816f1b96002c018868f0e0e062408b82031b721a4471c80571a3235f411d84df03ae04020c4cdb902de1e246578dcb001600c43488e3900ae048c6c784bd09ee376468c8d7d0202075c11d8789195e372c005816f19f600c40918d8f09ee3764347870702c2080c0898181033905be3c48caf1b960c8c6ec831d1baa162c0b0406b80ae048c6c78789195e049c0978d7d1b7234646ec40579a261e24657805719c901a6362810080af1e2465780a719f605bc6ec8789195e001c0918d8f025e0684018868f0e0e0dd407a84f7080a) (ReplayFast.packedGroup 6 0x130402144b7817a02fc16b80e887730ee410084b689832eec0928b98896f1b0c5ab8b3901522f921dcc6c3065f2fa4361832f00362eec0968b98865f1b0c02e8b730252006c5cc412386d23a52089c3c11459025e05e80bf1d5501760b48db8801f003c02e8c3702262b241978c250676314c27a8339188e0c0c04b870b1cd60fd400c8b60812f003c02e8c3702262b2419c8c47181e025c5c484df002a0c0c05e8227197e0ed40438b48822702f405f8113188e03ac02e84b7186d044e091800f0226309460780971712137c1818a93016e168c1dc84c08b47025c5c48127098300945d74113801e01742d18c36812f025c62981131a322fb2089c00f012e314c02e8c37066e311c19d81131591025e02e8c37001e13045648339188e025c33c8bec810b02f40fa80848983003c02e8c37098230942d1c32d188e009c09144c1801e00b428d82eb0d3e0d12089c0ad1691025e3118c62801f303c2608bd1012e006c0128ac916c2003c09b813118a6044c5c4400f812e006c564800b00422c9c0148c25001e017461b80310d1e39ac77b8c5f0b4613d42c58c528b47025c0148c2500422c9c007801b1592002c018868f1cd63bdc62f82330ee6017461b858b0f26314a04bc4c1001e025c564800b0d42017461b8bd1175e2b2461285a31d7d1a862608bd1175e003c136826300462c9c0d181811105168e095850301562d8400f8b271d021e2a04bcbaf09822f44007805d186e09b4227826308aa005c00e80191d422c9c0d18c2516c2311c1fd818107b62882007c05d186e1a8456483230616002c1908c53184a311c3518b8909be168c0148baf1712049c0138b6100462c9c136825b17a205d40c086c115fe00d400780970d7d1b0605e804a8d47139467146a1803a30941838c470d3f017475d469786160bca2c6c21f1d79130605e80bf1d562fb21f1c0bd017e3b120f1c4df002a1b04734411397da34640538b4880bb017457f838b088e11641b58e9480bb0174593811300422eba089c113159204340f1805d164e0f8c3f78bed1a322d2400f80a716c10f8e1c58459088e00e41b886a1181d078e5c48c0f02262b24002805d164e0c74682871300421a5c5d781270061044e02e8017164d017602e8ac902260dec00e8c2482270e2c22c844700720dc4607835f11ad01761c58459088e00e41b8826d04b602f4089805d02f200a43518c2480bb01745f6412381562d8202ec0350226130400289150b1a317c014837d00aa309418881e31dee05fc38c8d7513c2048c02e83e3004a2d821f1c44f08aa02341f1808f0806203c33b458d80aa113c22a80bf0fe6066c01280291aea2d842018c2502460dec12f83e30e3a25cc407808f0cfd130602a87170982317c3f9819b004a00a46ba8b61184a097c09144c18e2e00a461283111ded044e0028035175e03d42608b610eca1fbc095812717da2f445c48d191692044c03389150cee1a7c2c6805f06fa317a48ac2d9181d1d963b287f3863a303a3b2c035175e1d9462f84c116c2001469b86910d1e38a404b818117a216346298775181d13065d784c10fe6245469b47f386221fca48ac68f1cd61d843f9c02718491d960c584fd06fa1d92260cbaf01ea001401a805504da02f413187ef0256049c5f68bd1171234645a484c10226017c34f858d035a24543f98ce68227062c08944c186fa044e2c68c5e812f03d434e8707022a044c02d84c1012e19ca351c37b0d4527ae24b80d88fdf2ebc0978c528f031344097851c8e6f2d8c0558c4a8e0711c414386468dc31c3436ecded05891b6e5e6831717851b4e591830f16351b3619484d7026a1cc2365c6d30e051a8e4118871007e235a34cc699172a04dc5d54699825604bc5e643d3817e20bc22c826d089e098c2238455035221644268059162a2c7c71d8e9306f200a458d421d892e355c6f48e60808b3b4c57d4041955a010454c8021008a096c136821d02f20f4c5648a9502aa008c55c8aa9003e2a8405f893f19822a9407f86bf0e0e024476b43d399822daa10ec595008906ee0c186db0e9501160208a99152a01140bf81ba808b2a645568ac500422aa409680231572140c0228114837702fc0324041952a2ab40208ab900522aa40c0821d158a04b43cc80458d961b7c0228ac9037606e210ecaad00822ae4014802704c6015413681a3155206045588aa1152a096c1e981bb09c208740b98ce31a322b040548a9c843b330410e43d3955a010455c802915520604131805504da068c54a825b02f22b246608155043b2dac4be404582aa06e2020caad008206145668a9504da096c05f804502e62a940a8821d1d6a0bde49f8059130d087654a8aad154a054412d826d02e62af41bd8870808b1a645568041030a2b340128aa105b62a5401a821d158a13d417b8a9d00ce00340228abd06f60c3c3e38736808b2ab40208185159a0bac0228a9485ef3c1c558421d84da096c660858102f1010610e8ac11d420102022cab50b0a162c5648ac51df601120ddc1490f01010634c80410236009455080bf157a0dec65c883e80830f4c10e8ac1096e1a640128aa1152a00d405e80bf01da0afc020805f13c21c640dd8acd09f60bdc4a941bb952a00d402f86a30dc206ec5564041843a2b0425b80bf017a03b415f82eb05b62a5401a8aad04da096c1c28acd0d9a)) (q (ReplayFast.packedGroup 6 0x10d414f85f31aba1952091c1a5004206a208ac28d18d607e205bc27b18d1021623880c480a70af46a6404184220924107400f9ae60452002c00f04da098c0028053016e2ab456081231532010455e816b156a0c640be8aa90346060417b808514390bde1be85811599021600280b7010a2ae4131812304da05f40d18aad15322aa40c080bf004e0bec5508953012628ba042c0b7000a010455e81231532014c042837b15822af418682eb0682269a0b5c0b7000a010455e81231532014c5608085158a0c9417b8ab906f613d4179816b15690bde0298005016e2b040208abd158a0c945568123153202140148aa90d2a2ad20cbc4d5063e0852020c0b7000a065c0204123800a02dc020800f0246001405b80231572014c560802115522ab4042800f157a0c342048ece816f014c042844f08aa007400d801700320fec131826d034602fc426882f10ba024c5aa8b5303022c2a029c053003a014c75080b705ee09b413180bf0036005c0d1836918362c6c7898df486d3021417b80b71d420da400d8017089e1164007844708aa0e0c58f8b11061e10242c18e3a87070bdc05b8ea104c6006c1368017034602fc6fa8309061e300a1b4c01717862f1c58a830f1ced02de75080b7184200145628bcd010a09b41318c330036005c1b486d303463c341df43698036005c5d5876916450bde18180b7000a003c0be82f7155a2b1455483690b0a2ad471a8acc86d30bdc05b834285ef0ce4042800f002e0f4a0bec01b00a700140078053008102de2ca800e80d7005426f8e6880a702f40258557009900160078595000901161bc8efe805701f403d8818800b00b4002802b008a065c7794045805600140078c0b063a048c619402b8056001400780bd008a02dc5c240459816137c0058085017a00c40f18691029238a468d805280570014007804500d600ac0028085001e05f40118123178e2e9458f8e811df1065e091800e82fb00a4015415f89aa025e27b851c80d701ac0158005010a003c014815f06aa00c4348868f1c521c1c04b8e65173a3be40118b1882bf3a54002406b800a003c022c00b001208045bb402b800a021400780bd0056002c0af402b805a021400780bd008a0134091804b005605240b8871300d6065a015c355013200aa022c085008a1a440184045807202140078459017a113c22384551c5238e40be8e6506aa014c0a481710ea2011469f417d810a003c05e815f9dc202de0b8804a808b135416c8085016e13d40188e7b0d1e08cc73587731d1e01143198635151e03cc33a409786aa0da45e38e65177d01ae340875080b73a747784045891a13d426a8cdd1cda0d34392402b86d2300a002c085077200ac0108097098201145718005006208cc3b985a2808b02140158021012e0ee426080451e0613dc04280310d1e08cc383877306ea016c0c18793177d016e00f873707c62fc2022cbcd15f62eac62b80051d0d00ae1dc8045005630845e1809715e62c6c61482f7030a003c27480851a6e1a4c36f805b037100ae02283b9010a01ac18b84f50056057c00280311cf61a3c1198e6b0ee60e0c0be8eed165105f60128b0b04be2cbc27a800f09d202142b0852902fa3a242cb8cdc87070094007837b070a05f45ad858516c505f627a8e8f07ae097c0be8383187631042c68be08707003c2c28c1282fb13d4042879282bf13d418b8085016e2a3456c815f0d221a3c7148e6b05e63a3c1bf838306f63c0c65e8aee82bf12dc575402b862e0214007802b000a2b9c56c8ae30ea61da4581858515ed00ae016802b09ea0c5c04280bf00621a3c3838e6b1d1e0f5c0af817d1621057e18b84f5010a00c43478e6b1d1e0f5c383802d005602fc0af8b9502fb1d6c76b415f89ea021418b8e7b06f6003c3cc8ba10b0a2e9204cc4d51cd901ae0078bcd16462bec035817d0b06315a02dc149020d01161dc808504da098c05f8e8b1dfa130401886910d1e38e4735869905b601140bf81a30236009402d8bcd170a2bec5918b5d01e6057c0a880350cee12f449f80991d1d016e16d80851dfa00c4347869d1cd613d4747869f161a2b7c5a8803500b6026404d87e90ce51a7e04282128d3330845e18f0f0ea22dea260c06b18420bde1918bfc808b3bf474583b9010a02fc2608699008a01ac7878b1b05ee25f2035c3171e09011604283b91dfa130422c844f088e1154018868f1cd62134022869f1a7d011677e86991d1602fc022806b02a20bdc591469f961a3bdc5c646998db62f0c58a8bcd17aa13c41c28e7a898313042c2800e8983021426043d38b060f4a2d1cbab17663bc45ce459789a616bc59644b7806234dc56d43b9877212dc5e644c1812e0f4a25bcae700462c540148b95010a12dc675809717a912de1918bbe8773098c011826d0052068c04280971d26213204bc583001d021600780970b2a021425b84e9065e04240f78699004a0ee409b8f0916890ee62ca80850d3200941dc44b7896e2f3409a8b6e896f04dc0988b84810b16540428041155a2b14100813315490ee62ca8b55179a04d45b784e91d96029c59b432f97d204dc5dd4097801e165c0078097010a01745588be9026a2dca100c4e902e2041a042c0190d860cbc1dc84b70036080401980bd010e1b0c223845506760cd41e780850b02113c1368263034a11541fd80bf00ca) (ReplayFast.packedGroup 6 0x9ec7044d739af6211a672c2a119c935a60d8885295b7118c230845f14f516be0fd85af17762b6a6b0c73b095d34de69b8865036e21326afc4210c51353613b827b10f1352e24283e49a6f06cc0da884a9a4306c44354d1b853e1abc68e4225817e089406f4d0d874e100a683c3af0b192ca61518b289a0b13ac2f0422584e6089467dc5b703a9026e151809a8e3f1c7c3144aa185262a82675c4a11d61312e1598c4a99cf09d40ee4ce3857e03ba670c27b0c8d337628985b499b701f47004b298d6e1bbc5944cd9827609f43714cd58aae1cda594c1cb16512e861558ba11a39332e36886e303b2056a65fc29504e532f623c83d4956b104c55a4c47837e0abc1458c468c870aac3214bf1853e2fc235ccdeb0f521ae2375c5cf08d201f43754cb984ea318a64bcb6f0d1d31ae62b86fc98c70a7c1624c3b8dfa2dee3d48d1c96230adc58846b18a12133233fc2b516f5067e0cf806080ff1ac461d407580ea01fc33f4c5f8236068a62bcdeb13d5314e09a8d92989737ac3d4825304ce1ae2623c141186e1eb435a86b898830e841b746b18d621e9c7054c3b88e21a3a61bc28708e21aac6f78c368d730aac35c4c37810a385c323409b813612441068d4b01ad30ce27185e0985333440ba4799826604c464d457b8af61e62612c5f50e85057613b815c977f021c5df4c21818e2efa60dc4970556035a23dc2910bb611ec32649eb855627aa1b9c47906e611441ea4b278b4a0dba321c2c51bda2c9a0a6c14d0c85304e14c8ddf0bea124c6ec4c0f8ac201540d34c0b884e0ebc7184c03813a35a25fec025034d2fc657d865697db0a3c0418bbe97d33744155849719b52f9609a8c8c97c318f476d4bd1875e109c23c83ce96ab1ea45aa8631054602ec6f587a913d6081402a8bd10d8d2f563d48dd097a304e40d44bcd804a068a102c2a5092e12dc10280d6951b18ec5464bc788f238f2543c41b150d2f0e2de86748b0f17dc2c342cd859a0f92372c277058d043608686e4977f2eec08381f684a7125c1558deb0f52094a5ddc1f709d607ea5d9c6c7039b07342614731839e1cc25d7c28518d12eae54a8272974b11fc2a9864c97431ecc35d8210973b02845a84b99857e03c25cac29f058d0446088867c971b04ec0ac4b898942037a5c2cdf70d9d2dfe1ae8634968b01ec5a24b7b8942028406f4b778a26184a5b9c453088a0f425b7ce070589098e248826296c711ac5b14b6b88d609e45b1c07b01852d8600b801b03452d7613381e902e92d6e0978d9296af04dc0958d8696ab15846e84af7850e37e2558c2ab092e2bdc6e8432f865e2ac25a9cd21192e029c6864b2f85562cba5a8c1cf0455245600c891496370a1c58d42cb80720b2a575c28708e22baa37ac47d0de92d262838612968b0a1c6fc86b11ac12ce61548d1c85970b2c0424b2f8282068c70d80550ac22cbc4f54b3782060452597cde91ba115f615d857c965b0ae46fd46d38aa21b4a594c09104191fa623e87e8964f125c7304b2388da0d843234b1f85320b1258dcdf90d9e01bc54c4b19812a17fc0204b1584f61912588c60d0cb52c3637e82c88afb15f42bd8aa49617155c0bb4ae799c209dc3688ae696070aec2be81a50a2a1fba57fc49319b12bee3a987b495ef37a406b4253896e094c06b4af3853e382235ccdd10d7227aa577c3631b492bae3238e190109050e31e814304e52a860248aa095cf1bfc1634ae388e20a1c0618e190d9d2b7e2de8eea8a5b0a342a8810302f5033606680490a592b6e2ef81fa95b3389c2a04ad5892a3982069cded01a52b4623c836a959b0a7436e8210959316ec562c28f1d3103666f680d895830a3413381e702e52af604180f0957300940108052956b02540584aad821e35fa554c10703f12a966fd81d109991c6623c8719079d064638682a703210e0e00d8382954312040674a9d840207fa54cc5bb03fd1e2e305878a952b0d440a34a938dfe37bc05b4a8f8532382405b4a8d83a209ca517c4c9098a185a500c273028613324f0c10302ed267e36e8e60927f0a340f08b7e922b005c029480f9d660d223f9c1e104e51fbe25182bd0cb51fa604180ce8f3315f4266478b8c0a13323c0c41301651d960a185328eb70a6470447538d160b1239bc293009205e2398c2b504e51c963d3868b05911c66228836a8deb0a340418049019d1b962b0818e8db7099c0bd45c18b823baa1cdc1cf07351b4e14681c102061b0e0a081748ae715cc2bb84cc8d830ca439846a38c62392a350c4f70f011a7e13d8e588d330c3c4cf469589ea33721cec31b07391a4e18d869486cf0e3c1b340d589220352347c27f1995084e09a82128cf7004c65f467785be1bd21d6c2df0759073607c81cc8ce703e433d434f85ba0d3a324c2dd0dc9130614184c0896f125c25b43d3854a0f4a042c287010918d600a8d068c6711a46af45b386423b620d0c0130341168e14286488b2f04b43cc458d855637ac3d48497096e035c2f5808d07f916166d18158898311bc72f44bd88ca09fc21084ab0e52391225bc2ab0ca910fe14384710d5637bc0618cfb0d9d0f8e234807b050e030a1e9c48f0b650efe247829f0be6376416443b9891212aa1c1c017034d0da60488de085ef121423284aa84c7393c06b42118922024c06b420f8956392432a417d869a119c21f416b886e)))) (q (q (q (ReplayFast.packedGroup 6 0x1d8e31e826f08ae18ec138844d04ca111431c826b05b2263426a83231eae1a9c66e84cd09de143c0138023003a0bfc5518235035a2a6c5558ad7159e081c0c580f5141e283450981190ac617e43b14f57931a0c6c18f83231eae3d6600e8abe9eaf13ac27484d505b2008c0138029003a2a8c5558ac315962b4c54d84f71e762b3c292818b1eae3d2c56b4f5781ea16a410384c31d8604624c6cf53131a3d5600e8ac69ea71394358498d86420c741378265186a31147a58c5d1c862d7c7a98029175a081c79d8c590b4a2f3c0d2812b0306263279dc5931e753d4e7a5826504d600a411a461b8c7618e4289861a9b23002c75746a78c7a18ec6c845c18eee170429f43179c3e3cfa0bec31709ea39ac1798e8f091a0f5c7a8862d15222fe40be825f0d4e02c27a8c63b0c723d327a7c4f50f253d3628a86109e933d245d48d05176e3d2c30e8bb89e9718ec31c8f429e9318f422b8271089a11143108bb919ba13ac3118bb696ef18ec31c8b769e8f0c240d04f459a0a2b4a7a1c51307e618427a0cc170c46302279fc4d506463b7274ec623183d250e27b8bc11a0a2f644a1800b1d39341631d86371a090c0628e83011e0530be31d8637185e18746168d0583e2341279ec2d50c311da65d68bcf0c7a09bc132863903462c942bf87690a1e308a79dc63d04de099431c850f0046068c2bf4f398c7618e4308861307ae080c3c2c7851da11ac631e863b0d613cde0b3804e9e6b18f422b8271089a111460c8cdd17fd3cce25c86189e632ea40568b349e5f0d8c73645b3988a38a42d9461b87e6186a796c31706462ffa5a4c63b0c722d22793cf2718120c6c6184f2b97361d2c5f94f29879a177a793c31f064a3012792cf25061e0c6c5ff4f25983a0c246024f238c7a18e4287857e9e4318845f34f1f898a18420afcb9b02be2f7278ecc611de2304278dc4f509ee2e8a77bc62117f1165e2cb8b13042a2caa2cbce6b0e0e165c5da8ef717453c666118c0d06162b1a78bc4d509a6305a0eac1e703a93c5618282f2801f13dc0074753853e118c3a94e57853a122c72b457d8c7215f2786c00b09b2089a784c2031dad3c0e09580309da3140c747477b86c600443bd8ed09d7719543d686ab15ed110e2288443079d0a8e04882a30d653ad623b80ce9be311cc2128df098d731ac164475384f60ee4320c7530ebd0f0e3c88b1486af105c2e3846d0c5e0ea42428d7d0eaa1d5c1748def07861914320824506ae1c8272fcebb1d6a154c2328f09103a3c344168e5f08be209475d847b103209d47818f049e271cec787c421095d35866b082c49e1b197475d4f098cd63aea6b0cd610e093c1e15f8df49e0b12bc7298c629e07119422f88251d763ad420e840d103e38144134e5f9d763ad42a9846508be209475d8eb5086a11ec40c88230722207c70288270cba19ac416881d0be609d42a4ce5f18c514ce2a485328ab315642eb864c9dff0aac68e4efd84ea0b12343c0590d0d3bce242840d09551e8e31985cf0f453916154820e8d2704b43494aff85522bfa136c27f1c89096e13680050a6a096c0bc475d802a1d722c2c27d0b09086e182821a9a070a7c6814c8584f23bca641cc8319091a7e14c869e966f138c59b4d49891235242554c6d9b9e31b4656cca1063632b277dc2850c893be614180c493c713044f14ef396de0312776cc91024e36021f1c6ab07c53b86244848b1091146601285189c3338646bd4211853a084276dc267087d379e21f808504ce379a76ccd7b10d5364628b84cc993332646c84ed3852219326a4cd490ea93b3e2448d629d9706dc43d4ec989120a7c72b4ec79ca60b22644c12502623222762c4830c993afe0978b969d7b0a7c3514ea19d422ef275dc46308ca20aa3f4c28f0fd13ad623284611041136e0e884da9d530c8c6e24731817e1cc2753c55508f53a86559813717d52d6e21f875696af2d5c5ad4e9984f203126e7ce991b920c2c6e74e99862e0c8c6e04e9388c2117c52a4e179c2e20ba5cac27b17293a2e274855e9d0f106445f4db588c2117c46c4d8d9b1a21526b9cd731061326664c81371b693a0670888aa9cf7138c27281f89ad335a445d4e7788c6117c5314e5f8d12358a72cc29f1ab12a2620c840f1511393e71286448df71bec3824e4b90f622440d988c6925f1194230845f125d2d761468b5c9b0711847084d35852238b4326420f8912083a4cec9bb1c222672642cd411b06049c6494b5796ae34d40968c849a6b2d5c64d4c8b902621845a2885a990734d46458125190534d6098812b1a6938f605e86710c32120c22d4e278bba07e270ec46308ca11844994e17906206dc41c44db8baa136a706c46308c2237a500c28d140124ee231846508be24ea577caef1b5d380605b8a2498db37346e9831719511fce1468c6c8d67122c35980d681b30a7406c41eb83d61fca6fcc639039e3a9a696cdf91a5a04a409a8c849a5b31f40978d2c9bf3353c6c38127193536361c988569aef35dc6c68129026a322a6c6cc83025e34d26bbcd77195a049c6c64b5b9afe2d6c6464b0d9bd62c326fac4a501e1376600f802116a135a644281b310dd34de231846112dd260e69b89829a43118c2308a58940f0ea45034983910234846b489829b73132c26285de9b0b043c6c24d5984f635626d2c833107206d44174da3816e) (ReplayFast.packedGroup 6 0x30d42168583187910b63b182150747006c5d3423382120e8c11943f589ca1d8c31e863b16022c3c5e984cd0a1614145d8840918c10f8628284cc876f1d8c54b8b01001616040228b0487470d7c1ae8d3104bf2bb41008bee846704240be836d136a34c40be836d0c6e26e42e381091a5e2fd20f8c379136504260be836d168207c41198109136a18dc4dc8d051ce908ce222845307aa341459d41f186ba0d7c5a5820115b904260be836d168207c431d86370bbe097413581fb021107c612e84450c6e09ac22984e909d62eec5a58b4f07aa0d744da89b90b9e26620bec17d080a119c0f8817d080a3d040be840508a611141e781f10466167c175876304be0edc4d483451a62188c27a8b4f05ea1c2c73583a2876f0eec1de8d31169d097e0be825f07762fd212fc17d080a114c22283cf0466167c175876313520d1400c840505d6113422983fb13820f6c5ac41f1846605f4202859f05d61d8c226844508a630340f883cf18b60eec4d4834500320fec5af83db138107c62cf817d080a18ec31b84eb1a5e2dcc2f381f117d508ce2cf83b7181a05f420282eb04660d143b184450c6e114c23383cf18b6375c1dd861f147a2fac62e81ef04be2d1a1dbc23302fa1014175863b089a18e422986230c42119c5698c73025e08a45db423b959604dc5e9423382fa1014233817d080a167c2228453079e08cc5f58d31168e00640548b5e846705f42028453088a0f3c3b184f51e2e08cc60b823b07470fd400c8b6684771d8c38b8e290cf62d3c6988bf48467188c0bec23b17ce08cc19c83a3085a08ec2cf876309a613d42d285990b1e3a8428e876f0eda38a43838bdd177a2acc5f78f471e56002c7868e6d076e05f2119c6390c6e1d8c16d838b04660e8c21684f5096a133c11d859f07c22f72267c4d30fd626bc4d889ad08c6122425387550eae1ea46f786550ca6090432385250a3a2b7c3b7442d8b3e08ec5f543a38476167c5f583a309aa134450943a3847610b43b78e29099e2fd411d83a317b905be73587070c7a18ec31c89b1099a14542868b9f182a3a442b6816e874734bc27587630c7618dc2ef83b5044e3cfc00983a2899f313c233c4eb170110b627a823b0ec62fd428e8d2f09d613d411d82330ec618ec31b8bf917ba2cec00985df076a089c3858e6b085a3d441eb8e8e885b13d43b182650c7209ac5cd8e8f025e0f5c5598615003208aa11dc23b096a3cf212fcc0d09ba087c5d6850301ea0b6c22286370c72114c03783c103420f5438587071cd6097c7688e910a1a0f5c62c8615040604642b6856717862a2a10fc63b0c72145410f8612874732ec54f425f8c7618e4308861307ae087c7688bac847708cc2cf82eb188a314427a8d05189e30246228763074608ec12f8b43085a2b0a11dc63b089a18e4229823b04522ea2216c763088a18dc2298d2f03de04141e78c4f07ba04bc09b8ba9179607046ba43dd935e26a42e7899684bf30243b1844508a6097a1d1cc09188a1d8c2228453068a097e33c801b079e313c5d48d31168608ee1e087a1025a18b2119c59f07ba08cc7b28c44846710b41ee859f1a0a0ce4119898d158d08ce1ee8f691a0a13fc2cf876304663454267823b0d2e1dbc7148a911db908ee68a84e9099e07bc005876318aa08ec5af825f0e2e38a476e8e6d076a0d8c04480c715f908ee6828c5b03de04140128ec1175a1c2c11f823b0e0e07141018bcf02563b5a119c3dd085a3da468283a309fe167c3b1844508a60f541198c5b168e06843858e6b1d723a3a119c00b1a0a13fc3b184d50d2e1dbc3b687731c5239ac119825f00621d8c097846703422d9c0128bb688cf04bc5988025166910b61ee859f08ce3d9c68284ff0ec61fb400c8eeb09aa3dac1da861d15a61a5c3b68e6b08591a5e3b1851d026e1a5a216c4ff1d1e0f5c2164f6b9dd61fb400c8d050ec611142298f6b1a2a0f544664f6b89aa1d8c27480250c3a2b4c6328bb71dba387c3504eeb8b3e1fb400c8d0509fe0b6c3b1844508a6316c56384dd0b523b043858eeb119a0f5468a84e9004a31545d680f50cea14942c78c589dd70ed41e08d31168d3b0626e876303423b745a38a91876a34c23f6c44d0bd6114c17584031d811a5e30e85a517b118b62d28bca88cf167c6228f6507bb167c1ee8f2118890f761ee859f17d50f767b4859f07ba0f8626a87630b4a163c5de8ea117e6085400d8b9a87bb135427f838b05b61d8c31686390f261dbc3b68e291cd6097c5488b5900322acc0058e8f0d2e3cfc04c83e107ba119c1a687210eaa12a47b585f90b32163c25a8bef17e61fb42928eea9ed726c41d189c89ed3167c7b3cf5718193d9633c861d189d3d8e565859d155d2e0631d86371a5e2e027b0cc6f1a5e2d327afc183131d3cb630f8ad697032dcc2ef476397023cb43b1859f1ebe0c441858c049ebf2afc1828ab68ec72e043b18f2d15762ffc18e859f18390db622b844506da08041b54f2d9e5a2e043b18f189e5b1d8c5c083099e5a2aec1848ab69ebb308c60683051869283e5078f5d183e0c146184f5d86320c1c60e4a0f97fe30141868c088ec71d8c00e8a0e9eb709bc12e8105021213a40bc47638ec63d4c606876306563d0e31d863918123d5c7a18c189eaf18745ee8d05182d2a8e30e8c6e942716646084a0f8ec62ada4c6c61d15a5)) (q (ReplayFast.packedGroup 6 0x2ed2119c63b026e04ac62c8bb50a16359a117c01302fa042402e836d0ec613641ae822f159e002c736870b1cd608cc2d08bd702562fcc5da8d19004a2d340538b6484672b3c175863918b20d0c27a812f14da3a3c5f98bb50be6087c638422f82120d7426c8535002605f41b6876308ae11342228453045e31642d380171c76067438b8e29096a3cdc582422f8ec618f431d84e502de0dec00b8b2a802705f41b68109046618f431d8637045e13a42af8d6702120de4100817d06da05a4171805d00260d7c574812d15da2b9433c8515160e1874584401382120de410082e309aa1d8c0098e6d1c520b4a171c39715f9004e27482010026004456e8d1515d90b4e1bc84fb0ec61c5c179422f82fa0db4084823306f21d8c31b86390b4e08bc2628b0f05a63154580835f0eea1c3c3978395020e12940e2867085a7042426c835d05de041c38b81490eee3bba117c37909f604240be836d05d60b6c3b1863d0c7618dc31c822f09b20d742928a7914ce201453b833f099a101427582d305de1c5c3bb8e290a820b8c0a485c1009e2c1a177c37909f63c52169c52506ba13641bc84fb05b612d4385870f1cd61df433a872f05de15bc2fc83950552118c107422f86f204240be836d05d61d8c62a822f09d631941698b0106be1dd4533870b068639ac748831780362ec2169c16705a632cc5f742d38386188c30c84b9189108ce31e863b09ca13341bc850b09ca1d8c31e826f0c76099428f816f06ba0d7c2ca8bb116022c3c5e981a503062872084c109181a08cc2ca8c10846705f460282d3182a0de41698c1509f61d8c11987830e360bca169c109181a139431e863b07c108ce0848c0d09ca05f4602836d0ec618f431d816f06c22bc45878bc1045e13bc282850b182a2e7c2928ede845f18f431d84cc82df159c533410980ba04245e0816f17b907c61b0839882d318f431b84e902d2157a0b7c6791e820b4c7994109826e04b455b801b173d01760be836d021205bc59e805d1d5a2bc20cec37b0f350176084817d180a0db40ce8bc100ba30441b0859103e230520cec039021205bc59e81af1eb607bc5ee416f82fa0424602816f1822160c60a837910b105be037817d021230141b687630c7a18ec31b86390a6a067460684f509a214743b6822f135e269429e8361130a2bc40b385a7062e05bc7448c1904662e7a18bc763088a18dc22984eb02060f541ee8c16845f04240ce876302fa0bac1a1822f098a0c5c60c801b1e722e7a18bc109033a3d9a117c19d021230341178f57183108ce735870705b603d476b8ed10bf617fc33a89cb0a6e26ea117c109033a3034268817d180a18f431d84cd0a1a1a6460a419d821205f43b184e50b9e301431e863b099a141460a8379134d04260be836d0ec618f431d822f033a1394216819d09ca04240be87630466097e6828be2846701bc31e863b088a114c1ea8c3f0ace13fa0cec22f0212004c037817d06da1d8c2228453046613ac1ea825f09ea0c5c0ce8c3e862f3abc70f8f4e84bf30d462d835d078226d2119c22f09b20424009817d0ec618ec31b825f09ea14743d0876f076a0f047148eaf0465097e11784d90212004c0be836d05d61d8c31e863b186a0d744d28e6d06861c3c3bc810702923bbc62c85911d12005c3b4422f821205f43b1863b0c6e08bc61c84e90b2a30d427a87a1076a0f04119c5df187d08be1178467021201bc1178b7302fa0bac3b182330a360cfc4d483bd0782313a119c10900de08bc5b9817d06da0bac3b18317076e0f044d4833f067a0fd2117c10902fa0db43b1822f0466097c18b83b7078226a419e83f518a90cf631e863b040213a42b38afc862f01bc12e844500720d7c06789b500f6241a12fc4f5073a04241178233076e0f0442d42338c7618dc27585de845f0424037817d06da1d8c222845307aa08bc1198427084a26944d6838f134d08ce3b186390466097c18b89ab085627141c789bc862f18e42f989b1085627241c789be84bf26ec2f989b6846713ac3b1863d0c6e08cc100855f02d2097c62e8b090b023c44638425f8c7618e46b88f510c222f3c5d6850d08123162119c63918aa35c402b422f876a13d43d0410982fa0db43b184450c72114c0848d2f04660ed41e78317045e00441af89a513760b94213870b136e1c1c2f9833d1e16097a19ec63d0c7613942b3425f8c7231747a886151e122eb2117c317021234bc229844504660f3c1da817d06da1d8c31d8639045e0cf412f853506ba26944dd82e3084e38a44db876f0be63d3c57e8c5d1e6e1c542d3425f9a5e08bc19e863d0c72097c68a81ef098a13a40828b0118aa05240b38bd30d2a1dc436f869918c21bcc2bf43b798ca0804583433d89aa137462d422f876a34bc17584cf045e0edc316820109ba3192117cd1909ca1d8c22682650c7209ac229833d003226c468f8403002e08bc4d580df1336257c2ff8b688c5b1d8c1db82011596002c74b8edc899f13943b1863d0c7610b61ae842c862f04240be8317186a34645f1442d8ace269218bc10902fa08cc1b683b5062e30e427a8d2f187e13743b1851d0ede38a425a84ce862f1d8c2168abf062e3d3a2e7c63d0c76159e28f84cc89ff18dc4d484d38b8e26ba119c233021234c40be8be2899f3ab457c44b580223cba216cd2f187e137402e8bc90b2a) (ReplayFast.packedGroup 6 0x4c3b18595184e13641ae8e6d0e1e1de466081491dde1624615405180260e2c1b680010ec618f431d805109ca3d4c5ff8abb0b2a309c1ae8589185605bc00b81f080a3000402e8abb184608ec04c8af500020424613801700a22c7204cc09904750146009800117fe1d8c3ba870f0e5e01442c88c2a8477004c0008bff18462f1400d8ba30d26005c58e41f186fa2c72084c00117fe004c1c5836d040205a457a8bc500362e8c78d81f080bb004c1c5836d00ba042400e8acb156e08042748169045e2a5c3538aaf09e207c4555422f80260e2c1b6863d0c76080427481690d4e1334277850f160a2f5c5da81f1825a0e720dcc63d0c76304460a84e90343143c266410980ba004c1c5836d0ec618f4137863b04ca11142298c55181a2b1c10084e902d22bf435384cd179e0d7c5d6850f18b206940c18a1b06660be46228a2717d6102c68283cf1449017600e805d0c7a18ec5638acf0a1e13342758ad30c3a188c56b8f4b158501760098525003a2b1c55b84d109e20d7402e8aaf01322a5c3ba870b0e1e1de429f823b156e0b6407a8675156616f47a2409980260e2c1b68f3680bb004c2b08535071606bc2d3405186fa07c2009c0010026014402e80991eaa308a04ccf5315760cec2c5822f185501760288013000201742cf8c2280bb01742d2801280bb3d4c0288beb0026014404c8f53179e017462c8c0d0ec609bc1328d050052316c5d681a503061d2c4c786c9065a16ca04ccf53179e04ac0148bac80bb163c00940518026014402e858f18290176028801300ba000404c810917bd026604c8109803a163c56740999a0a000455d8c2d19763a7202ec0510026000402e858f18550176028801300ba13443b180991a0a0424637863700522ed409786a10c461dbc6268e29065a134c786400f825e003a084c63d0c72143c2bf859302fe00a408481371d7d04263b1800f1e910266028801302122fca028c0130372097c5de80130372097c0d0825700ba2acc1388e2900ba13443b1825d04d62f7400584b50132014457642718ec61dbc35080291735097e0d082570b4a1d8c5578029172e04bc4a141a184ae017426880010ec62ffc5e28abb17be0684714876f0d422e8c10f8c2e83431d8c25a8af502ce19e40828c2d03de068459f405186aa059c0288c210209095e000801d045e0ce460f8bdf000219e43118c2c845f15843b1826f04ca006c00b8ba3163a06b40c588828373004c117801d002608bc278805d09a21d8c0dc8ab7026e14743b6870704ae00a45cf425783060dd20dcc013045e017426881b90ec6085411d41b98ec618dc31c800b026e3bc43b787711c521b7c0dc423b80522aaa0dcc1b9013108ce4d385610ada00a40d2898e83732184431853d10b215b40dc422f80ba158426880010ec62ffc3bd8af5045e3bc43b7876d1c5208cc55d8f0d17be0ed43b18679185a068459f81ef1cf908ce02e84d10ec6005c00d8596845f000409681371746006c55d405d800201742cc8c2684373a0c781405d8ec618f431d8f5300ba303462a820109d2167457e86a7099a2f3c0088bad09de143c62c81831eaa05f60958ce91e0501762c7805c821300a479d405d8b4a01740148109172e04bc00e8f62821304b409b801d1555017602e8108822706845a581ef17dd04260008c1109d2017e7ab8f3480bb1d8c31e845704e21134222805d1e3a3bc427486a719ba057c6388d051545017602e859917a501763b687070ede38a43b1863d08ae09c4226844500ba318410084e9160a1a9c66e8011176a31c412b8b651c86313417a84011ec101763b68707005216645d8801d03060dd45654013800230747a98c3504be004a023c63d0c6e3a2a009cc3f0c3a188c6218f4b186100060be836d00ba000402f8c3500262be479b8112802705f41b6805d0212000402f8c3504be011c0098c3909ea0b6c3b1821b020a07bc5f1421b89aa12d43888363187e111431b845316820f541e089fb101229ec29c85bd0e91011e0b4811280270524084817d0002017c61a84d50ec630e40238c3d0a4a004c000817d00be30d410d805c808f00040be805d00be30d40238af90437059c089cbc9026e04b41d18abe808f00040be8c390292042402f8c3509aa01743b1863d04de097422682650c7200e40088363096a05e4387819b0d362e9c0978abf17c6005c5908035008e030400c80df1d55017e2ca84e50002042402e817d0ec618f4137863b04ca11142298c390b1230f427d8525099a141c2858c43174e017c57c8cc102ce2f240d2818302562afc5f180170cf234645908c3f16820f541c2811280bf03d426c82db096a1c2c73586750bde3b42009caf906c62b6425a400180261624084800106ba0d7c02f8c5504022bf202fc0130b06017c084800106ba01745e9823b025a0c5a0cec0570c3a319202fc5910025000600985830026042402e87630b22067462a8bcf00022c940108bad0256005c563400189b20dec1cc821b0e5a1cac00087771cd61a7478a805f097e06c42a0419d8026164402e8763046608bc1bd8cb7033908be1178b17026e006c54d423380ba00841198b97026e005c555423380ba04bc0968017155d066e0cd85110afd08be5928b17025a2c4a009c05d02fa0db431e8637002608bc63084e90abe05a45eb8233159e165462c812d0036))) (q (q (ReplayFast.packedGroup 6 0x2f4c5e0837906ba299a022c0130a1616842c482650036167c0148025089a037c2ca8ea5043e011c1378265035218e450783d9008a088417681311e5a2b4a176ca0f08a611141e7800108ae113469f80c9085a1d9c5374221928226c44c7857f134d011650780011862307c5c18ac3181200540988044802708842c4859f0a12115c2228453008e165475283cf06d616840098bcb17922f4c5e08bd906ba0c641dd8a68802700741378265034a000412e817500260f6417684fb18620c7456144fb86420c6455f42ed89f6164c0a982ed1ebe2ec22c9c453088a0f3c0008b6d085a060c50f44fb88a611141e7898513ee0bb421643d9800209bc12e8175171e13ec5678c4d187a16cc1938984802700045cf8c11156e2de460a815300250886023822085db04940988aaa844308842c981b188a611341fc800104de097413285890b2a167c2d081a502ea0bb40d88ba717522ee45da830d06f20f6453842ed88a611341fc8bcb00a22f245eb830d06f229c20d8c59d036216cc0c1898f13260bb44ca45b380022e3c0a98c608363000409281b1170603245c983d9061a28822cec0010b3a04945c18b8f17260f640c189d68b3b261c4c282ed1311164e000826f04ba09945be8ba30b1216542d081a5185605d46138bc50306054c092897c844311342298b490b26088402383fa8b2f2f041828bc88b2718ec31c85070c210f86000863b04ba18dc13584e307c230ca2c5c2b30282376462f425984ce09640fb4581836e0b222bfcaff1bd21c322b3c2751e0903ce07984df002a19f22a0c279163d14fe2f98d628a6f073c129451d894a19c228bc4650772145672984fe8a231ca41dc44ff84f2318a27dcbd702622b3a269c2ad09a513d615781bf1c3513a620b8e10847708ec1ad44dd9e261e92269c23719fd133e2e38efa898b118c77d44bf85ae0b546c943e39ade0f8c09981251b0d12d67248d7c88cf0a0c5b1442d80022e0c5bc83bb1721102e341864688130004064815317910f0613783c087eb03246448eec82e700040b943e39afe04a46c943e19e5207da1eec4d5002a04cc66b43c1800205d21dec3091e310ede141815501890e8e000826f04ba06fc0ba439d837e086a1ccc275163d0e5e6f68e7e872b1294671437b88ca09e472b437588c609ec72b436d881e024c359436382d209ec320433d81060f5219dc27500fa172c6bc82c486730e3c2564333995e1d5a18bc72904d90c067178708816b02d472387010589064609d805903210be62aa86c285df0a7c17740cf852e033a17ac27b15990b4e14482d285e7171c6ac42ef84ea30ec631409b8bee026a171ce0701850b4e0e7823703f509c613d8b1e84bf130439484ae84af0a7c107423b9c92129a117c1bf1c41089e70980b684370abc73c421587e20f12100cdcf062a0cac1908dc283e30c1c1898ca28377080c30941b986320c1c65240f99c32130207bc0f701f21b8a0cec1c11999066e14481cf046e10fa0c4c3e30ead05f63568739078905be14386ab1bde2c8c0424169884212aa0afc5bb00de2b8a095c03915d5044e1af818881330054113405f9e423bdc628405d850e38243814051978a2f6c1ec8bca808f12e479e403186f60de45954013825606ea000c05d00520002007c4210ea50006000805d1ea6014400987630062011c268805f17822e7c007821502fe3c8c60a405f802600043b1805100ba3d4c01880471b2238a43b786a1172e04dc7a4815e808f30345e78bad001613641ae821b1cd900c6000805d1ea6004c1c5836d006230341ae859100462c945d6826f04ca31640d6818b06fa288a018c00100a2004c1c5836d00622e7c097804706c23cdc578404780ba3d4c028802d00260e2c1b68763134a0d242028f428063004c000805d00a21d8c6c88e290ede1a847a48b9a800301747a9805100261d8c31e863b013200046088c5500160d7c26a8b01008e318428784cd09d6319402f8bb1025e04245e98167020a00c43488e290225042609784f70601017e014805c808f000402e81090002004c04c8c1106be2c0402e8f5318aa13541c5836d0ec6085479b8bd28003026402e8f5300260e2c1b687630c7608042748169008e359c353850f00020d7c57e8b0515d238d4572400180ba13a47a9800100be303204cc05d00260e2c1b6826f04ca05bc60881b909d205a42b086a7178202640d28b9f030626420b7c05d1ea60144009838b06da1d8c31d800b02de31542748169008e359c3538bcf09de143c5d68c59030605f20b7c051001600b402e8f5300260e2c0b7834906da1d8c31c84d51cca1c2c71487070ede06744dd819b1dd208ba0cdc19d00ba066c5d884f7022e080c2fa861b00ad066e02e86a709d6066a0cec05d00260e2c1b6809902d22fbc682819b9e9606720b7c05d1ea60144009838b06da1d8c4d2809902d23154097810980522ec204cc09900ba3d4c0288bcf17a604bc27486a7172d026602e8f5300a2004c1c5836d0c7604dc0958c55175a011c28b8d6680bb0144016801307160db4000876317fe017461183430132309c100816915ea2f141af8137134902660008bff00ba308c26a801307160144016834305b20db43b1863d0c6e18e41ae8d9114d620044d2870b026e04bc5e28bdf174634140cd8c2d185614942788bc280bb01440008bff0016) (ReplayFast.packedGroup 6 0x11c02b851b000200cc75084050c7a18ec12e86370c7209ac4d789b1097226b423184891c2212ac4cd8757023a37bc2668709132e389c219405789720b5c30c405188d21e8a023c04700260024028863b089a18e4229822900bd0146014804780260024019804717ce0cac5594047808e004c004800117ce2dd45de8b9b17ba13dc0cb805717e6160c5f74047802600240008033008a166c2d2859117de13445ba8ab317362f8c5f986a10d821dbc5768bdd1c5238e43ae404580022dd40948b9a8027004c2d080130012000413784570c760974222863700660114619859f0b2a05d45de8047156601441b58be300b601a418e8bdc80d318dc4d789850b92054c632405b80022de45c5831d06ba2692028c00104de09740ba899712fe016c18e8c1102a62de2023cab3000204c45ba4045800218f431d825d04d607e473d83e10d621334285850703622f7a018c001008a2dc4574815717a500564b78285128d004e5f5800980120b5425d86188013000400a81090012135c26880ff16e1002608980150062004c02880990212040402381270406000409680970ede1db471c8e6b05aa01a40048b9280d3000431c8b770c2a0f5c7688b7d0013002403441519ce20b0a096c031013204240898101008e18e42fa89b0824f04045d3815117690406000812f026a2db2023c1090132004c00a803100a200040238b8f176a13dc09340478226042404c8015000213c40238117025a1c1c5b8876d0d4203fe2cd8b8a808f04242788113013200c400a800116da2e5c26b800902c21dbc71c810103ae011c57280ff0b362ec2023c031008e044a0a8c00116da002427881610ede38e426b810103ae1b345728047808e0b9c798412d89e2049e08b87070eda0582089c0330212026400a803100022abc55f8aab154e13dc09481610ede38a42cd8acb16fe2ada084c013021200cc5634109802600c40008b87175a049c42a80998026011c04c40518b222f3c5e48051064a044a028c591179e00045b88b97025218ec0848bc5025a1e141eb8715008e0142096c591179e18ec31c82031c2a2f6c3108113808e2f2a084c00116e22e5c09484f70c7618e4287804702c22f2c3b686210e0e2f6c0dd811681333c9c61a8c4506323032018c015002600c42c88bcf008e2f2c310821f17b500c60098099005200c461a8c5918460de446540318026005408480290132000401880c9183a30f4089813500362afa089c6391362269c2b68385131e066459040318026005408480290132006c08980210062232a089c00108ae1134222863908a62aec69f8c2b026a26c44d3856d06fa263c0cc8b1c821302640008bcf17922dc45eb8029178a0de44d3813505d902660148f251eb901ae2388c8480b7102461c4045800201141ec8b8a808b054c0a88b00802b004c000805b170e30d4606804502920054563831d0262078a00ac00102922e1c26f801500362eb40928e690d7e01ac00e8c2280d739ac1828761002e2c92022c01300b6303461a84ef0026016c0228001170e04c4563812500362eb2022c01300b630340008b8709be0054022863d0c76111431b8453008e3114035855f06aa18d438986810202075c2f08c5b079e0eec0eb863b0c6e179c53985c918b501ae0098c4500022e1c26f8015088a18dc22984e71cb6316c20087130d02375c080405b808a000431e863700b60324602801509be04cc2c18c3d09e201ac0848ef107ba1dbc1aa8e291c72157c04c810109ce0ed46eb8c3e821313b4602406b800203240998c05002a05243a88e390ede13b4778405b808a10b402d858300d6006c5da80170d262caa035c00100d60424096801b16d90426278831b000204245c880470c462e0a084c0010c7618dc27385df0bc20ed40f987a1166501ae278831b0c7a18dc099811307ba05841aa876f1c7201ac0a4855f09ce1dac26a80151c72040471480990b962c1a02dc045085a0c6c02d81090b062b3a084c001154e04cc00a84d50c7a18dc2788ef107ba1dbc1aa8e291c72026403581010292157c27385cb15a5016e022842d0636000400581370212160c02d8b8e82130424109813700160c6c2c1805b005230aa084c31b035e000413782650c7204245b68aab026626c41098583174608cc5da4109863613540d7800104de09940968583034a263c0c18b8f159e0054084442d80022de426b84d9156e0ca40048109042610b45cf44d980022de426b81330b06305434c801d17fd01160d78013000209bc12e8175008a2de46068c1102a604cc4c28c0d008e3c9a022c013008a111422b836b000209bc0d7825d02ea13ec26c84f309ee164c2cb835d13ea054c5c9821f16d9165e621821f174d164e18d8f251e4e3d2c62144fb800209bc0d7825d02ea004c5c38c3502a60d744fa84ef8632011c62244d9888a115c1b584d9063613b679283231eb11366000805701920d74464405789b200540a98c80808b000431b8c391716315400a84df02660c6c02280570f261dbc7148e39013204041da81d70bc5015e27984f700ae087c5d8404598aa000431e863b09da319402284ef099901160008b8b09be00543c9876f1c5238e404c85cb0201004e0098021008910b60148bfe87b3055457042ed80362aba022c0130b2a167c222845706d616842c48029008a2f245eb8bc50b2e)) (q (ReplayFast.packedGroup 6 0xf2616c82df0b8e11a473980b6877f0b7c16d809307cd09be2508d0a82b30a247464121879210dc1e54061856a073c14780bd08fa020c3f480e301c20564030809d1306050c1df80210242037c226826e877f0ad40e78983028608d41df861904df1cc413785dd0baa13321dfc1cf0a660efa030c0e301c20a3c0e780830fd214cc23e82b5017a2f8430c87311bfa09bc2ee85d5099a0efc0308670877f182c33841638fd2020c1478bed02c607da137c2b5039e07fc0b1809d0a520f542638449028e063603180de80c31fbc2bd806082b30efc0c6828f039e020c3f485330072038407182b5017a230c21084630a5e1d543ab87590f521b446f786850a9609bc28788c10a7e231c0ac81ff0b7617742ea8efb0c4e21ac2f58a010aea1fba0acc139007203ec0b1886b050a056229fc1391a3a2ce42f982411102016c0a085bb10d637540ff452f81c20efc0c680e31186118c1478421039e020c3f48533017a3bcc25588c10912143c6fc88c6877f02f414780830fd2038c0e7853301c2152c29f828f01061fa4071818d05921bfc3688def04f6073c29980e10a1e23d41df841311fa15640ff85bb0bba175416b86450bd611b43f788dd0a5e15ec02481468ab304e401c80fb02c6056443b453f817a0a3c04187e901c6063416486ff0da237bc382873b04f6073c299803901c20ad423183851de616ec6ad81ff01f607ac09c81630a1e056443a418d81c60a3c0e780830fd214cc47d809d0a7e00e443084210ab2223c0da82c9034a1bf437f87010f521b5436886850abe063402a80530cfe23fc59c88f68abf038c47d80831542156e46f838f11d106360da829b10f2353409d8159031a03ec09481ff0b7618aa2acc28f039e020c3f485330a7e218404e80bd00c60ad4029867f01be23fc47b844d077e37f40db88788a9737e4338453f851e073c04187e90a660384462453388f6176c54e4529839e041c0ff450f810611f413780bd094219fc1d7845b0a62143c0cf8b110ce1143e550835282a30a7c318813b04ee0542282c2dd05be1bda165c437086a17cc1f2424b88f22b8c367806f0f4a0b2c6b54051883218cc02887a5087a1cec171414b88c632c41ad40c58496053c0a5864b01890c262ab822e83430b54002419184ee0c22033c56d032100360d08db28007019c006800289f709ec54982c689ef0ebc21283fc89df17cc68e84130e3d000e01a800289db070470744e788c617243c8870889c70a5c76243dd87ba09b2270c2790dfa1bfc6f586ab1bc202a406144d981a20e5225fc1b3097d099623c826489af09d456644d5891214fa15dc0bf1659079e15d81e6878311fc2ac425d84ba0f02268c54b0ec9044613e8cca81eb03d408840cd817a033225fc29b15cd1156000893e88a7138459b41eb800207aa227c0d10379111e1c884ae83a7074c2dc444582823352216c6410955102e2108046881318dc65f4309861239fa200c1cb19cd07c614a81f087f31194642408188d6020408043e388c6044a1f0c5cd0b86130a1eec6ab0eae054a1ecc2b517390b9e2dd82e686131bf46f587a906110f3e13d875b0c890ef67128ef28403080412486ea8777122c730438588c62c521b5cb8505890cbe2108e108637104c2fb8626861327ac6078dd085f3122c21082ed88c612aa173c06f1be1062e0c581851b010b8e20c804485af189c3cb82c884d3118c6ac40cf8906033a132c3a106d508a657f86890f3d02be01680ae84430a7c100c2010c65086e13f8c9684031e9c3458efc83e3070417c412d825a0b2206cc0d90591079e2bc865a837323f42fa88b2800b079c1578141051209a4091800503f616245b081b90b163a6c5fb832f03e221742fb885083e3113c22a83f909723c020f3c2af02820a2454686d30ae6048a0b8c83f071e20f2018c8ad071e22aa002c14100620a2415780051582096c1394005855e05040028de5051200c40f38273017e031c76681708373008c01481a282e305040028de505120abc01881e704e6111c756845906d5001606380050ab6013204dc20118da06e40f88c9c80af015c25f8be51a71015e3cc8d4f026e31f2002c2af006214d40028dfb039237f40a08289151a048c0b88529018e2a942be8e8900ae1434282821b07c6018c00f809b097203aa04dc2af07fe20bc59789a30136271a018c289055e0884337828904d600040fb8d09055e0a24135800103f209bc31d86370062177c3f480eb045208ce03181a880630abc144826b000207e41378e7b09ce00c45b08ea1109508a631d8572844309bc1e085830245087e36e80d68427157439b41e38c5e11a437b41bb828a14ca0d8c11f035e069a0d2cec71e1d06866f6870c833306cc3cf419789c638aa0b0c4850089055e30486030999054e20782f6825b394c2554127853e347434484fe822709ec6a9410987e20f1a080c27905c613fa07fc29f013309d42388c96812f1aac6f78af71bfe1912034c6870e19017e13c8b6f16c5015e29481a0808b117c255401384f62a3a004c0090026015c022405b88c6122410784ab0482393a02bcbdd064600cc559404788c6122420540458026011c004804510a9011e01280470026146c00480331d42017c02d844d04ca18e401080df0441011e02b804680bf006c00980290611016e00980290a3600cc1de80090026) (ReplayFast.packedGroup 6 0x37ac3d486c71836195432b806d040a16ac27c81cc88df10841b2c2ab1c221acc1078365116111ae0688ea2800705fc24b82ab0f9a0a3429b88c104f20b1c37e86ff1bd61ea43558c1b13d6195c235800311ea0dee33481c1186e23da001c04506f6378c1be800288d7021474c88f708de11ac46d857b11d914de0df80050a0b08dc10e88b083b7227c460885d0a0a11b40ed88da8a0b1c243d3868b0cc632e447c41db83b6117633188f883b7227c0ed884301fe0986071882683b7076c37f8cb883b7172414086d10dd237bc3678e67104e14d40ed806f19ce077c6e581c901f621d465c804905261bf40bd826104a5076e14f8aa110ea06dc07e82c303b6161437e81c900723ad412a8252878b227c03f88270dfe1d5c65c82f911820efe07388f4870f1ad43d684b718360d962f5808d09a50cb6238848905d30b8c25584ad11da10141c5812a85bf039447a42dd855a08dc29b40c185a6227a022c04505ba03041df42dd865a0ba43ea8505008a119416f82dd0c5e02e42af82f085d3198417487d6865b108428242e98a0a1224022846505be0b7431880b908420bc216dc02300a50b6611b800484970ebc25181ab00a5085630681e683c70a746d14045808a14120d8c4a1013e037a022c4210f6e092c282804508c618c42a5858b0ea61efa0bec66b01dd01160f187cf008a19ac3ea40458faa092c28284890f6e085403787bf02fa06c402287cb0f920e4470287c2836306c419e84af0ebe1a2c14f8558836312bc037875705d20b6414f875f0d163bf43fc84890eaa1ea432b85610e4e120c16d82dd101a0e1c57f80550fea154c0dd8d3503620b2216cc2d905be117c1e2417d853e01bc244863102fa0b6416f82db05ba11742c68461094e1d543ab87210e460d9429a84e3180e2fec60083cd065a10ca2c6c045095e202c3af833d0d163bf43fb445d853e01bc244845d008a202c19e87f704ea3bf45f886fd0e0237ac3d48e471d9e02c42f5808d100e0df41c889eb10061f942138cea88bb118422e42158f6e092c28287bf042a163423087c48b1b092c282845d8912165a10ac7bf091208542cb845f0f9508560be829701de128404f8ba515421efc32783af067a17442eb8e3d06a2133410a86fd0f523b3c2f582ff0805085614f82c51dfa09dc3f8404585b20b7c22f821500890cf61d7847d0bb60cf2125c17d04961f4a090c2750b960484162424b8b3a117c3e5859d08c21f142c983af0f6e167422e824b0faa16cc14b8637017a0f043eb849f08b60d440ab858d0b73127c1d782bd013e06ac06f459d8f6e092c3ea859d0b6719843eb459d8f7e157c2cb459383c61f3a2bec2990859092e282824b0a0a118c2c587bf04f615f42afc4870f91152e16f82dd0176122c178424b8916092a1dfc17d01e1092e05d82dd05be18bc23186f70eae0bb20f1c50503c6023404a83bf0fb6152c3ee824b0fc2118c24282df05b612ac1de87550fb21cf42af84d28497092c33087e28497164c125454b877e05f45cc43bf8a0a078c1df854b0f7d0ef623183bd0e11152e2ce84630faa152c32e87d68b3b12142cbc4ab0ebe1a2c16f82dd0b2e0bc412682450589165e1278247058916360be80ee8afb0b7c16e842d049a093c17843bf8126162a0f1c50503c60efc16d82df090a0f9c71187590956118c2c6857d05b60b7c24283e71c461d6425584630b2e1ee414b848505b60b7c1f38e230eb212ac230873d0f1a03843fd87ff174a16ec2f986268b2f15f433087be8b1b141416d82df090a0f9c71187590956118c2c68505090a0b6c16f83e71c461d64255816b0fad078e1eb85970fba078c24282db05be0f9c711875905da19743f0459785b60b7c24283e71c461d64255859388c6165a1dfc2db05be12141f387450d7a02ec06b824f077e118c2c945978cd61f822c9cc1b0fae163632e87d48b1703843dc457d8fce03843fe455f8bd6352a297c10f008114160be87d284971414126824a8a0b18c416f82db05ba123c2f9874082fb05f429743c99ba20df44f543bf85be0b6c28241e38fc6152c3ef41218df604820bec1e302fa1f0a173cdef0d562bdc17386ce82fb108c0be83bf01c61edc33186690fae1f5414f855f0a7e1f3a0bec17d077f1ee421183bf0afa19a41e4457d884a198c3eb8499075e163433486fd089a1f5227bc49909ed15ee2ed86a4877f0efc3e7453f88e214fa2afc4110495156677e87ba82fb038c0be43c98f960f243ea417d82fa1eda1dfc491077e393410844438e4a382a0f1c1e30885152e14f824a888719a43ea417d85b20b7c3e5846b00f605f45b542cd8486161a125c2df05b6123c2f982cd1a3904ae12585bb0e32110c29a812b1cc514fe14f827b02020b9c1b541e38a5e09ec0f187b90cc61f5c14f853f01c61edc238854b0f9611cc09387cf02020dac1d78dfe8a9714bc20d83c88a7f14bc202842b07921f2a297c7bf01ca14ba282c5050e7e0f9a297c1e30f7111262dd86470a6a1c621e5c4b10999078e33487d508920f2c0f14529810637c20f1c66f08921efc14e827b043e12cc05d852905ba0b7c0f184b90126113437e87d70f9e341c3e545298dfe1132287c29d043d113613d8e7e8893112424a87c88893199c3df849b097209ec14e8acd1b46087c3e787cb011a0244758860d0f790f2e24a84971021))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27c675826f0ba2144c30980230cfd0bfe55080ef05fe022a1e6cb2702ed0bfe35286371542120425080bd075e0f3422d8351013e397417f826e88130ebc250826f080610142f5820e82cb050415c80bd09fe13ac0b284088a0b0d6c52444eb852602f40a082b302f615540f884e309d6179227fc55509c513b622f846112d9052e41a814b106d0c06180884689d330941ad44b5871e12d457f44c388422a1a215c39f08560d02237c5cb0c55048620d807d024111ae210851684171194230893081eb03d410544498916112222ec463095a38946bd444f8d56379a224c48712e505ee31d8e4081e702f41498049154209cc0ea817a808b011407940f5808a03d2222c0450e650fe602284c287c301143a343c58d122bfa119c2b9017e0a340a081c104650efe2ab838780923102088cdef0c5e3384737843b02210dee0e08444844705040e082b9017e18e425181e70af22c0c1398e1b0b6e088c30b4375854237ca1b2c1c102820a4c15c80bf04671b4c546857304650cce0248b0a85d3121c210857c85bf0a6c10d426180de372a12ac42109cd084e224864483b730dc3ab4035846e00d20e6c4211bb50656231833305f103062108463040901765948e608007000c331805c800723e4001849311c9017600188f5090e2392001c0030182076a001c0031086030447a826111ee030447a81951182117402e8875018223d447280ff039a13fc44f888b0dfe0a341bd41cd850e095202ec0c111ea117402288e508e20a7c14380b90c5e1f3407f821f09fe1bf41b5805d02022fc42e285bd0a720314038856917650656001884305be030606081cd052e0654460865d11f20ba42aa88e50426117c23088ed11b61bd4024889f09da09d444582558ada2fc2109c8e5039a030400188430cba23e4174855509c6065446080bf04aa222c15c81f102820704204821303d2236c44f83391ca632e2174c0c1039a0654460887504ee0a5c0018843053e239412e888b05d2117c23088ed11b60f042a98ba508f617442b982c503761bf472e87a91ac60d6c2f588b1013a0474196c23f04610ba60608195118221d414f827701820654460827f884210b212ec29f04ee2bfc0d986ae839b23dc0e688c104f6118c060819d11da05a413d800310861d5c3af8def0d161c2458f889f00c222c212ac29f0ada05fc35188db072201242ab8c41119d08163418708839b0654060419d98d2389417141958006038442140c18182197447c80c11cbe209c33588c10a2a05a2060c0c1040a21d447b8e5f104e199446088e5039a236c19c838f0eae06543558def111602143818e0b007214d40ce889e839b23dc72f81cd104d030647288f9040a21d447b8e5f104e030446d83390eaa1d5c3d486ab1bde2bfc0428703111600e429a822f0a2a2302060c8f9104e030447b420591ee209c07c88db1cbe073617487570d5637bc57b80850d9e1c0c3c4806f007216ec29a837311d903062528671065a1d543ab87a90d5637bc6338af70d9e382c458806f0b7603020cac29b104e0a1c72f8641095905fe1c7856d1d7901d614481cf046e2d6a001c07511ea198c0014075889e1994001c8f90006222c2bf88e480db0aac31880bb1bd61ea410286c6806b0a240e7843f070d000e47c800300da05fc03a80350aaa07c466884e280eb01d40bfc8750cd6073203ac637006a02f40d781411bfa084c45886691d4e23d44768db509d101b647c800311ee01b443a817f006a073444f80e711ea118c03a417f839a19bc47a846308dd01b647b88f90006065444f8281006a06bc03688c102fe050415582b30d721eaa036c06d077d065601a8293017a06bc24b85371182087c0ca88b0843f09ec1bb8689163d06560a082b31bfa2cbc546825d023a359a0bfc643116100d601a88c102fe065447b80351182209c1558295043d05fe0bf8874843f19a42aa84ed11ea00e41fc4195904e00d44608279035e087c43a8141032a30dc12a84ff0d721bf20cac2ab0329087e01a81cd918205fe0db885c806b209c01a88f70cda11ac47a4035806a01fc44f40d188e21aa43ce83b70e0500d60d780d10a0a0a24623887501f2236c157832d0eaa1d5c76d86b8800723e4001803502fe23dc0e681db8cd223d20e6c035089d05fe3e6817f113e23040e688f5055609d416386fd0f52355c458823f03b507360228497055609d416386fd0f52195c32a84f91bd627ac13483e306ea170c2e681cc806b19ac01a83bf000623dc47c8463113e01d63848def078901b60e18463055e125c0a084450d72236c3aa833911c900d6001889f11f2125c15587cd104e09fc23588f5043e230416386fd1bd61ea44f586550cae13e4036804504fe0b1c37f86ab08e23564089808515ee149401a807507c1087e23580d18cde23d2001c8f9092e0aac00180bd01a223d41b288f70c6e08744588dfd10ea039c46082c904ee1bf46358bf1043e1ea402a8561011a19542a5c5eb023634ca1b2c4970556039c4608b9504f6190c37e88b11bd61ea415981cf1836195404685eb023608d2068c00311f2034425280ef0a6e1084282821d06ca22c422f81cf17da23b20e6c37d0efd000e47c882708d623d4001806d8cd223da001c00310ea075c3e6806d0cde2302036c04508e20a0c24b82ab0c6202ec37281131ab21bf429d8539018a) (ReplayFast.packedGroup 6 0x165416a84530b120a2c04381fb04ce07440bc8433099a147c1d2443389a201321d2c4a1094a148c28485070749061601882d5056207140c280170942006406f418596ae014601081b0805700c4210866b0abe105c0e280510bc6122474284ab083a1d543ab87a91bde00ac04486510866376c227818505aa3652227c88f1112145c43e44338b3a211a015c0310cd60b54070802a811335246e882a9106500ae2f1802b01123a14687441d9c8a016c44744178cca00c220ac84d10b2218c2bf882e87e70cbc44843ef9a26113a1e6c2a910fd0ee645b858b05450eb6419887f043a22421d2c09f1c6d0e26243838887470ab40bd42db85b6018c075431f85aa0384050822f1ace047418f439d855e050414582730b060e8a1c3c11b07390df64e18e1113410da62208eb6869715743528d2f02ed0d1624f8b10866f25c41518a50863f183c11842e18032007468541d38766074a16dc04904dd074e30381d2845f0134117426f81d6096616781b0814f344465480a71a4d08e6231846114510856195831f193d081e57f88c68313062417141f5836a22420f4c299053621fa0f2c41d11a90756470838f11d5059614c829b1419057e03d8a7c82af11fc69a411597a2057c60540f3903e0e4441140db912e0e4444d40cd893e0852018c0311be900ae015882500f22272065c48b090e20fa039c29d1df900c625280ef094a01cc01880bd0c72127c1d7847d08b60a4c15e815701961bd455e858d0afa2ae42138353122a0e940a183d503ca2d740f485a10a29032e03980310b7218342f5849f057a055c32e80bd0c720ebc23e845b0696036c11c8405122a07d40248ab906de032c2d2859f16ad032e1d6884e806312940778073094a055c0798433070e01cc01880cd01e60fcc1f784a50866180c0f881570cba127c31c8293017a04542ef8197098e24541a9834308b608f42d280cb16ba2eea08ac07306fa00c406680f307e6129421986090c0617ac0f883651572055c15e865d0c7202f411e8915022a0cdc2d28b5710a6218442d801310a1045611e84210abe05941a1851b0a421684500811503aa2d4c2ad85c70c4a1e3c3ca8def0e760e1416d40f380e60df401880cd0c062ae402984210cba129407982070bbe065c0818915004635dc1a283a501362152103c36503e2014c32e823d040e245401183410b3e0d12103cab9084212941d282e102ca171c6db416591b2238c44488af10b60e3c6c240cd83e2055c15e849f0c721fbc1b485750ae2059406380cd07661334081823d04b23792018c42100e619741be85e31d0a09bc01885eb0c1a0fcc11c8da90c4e19643c787951b7637bc39d8597070a12bc1bc88e8806319742f180530fde022c2c78aa1006208fc0108230806308e455c8db11b12348c6de8207006109be32e85e30772183413743b9847236da1d6c4e710c10df6252857c86d316443f742db8956121c45e426f85b60ffa06dc34b01b6008c137434b857a06c20fac293075e02f401180db080633ec0a1835281e703bc15e8557009218e40f8809f00a6008c1ff86030c1202f40798a0102060f320f8c2bd0c1a12d433f416582ee040c266809f03620ecc0d541578a8e15440ab85830fdd01ce0b288c70a3a07c40fa88e109fe108419e88a504ea11840398ee110920a742164073867a22942dd83af076a120c31b80bd07ae128422d834b11d609d42308487067210b43ab87590492093412782990dd21a140ee86f70c4e18ac03985ad075a13cc3c38600867706d416441f18a3a059447981f511c211844638637017a23ac24383390eaa1d7c6f5868b03e2212414e870d1dfa22444528dfd06d222da0f8c16503ea23ac24388e108c20ce43af868b0eae1ba446381f1067622920f8c8e111d60e3c46381a506ca22440da886282cb108428e8165067a10540fa84ff09d612240f884611132235c41e8cb904ea159c37e8bf106fa315a0f8c29f077235243af868b082e15b42b48cd103e113ae0b2851d09fe0cf420a81f509d6118444c88d70ace0e4446484270a2513ae0b2851d067a105414f81f50772095c3af868b0a4a17d420b84eb02fe19fc03185688a4b3bf444c41658842059220bccb91135059625280ef03ea36d41dc875f0d161d543d4851d082e05942c244eb9972224a20bc41503ea36d412b85eb1c22105c33f82b5096b02841c94417891222ac45788ad096a0d9443f441583ea147420a84a509fe16ec07783af1176118424484a1084212ac7088759114e1a1433f80a10c4e17ac0d54415882a22fc0fa88bb08c2147420b8e11114e13ac2bd4415894a03bc0fa88bb08c214747438637017a13fc2e985d91c22229c33f82b5014214941c9c02106650b8647888df11a60b8420a83928b5716ac4234393872637122d5c88f0afe23a22cec8410c6620d22cbc8bf118a18cc44a4593890e23aa2c6c47d157a0f422c5c41711e516162bd8569053e2bfc77e889a8afb027c077457b891222fc45d88bd096a2202028c8f3114a01f447f88f300a22292199c1cf04690bfe12b8e45110107d6252851d0d4a1574550804906de169419981f505fd15a665c887c8abf118c22f88f08ab3183c30384cc8a6f022c213826e81e7099c2ab80f28a4b073c3078a00878f171c1e343d1875e0f420c6c2b90319145e03e80508a2b34b46c68b528a27)) (q (ReplayFast.packedGroup 6 0x118c044408b8832117c103408984f610b2018c1bd02fe022c018802b03d6022410b8a77001e29e2044c1eb0472288c53b829b1b46022453a42398056121c7068d4d047209fa11dc27b04f224ca11cc24105360a645148a0b033a065c5124217910a085c0ea418585360a7c515417f830a00c41c781eb0056221c474817f10e1081e13a842c830b1184018838f03d600ac443818510e2108414d82771caa122432e81d483d705d401841a5884235220cfcaff117905fe14d825a806300c40de417183fe14d436d40cf88ca12bc3aa87570f521aac0678a5b1c22291a067c4c1019e0d6c4f940cf93c6248a018c19f02e2033c0bf8031145628a414f81a480630a6c01881a514ed00c6243803103d612b423189fd04ba2a0a0f5c7550ebe1ea43458aff033227fa0bfc0cf033e05c40bf8a290472288c24384ad0eae1d7c6f7868b04e2282c0cb8e0082ff033c0cf817100620a6c0bf81a584f607ca0bfc1a513f9033e0cf81710062033c0bf81eb13a628cc518848908b907ae230848706721d7c34581eb04f6117463189da83d728dc4ec829f04ee07ca0bfc46102fe07ac16c84ad091223aa0f5ca8503d6280a067c03102e2067c103888708c2121c19c87550ebe1c9c34580cf04de117411d426f93b2284413b8b1e840f00c40b8819f040e09bc16c84af0832022447142d98eae37bc6bd887084df069450142079a9a081a12dc1b30a7a0f8a11dc271139d081e14d8461090e190419c41f3884235820cfc19f02e200c40f98885040e235c10bc25d10dd081e0d289fe83e707cc4438171033e07cc4488461090e0ce43af868b053e081c13b82c4840f00c443241f388c200c40cf817102fe07cc24484ad0ebe1a2c0cc887083e728140d2c1b3034905fe230848702fe0ce43af868b033221ea0f5c27703663b220cfc19f1be905c6045817114a6108452f84af0eae37bc6bd803113e105c60458d21090e05c450a8a59095a1d543ab87a91bde2bfc52d8031011227bc2678a5482e3121c0458d2103d60ce43aa87a90056081c0b841eb811607aa044c197011107ae6908487084212a43aa87270112033e2508b110cfe15840f5408b894a37d401884830c6e128405f808b075e0cf422d8089014219fc0278353019e008c2a185371a163bd4271408b9bea00c4044867f009e033c04582b5052e18dc39881470a8637640f984e2833f0a5c25080bf0056022458881970cfe067c0278df90116033a0e6c1cd1259066613b819883d701541c441cd924606862108489047502260158089084205d40f481a103d619740ea8217071e073210bc8ad1b06235a0f5ce0d1a9a07ac2ad41a1834205d20f5ce550226121c0bd408983d606946b48461030a121c19c87550ebe1ea434582170cba392c57f80891d9d085e10b81b308ba223a10bc87904e221a20f5c8bb117a21ac453842108c2121c22e8e11118a197446341cd982622aa0b8ca19142e27440b88a14834335a41c78185910e06cc438417b91ae14f4438417591760e3c45e4171890e11720a5c5e9085900ae018802b094a052c1bd82db0611052e018866b0cca00ac0df814b02ea0b640b84175837e0614157828b028205ec18f4171855e06fc77083b902e2046c59741719c1a20d40b88300829700c401581bf034200c4015817500aa19ac33280631c1a0cc41dc814b055607320bac1bf030a0abc0a0828b1ca2160c1ce8175042e07ac00242178282085c0ba4259916a30dc40d424b884e3ac20cbc0a10c1a092a0c2ce9504b505e6448884900b223aa044c5f510fd00ae018802b0cd60a2c2528665011205e40cb8427030a0ab411b81cf1e0203ac0a18ac50146177417d855907fd06162108184832f05e404480310cca00ac335828b094a108400482d5030a0ab40e78f0101d6058c1394185875a0cc423182311c8a021c2fa857f115905e6018808905aa0614018828b038a00ac33586650112038421082d504de397c0bc819704b200c2137ce5f11fe20b4475848709561d5c0c3cdef07dd06161ec80210cfd02260c280310cd619941dc808908c616aa044c031084219ac3328185077209bc77084ab0eaa1d5c3d48def0112100c1558ddb081215fc0c382ab017618c4156866b05aa094c0e486c711d20a0444d4409911e35b443e4403906a0f366b68846877321241d2c8ff032a2292137c1850062199433583ad0662118c210826e8663211c167c8ff043a22d2137cee1095608c43ab8e451bde17d44498d6d116908c642481d1854622da0c2c03101c2074416a867f014219ac33281851cbe108401082310bd6391420e888f0b9221f20fdc84d0ada21620e8c031005619ac33280e1030a05e472f84a504de065e04f80230811061647f88a500fe20b20bcc2a50799021e708883680af15b444d402b805600c40e284a505aa0b3c780805708a605e404380310cd6105c0c241798516065a02bc08700620b3c16a866b082e00ac02b801900362d440c24057894a3c040bc808700620b5401582cf0cd6105c0e2828b00ae040c0c28197839e050c051855919fd0616210855f1dc212ac3aa87a9075a06147228aff0bea22b20c2c3b9109105e620b8415010f00c4250802b0cd6071416a80e11916061422980871b72065c2ef8523076605e4198809f080505e6250809f07f9021e01881c5005619ac0708c8b030a) (ReplayFast.packedGroup 6 0x37bc1ec87590d0a1c8c43585f30e9a347412686271abe16ec2df84f109c614d42a68599021600f445e41a38382050415a811b00c6068a117c19b08c20054022800314ca17cc16d8839081e12ac17f87570eb20d946f78685112a1c2446286270b7613fa0cdcdf5008b066c02280150006103c242846109561d5c6f7866b06c5061e33588fe808b118400a8045000619ac47f83bd114a03840c3404588c20054416800302a61d5c35584c1008a21ea0c3c40f109208c406283391121011641681530eae1aac34788a50eaa1bb40e2866b051620b447f8c37030e224411b8863008a22da0cdc19b0cd608ba18fc461094e1d5c6f7874f0e12219a12fc5ff1ab909662f984e6845f118424480150006103c25587571bde0b6c1d680150006103c23082db0006118424484ab0eaa1ea41e9822f01c220da117c461091212ac07087571bde1d543d4840316720ce4419419b8cd608bc174840f0912118425587571bde066c12c84a910290966355816f098221e20cdc2e908c2122420784ab0eaa1ea41e9822f08c212ac3ab86ab073a0e2412f8815033621e2117c66b045e0ba4207848908c212ac3ab838f104605bc2ad422f8cd60ba4244840f08c2129c3aa87a907a61d5c0e2828b045e0964244840f08c2129c3aa87a907a62ce443f422f85163a8c05f831f02820e8c11785511ace15cc08e84f4863f0ba40e28489081e118425387570eaa1ea46f7828b063e08dc1ad81871672205a1adcb39111d0c7e59c840885d300540014045812a17dc297403d8c6211841a6838f06ce158c6a88721019200f41d5804485b70aac1b640d18be63912062c2a706d901b614f80cf04f62bcc03680c50e05033e37e80d10dc90056174865d08420ba40678015077200ac16d88e1063e09dc23f89e5067a113c708431f98c61bf43d4835b11550ba6067802b002a0c7c1dc8e0d05d10ee626383b888ff09dc13a89de889f117c4fd4417853a267a00ac015019e22ea205c2851ada31a451d806114a90ee6252801501dd0ba645582e911ad0b6e00a8df483d709e4232848b053a0b6c21641d5890e09fa0e6c27704f2243a0d0c4870532085a018cb6311b1005601880150cca0752018c66b0062033c0f58e0d077101d6410868f1131005600a80e1006319ac70e8665019e01d200ac665019e238424480cf0cd600c478787551bd600542318d371cc2102c52740159d46033c2448f0f0eaa37ac00a81a11cc222aa00ac7571bde1d54067802b0cd600c40e181cd002a102e0e1844e802b25bc00a84211df60ffe2dd840a8773105c46f407580ea0ffa0d0c1a112c107363ab8def0eaa27f44a38d6d189608dc4ef40cf819e11fc1c780310cba199406683b911d222b40e68174895335ec415447f819e00c432e80cd095200ac23f8277084207cc14c88ad090e0e7223fc02b1a9a11fc43444a98cca12a40a4865d09ba0f62254c66509a1033e26781d5019e133c1dc827708c212a2267c0cf0056118426784e110f622dc13b847e89c3138413b84a886d73b2c431433184ee09d443341cd8a7a1a7a067c0cf06620dac0ba40cf819e0cc407088c708c2133c19880cf01c2068445340cf839a00ac26784610cd6033a22ec1a11209073626781cc84bf20543478866839b00ac12f84870912073212fc461095a1d5c355825f08ba130449481a11279097e12f846109c3068443444d1805621aa267c331098f00c425ac0630cfd073625a8a04819f073421080ce896b24e407c8a848953122414f827e88ff0a640f943318662119e252866501dd0f6676c88c486630f6425280ef06621d5c6f7866b005635ca229c94f0e122512198c4a501de1d546f5848b1cc219ac01881c30eae37bc3aa802b06620d8c227c2d518950f6677083d88867085c4a742db84f20b6c73f4427823a38ca1ecc46102d10ce611b800481971aac23340318196221401880cb07b2119470688210cc20384470833910791076070896e88171224708819d1ada25844b6840b12b1105e1428489084206742558e8111b21d5c6f784c51ada16ec44c840b81060b4a1ffc66b11bd0fbe2f580a109a501d621088e110421224740807f095601d444c43e3850a06721ecc03101960f6433288e087b3032c21082a91a9215b446b43398afe235a0bdc56d0349032e065803102f60e3c33288ea82f70f640a480cb071e0ce4474817b050a102a1ecc0cb07730e3c0158870875b03846b940cb867200ac065888f10ca11742438886871312bc3ab86ab07110e76434874f11690e26260874f10550cc61988d7b10d10d8e47f8d7b10f5032e19c803106c61084070802b0cca12bc3ab8def0eaa1ea46f580cb0e1a2bfc4bd8d7b12a1032e06588710e9e23a21b1c0310cca108401584af0eaa1ea41c484af0eae1aac1b1438995fe097a0c5c487091225da0c1c55113c106060c0818b19de060c676427384e60d4a1b5c38f08c20384015842103aa14441b1c823098221c212fc82d10f6108412f403f905a00fc43d43398cd600c2139c53104e506066cf8d8b030233e218fc27704f627f2184c933001e24d2180c2910a650b6e23284e082c3101c0b0416384ce058a0acc2ad02b10b660158002800b06fc002429584f20daa137c2950aaa193212dc29b053e0a744ab423985360a7c448421788c60d8a0f5c02b10dd05fe210829d0113))) (q (q (ReplayFast.packedGroup 6 0x73c081828d06b505560858df4825b1084096410b8cca010202dc40f09120a942ff8173086e083a020c03d11c2005401e804100b6042c001840f08be12940708155085e3a4c26a829f0f5e1ecc2778e230e76146c1658cdf05d60c3c1c5833f14d10556020810b01c200f400a805b0006103c0aa815b02d60254455415b886e10d40b98a4682ab0104085803d002a000c030815b05de2262085c0410216016c00a803d0006103c0af866b02aa05fc1808ba102d602544b0417f97420bbc4ac415f974213b20aacba112c9042e00a803d00b6118c53f840f15b610dc020810b12de05540af8a5882e70f4c04a825e82bf0bbc0b58a41012a0184527415580b6118c01e8041086e1074085c015007a29fc2078093055617cc131405b807a2384020805b021600f400a815502b700f407088ba82ab000c16d866b12c9016e12b805a81db1a2c65c405b807a016c52d8a83007a03b4521804101c2005401e8a811de61d5c6f7840f090a25c419b836d039e08dc120819d0c8a2b2453e40ed802a00f41de8a8080b70104076803d002a000c2078ef305b61d543ab87a91bde0f4c02d80e114b2291c2058b3913de0d9450a405b92ca25bc68e85f304820ffc02d40ed802a00f400182db01da28ec070895881db00f400a800305b603b41de80e114b103b61de896e808b10841024041807a0054020804508ca082c70e892f126a0a7c0768ea7039a2bec26a40ed85de2472022c041007a00540768931008a24d2076c015007a01040aa863704f207ac0768ef30eae1d7c35586d10d16378c3478b1f00de11ac4b88a4302be2944148847b1d4e176c0e787310a6a27fc0ff813901f6056c0db89ba82ab0c2411d81eb01da121477987570ebe1aac6f7868b1d321a3c2358a8312e2290c6708b1f14a2073c01c827f059206140d7815502e627fa076c46b1501010601e804108ca3874335892a808300f475180ed008201d633588ba808301d445d8ef30eaa1ea4020893507a62ce44928913025f073c11b8c0280833bcc3ac86851c8e1d5c6f786ab0eaa1bb43d4840f02fe2a0c57b86cf00de16ec1698a51012a17dc05980410c5204bc4ce417f9bde1aac1e98d1d0482030c03788df0d9e16ec16988aa80eb3bcc3ab86ab00e903b601e80151502295c00a803d126212242108e11097a12ac5268a3f0eae073c11b8289087e19ac53f40c5813a063201ec03d0cba0314230801501da000c242840f09561d5c3af8def0d1635ec0a5c2c9036e2182076c2230712031401e8461002a10840bf8003090a12ac3aa87570ebe1bb4345814b01da08bc4f640ed9bde1214230862f04f60ef40ce838504e2085c4f485bb13ba279c1268083069a03b437b414b90f2118424284ab02961d6434284a304f60ef40ce82450af2079c2f586290a36091c0308872848f118424284ab0ebe1a2c16481af0eae37bc67085350b4e0e2c18f4245939a01844ea414b88c2121425587550dda0a6c0a5821704fe0b344f6414b88c21214255829b0eae085c13f814b1406091c1228061069a281c37b417f88c205fc24284ab0eaa1d5c6f58def0422114c219894f12920904126824f033a0e141a6894b0b761bdc04180ec82ff28244a6844902fd088e1b3846105d2103c062848509561d7c34587550dda0e24149803d002a088c19d8375071e08bc508438f802a00f41c482930446031424281e9042d0dd600a8461007a03141c482e906ce0cec1498223111e0314242838904f606741ba806111110dd61de887c8677103c24284ab0ebe1a2c14d833b042e21821b3c39501890d8e146873086af0a6c77e4339812a17dc1ba417585aa0012062c0c5007a00541b38003081e19742308003090a05d2180c1cf01060c043f44243812a024c41b40b180de02c40cdc08d031905d625587571bde0f62062c03d002a03141b383890006229c32e88c502ea1184207848509561d643428e470eaa1cf404a831b0bee0d5c55a85bb07d222fc03780ed874e066a062c03d0c72129412181cf018a0ce46fe82bb017a03b2062c243007a118400a83670712000c44080c51072018445f836302ea0d5a1c4c3671be90d6e6f786ab1635040e14682b7039e02fc0a181030f1602741c98052848700f4230801506b6090c1498389044606f21c4c38700060154242840f09561d543ab8deb1bde0354070866108050d9e332803c86b700f400a824306b6000c44a83bd06c71974462435b807a118407080150006103c24284ab0eae37bc3308403018a1022121c03d08c200540018485081e12ac3ab86ab0cca20743478894845f0a641668b1e833711f41ea403d845e00f400a819b04850bfe207842c8487118417f8003116e121420784ab085a1d5412186ed0b0d066e00a803d045e066c1ad84610006121420784ab0ebe1a2c43d858110c50d6e2308003090a103c25587550ebe37ac345821106b62124431833b06ca22421adc00308c2121420784ab0eaa37ac108835b034621221adc00308c2121420784ab0ebe1a2c45282391df90bfe14c88b682e70a340a081730575095e15f851c846319cc1f0422f807a1184085c0150006011620785f304ad00f602288c7033608bc00a80450006299423082db107218c420784ab0eaa1ea41e988a7007a018445f8d1d07520934178834d117900f644a8461081e12ac3aa87a90eae) (ReplayFast.packedGroup 6 0xb543358665051207f41eb8421085e08cc1c583a10b3e163c37881a704ce01ec1cd811d0c2207b42648aa880f701ec0198c988507129407882d503ae00ec11984a501e20a240eb803b05720c02065c0cb10f1030e141846501850c065df82f984ce2f32153c2a711d10ba625282e885a7397c169843f10c10bce2ca836e85db021477c887885d3355442a407b895e1d5c355893b05a60ba403d837c85d30b4c061828313020cbc4c542d388ba24220fec1d7007606c6001818b8572018c0d8416782ce07f20b9c82b104a0f8c40a403b831605cc01d42a78722234a0b9c0150216199433582d308c61084153848b1bb612ac174817302f10ba61538ddb00b20a8c456418b8076042c00a818a85bb2104770819c831719ac332884708c6062c21084ab0eaa1ea441f8aff10910b4e474857f11fd085e02c88e8834b3d345a8410b90fa0054085803a82e70b743aa410b894a03ac419810b05f21d546f5817305b219945d0817901a905ce08582f90eae37bc3aa848b02e60ab40e7823704a6199423189db050a3bec0ce85bb158a28d20b9c10b0842118c151887e821719ac44740578842118c0b982ec807706f400ac03b0cca005201dc03b002a21f4020866b111e015c00180e108c63bcc3ab8def0d56205c57b86cf00de16ec16981a480af19ac15880bf09420384447846300560a240858057022a00245e38a9502b206961f9887e8217118c085890b12320a14210832f033a011c48889170a6a073c23c83af0522116c132800880af222410b8890802b00ec00a88808077015c01d80150cca225202bc03b05d2229472f82a900ae0692178cefb0d9e2432174c03b002a05ee070889481e7114465e4051812a17dc1f4403b8076199401d801501e601442078485094a03c432e88c5007a118c55086f5095601bc17888be81e701442078485094a03c432e80f300c239dc25587571bde23144358baf117d03ce4c181c7157203ca028c2bd00060b640f88051038e260c079c23d114e2ab442940d18bee22da01dc03b002a034433588c701a200f40ea88bf08be0aa40bd88bc81a303cc174881d01a200ac462842108c60aa46a4856d08c6122425587550f5227c4282828500c2067452e40d18006108402d80d108c6117c525806114c50ba646380f385d2038401e82f3005603ca179c2f3000503ce1808aff0f5a1ecc6f7873b1e1e20ac40a80f3050a131463485bb17a22092180c421126e118c1978e4507de249a179c2a905e615b472f81a485e70aa41798ef308c624da179cb7b0ea90bc61f881ea85d30384416429188ae2eaa01dc01500760a4423282e9055205ea174c66b118d0a46020829111fe121c0c488f3050e119421084ab0eae1aac6f7808515ee191c322803900de14d4166c5bb06e50a46154856d08ca069201dc041002a00ec33588bc807723ac1aa803b081e000c4748419083e238c134c115119500ee15484890c62119405c8d491c8a12ac2b2856b0eae1aac6f7826905b21f1c4748871050e011c0c4808515ee191429d803b00e216a41f084450cee0d3c178426988ca0342065c00315120bdc3ab80cb11e1093e20f84aa842f12240c441d5852207520b9c757025a1aac6f7817283d3117c13f410b8912121c49c410384ee06cc5c64015802a21f400a81030cba22440f4803d08d609dc40b810b10c907a6448848904720a4401e827f08be22240eac5db1749040e00a888f03aa00ac0018485001e224413d8463049e3bcc0ce887f0eae22240308103102d075600a888f10ca09ec2318421110e121c0ce812d042e0bb444481e90eae01843558def102e05ce1db8172802b075400a889b04d219744524269807a097443382d90d4a083e2dd820e83ab0054451827b08c60a6c0ea889a84af118c232891e802b095c00a425f8912164a12bc2570cba0a4412f845f04c6176c5d2803c84bf0a6c15f825f0366392c0bd887084c7238c439825d11e5097e096848904bd095e783803d021715540248aa1164e0d2a00acf07002a00ac00184850536085c0158003090a00f437a855f025a06d443040159a9a042c14d80150366098c438401588c60afc25282c704d20bcc38285bb0e763bcc001801504ae238c131c487042d042e6a6829b057e12944748879090e06cc01e81f304fe0e442af88d3157a018460588b50216000a12fc8eb090e04b212bc3af157a32f2127c485053209ec23182fe849b182c302854f06dd05360e5827d0dfe05343748d8e829b18bc37e86ff0d8e37bc0a64247820a34e2122c02f18f9044608886fe8483090410ac245042a05aa122c319064a0c9c6514241995a32a211dc413098508be72e8ba4844f106c237422388221b12107c4130be61d0c59c420b83922a620ffc2b7045a009467f41eb87520f1a0e6c29f044e34720c2c1b51a35025e143809682ff073c0ff40678366019a0b5cdc71ba60c84655415f8052069a0adc08d0c1a13da0aac08d09ed00f6020865d0079042e2fb8095081e12146ef812d0dfa10dc346403d807a237c00a8003007a055408588ab08c63bcc3af868b04e222ea0aac0410cba05fc0aa815f02b6018456d801500063bcc3ab8def007a237c05b88d882b7056c0b5417f821600f445d417388c633820b5c03d002a000c46f83bd1131057e08581bc821b0adc32d810d0469056e32e80408207)) (q (ReplayFast.packedGroup 6 0x54244802b02160b640ab82e30289055e3aa875f0f521a2c57f8cb9117904b64158517104903de07b855f040d042e0eb802b042a0422045c03b002a022c096810b08c600ac020825f105a0f7413680030d5604543ab824f11a9042e01d810b002904b601d80e1011600ec00a802b118e0a6c0f6410b8a2e00ac479410380fa040a045c08b0056061a06ec0e10075022e01d80150116397c06e408b811600ac020803b002a23fc46383570e0a1cec08580031c0a067a085c03b002a0d5c382873b0dfa1bb437f829b052e00ac0208ef319be10e421d88eb0722154c46a83bf04ca0ce443d88b719b203ce15a80f281bb00ac41682df118d022e015803b002a097c01588c711e60a6c045403b807604b4015895701ba2554085814b88c61224022403b825a00ac424803b106a052c16c8831107e2bfc12e87ad107237bc33583cc829704b401588490552103c06e884708c6088c6a4412d81ba04b40858195111d04b606e803b025a15fc4748195113504b601583a4821b042c25e88168213227447982ef117d015e140821280a700ac49c403d88c623a2015c07b0056119c00a803d00060334084812d11360684449403d825a04242318ef30eae37bc1c285bb0eb2391c3aa873d090a09ec0ce840d021a00f40158467002a128c0f385eb0c722274433805300ae2062086c03d0056119c00a8665021904b6015865d11450436252837b01e10426332802b1129040e22f81610752101c08440f7918a145c45f402b8cba00aa079c1c901ed02c622f827505c610b43ab82490dd2339a047c5eb0219014e24080bd0162066a015c02b0a2e118c21083bd04aa35b42f587a50e7612ac2438053010e000c04781ed053605940cb8a2c811f199445e40538056118c2108d6d0f4a1cec25584870b920654332896703da0f3c14d808f12a500ae079846704b200ac04380cd0bd622d40e5829907321bf4376820d011a018c029402b8056040c474848710f2223c2af81b30259040e0158197116a072c14c83990dfe23a413a848704fe21e40ab888e81e7000c10a88f108ce00f4119810304b20dec43c814b084200f400184850c72128c04385eb035a12ac21b82310dfa1c0439e8e470d0a01440588627116a16ec302860b01e6153c56841ad890a108401e8481017a1d543ac873d1c8e1a1405886270b76066e079845b074e066c1f4410388ce09641198003111e128c13a8421007a0a6c0d68efd03e610e421d86fd0dfe0e2c36a86ed054e0ce41df88b510f206cc09d8cd90392040c04e810c820706cc2f5824d05ae00e40ec810284b3199446242338cca37d2091c141037e048a118c38b1e1d088e2b6883e842f085c4474215890a0b8c22f85cb07e2336a0d6c29b035907f632c83fc83db3bf46fb8d6c80a3104c02841eb891a088a0f2c46903d501a624a806883ab09d46c741d1880a085201dc1d7007503d615080f482a306cc0a84135864604d428041ad890a0bfa0d4c5270ade19243c1419f91d6079422388d482fb37ac3d483c882eb1e742b08bd482e7096443c416d915a0e44454403f807e23820abc439087633620a2c263117d047e0cf888082371e4477d410383321b2c08140f788b20a4200fc01f17f9021e25181e680f701ec25280ef010e075c0ba803a81bb12940be40cb8566046c199408f890e03740668962810f047c21080cb028a075c01d8087011e073c11b8bed038608dc231848b09561d5462586650eae37bc43d8665050a31a4479408f828a118c04381d70076023c33281d0811f118c15181c3055e21a4231848b09561d543d484b70bda1d5c6f782a30c5e0a1477d80470b8a14e404740878196021c0e7823717da03dc03d883081ef19940a2807b050a0b72043c665010e01ec4244087828a118c03d8086811f1ea46f580bb05561ae460d8dd1096e04e404784f901ee08c43634145828a032c0ab8237039e2fb40a28157091619ac0eb803b02da0b8c478416d846e070c332866b0eaa312c47f41578cca19ac16741458cd601ec423411f894a01ec07740dd890a1122065cea300f700f40eb803b094a01ec06581c301ba018407840dd894a01ec0eb803b0196070c06e84a30b2208f407882b902c6018c0c680250359032e03d80cb00c2129407880cb039e075c01d82d5180503760ea86708197075c01d84a501ba018c06540dd894a03c403d81d7007608cc0fe83d70cca018c30a84db05aa075c01d84a501ba047c2188033028a10840ab41458512162437881a704ce05142858e7b0999055e64c82e91b59047e23c811f0052006c1a185950a42147c1e5411f834e160c0258c4081bb19ac14481d7007612941c583a10b3e163c210843100661bc42578c9904ce0b4c3ab407b83ae00ec031807b03fa075c01d84a5023e166c2d2828f07ae0ae406e836901bd03762c885a1038608cc15c80dd013a08f40ab865d03ce009451781ad1c56099c55441578ce218545d281bb1c5a009c28c411f83ae00ec25280cb851e0ae407080cb00a619c45d285d90ba615cc0d481a7023e05b2065c0e1051e0ae405f82f917c22ff42bc85770b06055c338407b894a075c01d807b038603c203dc1d7007608cc0fe82b90506037c220844b00f60f5c24284a501e219ac210893b09561d5c6f786ab02e60bb401c83710a6a1c0c065407b83ae00ec14184a501e2) (ReplayFast.packedGroup 6 0x4ec0888198828b0a346ac81130b7605c209cc333065904d6146817e825b369c6d7835f198d04862488416823f17cc2a4407d8b92042a005c41b00fa172c14e8275092e32e468186ff0e02048405a85f10dd21a1400581df044e137c09a410b84f61134287810b0dfd04761ac86f682372e8400141158b8e11a41e1410d84d600040fb405d8cca038406e810301b602c424b800f00b9042e21a8d28801f003c0dc4109801e1f42081c00f116503e6007888c81ef003c46140f3801e2372076c00f11dd0376007884481b7003c45040d7801e21da068c00f1051030e007885e8183003c47340b1801e23f204fc00f11a1022e155849705ce1eb435a84b701ae17ac0aa406b853e01aa01bc48f053e18c405c8471019e03e46f587a9183627ac25b8dd10bfa0f7c3908037070206a2044c469023501ee12081d100f605ac18e8dc880f70ca4754405b8046057a02bc00f118621dc0d9888c80a7127c0fe4045801e011447d403d801e228401e88fa808f0a041618d5908760532022c3cf1165010600788fa807b18cc477402b8be60342007c07b001d005637f8540801f015c01e82870c7e11940228489002a014c007802b10ce01040c4889d00b6000c08a8897083e011c255405b80a6015c0228489007a062444e802b0082005443382870c7e1194007840f02a6011e02387570a6a1aac6f782ed01860bc401c806f059900f601e80530cd6228a00ac03d013e0224058800f00a600f400a866b04ae0b6416d805b12ba022c51c40b1813e00f4335805300560224522409f801e014c01e80150cd6095c16c802b12420b6c02d89010116246a044c2d9081e027a02bc053001e2062022c04500a7108402b808900a5027e00a82d9037e0a2c0ed82f6811301fc232809f0912022204fc02b11fd014e04f846300ae014c2448204813f015c04f4053801e00ac49e800f0182121c029409f801e20aa045c063070d022618b84aa80af19ac01ecdf5001f022c02b8089007a01ec00788a2811700ac020809f00ae022414f801506f600f403d83310116000c0f98e0501b5027e02b8089053e122400a802b00820dec01e807b066207a444e408b852e00ac0208ba50b76015c01e807b0116226a044c089007a01ec0bd4089805600f403d84a51dc220d4077807b005600f4452801500820dec43382af0cd6070c4518463050a022444e809f0eaa1e7425684ab07161014109409f81da2d544494089807a01ec00a802b00820dec433866b07c6228a02bc03d00f6011601588a4807b00f402b81090162122414f8cb90dfa1c143d4873b1ac617ac022846301123bcc2028003013e33aa022c03d016232e437e87a90212015c02282750912358c2f5829f09aa07cc001810b054d02c601580b104be0302058c02b008a23fa02bc03d008a015c244829f057e03da02bc02b0205011600a80450006062c0844045807a0bbc0158041007a0afc2528057008a381407780dd033d01160158041052e2e942dd8045007a108405880dd005623cc12f82e281bb015c00a803d04ea1d7c34584b501e502c601589791dc201f40584057852e00ac0208ba50b7600541bd8553007a0afc252800300ae0f042e8857303760374077810d0462047416487010d0a00ac0208015081e189c068836901890476015836a821b005413a875f0d160b2407981af023a018c0d34057857e015a085c4a1013e092a084c395007903de21080f6820723cc28b88fe81e72c7c01588b681bb0a5c117404589b200f607980dd0cd600f40708846807b03743358015005601041bd887904fa070c15780450c6202ec155803d116a072c1dd80910d6a1adc55886e30dde158409c82d1041100f602280dd0cd60054015804106f621e40818ba1000603b443086e70eaa108425782a7181600f45e841038cd6122403d88f100fa0b8c3ab86e910c23a146e540f382960112076c7a91bd627ac60d8dd1096e015404685610a950376015851d052e00ac0208ba5002a16ec022842109d2229c0de88bd011612d4001408b884217cc313878d0f2a1ea439e873b0e9a3bcc25783790595015e03d802b02060422022c0570116038401584631dc20112045c02b118d015e0158187118d00f62dd8260807715541378141038230a200ac0570912005401e810c802b00ec0708057011600ec00a803d0296223a045c0570912037401e803b002a000c0458275053e32e4382873b05c600ac0208887111207cc70283911105037602b803b002a0bbc045c03d1101015e0158891007b022c01d8015007a19ac06e802b0082122472f80ed01e63bcc25584ad0006101420f838b02162bfc3d686ab1bde09b402b882a8217208c13488e881e71d543ab87a90d562bfc136882281db1224096826d0d521aac3d4875715fe0b8c47140dd81ba00f601e808b0076005472f80ed0f5a1ed4355868b04da32e440e40ed85522bfc08f821b104500f60458489007600540ab814505b203b40b48463007a231412e887881db00ec00a808b0216051400184a105b2055c0158041017e18dc14b8ba51c0a2f1c2dd8421095e03cc57f83910f6a03b445c40f380760054045815709121084255843b095e00ac02088bd10e213a40a880f302d905160ab802b0082103c77984af08c6051446282a711d20efc12e8172828b00ac0208297041e2e92085c08b0076)))) (q (q (q (ReplayFast.packedGroup 6 0x3dc08182990076010413d8005006e011407682c50dfe37bc37e873d0fd200e46708435086e11b407986f501ae12fc07c8051036203ba022c03b008200f407b8013020500f6332800f8162003c00280e101ba0874081400f801e02c401d804101ee09ec0ab8103006e057407780570a9217fc0d8400f816200ec02080f704f6055c081841701ba09c401b800506ca03e437e87a9001d00ee31f8160806f00dc07b80db007a00ec076805d040201040b0865d034602c407c8cb90d1205aa01dc005007a0a4c02e80470c720af4251803b01f205040318225010d00ee01e803b0082017402384a3000a011423680f3154201bc01b80f70092036c2e4827505360d5c37e86ff0daa1ba46f7840103ba077c737810304a2072407d8535032e05dc001809d035e104c04782d6808f011401b80f7086a017406d82750162057c0688bf10006030425080a10ada063407c40458076017402080db0b9200dc07b8b150f4e1a2c65c804506ae02c407c84a3018900ee31f800508fa00f401b80f70cba09bc0b080b10b760a7c0258003018200ec0b285eb00cd00ee002803d0526011c01d80f880cf0ebc25080a1035619fa025c48f0be6104c36c403d806e03dc06d8275007a000c02580d1016100f601e80670c7e017425a816080cf00dc025867080bb00dc077404b806e03bc06b803701ee012c0db80c28097030c251803d01ae036c07e865d03ce01042f585c9006e03dc06d82d702d2104c08180cd000500f606b803701b603e402b80c1007a03f40e3823f048d00f6023803701ee066437e87a915fe00f40584047806e03dc14d80db04ea1b8406e403d806e03dc06d81990dfe37bc14d865d008200f40258003032e040c2e480468097197402080db006e03dc08885390a76066438086850dfa1bb436a829b021204ec2e48413067218ac31384f30bd617bc1fc87ef1d86158408b818e806f1994058803701f20014070804b01b900de02e82ad000a038406e80db0cca19ac05880410502172401b80d706f603cc236812302ea191201bc14901b619ac02085c90cca02c402e80050386038406e8ba10006030c07e82d518961b9c3ce8dcb007a168c03780f31816041401b40558cc2010201bc00900660912004c009117219bc04f40098012198c04f400991aa0024436829f006e232c24986550f6a1a2c37281b710a900de03585eb023e002414f8631013e21b4465883b0926019c05d888300e2207c23880cf006e01b46f587a9000622a44f58c1b0cae126402a8381011a1584699872100523432038c11f1076193c0388897021e03c2038c009023e04fc4fc809f044203ac466406b813e232c071800910da047c12e888309261f0409f89f9053e18c440f80b908e2033c3d48657043e03fc27c8563112e21540db80f50226396437f806b020214ec2d4814f00e20f8433986e2823f04fc469410f87ae047a004c13f013e234c13d800901fe080440f88cd025e03ae14f8efd0dfa1ea424b84d7096e043c2874009827e234c13d8149057e03ac09e883b092e105c4548009110615fc465413d827e234c14f809f057e04f440f853f02a103ae09f80ea82e30344001413f8cd2027a09ec0e3013d04be071883a823f027c14f827b058a1bf46d184770006047c4b48083084a0f4208fc11b11990026101886d112e002445c411b892e0aac6f587a91836195477f810f811a17ac27b800281eb002416381b710d9002645480091bfa02f440f814106c63b52078c11b11a903ae00185f3091e152413d88d281a3123c08f4069869a01a203bceb30065017602e8004809715fc0604005800a03aa007c16b0161001607880d1000a055403f80da800b1994007812f01a20584058815702060ddc3d68def0e0614d414384710c8a16ec3c480ed0f5e1a1437782a5001e070c0b98289000a05c43f9800301ae0ebc6bd8cbd01e5001606887030a6a0a1c23886450b761e2407681730002001406b8d7b01e6012c1b9400f81620ac407c82a902d61ebc3d886ef0dae01dc11b8103001e030c087852f19ca2c64046825100062e2402a80c10ada064a03bc0f9016205ac3d786ef0f5a37bc35587b5055218c414480d101720554238828715ee10fc322807700e207240e785c50b7a1be4081800f027a04fc07a417382e61994058815700de0344335804115ee1aa43d483770206073c0b58c0301f105ce33280b102ae01bc06882370206003c0b082a51d75001615d81e1000905c618d820b0b0d05ae57f80c082cf125c287415d81ee09ec081829905821c0434286ff1bde1b4437e873d0dda03bc78080f102be13ec076847d0fd22af401c816701ae35ec079816d075e05ac00185350b0e09440ae416d894618e465e845b0b7617742ea83510636133400186090b7105ae22883af04ca000c04f80950bee07ac060416781ee040c14c84fb01da2af407887e904f603bc0af804906ca03cc07c8ab908da35642dd80c3047a059c556416983aa380c1cc416182aa01040b080f082bf03dc058800f02bd058607b81610b7619740818299001e059632e80b102ae358c36c87b50826106c345800301da0cf477e80da82c31974058848301ee09bc00780d704ee057e2a48157892603020aac66b0081054e2648f1e82a3207c466805f1171053640e88bf168a23120a5c0f701f206d406141118536) (ReplayFast.packedGroup 6 0x28c0054009801200c40048035194201ec65340358012024c04f8dc0802f005c1fa80351905001608d8004811f14a4002408b85ce0012040c499000901fe24e800480fb0e7c002407589660012039c477000900ae05286150056090c6924071812e0012035c42b0009018613d816680ab06d4056405380e201ac648404b992a367404e8da0806b027402a8c7f024a321a018c09d011e015464e400b800a00c445d800b0cce2382005c08b107a012c46f800b043a22aa005c00b113200c445d80c11042022c01a883c809701d4018c09100962084045883d04f2001473f86fd0dfe046c35580308097001402588e100a619a446f4053811620f414e80051b46113406188d88097002c44c8005051e11dc05e808b107a0a7431c849b00a622ac0e782b70cbe237c17a8da3000623641d7804a801701fc45d808b107a001403988210016236404d88e100a622ac32f88df05ea01f40ad8002801701fc45d808b107a0a746d188df00c2002c4704073811620f403f88bb053a001404c88df00e62364040865f11c101ce002808b107a01fc45d829d0132237c03986fd02360184470407f800a039c410807f0cda237a045c08b01230054470408b80ce001407288bb01c6208446f8471053e09e4002810100be0a5403788d90b7637c40b8405380c2237c13d80530242000a029c06111be0a640028da311b20244085807d0b7614a444c40158cc60012009c08b10d6036c0018005016e21ec32f8013075e0014212865f1a9a21e400a8831089a1bf46f5887115aa1254434850f068a02340294015800a038c0cb80c5102a005443440139a9a21e44398c690f4e1a2c00982011cfe21a443381f1106102de045886b053e001405b883100ce21e46d1844d018621ca05bc005016e19a443c40b7811621ac14f800501b6000c13d8da3058a21cc06286fe8137030c65c408b800a033c0458873000a039c05b408b800a036c001809b000a035c00280e70116205206dc0db10d60014333887b01ba2e8441840dd81b6000443540db800a198c43d8d650f661aec06d82111061036e00280e3024e205206bc66710f5033e336887881370394418406990ae2164431884d03f601a2043c3a707c9020e0fa88c6801300246e28c9f013636fa004c0830012021c6e64083994a020c65440b185e600f2056c27b045100ee5868210800f04b401d8006802f005c6cc8d9b013e324a04bc4bb0079010e67a8cf307b6334a00bc017013a01546474017992200246cb4011802231ec0668d41015a340469c8043002e351a021c0cd1a82004463d80ab1a2e3b9469c40178c3e3b9c6a24011819a350404b8011066a350c3118d450c42351c69c83f71a2e02a47738d00802334f40088503003634aa008cd3d002e34ec06a80c9196a0d7c0088097019a350402187171c52106c0584043819e029c04b4017802e006468b401781aa03346a080a91a023b8c00b8043000a126417040d58976001204bc0cd1a82007469e80971a86023c2cf80c8819f03342098d40819b12e400240c581c60b9c40a40c382361bf2060c0e7000902ee337800480ef01dc01e40b7968a2052059c813036a205a058c30305c9029e1818e8e80130c8400440a3871a0022050c4230011027e18e8008813b0c9c004409b862a002204bc3130011024e1888008811f0c34004408786160022041c307001101ee182800880e30cac004406d86520022035c3250011019e334800480c3197c002405d88e2025a02bc217108d015618c800880a30e5c4f5404b84e6116a024c1d30c0e16c40518ddc808f11d4002404588e60012020c0a7008202a40568c788083344467e80ab18ed00f603d8349001100ee1b08aee806f10a4002402f81c60012012c589034d00060728000804300bc004400f868e026c0044007825a330c1ae8cc4800b000407b8007006e001401280b1053e003c03080ed0042368c0204021800a001c01b800f00c203b420d82b5000203dc01280b1053e055c0e7803b0b76012c36c80030bd619fc0508021046900ee0078007000a00dc14786370e62120c15a80250162055c00080f7039e13fc76980d70a5609dc2a480d10bd6000c05081d3028e109c11a4025800e00dc002800f00c207c411d865d000a001c01b806101da000407b804104f602dc08a87a70bd61a2c04380f902961e7a007c0ef00030554002800f0006009405880e101ba00dc0038237055a073c129879d000200ec0b180ec8077001431f8037000e08dc15681cf051e02f41da8baf01ae07140a180a319fe183c30385af099a031c0c140018c7e00dc0038237039e001414780bd02b20e8c000810d03f2031c04185df0a5a00f40764025806e001c11b860d03fd003e00280e101ba2e840588055000a038406e8ba10162003c0768413006e001c11b82ad039e0a3c31f803b0e6a079403785af045a0094269403d975e035a01dc4690c5e0ea40498491017637ac39e872101aa0f9c1bf80c0801f00dc0038005017a0a3c6fc823702c5001e01d8041020600dc01e80f7053209ec16286fd0e021cf47238685008e057400780030bee02542098ab5016618a40038e9f07da10f41f5400f807a00ec0208037008a03b40ae800501de03dc081829904f60b1438086850dfe37bc007804901e635ec06b83650295012623e80bd075e020c0b64047807a)) (q (ReplayFast.packedGroup 5 0x20c006400580a202ec0338015011e00140bc8031006a015c24981fb04f62fc2002c0bb01d20014010806501aa0efc0214005802a00144318005002a01440344005800a006c028c0bb011e014441c857f1101014605d808f00a2369441983c5059101462bf817d0dfa1134033888e800b005405d808f0106019c4248005118d010e4c181c719dd006e05d801500ca023c06a8067003615842c88043006205e2021ccef1b4a2fa4041401b819a02ec010801500ca0354029805102f233c467a8cf9047a08fc101801b003a00646768cf30086334c27e80a701521c746678ec303de046406481810252168467b405180ce02ec00a808f01aa01940188cf90ada2204447883304f60142018c057006a096c02a827b006100d601a883880a7033403380bb002a019404780d500a601642bf856d1b4a33e402b80ad10710166032817918ea33d4055807d118d014e00a8891019a019c05d806501aa014c63a8cf50156220444780611065014e03380bb002a015c440827b04b600c604b88328043023c06a803300a600c402c802101420334654405380b2005c265809f019a014a02cc015082900d602c8880800b125406c82c902f2001402c8034805708f401540a39082211c42481cd1071027e00b84c90a45027615a81a5073501f603e827b11fd01f64248e7f053a034a00bc0cd00fa005c04dc0d5001101f60668033002e01f419f804780fa147c023407d80fa00ca00bc01d019a005a04cc1b70113231c45f88c50b8e17cc0444017813238fc00b4099802e142403e8047808e14842668545096101c6066880e802f033400b8053806601c200bc5090a46139406a85a1003a00a406680168097014c025406d819a00f2008c06d18fa004409b8d4e80db01b464d8133191901b60988c5280130d04004405380a6324c0368d9a812303546cd408f817622f404780bb00ce00540488003005e23ac068812704f624da048c003012229845d089668123024454282f512ed02465d080d104f625d2047c08f017622f2047c06711d20054475827b053e0b1437f808f005e0244045882281230a7c6d188e2811f019c05d8091053e368c04c808d04f60b1437f8def0dfa1ea403a80cd00ce02ec06a884101163ac448185eb1ac610d4109808e813309ec14f82c50e02391c37f80cd00ce02ec06a806110820ebc0458903011e38c403780c7015e02c204bc035000a0b12034c069105d024e30a850d0c2216dc1154091855622f4474827b1b4639fc4718005800a1bf2047c96712d625d414f827b08da368c16288410dfe37bc3848b1512b616ec047407b80fe037a01ac8331102223c0f188888063) (ReplayFast.packedGroup 4 0x3540384005819a03542d080768003001400080cd001a001400a802f00ce006c40e88c711022314154814d08e218c405c802f00fe035402282e1000604ac209848f1a3a002c02687ad02de33246f7805d0e060e9c08e401b800a00bc00a807f00ce003411c801b105a205c40980b3105613ec13d8825030a0b84001401b800a005411c80d5005e01fc033800d005a02fc13c82c50dfe1c043558e470036011417080030826049c3c080b510c6020c47f808d012a01bc03c8295010a04ac02e88b7114a16ec01f800b07620ad409a816f013a1154048401b84f2005411c82c50dfa1ea402f8020801b001400a802f019a019c0188239001a204c431884d10c2017c00d885a8063019c40e88c7110223140a6801b85520354022801b0006104c24784ef1a3a17cc28d87ad0f5e003c02e8e2305d6021a00dc08b0f5a006a006c005005e0054033800d105a205c059882b015a023a006c0150472017c13c82c50dfa1ea4006802191e6006c444400d802a08e413c82c50dfa1ea437f8067001a000c04588ff111e006e57f808e801b001400a823904f20b1437f86ab01aa00bc0668067017e104c093808311fe110c238808515ee04ac4528039007e01bc005814502de366c6d5804104321152002c08f01760054033800510c623fc4488849118e))) (q (q (ReplayFast.packedGroup 3 0xdc0238eb2800b003406a800f006e00f400680d5001e00dc0028589003a0022007c0cd00020dec0028011005e003c2c4805b0135003e000801501aa012c0078e170052004c429819110c50046006808100020dec0028073017a005c26484cb020e006c00f8523002208f40668048803f005c04083b30002035401b806d0b12007400f83fa803b016c000401b801a0074019803701020ecc00c83fa801b00041bd800500ce00bc001801b002e132c006809f0b12016c1c1801b00d6008400a80a30026104c01d80888043005400984130131003606a800d00d9006e00d882f0076214a00dce1710a60bd4430400d8066) (ReplayFast.packedGroup 2 0xe008800f00020054013802905f6016c00182b3012604e2008c00f001b001405e8001002a08f411f82b3051e073c5f0802705fa0bec06583530019000e001802f002a00aa007c0d5001e0334004400f819a000400785a10b120e0a007c0d5067d003603a8073017a054c2da400581aa003400280330036)) (q (ReplayFast.packedGroup 1 0x33400082b900f6006404d400581d2000e00180330002033406a803d001200a401185a10049000e007800d0002000c0e0800501aa166c02780070015) (ReplayFast.packedGroup 0 0xbb0006008c0018001000a0ae4013807a8007000c074800100c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27691 : (runProg 6 (evenMask 217) (s27691,get4 s27691 0) p27691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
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
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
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
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h60 h64 h67 h72 h76 h80 h84 h98 h103 h120 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s27691 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4553,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1359,(R Z5482 u103 103),Z1359,Z1359⟩,⟨Z2240,(R Z6537 u98 98),Z2240,Z2240⟩,Z3025⟩,⟨⟨Z478,(R (R Z4815 u8 8) u72 72),Z478,Z478⟩,⟨(R u29 Z1507 29),Z5806,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),Z6798,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3328⟩,⟨⟨Z907,Z5060,Z907,Z907⟩,⟨(R (R Z1812 u97 97) u103 103),Z6084,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u49 Z2590 49),Z7203,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3616⟩,⟨⟨Z1154,(R Z5315 u84 84),Z1154,Z1154⟩,⟨Z1993,Z6372,Z1993,Z1993⟩,⟨(R u120 Z2867 120),Z7570,(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R Z4759 u8 8) u72 72),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1396,Z5545,Z1396,Z1396⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6578,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,(R u60 Z3060 60)⟩,⟨⟨Z557,(R (R Z4833 u8 8) u72 72),Z557,Z557⟩,⟨(R u29 Z1564 29),Z5966,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),(R Z6841 u98 98),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3385⟩,⟨⟨(R u67 Z982 67),Z5126,(R u67 Z982 67),(R u67 Z982 67)⟩,⟨Z1833,Z6140,Z1833,Z1833⟩,⟨(R u120 Z2666 120),(R Z7345 u28 28),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3668⟩,⟨⟨Z1192,(R Z5356 u84 84),Z1192,Z1192⟩,⟨(R u120 Z2068 120),Z6414,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u128 (R u120 Z2884 120) 128),Z7667,(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩,Z3875⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z4777 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u29 Z1468 29),Z5623,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z6622,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z671,(R (R Z4853 u8 8) u72 72),Z671,Z671⟩,⟨(R (R Z1627 u16 16) u28 28),Z6002,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2497 49),Z6955,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3489⟩,⟨⟨(R u93 Z1070 93),(R Z5198 u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1866 u98 98),Z6204,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2757 u56 56),Z7505,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3719⟩,⟨⟨(R u120 Z1231 120),(R Z5397 u84 84),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2156,(R Z6456 u98 98),Z2156,Z2156⟩,⟨Z2952,(R Z7734 u98 98),Z2952,Z2952⟩,(R (R Z4009 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z325 u3 3) u8 8),(R (R (R Z4797 u8 8) u72 72) u84 84),(R (R Z325 u3 3) u8 8),(R (R Z325 u3 3) u8 8)⟩,⟨(R u93 Z1490 93),(R Z5731 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z6676,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 Z3294 128)⟩,⟨⟨(R u80 Z806 80),(R (R Z4875 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1723,Z6048,Z1723,Z1723⟩,⟨(R u113 Z2549 113),Z7088,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3550⟩,⟨⟨Z1124,Z5249,Z1124,Z1124⟩,⟨Z1940,Z6274,Z1940,Z1940⟩,⟨Z2787,Z7533,Z2787,Z2787⟩,Z3765⟩,⟨⟨Z1335,Z5441,Z1335,Z1335⟩,⟨Z2206,(R Z6502 u28 28),Z2206,Z2206⟩,(R Z2994 u124 124),Z4183⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4593,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1381 u28 28),Z5497,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u60 Z2245 60),(R Z6544 u98 98),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3042⟩,⟨⟨(R (R Z508 u73 73) u76 76),(R (R Z4819 u8 8) u72 72),(R (R Z508 u73 73) u76 76),(R (R Z508 u73 73) u76 76)⟩,⟨(R u93 Z1527 93),Z5841,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2385 45),Z6810,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3337⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u84 84),(R Z5087 u84 84),(R (R (R Z933 u66 66) u81 81) u84 84),(R (R (R Z933 u66 66) u81 81) u84 84)⟩,⟨Z1821,Z6096,Z1821,Z1821⟩,⟨(R u113 Z2604 113),Z7208,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3620⟩,⟨⟨Z1165,(R Z5321 u84 84),Z1165,Z1165⟩,⟨Z2001,Z6382,Z2001,Z2001⟩,⟨(R u128 (R u120 Z2871 120) 128),(R Z7585 u28 28),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩,Z3854⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z4763 u8 8) u72 72),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1406,Z5557,Z1406,Z1406⟩,⟨Z2273,Z6586,Z2273,Z2273⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨(R u12 Z569 12),(R (R Z4839 u8 8) u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1568 29),Z5978,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2457 u16 16),Z6856,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3451⟩,⟨⟨Z993,Z5136,Z993,Z993⟩,⟨Z1837,Z6154,Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z7390,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3684⟩,⟨⟨Z1198,(R Z5375 u84 84),Z1198,Z1198⟩,⟨(R u45 Z2084 45),Z6424,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),(R Z7702 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3880⟩⟩,⟨⟨⟨Z293,(R (R Z4783 u8 8) u72 72),Z293,Z293⟩,⟨(R u29 Z1473 29),(R Z5655 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z6636,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3183⟩,⟨⟨(R u80 Z709 80),(R (R Z4859 u8 8) u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6010,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2508 113),Z7009,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3500⟩,⟨⟨Z1095,(R Z5214 u103 103),Z1095,Z1095⟩,⟨(R Z1870 u98 98),Z6214,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2768,(R (R Z7512 u28 28) u98 98),Z2768,Z2768⟩,Z3735⟩,⟨⟨Z1254,(R Z5411 u84 84),Z1254,Z1254⟩,⟨Z2160,Z6464,Z2160,Z2160⟩,⟨(R u60 Z2959 60),(R Z7748 u98 98),(R u60 Z2959 60),(R u60 Z2959 60)⟩,(R (R (R Z4019 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z4801 u8 8) u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1494 93),Z5754,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2335 45),Z6682,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1736,Z6056,Z1736,Z1736⟩,⟨(R u113 Z2555 113),Z7092,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3564⟩,⟨⟨Z1134,Z5270,Z1134,Z1134⟩,⟨Z1966,Z6288,Z1966,Z1966⟩,⟨Z2804,Z7537,Z2804,Z2804⟩,Z3773⟩,⟨⟨Z1342,Z5447,Z1342,Z1342⟩,⟨Z2212,(R Z6510 u28 28),Z2212,Z2212⟩,(R Z2998 u124 124),(R Z4265 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4647 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1385 u28 28),Z5530,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u60 Z2250 60),(R Z6552 u98 98),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R Z3046 u124 124)⟩,⟨⟨(R u12 Z518 12),(R (R Z4825 u8 8) u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1533 93),(R Z5910 u28 28),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2395 45),Z6821,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3352⟩,⟨⟨Z954,Z5103,Z954,Z954⟩,⟨Z1825,Z6118,Z1825,Z1825⟩,⟨(R u113 Z2614 113),Z7265,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3639⟩,⟨⟨Z1172,(R Z5331 u84 84),Z1172,Z1172⟩,⟨Z2035,Z6392,Z2035,Z2035⟩,⟨(R u128 (R u120 Z2875 120) 128),(R Z7636 u28 28),(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R (R Z4769 u8 8) u72 72),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨Z1410,(R Z5564 u103 103),Z1410,Z1410⟩,⟨(R (R Z2293 u76 76) u124 124),Z6604,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R (R Z4843 u8 8) u72 72),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1582 93),(R Z5986 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6887,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3458⟩,⟨⟨Z1001,Z5159,Z1001,Z1001⟩,⟨Z1852,Z6172,Z1852,Z1852⟩,⟨(R u113 Z2726 113),Z7492,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3699⟩,⟨⟨Z1202,(R Z5381 u84 84),Z1202,Z1202⟩,⟨(R u109 Z2115 109),Z6432,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2927 113),(R Z7709 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R (R Z4787 u8 8) u72 72) u84 84),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u29 Z1477 29),Z5679,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z6648,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3229⟩,⟨⟨Z724,(R (R Z4863 u8 8) u72 72),Z724,Z724⟩,⟨(R u80 Z1649 80),Z6018,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2523 49),Z7054,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3528⟩,⟨⟨Z1107,Z5221,Z1107,Z1107⟩,⟨(R u109 Z1905 109),Z6238,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2773 120),(R Z7517 u28 28),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3741⟩,⟨⟨(R u93 Z1287 93),Z5420,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2184 u98 98),Z6474,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2978,Z7789,Z2978,Z2978⟩,(R (R Z4029 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u12 Z460 12),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1498 93),(R Z5762 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2339 45),Z6696,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4887 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R Z1787 u3 3),(R Z6064 u98 98),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u49 Z2576 49),(R Z7120 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3578⟩,⟨⟨Z1140,Z5284,Z1140,Z1140⟩,⟨Z1974,Z6356,Z1974,Z1974⟩,⟨(R u120 Z2815 120),Z7542,(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3795⟩,⟨⟨Z1348,(R Z5456 u103 103),Z1348,Z1348⟩,⟨Z2221,(R Z6518 u28 28),Z2221,Z2221⟩,(R u60 Z3004 60),Z4319⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R Z4755 u8 8) u72 72),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1392,Z5540,Z1392,Z1392⟩,⟨(R u12 Z2255 12),(R Z6564 u98 98),(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R Z3050 u124 124)⟩,⟨⟨Z525,(R (R Z4829 u8 8) u72 72),Z525,Z525⟩,⟨(R u29 Z1554 29),Z5958,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),(R Z6832 u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3373⟩,⟨⟨(R Z962 u3 3),Z5114,(R Z962 u3 3),(R Z962 u3 3)⟩,⟨Z1829,(R Z6130 u98 98),Z1829,Z1829⟩,⟨Z2626,(R Z7309 u28 28),Z2626,Z2626⟩,Z3645⟩,⟨⟨Z1180,(R Z5343 u84 84),Z1180,Z1180⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6406 u28 28),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u128 (R u120 Z2880 120) 128),(R Z7645 u98 98),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩,Z3866⟩⟩,⟨⟨⟨Z247,(R (R Z4773 u8 8) u72 72),Z247,Z247⟩,⟨(R (R Z1462 u76 76) u124 124),Z5596,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2300 45),Z6612,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4849 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1593 93),Z5994,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6950,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,Z3464⟩,⟨⟨Z1042,(R Z5171 u103 103),Z1042,Z1042⟩,⟨Z1862,(R Z6190 u28 28),Z1862,Z1862⟩,⟨Z2743,(R Z7501 u28 28),Z2743,Z2743⟩,Z3710⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R Z5388 u84 84),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2147,Z6444,Z2147,Z2147⟩,⟨Z2942,(R Z7725 u28 28),Z2942,Z2942⟩,(R (R Z3983 u8 8) u72 72)⟩⟩,⟨⟨⟨Z320,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z320,Z320⟩,⟨(R u93 Z1486 93),Z5723,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z6660,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 Z3242 128)⟩,⟨⟨(R Z748 u16 16),(R (R Z4869 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6030,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),(R Z7084 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3542⟩,⟨⟨Z1116,Z5238,Z1116,Z1116⟩,⟨Z1934,(R Z6252 u28 28),Z1934,Z1934⟩,⟨Z2777,(R Z7525 u98 98),Z2777,Z2777⟩,Z3760⟩,⟨⟨Z1316,Z5429,Z1316,Z1316⟩,⟨Z2197,Z6484,Z2197,Z2197⟩,⟨Z2990,Z7835,Z2990,Z2990⟩,Z4139⟩⟩,⟨⟨⟨(R u12 Z471 12),(R (R Z4811 u8 8) u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1503 29),(R Z5795 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2360 109),Z6771,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4893 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1799,Z6072,Z1799,Z1799⟩,⟨(R u49 Z2586 49),Z7148,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3596⟩,⟨⟨Z1145,Z5297,Z1145,Z1145⟩,⟨Z1983,(R Z6364 u98 98),Z1983,Z1983⟩,⟨(R u120 Z2822 120),Z7547,(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3813⟩,⟨⟨Z1355,Z5471,Z1355,Z1355⟩,⟨Z2236,(R Z6528 u28 28),Z2236,Z2236⟩,Z3011,Z4443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4555,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1360,(R Z5486 u103 103),Z1360,Z1360⟩,⟨Z2241,(R Z6538 u98 98),Z2241,Z2241⟩,Z3037⟩,⟨⟨Z504,(R (R Z4816 u8 8) u72 72),Z504,Z504⟩,⟨(R u29 Z1508 29),Z5816,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),Z6799,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3331⟩,⟨⟨Z927,(R Z5065 u103 103),Z927,Z927⟩,⟨Z1818,Z6086,Z1818,Z1818⟩,⟨(R u49 Z2591 49),(R Z7204 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3617⟩,⟨⟨Z1155,(R Z5316 u84 84),Z1155,Z1155⟩,⟨Z1995,Z6376,Z1995,Z1995⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7571,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩,Z3824⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1401,(R Z5551 u103 103),Z1401,Z1401⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6580,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,(R u60 Z3066 60)⟩,⟨⟨(R u67 Z558 67),(R (R Z4836 u8 8) u72 72),(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u29 Z1565 29),Z5968,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2424 109),(R Z6842 u98 98),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3388⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z5127,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1834,Z6146,Z1834,Z1834⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z7350 u28 28),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3672⟩,⟨⟨Z1195,(R Z5362 u84 84),Z1195,Z1195⟩,⟨(R u120 Z2073 120),Z6416,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2885 120),Z7680,(R u120 Z2885 120),(R u120 Z2885 120)⟩,Z3876⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z4778 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1469 29),Z5624,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z6624,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z694 u16 16),(R (R Z4854 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6004,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z6982 u28 28) u98 98),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3495⟩,⟨⟨(R u93 Z1077 93),(R (R Z5200 u84 84) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1867 u98 98),Z6208,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u120 Z2762 120),Z7506,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3722⟩,⟨⟨(R u120 Z1236 120),(R Z5402 u84 84),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2157,Z6458,Z2157,Z2157⟩,⟨Z2953,(R Z7735 u98 98),Z2953,Z2953⟩,(R (R Z4011 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u67 Z343 67),(R (R (R Z4798 u8 8) u72 72) u84 84),(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u93 Z1491 93),Z5736,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),Z6678,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨(R u80 Z807 80),(R (R (R Z4876 u8 8) u72 72) u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1733,Z6050,Z1733,Z1733⟩,⟨(R u113 Z2550 113),Z7089,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3559⟩,⟨⟨Z1127,(R Z5250 u103 103),Z1127,Z1127⟩,⟨Z1943,Z6278,Z1943,Z1943⟩,⟨Z2801,Z7534,Z2801,Z2801⟩,Z3767⟩,⟨⟨Z1336,Z5443,Z1336,Z1336⟩,⟨Z2209,(R Z6504 u28 28),Z2209,Z2209⟩,(R Z2995 u124 124),Z4187⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4595,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1382 u28 28),Z5523,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u12 Z2246 12),(R Z6546 u98 98),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3043⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R (R Z4820 u8 8) u72 72),(R (R (R Z509 u66 66) u73 73) u76 76),(R (R (R Z509 u66 66) u73 73) u76 76)⟩,⟨(R u93 Z1528 93),Z5852,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2386 45),Z6811,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3339⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5088,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1822,Z6106,Z1822,Z1822⟩,⟨(R u113 Z2605 113),Z7209,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3632⟩,⟨⟨Z1167,(R Z5326 u84 84),Z1167,Z1167⟩,⟨Z2030,Z6384,Z2030,Z2030⟩,⟨(R u120 Z2872 120),Z7608,(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z3856⟩⟩,⟨⟨⟨(R u67 Z139 67),(R (R Z4766 u8 8) u72 72),(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1407,Z5558,Z1407,Z1407⟩,⟨Z2279,Z6588,Z2279,Z2279⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨(R u12 Z574 12),(R (R Z4840 u8 8) u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1569 29),Z5980,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6857,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3452⟩,⟨⟨Z995,Z5139,Z995,Z995⟩,⟨Z1838,Z6156,Z1838,Z1838⟩,⟨(R u113 Z2714 113),Z7489,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3689⟩,⟨⟨Z1199,(R Z5376 u84 84),Z1199,Z1199⟩,⟨(R u45 Z2096 45),Z6426,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u49 Z2902 49),(R Z7705 u28 28),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3881⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z4784 u8 8) u72 72) u84 84),(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u29 Z1474 29),Z5661,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),Z6638,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u80 Z710 80),(R (R (R Z4860 u8 8) u72 72) u103 103),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z6012,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),Z7029,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3501⟩,⟨⟨Z1099,Z5215,Z1099,Z1099⟩,⟨Z1871,Z6216,Z1871,Z1871⟩,⟨Z2770,(R Z7513 u28 28),Z2770,Z2770⟩,Z3737⟩,⟨⟨(R u29 Z1255 29),(R Z5417 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2162,Z6468,Z2162,Z2162⟩,⟨(R u60 Z2962 60),(R Z7761 u98 98),(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R (R Z4023 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R (R Z4802 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1495 93),Z5759,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),Z6683,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R (R Z4882 u8 8) u72 72) u103 103),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1765,(R Z6058 u28 28),Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z7093,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3566⟩,⟨⟨Z1135,(R Z5277 u103 103),Z1135,Z1135⟩,⟨(R Z1971 u98 98),Z6350,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2805,Z7539,Z2805,Z2805⟩,Z3774⟩,⟨⟨Z1344,Z5448,Z1344,Z1344⟩,⟨Z2213,(R Z6512 u28 28),Z2213,Z2213⟩,Z2999,(R Z4273 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R Z4752 u8 8) u72 72) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1388,Z5531,Z1388,Z1388⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6554 u98 98),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u12 Z519 12),(R (R Z4826 u8 8) u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1534 93),Z5935,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2396 45),Z6822,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3353⟩,⟨⟨(R Z957 u3 3),Z5106,(R Z957 u3 3),(R Z957 u3 3)⟩,⟨Z1826,Z6120,Z1826,Z1826⟩,⟨(R u113 Z2615 113),Z7285,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3641⟩,⟨⟨Z1174,(R (R Z5332 u84 84) u103 103),Z1174,Z1174⟩,⟨Z2041,Z6396,Z2041,Z2041⟩,⟨(R u120 Z2876 120),(R Z7637 u28 28),(R u120 Z2876 120),(R u120 Z2876 120)⟩,Z3861⟩⟩,⟨⟨⟨(R (R (R (R Z193 u66 66) u72 72) u76 76) u84 84),(R (R Z4770 u8 8) u72 72),(R (R (R (R Z193 u66 66) u72 72) u76 76) u84 84),(R (R (R (R Z193 u66 66) u72 72) u76 76) u84 84)⟩,⟨Z1411,(R Z5565 u103 103),Z1411,Z1411⟩,⟨(R (R Z2294 u76 76) u124 124),Z6606,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z4844 u8 8) u72 72),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1590 93),(R Z5988 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6946,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,Z3460⟩,⟨⟨Z1002,Z5163,Z1002,Z1002⟩,⟨Z1853,Z6180,Z1853,Z1853⟩,⟨Z2731,Z7493,Z2731,Z2731⟩,Z3703⟩,⟨⟨Z1203,(R (R Z5382 u84 84) u103 103),Z1203,Z1203⟩,⟨(R u109 Z2121 109),Z6434,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),(R Z7710 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R (R Z4788 u8 8) u72 72) u84 84),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u29 Z1483 29),(R Z5717 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),Z6654,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z745 u16 16),(R (R Z4866 u8 8) u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u128 Z1650 128),Z6020,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u49 Z2524 49),Z7060,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3531⟩,⟨⟨Z1108,(R Z5227 u103 103),Z1108,Z1108⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),Z6242,(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,⟨(R u120 Z2774 120),(R Z7522 u98 98),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3756⟩,⟨⟨(R u93 Z1293 93),(R Z5423 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2185,Z6476,Z2185,Z2185⟩,⟨Z2979,Z7797,Z2979,Z2979⟩,(R (R Z4031 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u12 Z462 12),(R (R Z4806 u8 8) u72 72),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1499 93),Z5772,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),Z6704,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3317⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4888 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1788 u3 3),Z6066,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u49 Z2577 49),Z7137,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3589⟩,⟨⟨Z1142,(R Z5286 u103 103),Z1142,Z1142⟩,⟨(R Z1975 u98 98),(R Z6358 u28 28),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u120 Z2817 120),Z7543,(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3799⟩,⟨⟨Z1349,Z5463,Z1349,Z1349⟩,⟨Z2223,(R Z6520 u28 28),Z2223,Z2223⟩,(R u60 Z3005 60),(R Z4391 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z4756 u8 8) u72 72),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1393,Z5542,Z1393,Z1393⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6570,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,Z3051⟩,⟨⟨Z531,(R (R (R Z4830 u8 8) u72 72) u103 103),Z531,Z531⟩,⟨(R u29 Z1555 29),Z5960,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2411 109),(R Z6833 u28 28),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3375⟩,⟨⟨(R u67 Z979 67),Z5115,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1830,Z6134,Z1830,Z1830⟩,⟨Z2628,Z7311,Z2628,Z2628⟩,Z3649⟩,⟨⟨Z1181,(R Z5353 u84 84),Z1181,Z1181⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z6408 u28 28),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u128 (R u120 Z2881 120) 128),Z7660,(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩,Z3868⟩⟩,⟨⟨⟨Z255,(R (R Z4774 u8 8) u72 72),Z255,Z255⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5599,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2301 45),Z6614,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4850 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1594 93),Z5996,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6951,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3465⟩,⟨⟨(R u29 Z1044 29),Z5176,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1863,(R Z6192 u28 28),Z1863,Z1863⟩,⟨Z2752,(R Z7502 u98 98),Z2752,Z2752⟩,Z3713⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R Z5389 u84 84),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2150,(R Z6450 u28 28),Z2150,Z2150⟩,⟨Z2946,(R Z7727 u28 28),Z2946,Z2946⟩,(R (R Z3999 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u8 8),(R (R (R Z4792 u8 8) u72 72) u84 84),(R (R Z321 u3 3) u8 8),(R (R Z321 u3 3) u8 8)⟩,⟨(R u93 Z1487 93),Z5724,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z6664,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3263⟩,⟨⟨(R u80 Z755 80),(R (R Z4870 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6034,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),(R Z7085 u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3545⟩,⟨⟨Z1117,(R Z5239 u103 103),Z1117,Z1117⟩,⟨Z1935,Z6262,Z1935,Z1935⟩,⟨Z2779,(R Z7527 u98 98),Z2779,Z2779⟩,Z3762⟩,⟨⟨(R Z1329 u28 28),Z5430,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2198,Z6488,Z2198,Z2198⟩,⟨Z2991,Z7844,Z2991,Z2991⟩,Z4143⟩⟩,⟨⟨⟨(R u12 Z472 12),(R (R Z4812 u8 8) u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1504 29),Z5800,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2361 109),Z6794,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3321⟩,⟨⟨Z883,(R (R Z4896 u8 8) u72 72),Z883,Z883⟩,⟨(R u67 Z1800 67),Z6078,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u49 Z2587 49),Z7165,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3613⟩,⟨⟨Z1146,Z5312,Z1146,Z1146⟩,⟨Z1984,Z6366,Z1984,Z1984⟩,⟨Z2828,Z7552,Z2828,Z2828⟩,Z3816⟩,⟨⟨Z1356,Z5474,Z1356,Z1356⟩,⟨Z2237,(R Z6533 u98 98),Z2237,Z2237⟩,Z3015,Z4519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),(R Z4589 u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1376,(R Z5487 u103 103),Z1376,Z1376⟩,⟨Z2242,(R Z6540 u98 98),Z2242,Z2242⟩,Z3038⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u76 76),(R (R Z4817 u8 8) u72 72),(R (R (R Z506 u66 66) u73 73) u76 76),(R (R (R Z506 u66 66) u73 73) u76 76)⟩,⟨(R u29 Z1509 29),(R Z5837 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),(R Z6807 u28 28),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3333⟩,⟨⟨(R (R (R Z930 u66 66) u81 81) u84 84),(R Z5076 u84 84),(R (R (R Z930 u66 66) u81 81) u84 84),(R (R (R Z930 u66 66) u81 81) u84 84)⟩,⟨Z1819,Z6088,Z1819,Z1819⟩,⟨(R u113 Z2602 113),Z7206,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3618⟩,⟨⟨Z1158,(R Z5317 u84 84),Z1158,Z1158⟩,⟨Z1996,Z6378,Z1996,Z1996⟩,⟨(R u120 Z2869 120),(R Z7580 u28 28),(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z4761 u8 8) u72 72),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1402,Z5552,Z1402,Z1402⟩,⟨Z2269,Z6582,Z2269,Z2269⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R (R Z561 u73 73) u76 76),(R (R Z4837 u8 8) u72 72),(R (R Z561 u73 73) u76 76),(R (R Z561 u73 73) u76 76)⟩,⟨(R u29 Z1566 29),Z5974,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,Z6848,Z2435,Z2435⟩,Z3434⟩,⟨⟨Z990,Z5129,Z990,Z990⟩,⟨Z1835,Z6148,Z1835,Z1835⟩,⟨(R u49 Z2682 49),(R Z7351 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3675⟩,⟨⟨Z1196,(R Z5373 u84 84),Z1196,Z1196⟩,⟨(R (R Z2078 u72 72) u103 103),Z6418,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u128 (R u120 Z2886 120) 128),(R (R Z7689 u28 28) u98 98),(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩,Z3878⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z4779 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1471 29),Z5652,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2316 109),Z6632,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z695 u16 16),(R (R Z4857 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6006,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2506 113),(R Z6984 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3496⟩,⟨⟨(R u93 Z1083 93),Z5209,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1868 u98 98),Z6210,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u120 Z2763 120),Z7509,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3724⟩,⟨⟨(R u120 Z1242 120),(R Z5403 u84 84),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2158,Z6460,Z2158,Z2158⟩,⟨(R u60 Z2957 60),(R Z7741 u98 98),(R u60 Z2957 60),(R u60 Z2957 60)⟩,(R (R Z4015 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z4799 u8 8) u72 72),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u93 Z1492 93),Z5742,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),Z6680,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨(R u80 Z813 80),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1734,Z6052,Z1734,Z1734⟩,⟨(R u113 Z2552 113),Z7090,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3561⟩,⟨⟨Z1132,Z5259,Z1132,Z1132⟩,⟨Z1945,Z6280,Z1945,Z1945⟩,⟨Z2802,Z7535,Z2802,Z2802⟩,Z3769⟩,⟨⟨Z1337,Z5445,Z1337,Z1337⟩,⟨Z2210,(R Z6506 u28 28),Z2210,Z2210⟩,(R Z2996 u124 124),Z4219⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4623 u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1383 u28 28),(R Z5524 u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u60 Z2248 60),(R Z6548 u98 98),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3044⟩,⟨⟨Z512,(R (R Z4821 u8 8) u72 72),Z512,Z512⟩,⟨(R u93 Z1531 93),Z5879,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2393 45),(R Z6818 u28 28),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3341⟩,⟨⟨Z936,Z5089,Z936,Z936⟩,⟨Z1823,Z6114,Z1823,Z1823⟩,⟨(R u113 Z2612 113),(R Z7240 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3633⟩,⟨⟨Z1169,(R Z5328 u84 84),Z1169,Z1169⟩,⟨Z2031,Z6386,Z2031,Z2031⟩,⟨(R u120 Z2873 120),Z7612,(R u120 Z2873 120),(R u120 Z2873 120)⟩,Z3858⟩⟩,⟨⟨⟨Z141,(R (R Z4767 u8 8) u72 72),Z141,Z141⟩,⟨Z1408,(R Z5559 u103 103),Z1408,Z1408⟩,⟨(R Z2290 u76 76),Z6592,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3105⟩,⟨⟨(R u12 Z580 12),(R (R (R Z4841 u8 8) u72 72) u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1580 93),Z5982,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6863,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3454⟩,⟨⟨Z996,Z5147,Z996,Z996⟩,⟨Z1849,Z6158,Z1849,Z1849⟩,⟨(R u113 Z2719 113),(R Z7490 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3690⟩,⟨⟨Z1200,(R Z5377 u84 84),Z1200,Z1200⟩,⟨Z2107,Z6428,Z2107,Z2107⟩,⟨(R u49 Z2907 49),(R Z7706 u28 28),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3882⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z4785 u8 8) u72 72) u84 84),(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u29 Z1475 29),Z5674,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2320 109),Z6640,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3209⟩,⟨⟨(R u80 Z712 80),(R (R Z4861 u8 8) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1637,Z6014,Z1637,Z1637⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7039,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3505⟩,⟨⟨Z1102,Z5216,Z1102,Z1102⟩,⟨(R u45 Z1873 45),Z6220,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2771 120),(R Z7514 u28 28),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3738⟩,⟨⟨Z1278,Z5418,Z1278,Z1278⟩,⟨Z2178,Z6470,Z2178,Z2178⟩,⟨Z2964,Z7769,Z2964,Z2964⟩,(R (R Z4025 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z420 1),(R (R Z4803 u8 8) u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1496 93),Z5760,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2337 45),Z6684,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3306 128)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4883 u8 8) u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1770,(R Z6060 u28 28),Z1770,Z1770⟩,⟨(R Z2574 u98 98),Z7099,(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3572⟩,⟨⟨Z1137,Z5278,Z1137,Z1137⟩,⟨(R Z1972 u98 98),Z6352,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2807,Z7540,Z2807,Z2807⟩,Z3793⟩,⟨⟨Z1345,Z5452,Z1345,Z1345⟩,⟨Z2214,(R Z6514 u28 28),Z2214,Z2214⟩,(R u60 Z3000 60),(R Z4293 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4753 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1390,Z5533,Z1390,Z1390⟩,⟨Z2253,(R Z6556 u98 98),Z2253,Z2253⟩,(R Z3048 u124 124)⟩,⟨⟨(R u12 Z522 12),(R (R Z4827 u8 8) u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1535 93),Z5954,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2397 45),Z6823,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3357⟩,⟨⟨(R Z959 u3 3),(R Z5107 u103 103),(R Z959 u3 3),(R Z959 u3 3)⟩,⟨Z1827,Z6122,Z1827,Z1827⟩,⟨(R u113 Z2616 113),Z7307,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3642⟩,⟨⟨Z1175,(R Z5334 u84 84),Z1175,Z1175⟩,⟨(R Z2051 u56 56),Z6402,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u128 (R u120 Z2877 120) 128),(R Z7640 u28 28),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4771 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1412,Z5571,Z1412,Z1412⟩,⟨(R u45 Z2297 45),Z6608,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z4847 u8 8) u72 72),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1591 93),(R Z5990 u98 98),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u128 Z2478 128),Z6947,(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3462⟩,⟨⟨Z1005,Z5164,Z1005,Z1005⟩,⟨Z1854,Z6184,Z1854,Z1854⟩,⟨Z2734,Z7494,Z2734,Z2734⟩,Z3707⟩,⟨⟨Z1206,(R Z5383 u84 84),Z1206,Z1206⟩,⟨Z2136,Z6436,Z2136,Z2136⟩,⟨(R u113 Z2933 113),(R Z7712 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3886⟩⟩,⟨⟨⟨Z300,(R (R (R Z4789 u8 8) u72 72) u84 84),Z300,Z300⟩,⟨(R u93 Z1484 93),Z5718,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z6656,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z4867 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6022,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2525 49),Z7082,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3536⟩,⟨⟨Z1111,Z5233,Z1111,Z1111⟩,⟨Z1924,Z6246,Z1924,Z1924⟩,⟨(R u120 Z2775 120),(R Z7523 u98 98),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3758⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5424,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R Z2187 u98 98),Z6478,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2982,Z7810,Z2982,Z2982⟩,(R (R Z4043 u8 8) u72 72)⟩⟩,⟨⟨⟨Z465,(R (R Z4807 u8 8) u72 72),Z465,Z465⟩,⟨(R u29 Z1501 29),(R Z5789 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),Z6740,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4889 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1789 u3 3),Z6068,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u49 Z2578 49),Z7145,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3591⟩,⟨⟨Z1143,(R Z5290 u103 103),Z1143,Z1143⟩,⟨(R Z1976 u98 98),(R Z6360 u28 28),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u120 Z2818 120),Z7544,(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3800⟩,⟨⟨Z1353,Z5464,Z1353,Z1353⟩,⟨Z2224,(R Z6524 u28 28),Z2224,Z2224⟩,(R u60 Z3006 60),Z4395⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R (R Z4757 u8 8) u72 72),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨Z1394,(R Z5543 u103 103),Z1394,Z1394⟩,⟨(R u60 Z2259 60),Z6572,(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u67 Z555 67),(R (R Z4831 u8 8) u72 72),(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u29 Z1556 29),Z5962,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2412 109),(R Z6839 u98 98),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3382⟩,⟨⟨Z980,Z5118,Z980,Z980⟩,⟨Z1831,Z6136,Z1831,Z1831⟩,⟨(R Z2651 u56 56),Z7312,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3651⟩,⟨⟨Z1187,(R Z5354 u84 84),Z1187,Z1187⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6410 u98 98),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u120 Z2882 120),Z7661,(R u120 Z2882 120),(R u120 Z2882 120)⟩,Z3873⟩⟩,⟨⟨⟨Z257,(R (R Z4775 u8 8) u72 72),Z257,Z257⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5610,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2302 45),Z6616,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1595 93),Z5998,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),Z6952,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3467⟩,⟨⟨(R u29 Z1056 29),Z5192,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1864,(R Z6196 u98 98),Z1864,Z1864⟩,⟨Z2754,Z7503,Z2754,Z2754⟩,Z3716⟩,⟨⟨(R (R Z1226 u8 8) u56 56),(R (R Z5391 u84 84) u103 103),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2151,(R Z6452 u28 28),Z2151,Z2151⟩,⟨(R u60 Z2947 60),(R Z7730 u28 28),(R u60 Z2947 60),(R u60 Z2947 60)⟩,(R (R Z4003 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u8 8),(R (R (R Z4793 u8 8) u72 72) u84 84),(R (R Z322 u3 3) u8 8),(R (R Z322 u3 3) u8 8)⟩,⟨(R u93 Z1488 93),(R Z5725 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,Z6668,Z2329,Z2329⟩,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R u80 Z757 80),(R (R Z4871 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6036,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z7086,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3546⟩,⟨⟨Z1119,Z5245,Z1119,Z1119⟩,⟨Z1936,Z6270,Z1936,Z1936⟩,⟨Z2780,Z7531,Z2780,Z2780⟩,Z3763⟩,⟨⟨(R Z1330 u28 28),Z5431,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2203,(R (R Z6496 u28 28) u98 98),Z2203,Z2203⟩,⟨Z2992,Z7846,Z2992,Z2992⟩,Z4147⟩⟩,⟨⟨⟨(R u12 Z475 12),(R (R Z4813 u8 8) u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1505 29),Z5801,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),(R Z6795 u28 28),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3325⟩,⟨⟨Z894,(R (R Z4897 u8 8) u72 72),Z894,Z894⟩,⟨(R u67 Z1801 67),Z6080,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u49 Z2588 49),Z7180,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3614⟩,⟨⟨Z1147,(R Z5313 u84 84),Z1147,Z1147⟩,⟨Z1987,Z6368,Z1987,Z1987⟩,⟨Z2831,Z7559,Z2831,Z2831⟩,Z3818⟩,⟨⟨Z1357,Z5479,Z1357,Z1357⟩,⟨Z2238,(R Z6534 u98 98),Z2238,Z2238⟩,Z3016,Z4547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),(R Z4591 u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1380,Z5492,Z1380,Z1380⟩,⟨Z2243,(R Z6541 u98 98),Z2243,Z2243⟩,Z3041⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u76 76),(R (R (R Z4818 u8 8) u72 72) u103 103),(R (R (R Z507 u66 66) u73 73) u76 76),(R (R (R Z507 u66 66) u73 73) u76 76)⟩,⟨(R u29 Z1510 29),Z5838,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2384 45),(R Z6808 u98 98),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3335⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u84 84),(R Z5079 u84 84),(R (R (R Z932 u66 66) u81 81) u84 84),(R (R (R Z932 u66 66) u81 81) u84 84)⟩,⟨Z1820,Z6092,Z1820,Z1820⟩,⟨(R u113 Z2603 113),Z7207,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3619⟩,⟨⟨Z1164,(R (R Z5319 u84 84) u103 103),Z1164,Z1164⟩,⟨Z1999,Z6380,Z1999,Z1999⟩,⟨(R u120 Z2870 120),(R Z7582 u28 28),(R u120 Z2870 120),(R u120 Z2870 120)⟩,Z3852⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z4762 u8 8) u72 72),(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1404,Z5553,Z1404,Z1404⟩,⟨Z2270,Z6584,Z2270,Z2270⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨(R u12 Z567 12),(R (R Z4838 u8 8) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1567 29),Z5976,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2456 u64 64),Z6849,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3439⟩,⟨⟨Z992,(R Z5130 u103 103),Z992,Z992⟩,⟨Z1836,Z6150,Z1836,Z1836⟩,⟨(R u49 Z2693 49),Z7370,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3680⟩,⟨⟨Z1197,(R (R Z5374 u84 84) u103 103),Z1197,Z1197⟩,⟨Z2083,Z6420,Z2083,Z2083⟩,⟨(R u120 Z2889 120),(R (R Z7692 u28 28) u98 98),(R u120 Z2889 120),(R u120 Z2889 120)⟩,Z3879⟩⟩,⟨⟨⟨Z272,(R (R Z4782 u8 8) u72 72),Z272,Z272⟩,⟨(R u29 Z1472 29),Z5654,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2317 109),Z6634,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u80 Z708 80),(R (R Z4858 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6008,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6987 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3498⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5213,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1869,Z6212,Z1869,Z1869⟩,⟨(R u120 Z2764 120),Z7510,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3733⟩,⟨⟨(R (R Z1248 u72 72) u84 84),(R Z5407 u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2159,Z6462,Z2159,Z2159⟩,⟨(R u60 Z2958 60),(R Z7742 u98 98),(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R (R (R Z4017 u8 8) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z4800 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1493 93),(R Z5753 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),Z6681,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3300 128)⟩,⟨⟨(R u80 Z819 80),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1735,Z6054,Z1735,Z1735⟩,⟨(R u113 Z2553 113),Z7091,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3563⟩,⟨⟨Z1133,(R Z5260 u103 103),Z1133,Z1133⟩,⟨Z1948,Z6284,Z1948,Z1948⟩,⟨Z2803,Z7536,Z2803,Z2803⟩,Z3771⟩,⟨⟨Z1341,(R Z5446 u103 103),Z1341,Z1341⟩,⟨Z2211,(R Z6508 u28 28),Z2211,Z2211⟩,Z2997,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4625 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1384 u28 28),Z5526,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u12 Z2249 12),(R Z6550 u98 98),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3045⟩,⟨⟨(R u12 Z513 12),(R (R Z4824 u8 8) u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1532 93),Z5899,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),(R Z6819 u98 98),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3351⟩,⟨⟨Z941,Z5093,Z941,Z941⟩,⟨Z1824,Z6116,Z1824,Z1824⟩,⟨(R u113 Z2613 113),(R Z7245 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3635⟩,⟨⟨Z1170,(R Z5330 u84 84),Z1170,Z1170⟩,⟨Z2032,Z6388,Z2032,Z2032⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7625,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩,Z3859⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R (R Z4768 u8 8) u72 72) u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1409,(R Z5560 u103 103),Z1409,Z1409⟩,⟨(R (R Z2291 u76 76) u124 124),Z6596,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4842 u8 8) u72 72),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1581 93),Z5984,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6876,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3456⟩,⟨⟨Z999,Z5158,Z999,Z999⟩,⟨Z1851,Z6162,Z1851,Z1851⟩,⟨(R u113 Z2720 113),(R Z7491 u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3691⟩,⟨⟨Z1201,(R Z5380 u84 84),Z1201,Z1201⟩,⟨(R u109 Z2110 109),Z6430,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2921 113),(R Z7707 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3883⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z4786 u8 8) u72 72) u84 84),(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u29 Z1476 29),Z5678,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2321 109),Z6644,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3211⟩,⟨⟨Z722,(R (R Z4862 u8 8) u72 72),Z722,Z722⟩,⟨(R u128 (R u80 Z1642 80) 128),Z6016,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨Z2522,Z7045,Z2522,Z2522⟩,Z3506⟩,⟨⟨Z1105,Z5220,Z1105,Z1105⟩,⟨Z1894,Z6224,Z1894,Z1894⟩,⟨(R u120 Z2772 120),(R Z7516 u28 28),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3739⟩,⟨⟨(R u93 Z1281 93),Z5419,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2183 u98 98),Z6472,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2965,Z7776,Z2965,Z2965⟩,(R (R Z4027 u8 8) u72 72)⟩⟩,⟨⟨⟨Z459,(R (R Z4804 u8 8) u72 72),Z459,Z459⟩,⟨(R u93 Z1497 93),(R Z5761 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),Z6692,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4884 u8 8) u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1786,(R Z6062 u98 98),Z1786,Z1786⟩,⟨Z2575,Z7110,Z2575,Z2575⟩,Z3575⟩,⟨⟨Z1138,Z5283,Z1138,Z1138⟩,⟨(R Z1973 u98 98),Z6354,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R Z2810 u56 56),Z7541,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3794⟩,⟨⟨Z1347,Z5455,Z1347,Z1347⟩,⟨Z2218,(R Z6516 u28 28),Z2218,Z2218⟩,(R u60 Z3002 60),Z4313⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R Z4754 u8 8) u72 72),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1391,(R Z5534 u103 103),Z1391,Z1391⟩,⟨(R u60 Z2254 60),(R Z6560 u98 98),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R Z3049 u124 124)⟩,⟨⟨Z524,(R (R Z4828 u8 8) u72 72),Z524,Z524⟩,⟨(R u93 Z1536 93),Z5956,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2398 45),(R Z6831 u28 28),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3359⟩,⟨⟨(R Z960 u3 3),Z5108,(R Z960 u3 3),(R Z960 u3 3)⟩,⟨Z1828,Z6124,Z1828,Z1828⟩,⟨(R u113 Z2617 113),Z7308,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3644⟩,⟨⟨Z1179,(R Z5342 u84 84),Z1179,Z1179⟩,⟨(R Z2052 u8 8),Z6404,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u120 Z2879 120),(R Z7644 u98 98),(R u120 Z2879 120),(R u120 Z2879 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4772 u8 8) u72 72),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1440,Z5586,Z1440,Z1440⟩,⟨(R u45 Z2298 45),Z6610,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z618,(R (R Z4848 u8 8) u72 72),Z618,Z618⟩,⟨(R u93 Z1592 93),(R Z5992 u98 98),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2479 80),(R Z6948 u28 28),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3463⟩,⟨⟨Z1008,(R Z5170 u103 103),Z1008,Z1008⟩,⟨Z1861,Z6186,Z1861,Z1861⟩,⟨Z2742,Z7495,Z2742,Z2742⟩,Z3708⟩,⟨⟨Z1212,(R Z5384 u84 84),Z1212,Z1212⟩,⟨Z2144,Z6440,Z2144,Z2144⟩,⟨(R u113 Z2934 113),(R Z7715 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z3979 u8 8) u72 72)⟩⟩,⟨⟨⟨Z316,(R (R (R Z4790 u8 8) u72 72) u84 84),Z316,Z316⟩,⟨(R u93 Z1485 93),Z5719,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6658,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4868 u8 8) u72 72) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z6024,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u49 Z2526 49),Z7083,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3540⟩,⟨⟨Z1114,Z5234,Z1114,Z1114⟩,⟨Z1930,(R Z6250 u28 28),Z1930,Z1930⟩,⟨(R u120 Z2776 120),(R Z7524 u98 98),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3759⟩,⟨⟨Z1307,Z5425,Z1307,Z1307⟩,⟨Z2189,Z6480,Z2189,Z2189⟩,⟨Z2989,Z7825,Z2989,Z2989⟩,(R (R Z4047 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u12 Z470 12),(R (R Z4808 u8 8) u72 72),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1502 29),(R Z5794 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),Z6756,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4892 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1791 u3 3),Z6070,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u49 Z2579 49),Z7146,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3595⟩,⟨⟨Z1144,(R Z5291 u103 103),Z1144,Z1144⟩,⟨Z1978,(R Z6362 u98 98),Z1978,Z1978⟩,⟨(R u120 Z2820 120),Z7546,(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3811⟩,⟨⟨Z1354,Z5466,Z1354,Z1354⟩,⟨Z2235,(R Z6526 u28 28),Z2235,Z2235⟩,(R u60 Z3009 60),Z4435⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R Z4758 u8 8) u72 72),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1395,Z5544,Z1395,Z1395⟩,⟨(R u12 Z2260 12),Z6576,(R u12 Z2260 12),(R u12 Z2260 12)⟩,(R u60 Z3055 60)⟩,⟨⟨(R u67 Z556 67),(R (R Z4832 u8 8) u72 72),(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u29 Z1557 29),Z5964,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),(R Z6840 u98 98),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3384⟩,⟨⟨(R u67 Z981 67),Z5125,(R u67 Z981 67),(R u67 Z981 67)⟩,⟨Z1832,Z6138,Z1832,Z1832⟩,⟨(R u120 Z2660 120),Z7314,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3665⟩,⟨⟨Z1190,(R (R Z5355 u84 84) u103 103),Z1190,Z1190⟩,⟨Z2067,(R Z6412 u98 98),Z2067,Z2067⟩,⟨(R u128 (R u120 Z2883 120) 128),Z7663,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩,Z3874⟩⟩,⟨⟨⟨Z267,(R (R (R Z4776 u8 8) u72 72) u103 103),Z267,Z267⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5619,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2312 45),Z6620,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3158⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4852 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1606,Z6000,Z1606,Z1606⟩,⟨(R u49 Z2495 49),Z6953,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3488⟩,⟨⟨(R u29 Z1057 29),(R Z5193 u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1865 u98 98),Z6200,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2755 u56 56),Z7504,(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3718⟩,⟨⟨Z1229,(R (R Z5396 u84 84) u103 103),Z1229,Z1229⟩,⟨Z2152,(R Z6454 u98 98),Z2152,Z2152⟩,⟨(R u60 Z2950 60),(R Z7733 u98 98),(R u60 Z2950 60),(R u60 Z2950 60)⟩,(R (R Z4007 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u8 8),(R (R (R Z4794 u8 8) u72 72) u84 84),(R (R Z323 u3 3) u8 8),(R (R Z323 u3 3) u8 8)⟩,⟨(R u93 Z1489 93),(R Z5730 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),Z6674,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 Z3293 128)⟩,⟨⟨Z776,(R (R Z4874 u8 8) u72 72),Z776,Z776⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6046,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z7087,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3547⟩,⟨⟨Z1122,Z5248,Z1122,Z1122⟩,⟨Z1937,Z6272,Z1937,Z1937⟩,⟨Z2785,Z7532,Z2785,Z2785⟩,Z3764⟩,⟨⟨(R Z1333 u28 28),Z5434,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2205,(R Z6500 u28 28),Z2205,Z2205⟩,(R Z2993 u124 124),Z4167⟩⟩,⟨⟨⟨Z476,(R (R Z4814 u8 8) u72 72),Z476,Z476⟩,⟨(R u29 Z1506 29),Z5805,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),(R Z6796 u98 98),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3327⟩,⟨⟨Z906,(R (R Z4903 u8 8) u72 72),Z906,Z906⟩,⟨(R u67 Z1811 67),Z6082,(R u67 Z1811 67),(R u67 Z1811 67)⟩,⟨(R u49 Z2589 49),Z7202,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3615⟩,⟨⟨Z1148,(R Z5314 u84 84),Z1148,Z1148⟩,⟨Z1990,Z6370,Z1990,Z1990⟩,⟨(R Z2839 u103 103),(R Z7567 u28 28),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3820⟩,⟨⟨Z1358,Z5480,Z1358,Z1358⟩,⟨Z2239,(R Z6536 u98 98),Z2239,Z2239⟩,Z3018,Z4551⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27691 ok27691)
