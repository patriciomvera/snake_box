import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s28185 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144031966183538774) (lf 57349) (lf 57349)) (node (lf 11142328850567662002218) (lf 9371864829330008408128) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 65426781003847) (lf 1130538760359821392) (lf 65426781003847) (lf 65426781003847)) (lf 66528440393833)) (node (node (lf 1006739467) (lf 1144037461124431968) (lf 1006739467) (lf 1006739467)) (node (lf 136902151184567) (lf 138003205914632) (lf 136902151184567) (lf 136902151184567)) (node (lf 17114587295) (lf 1153035862943596552) (lf 17114587295) (lf 17114587295)) (lf 141303956119745)) (node (node (lf 99516339626117) (lf 136350046027806) (lf 99516339626117) (lf 99516339626117)) (node (lf 17114325175) (lf 137998641954836) (lf 17114325175) (lf 17114325175)) (node (lf 16577798375) (lf 1153011674626949142) (lf 16577798375) (lf 16577798375)) (lf 3162439)) (node (node (lf 125906229502117) (lf 139649520484396) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044949476249747592) (lf 135250333057072) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407344877742) (lf 1044943972181000240) (lf 131407344877742) (lf 131407344877742)) (lf 107212988186654))) (node (node (node (lf 1597579) (lf 1116979579476443166) (lf 1597579) (lf 1597579)) (node (lf 12282405043) (lf 123158724870216) (lf 12282405043) (lf 12282405043)) (node (lf 14564384969) (lf 1071984265065775208) (lf 14564384969) (lf 14564384969)) (lf 136905641238745)) (node (node (lf 13758603405) (lf 9150359766565317345310) (lf 13758603405) (lf 13758603405)) (node (lf 1007679) (lf 1130484879725854732) (lf 1007679) (lf 1007679)) (node (lf 15101272273) (lf 972867688861040652) (lf 15101272273) (lf 15101272273)) (lf 3547567)) (node (node (lf 100615985488007) (lf 819747496393097256) (lf 100615985488007) (lf 100615985488007)) (node (lf 581699) (lf 1130517865746268182) (lf 581699) (lf 581699)) (node (lf 13282196222757233557544) (lf 936838887815643172) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3375457)) (node (node (lf 15503581319) (lf 123156980039726) (lf 15503581319) (lf 15503581319)) (node (lf 130305886871693) (lf 138004682702958) (lf 130305886871693) (lf 130305886871693)) (node (lf 13724918087124272316468) (lf 140751448506448) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 1144021518340046878))) (node (node (node (lf 10000375941) (lf 1116988375569465390) (lf 10000375941) (lf 10000375941)) (node (lf 103916265447589) (lf 1144031961552699470) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827019) (lf 1130538762373087342) (lf 1827019) (lf 1827019)) (lf 2072701)) (node (node (lf 11745222795) (lf 98966650126366) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150015983770) (lf 138003205947404) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876163) (lf 1153051256375050252) (lf 1876163) (lf 1876163)) (lf 3490079)) (node (node (lf 1302683) (lf 1008898681950814248) (lf 1302683) (lf 1302683)) (node (lf 98531217821732469624815622) (lf 90170355908644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 1071946878650187812) (lf 15906726059) (lf 15906726059)) (lf 3309933)) (node (node (lf 12416524425) (lf 9298077846437966217268) (lf 12416524425) (lf 12416524425)) (node (lf 44535523156041) (lf 130852286480452) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443547829) (lf 129756868476996) (lf 16443547829) (lf 16443547829)) (lf 1135014320024813612))) (node (node (node (lf 1171591) (lf 918844285615964232) (lf 1171591) (lf 1171591)) (node (lf 11437512784544503578646) (lf 698136016694919176) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16980353229) (lf 1044936277747367944) (lf 16980353229) (lf 16980353229)) (lf 141304358887647)) (node (node (lf 1712265) (lf 105563719991326) (lf 1712265) (lf 1712265)) (node (lf 16980091037) (lf 137998239301646) (lf 16980091037) (lf 16980091037)) (node (lf 7852564517) (lf 1153035863346249742) (lf 7852564517) (lf 7852564517)) (lf 3424565)) (node (node (lf 1581213) (lf 7896071249239915102252) (lf 1581213) (lf 1581213)) (node (lf 57729796874309) (lf 140754334023716) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127393965) (lf 9002947946860493013028) (lf 139104127393965) (lf 139104127393965)) (lf 3539321)) (node (node (lf 59926672416805) (lf 112162400469046) (lf 59926672416805) (lf 59926672416805)) (node (lf 1990867) (lf 1071965573368102982) (lf 1990867) (lf 1990867)) (node (lf 140204444672183) (lf 9076861048134287851600) (lf 140204444672183) (lf 140204444672183)) (lf 13087801408)))) (node (node (node (node (lf 90119) (lf 16644595832) (lf 90119) (lf 90119)) (node (lf 16040452239) (lf 9298122889031309770816) (lf 16040452239) (lf 16040452239)) (node (lf 135804250415303) (lf 138004280311912) (lf 135804250415303) (lf 135804250415303)) (lf 141303956300021)) (node (node (lf 13624500363) (lf 1144050655263965304) (lf 13624500363) (lf 13624500363)) (node (lf 136901614280873) (lf 1130533257969762312) (lf 136901614280873) (lf 136901614280873)) (node (lf 23623114846) (lf 1153049057083326472) (lf 23623114846) (lf 23623114846)) (lf 1157564759124213952)) (node (node (lf 810733704834072708) (lf 9372080983420424912926) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1581121) (lf 1044920335634071572) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 1107986673470193686) (lf 16040911047) (lf 16040911047)) (lf 3293511)) (node (node (lf 1026919682631073957) (lf 8264961095818015064110) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 5302231115) (lf 16845832260) (lf 5302231115) (lf 5302231115)) (node (lf 1990771) (lf 1108015258624950320) (lf 1990771) (lf 1990771)) (lf 1278019))) (node (node (node (lf 872488965) (lf 918826693429919784) (lf 872488965) (lf 872488965)) (node (lf 16308953267) (lf 13690847308) (lf 16308953267) (lf 16308953267)) (node (lf 15101272265) (lf 1108013062084804712) (lf 15101272265) (lf 15101272265)) (lf 141303956185273)) (node (node (lf 112711552835717) (lf 783713201815928862) (lf 112711552835717) (lf 112711552835717)) (node (lf 1548459) (lf 1130493675819008012) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 101164465553420) (lf 843877) (lf 843877)) (lf 3293449)) (node (node (lf 819742003734659206) (lf 900812289685913640) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1663171) (lf 1130531059885998102) (lf 1663171) (lf 1663171)) (node (lf 136904835899561) (lf 140748494602276) (lf 136904835899561) (lf 136904835899561)) (lf 3514795)) (node (node (lf 126455515512966) (lf 9372080992216517935150) (lf 126455515512966) (lf 126455515512966)) (node (lf 1062963875027697804) (lf 17181376667) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16980549875) (lf 1108015263054217324) (lf 16980549875) (lf 16980549875)) (lf 900812289282998307))) (node (node (node (lf 1105927) (lf 1135006072613863476) (lf 1105927) (lf 1105927)) (node (lf 134702591025317) (lf 17046683726) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056403) (lf 1153003977105915912) (lf 2056403) (lf 2056403)) (lf 1711436586065690684)) (node (node (lf 96217938911371) (lf 7084369466302363254814) (lf 96217938911371) (lf 96217938911371)) (node (lf 8389140541) (lf 1130533258238197772) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 738668408778031118) (lf 1990891) (lf 1990891)) (lf 3309861)) (node (node (lf 12684861589) (lf 8265105207707556298792) (lf 12684861589) (lf 12684861589)) (node (lf 1035945575462789314) (lf 936838892849070116) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1941613) (lf 7674737337554715590692) (lf 1941613) (lf 1941613)) (lf 3309935)) (node (node (lf 128105521160357) (lf 117659824472116) (lf 128105521160357) (lf 128105521160357)) (node (lf 12396644407632502292552) (lf 135250333057092) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 69827109511255) (lf 140753326932036) (lf 69827109511255) (lf 69827109511255)) (lf 878307492533633076))) (node (node (node (lf 1630343) (lf 1117002669220626504) (lf 1630343) (lf 1630343)) (node (lf 16577405111) (lf 738675560167014408) (lf 16577405111) (lf 16577405111)) (node (lf 6510338127) (lf 936823494653018120) (lf 6510338127) (lf 6510338127)) (lf 9445881521099733975230)) (node (node (lf 10134659219) (lf 918821190637289502) (lf 10134659219) (lf 10134659219)) (node (lf 4362592287) (lf 1130517865209397262) (lf 4362592287) (lf 4362592287)) (node (lf 15638241445) (lf 738671707312914452) (lf 15638241445) (lf 15638241445)) (lf 3375425)) (node (node (lf 303139) (lf 900814488709169196) (lf 303139) (lf 303139)) (node (lf 119311039013063) (lf 16844881968) (lf 119311039013063) (lf 119311039013063)) (node (lf 1135037413930401964) (lf 1071975469576732708) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3391869)) (node (node (lf 130303739125925) (lf 8265105215404137693238) (lf 130303739125925) (lf 130303739125925)) (node (lf 16443449555) (lf 140750777180230) (lf 16443449555) (lf 16443449555)) (node (lf 140204310421719) (lf 140753327816812) (lf 140204310421719) (lf 140204310421719)) (lf 963880277192015907)))) (node (node (node (node (lf 1106053) (lf 756691609286148126) (lf 1106053) (lf 1106053)) (node (lf 35737416622121) (lf 139650862661696) (lf 35737416622121) (lf 35737416622121)) (node (lf 135804116066455) (lf 138004682965102) (lf 135804116066455) (lf 135804116066455)) (lf 141303956299993)) (node (node (lf 10537246859) (lf 756691604051656734) (lf 10537246859) (lf 10537246859)) (node (lf 1116998273120780456) (lf 1130537656016338952) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 141302345490641) (lf 1152999579327774732) (lf 141302345490641) (lf 141302345490641)) (lf 3187075)) (node (node (lf 3691241495) (lf 774711500119310376) (lf 3691241495) (lf 3691241495)) (node (lf 1441187619047702576) (lf 738675561106538518) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892551) (lf 140751985098774) (lf 1892551) (lf 1892551)) (lf 3178833)) (node (node (lf 12282355881) (lf 105564793733166) (lf 12282355881) (lf 12282355881)) (node (lf 1053954476615417994) (lf 138002669437008) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16443662515) (lf 129754720993348) (lf 16443662515) (lf 16443662515)) (lf 878307491057238046))) (node (node (node (lf 1409392645) (lf 918828892453175340) (lf 1409392645) (lf 1409392645)) (node (lf 11363464594523139899412) (lf 117661435084876) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1117015867454570696) (lf 1071986464089030764) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 9445854497302812229816)) (node (node (lf 43432789794827) (lf 9150368773764572102686) (lf 43432789794827) (lf 43432789794827)) (node (lf 1564843) (lf 138001058463756) (lf 1564843) (lf 1564843)) (node (lf 942183) (lf 118756651597836) (lf 942183) (lf 942183)) (lf 3244301)) (node (node (lf 963870386419851398) (lf 9150485872852442087464) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 97926681079912863791333380) (lf 1130537656955863062) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117020816129425576) (lf 118759605174308) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3178857)) (node (node (lf 26940786647049) (lf 100067638165556) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028331806791) (lf 114359611818052) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980582645) (lf 118760543928388) (lf 16980582645) (lf 16980582645)) (lf 107213658636328))) (node (node (node (lf 1543626759) (lf 12215091254) (lf 1543626759) (lf 1543626759)) (node (lf 6936804533563976614036) (lf 139652339056726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9224371956932425629850) (lf 101164196954120) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445872513900345131196)) (node (node (lf 1171597) (lf 7896026205547059920926) (lf 1171597) (lf 1171597)) (node (lf 12953559221) (lf 1130537656284774412) (lf 12953559221) (lf 12953559221)) (node (lf 1876069) (lf 8560027918612425900046) (lf 1876069) (lf 1876069)) (lf 3457325)) (node (node (lf 10551960982613777399830) (lf 136350717116456) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1035945575395639430) (lf 1130531060825522212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788191944845590572) (lf 8781541981979301953572) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3277173)) (node (node (lf 3154485291) (lf 9371954894725486215220) (lf 3154485291) (lf 3154485291)) (node (lf 123709085556937) (lf 936857584546742342) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826975031351) (lf 1044953874094161990) (lf 69826975031351) (lf 69826975031351)) (lf 1116999922052169780))) (node (node (node (lf 9740205152082650513412) (lf 1278030) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819292311) (lf 138001058430984) (lf 12819292311) (lf 12819292311)) (node (lf 6376054815) (lf 140746615717896) (lf 6376054815) (lf 6376054815)) (lf 141304359002337)) (node (node (lf 14161207443) (lf 10603839518) (lf 14161207443) (lf 14161207443)) (node (lf 4228243487) (lf 1130533258372415502) (lf 4228243487) (lf 4228243487)) (node (lf 1099008067021611172) (lf 118759605043220) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3506497)) (node (node (lf 88255274378863047984037892) (lf 112161729380396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119310502125705) (lf 138002668585008) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438094895) (lf 1153049058962374692) (lf 69826438094895) (lf 69826438094895)) (lf 3539325)) (node (node (lf 1062952877763674276) (lf 123157516910646) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16443449493) (lf 1044949473161969744) (lf 16443449493) (lf 16443449493)) (node (lf 140204310192311) (lf 9076897092324469669996) (lf 140204310192311) (lf 140204310192311)) (lf 1117002671837872200)))) (node (node (node (node (lf 1138823) (lf 86871888216094) (lf 1138823) (lf 1138823)) (node (lf 1369129474381430824) (lf 918844280381472840) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 9076770979996205891734) (lf 17181638811) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136905775325369)) (node (node (lf 10537246853) (lf 6715389548831227346974) (lf 10537246853) (lf 10537246853)) (node (lf 499739) (lf 140754333794312) (lf 499739) (lf 499739)) (node (lf 15101305049) (lf 828752500785184780) (lf 15101305049) (lf 15101305049)) (lf 3326211)) (node (node (lf 47832447049751) (lf 95668786282536) (lf 47832447049751) (lf 47832447049751)) (node (lf 17248559289) (lf 85222218039318) (lf 17248559289) (lf 17248559289)) (node (lf 13282196222757368004648) (lf 1153052356557783062) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3359067)) (node (node (lf 15503646889) (lf 1144009971320078382) (lf 15503646889) (lf 15503646889)) (node (lf 59928820162573) (lf 138004280049768) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224480056519836713138) (lf 1044943977549987910) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107212987547678))) (node (node (node (lf 4630814725) (lf 918829991964803118) (lf 4630814725) (lf 4630814725)) (node (lf 101716973740181) (lf 139651667968076) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810635) (lf 1108015261108060268) (lf 1810635) (lf 1810635)) (lf 2072827)) (node (node (lf 9961593105863866925062) (lf 7527082316872943042590) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1466523) (lf 1130512367516958732) (lf 1466523) (lf 1466523)) (node (lf 106994141370981130044981282) (lf 1062968268711362572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424537)) (node (node (lf 18790662152) (lf 112161460944936) (lf 18790662152) (lf 18790662152)) (node (lf 47834058006599) (lf 90170355744804) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020815994978472) (lf 891802890871013412) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3342697)) (node (node (lf 1333091880732491784) (lf 109963242962996) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 61028197523471) (lf 127553751547972) (lf 61028197523471) (lf 61028197523471)) (node (lf 16712114357) (lf 118761215098948) (lf 16712114357) (lf 16712114357)) (lf 900827139401121836))) (node (node (node (lf 10134560903) (lf 12886179904) (lf 10134560903) (lf 10134560903)) (node (lf 9002857884217955877012) (lf 138555109113976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101304989) (lf 140746615554056) (lf 15101304989) (lf 15101304989)) (lf 2089087)) (node (node (lf 1712271) (lf 9297978755151535980574) (lf 1712271) (lf 1712271)) (node (lf 12685058205) (lf 1130493675953225742) (lf 12685058205) (lf 12685058205)) (node (lf 7047258149) (lf 1153011674090078222) (lf 7047258149) (lf 7047258149)) (lf 3244337)) (node (node (lf 8191210140077751713934) (lf 9297942734051098345516) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 40136939708425) (lf 1130534359360454692) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307900154029) (lf 972891879727824932) (lf 130307900154029) (lf 130307900154029)) (lf 3277175)) (node (node (lf 11745452171) (lf 105565330604086) (lf 11745452171) (lf 11745452171)) (node (lf 123159329734856) (lf 1044943975603830854) (lf 123159329734856) (lf 123159329734856)) (node (lf 136905775538391) (lf 1044953874765250640) (lf 136905775538391) (lf 136905775538391)) (lf 13087719478))) (node (node (node (lf 110512261111941) (lf 14362574934) (lf 110512261111941) (lf 110512261111941)) (node (lf 106115288719541) (lf 1130512367248523272) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321431) (lf 8707754990291166740488) (lf 15101321431) (lf 15101321431)) (lf 141304358772929)) (node (node (lf 3556941829) (lf 117658348077086) (lf 3556941829) (lf 3556941829)) (node (lf 12953575599) (lf 1107970730014720014) (lf 12953575599) (lf 12953575599)) (node (lf 7047274567) (lf 738672806824542230) (lf 7047274567) (lf 7047274567)) (lf 3227973)) (node (node (lf 125905692598437) (lf 9298122878036193493036) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035209) (lf 129752774836272) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773485231) (lf 129754720993328) (lf 140203773485231) (lf 140203773485231)) (lf 3506559)) (node (node (lf 1062952877763625100) (lf 139650191573046) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134154915823764) (lf 1071971070926241872) (lf 134154915823764) (lf 134154915823764)) (lf 9150697582724241866934) (lf 117660831105102))))) (node (node (node (node (node (lf 90117) (lf 15033172035) (lf 90117) (lf 90117)) (node (lf 91277957943850287122169870) (lf 963875879145553984) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426780905495) (lf 140751448268880) (lf 65426780905495) (lf 65426780905495)) (lf 206716307161204)) (node (node (lf 9597722763) (lf 16644276344) (lf 9597722763) (lf 9597722763)) (node (lf 136901614297257) (lf 1044920334828765192) (lf 136901614297257) (lf 136901614297257)) (node (lf 1144037465621446814) (lf 1044953869933412360) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 1157564759124410592)) (node (node (lf 10537312389) (lf 138549069316126) (lf 10537312389) (lf 10537312389)) (node (lf 12819226783) (lf 936833944576983060) (lf 12819226783) (lf 12819226783)) (node (lf 15638257863) (lf 140747555078166) (lf 15638257863) (lf 15638257863)) (lf 3211591)) (node (node (lf 125905692565637) (lf 9372080991117006307372) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044953874296258696) (lf 17181138992) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139654017663150) (lf 140751447654448) (lf 139654017663150) (lf 139654017663150)) (lf 107213927710764))) (node (node (node (lf 1597587) (lf 1134993977985957918) (lf 1597587) (lf 1597587)) (node (lf 12148170899) (lf 136352864600136) (lf 12148170899) (lf 12148170899)) (node (lf 16711885015) (lf 1130534363923857512) (lf 16711885015) (lf 16711885015)) (lf 136905641238713)) (node (node (lf 13758734477) (lf 9297933719155262193694) (lf 13758734477) (lf 13758734477)) (node (lf 417835) (lf 698140415009931276) (lf 417835) (lf 417835)) (node (lf 17248821465) (lf 8560027917512914272268) (lf 17248821465) (lf 17248821465)) (lf 3178761)) (node (node (lf 118208171532423) (lf 8264961092519480180776) (lf 118208171532423) (lf 118208171532423)) (node (lf 614467) (lf 118757658902550) (lf 614467) (lf 614467)) (node (lf 136904835915977) (lf 118758262046756) (lf 136904835915977) (lf 136904835915977)) (lf 3408225)) (node (node (lf 15503646855) (lf 9371954891426951331886) (lf 15503646855) (lf 15503646855)) (node (lf 130306155323533) (lf 138005085356148) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104933028083) (lf 135254427238518) (lf 139104933028083) (lf 139104933028083)) (lf 878296496611885096))) (node (node (node (lf 11074117765) (lf 1135002774078980142) (lf 11074117765) (lf 11074117765)) (node (lf 103916265447573) (lf 15033172046) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056415) (lf 140754334629998) (lf 2056415) (lf 2056415)) (lf 1711436586065756268)) (node (node (lf 10671480967) (lf 9150395795362336374814) (lf 10671480967) (lf 10671480967)) (node (lf 1548349) (lf 1044920335097200652) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 6051207674188580175886) (lf 1925351) (lf 1925351)) (lf 3178789)) (node (node (lf 1269907) (lf 11274928168) (lf 1269907) (lf 1269907)) (node (lf 98531217821735768159698950) (lf 137999715696676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943819) (lf 1098968476817063972) (lf 16040943819) (lf 16040943819)) (lf 3162479)) (node (node (lf 15637881001) (lf 9371864822732938641460) (lf 15637881001) (lf 15637881001)) (node (lf 53331750412365) (lf 138004682096708) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298276040563618513076) (lf 17181638724) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 878300895061114926))) (node (node (node (lf 13355835527) (lf 109961632399432) (lf 13355835527) (lf 13355835527)) (node (lf 12416639155) (lf 698139315229851656) (lf 12416639155) (lf 12416639155)) (node (lf 14832738461) (lf 1062950676256882696) (lf 14832738461) (lf 14832738461)) (lf 140204310388959)) (node (node (lf 114358739894408) (lf 9150449838557864919070) (lf 114358739894408) (lf 114358739894408)) (node (lf 1564735) (lf 891797947900542990) (lf 1564735) (lf 1564735)) (node (lf 6778560549) (lf 140751985033230) (lf 6778560549) (lf 6778560549)) (lf 3359031)) (node (node (lf 1843357) (lf 105564659515436) (lf 1843357) (lf 1843357)) (node (lf 44535120437257) (lf 12349300784) (lf 44535120437257) (lf 44535120437257)) (node (lf 1135037413930598604) (lf 9076734923155465437220) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3187075)) (node (node (lf 59926672416781) (lf 9371864823832450269238) (lf 59926672416781) (lf 59926672416781)) (node (lf 1728659) (lf 1130534361642156102) (lf 1728659) (lf 1728659)) (node (lf 136905775440087) (lf 1153051260938453072) (lf 136905775440087) (lf 136905775440087)) (lf 1144021520621748288)))) (node (node (node (node (lf 286727) (lf 16913031292) (lf 286727) (lf 286727)) (node (lf 1071961176664260750) (lf 123158187999296) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441649815) (lf 129756868862060) (lf 119311441649815) (lf 119311441649815)) (lf 136905775554793)) (node (node (lf 7453250302387237781643) (lf 6346436652957855711262) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 136902151184553) (lf 1071941932593037320) (lf 136902151184553) (lf 136902151184553)) (node (lf 193520556818512) (lf 9076861008551869251592) (lf 193520556818512) (lf 193520556818512)) (lf 1157564758855778496)) (node (node (lf 1237015) (lf 6420241649148895789096) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702576) (lf 1062934734143586324) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1958119) (lf 140747555242006) (lf 1958119) (lf 1958119)) (lf 3342663)) (node (node (lf 1026915284316102788) (lf 100067235512366) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 15772262603) (lf 108864000450630) (lf 15772262603) (lf 15772262603)) (node (lf 7986913395) (lf 114361557975108) (lf 7986913395) (lf 7986913395)) (lf 1597596))) (node (node (node (lf 1409359877) (lf 1008898685977493544) (lf 1409359877) (lf 1409359877)) (node (lf 1089971177462849682) (lf 1117004865827618892) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16711950553) (lf 1130538761970434152) (lf 16711950553) (lf 16711950553)) (lf 141303956054201)) (node (node (lf 112711552966797) (lf 7895990176750040891422) (lf 112711552966797) (lf 112711552966797)) (node (lf 1548443) (lf 85221546786828) (lf 1548443) (lf 1548443)) (node (lf 827459) (lf 936849886958714892) (lf 827459) (lf 827459)) (lf 3326217)) (node (node (lf 963857191810515078) (lf 7896107275837910876200) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1728707) (lf 1062934734277804054) (lf 1728707) (lf 1728707)) (node (lf 128108474212521) (lf 101166076166180) (lf 128108474212521) (lf 128108474212521)) (lf 3539297)) (node (node (lf 126456052383878) (lf 7379517383576880857140) (lf 126456052383878) (lf 126456052383878)) (node (lf 8707854109071898132620) (lf 17181925560) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104664576181) (lf 140753327554668) (lf 139104664576181) (lf 139104664576181)) (lf 900827139132686376))) (node (node (node (lf 1006706695) (lf 864791194482769974) (lf 1006706695) (lf 1006706695)) (node (lf 134702591025301) (lf 123159664394326) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728667) (lf 828752500516749320) (lf 1728667) (lf 1728667)) (lf 141304224719085)) (node (node (lf 96217938911367) (lf 7379517371482252951582) (lf 96217938911367) (lf 96217938911367)) (node (lf 4094074925) (lf 1071941932861472780) (lf 4094074925) (lf 4094074925)) (node (lf 1925315) (lf 7305649321597894688782) (lf 1925315) (lf 1925315)) (lf 3326245)) (node (node (lf 8117414155484147122316) (lf 123156577386536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 963880284776317062) (lf 1130517866685792292) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 68726792478797) (lf 972886382169604132) (lf 68726792478797) (lf 68726792478797)) (lf 3342703)) (node (node (lf 128104447385737) (lf 9371909858729212428340) (lf 128104447385737) (lf 128104447385737)) (node (lf 1513254010252525640) (lf 138005219033156) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 69827109511223) (lf 972891882009526342) (lf 69827109511223) (lf 69827109511223)) (lf 900827139937992756))) (node (node (node (lf 1122313) (lf 13691486284) (lf 1122313) (lf 1122313)) (node (lf 135802102669463) (lf 1130493675550572552) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523620447) (lf 118756383162376) (lf 8523620447) (lf 8523620447)) (lf 9445881521099197104318)) (node (node (lf 12013707411) (lf 112160789856286) (lf 12013707411) (lf 12013707411)) (node (lf 8523358271) (lf 118757658837006) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 7305649324896429572116) (lf 16443613413) (lf 16443613413)) (lf 3408193)) (node (node (lf 1351717) (lf 109962706092076) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 108862053597232) (lf 128107132035271) (lf 128107132035271)) (node (lf 9298226494919463764140) (lf 140751985213476) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3416479)) (node (node (lf 130304812884133) (lf 117659958689846) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564352149) (lf 140754334302278) (lf 14564352149) (lf 14564352149)) (node (lf 140204310421687) (lf 140753998905462) (lf 140204310421687) (lf 140204310421687)) (lf 963880284506996808)))) (node (node (node (node (lf 1138821) (lf 783713207050420254) (lf 1138821) (lf 1138821)) (node (lf 35737416605737) (lf 9298276011418640646208) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798002144061571270) (lf 138005085618292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141303956299961)) (node (node (lf 11610988683) (lf 92369580261406) (lf 11610988683) (lf 11610988683)) (node (lf 1116998273120764072) (lf 1107970729612066824) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 15101321425) (lf 6051207673089068548108) (lf 15101321425) (lf 15101321425)) (lf 3195139)) (node (node (lf 5838725143) (lf 7895981175048344272936) (lf 5838725143) (lf 5838725143)) (node (lf 175926223028272) (lf 85222217875478) (lf 175926223028272) (lf 175926223028272)) (node (lf 1908841) (lf 1153049058022850582) (lf 1908841) (lf 1908841)) (lf 3211601)) (node (node (lf 11745435783) (lf 109962840309806) (lf 11745435783) (lf 11745435783)) (node (lf 1679437) (lf 14497022107) (lf 1679437) (lf 1679437)) (node (lf 16577880275) (lf 17181376580) (lf 16577880275) (lf 16577880275)) (lf 900827138461597726))) (node (node (node (lf 2483134469) (lf 11544002604) (lf 2483134469) (lf 2483134469)) (node (lf 11363716799950764785684) (lf 123158993305676) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12765696389844098957338) (lf 1130534364192292972) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 9187586568371679461560)) (node (node (lf 43432789794823) (lf 9297942726354516951070) (lf 43432789794823) (lf 43432789794823)) (node (lf 1564827) (lf 85221546950668) (lf 1564827) (lf 1564827)) (node (lf 843811) (lf 1153030365653811212) (lf 843811) (lf 843811)) (lf 3162383)) (node (node (lf 7896026205551422750854) (lf 9371846801737359360040) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11953940559313576148996) (lf 1130538756467507222) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1049465172316979368) (lf 1044936279626416164) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3211625)) (node (node (lf 57727649128485) (lf 105565196386356) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535523106831) (lf 138002668585028) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104933028021) (lf 1044943972181000260) (lf 139104933028021) (lf 139104933028021)) (lf 11274616867))) (node (node (node (lf 4764852231) (lf 1135007172125491254) (lf 4764852231) (lf 4764852231)) (node (lf 9002857885867424759972) (lf 136354475212896) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1843421) (lf 74771354484744) (lf 1843421) (lf 1843421)) (lf 9445872513900345000124)) (node (node (lf 14026924173) (lf 8264961087021922041886) (lf 14026924173) (lf 14026924173)) (node (lf 12953559213) (lf 1107970729880502284) (lf 12953559213) (lf 12953559213)) (node (lf 7315726437) (lf 8781388847497343172622) (lf 7315726437) (lf 7315726437)) (lf 3359023)) (node (node (lf 10551960982613777399822) (lf 7527055302971760164908) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1646665) (lf 1062939682415673380) (lf 1646665) (lf 1646665)) (node (lf 13429720636300764741676) (lf 9002902910864219226148) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3309941)) (node (node (lf 11745468587) (lf 138550545711156) (lf 11745468587) (lf 11745468587)) (node (lf 14027432137) (lf 1130517868967493702) (lf 14027432137) (lf 14027432137)) (node (lf 113038991888536552793096246) (lf 140751985492038) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 1144021519816441908))) (node (node (node (lf 13490004103) (lf 136349911810126) (lf 13490004103) (lf 13490004103)) (node (lf 16577454263) (lf 85221278515208) (lf 16577454263) (lf 16577454263)) (node (lf 8523604047) (lf 7674737322161552801800) (lf 8523604047) (lf 8523604047)) (lf 141304359002305)) (node (node (lf 7748434236364146507923) (lf 1116979577060179998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523341871) (lf 1071941932995690510) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 140751985082388) (lf 1892455) (lf 1892455)) (lf 3522881)) (node (node (lf 88255274414891845003001860) (lf 9371864818334892130348) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595147913) (lf 14496784432) (lf 128106595147913) (lf 128106595147913)) (node (lf 13503584176538450182222) (lf 9076861023945032040484) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3359103)) (node (node (lf 1062944631225090188) (lf 9371954895824997842998) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134155184308434) (lf 1130531063778312272) (lf 134155184308434) (lf 134155184308434)) (lf 9372063017957968363734) (lf 1144024269602144328)))) (node (node (node (node (lf 1204359) (lf 963857192145567774) (lf 1204359) (lf 1204359)) (node (lf 1369129474381414440) (lf 112163608428616) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 9076798002144061472918) (lf 17181925592) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141303956283625)) (node (node (lf 11610988677) (lf 774706002561171486) (lf 11610988677) (lf 11610988677)) (node (lf 1007677) (lf 698136016963354636) (lf 1007677) (lf 1007677)) (node (lf 15101305041) (lf 738667309266403340) (lf 15101305041) (lf 15101305041)) (lf 3350935)) (node (node (lf 100615985488019) (lf 98967321215016) (lf 100615985488019) (lf 100615985488019)) (node (lf 1153027620231151800) (lf 137998776172566) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282128667113555558440) (lf 101166076002340) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391835)) (node (node (lf 15503532167) (lf 117659421818926) (lf 15503532167) (lf 15503532167)) (node (lf 59928551661581) (lf 129754721378412) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 140750777417798) (lf 2007157) (lf 2007157)) (lf 963877533244899358))) (node (node (node (lf 9463472261) (lf 963865988238589998) (lf 9463472261) (lf 9463472261)) (node (lf 134702591025331) (lf 9372081008709192351820) (lf 134702591025331) (lf 134702591025331)) (node (lf 2056413) (lf 1130538762238869612) (lf 2056413) (lf 2056413)) (lf 2089211)) (node (node (lf 9961593105864873598986) (lf 810734799580200990) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 2056371) (lf 936833944040112140) (lf 2056371) (lf 2056371)) (node (lf 1892581) (lf 140751985016844) (lf 1892581) (lf 1892581)) (lf 3359007)) (node (node (lf 18790645768) (lf 9150503887250951602216) (lf 18790645768) (lf 18790645768)) (node (lf 98531217821735768226848834) (lf 137999715532836) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449976939) (lf 936838887815807012) (lf 7449976939) (lf 7449976939)) (lf 3178861)) (node (node (lf 12416524453) (lf 9298059832039456702516) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929465414) (lf 138004279394372) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980549861) (lf 1044949469739221060) (lf 16980549861) (lf 16980549861)) (lf 918828887084204067))) (node (node (node (lf 1122439) (lf 1116998271174115392) (lf 1122439) (lf 1122439)) (node (lf 9002857885867424645268) (lf 139654889193596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810637) (lf 891813890416492552) (lf 1810637) (lf 1810637)) (lf 14093884496544902398014)) (node (node (lf 1155209) (lf 9371765731446508404766) (lf 1155209) (lf 1155209)) (node (lf 16980091061) (lf 85221681004558) (lf 16980091061) (lf 16980091061)) (node (lf 7315693637) (lf 1071957875914293262) (lf 7315693637) (lf 7315693637)) (lf 3309873)) (node (node (lf 1302685) (lf 7527082324569524437036) (lf 1302685) (lf 1302685)) (node (lf 57729796874311) (lf 1107975678689460260) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127590605) (lf 8560226089090658467876) (lf 139104127590605) (lf 139104127590605)) (lf 3309943)) (node (node (lf 15772016811) (lf 9150449851752004452406) (lf 15772016811) (lf 15772016811)) (node (lf 1728595) (lf 1130531063107223622) (lf 1728595) (lf 1728595)) (node (lf 136905775538359) (lf 1062968273274765392) (lf 136905775538359) (lf 136905775538359)) (lf 900827140743299136))) (node (node (node (lf 13490266249) (lf 1117010365802020950) (lf 13490266249) (lf 13490266249)) (node (lf 101717107974313) (lf 936833943771676680) (lf 101717107974313) (lf 101717107974313)) (node (lf 17114603743) (lf 1153030365385375752) (lf 17114603743) (lf 17114603743)) (lf 141304224751841)) (node (node (lf 99516339626131) (lf 9298122870339612098590) (lf 99516339626131) (lf 99516339626131)) (node (lf 17114341567) (lf 85222083657748) (lf 17114341567) (lf 17114341567)) (node (lf 7449927751) (lf 7305649325995941199894) (lf 7449927751) (lf 7449927751)) (lf 3260741)) (node (node (lf 99517145063557) (lf 9371909854331165917228) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107668906121) (lf 138004547862576) (lf 128107668906121) (lf 128107668906121)) (node (lf 140203773452463) (lf 17181376560) (lf 140203773452463) (lf 140203773452463)) (lf 3539327)) (node (node (lf 1433647) (lf 900825483825446976) (lf 1433647) (lf 1433647)) (node (lf 134155184259220) (lf 1130534362313244752) (lf 134155184259220) (lf 134155184259220)) (lf 9372063017957162926262) (lf 1597518))))) (node (node (node (node (node (lf 155653) (lf 15033983072) (lf 155653) (lf 155653)) (node (lf 16040452267) (lf 12885540928) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748119) (lf 140754334384208) (lf 119311441748119) (lf 119311441748119)) (lf 206716307161192)) (node (node (lf 13624254603) (lf 16912711804) (lf 13624254603) (lf 13624254603)) (node (lf 106115288703145) (lf 1130531058946473992) (lf 106115288703145) (lf 106115288703145)) (node (lf 1843297) (lf 1062968268442927112) (lf 1843297) (lf 1843297)) (lf 1157564759124410560)) (node (node (lf 12147990677) (lf 139648580960286) (lf 12147990677) (lf 12147990677)) (node (lf 17114325167) (lf 1130517865612050452) (lf 17114325167) (lf 17114325167)) (node (lf 1908967) (lf 936849887629803542) (lf 1908967) (lf 1908967)) (lf 3227975)) (node (node (lf 125906229436549) (lf 98967723868206) (lf 125906229436549) (lf 125906229436549)) (node (lf 8560262142083443769480) (lf 17181925424) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139654017630382) (lf 17181638704) (lf 139654017630382) (lf 139654017630382)) (lf 100066027552803))) (node (node (node (lf 873778601320824964) (lf 783718704608559144) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 16308936883) (lf 138551887888456) (lf 16308936883) (lf 16308936883)) (node (lf 123709622509769) (lf 1099005862830047336) (lf 123709622509769) (lf 123709622509769)) (lf 136905641107641)) (node (node (lf 95118293049477) (lf 9371720695450234617886) (lf 95118293049477) (lf 95118293049477)) (node (lf 1564861) (lf 1130485979237498892) (lf 1564861) (lf 1564861)) (node (lf 17248821457) (lf 8781388846397831544844) (lf 17248821457) (lf 17248821457)) (lf 3211529)) (node (node (lf 118209782210711) (lf 105564391079976) (lf 118209782210711) (lf 118209782210711)) (node (lf 680003) (lf 138003206029334) (lf 680003) (lf 680003)) (node (lf 128108608430249) (lf 1044925280483147812) (lf 128108608430249) (lf 128108608430249)) (lf 3440993)) (node (node (lf 100067236446342) (lf 136351119769646) (lf 100067236446342) (lf 100067236446342)) (node (lf 1062970472298815690) (lf 135252279517302) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16712114419) (lf 17181638840) (lf 16712114419) (lf 16712114419)) (lf 783718697226534947))) (node (node (node (lf 11074183301) (lf 819754098697355316) (lf 11074183301) (lf 11074183301)) (node (lf 134702859493557) (lf 16643981390) (lf 134702859493557) (lf 134702859493557)) (node (lf 1826971) (lf 140754334679156) (lf 1826971) (lf 1826971)) (lf 14020088513050675347516)) (node (node (lf 11745222791) (lf 9297969747952281223198) (lf 11745222791) (lf 11745222791)) (node (lf 4362575925) (lf 1130531059214909452) (lf 4362575925) (lf 4362575925)) (node (lf 1990887) (lf 1153003977508569102) (lf 1990887) (lf 1990887)) (lf 3195173)) (node (node (lf 1269899) (lf 1116985074618318888) (lf 1269899) (lf 1269899)) (node (lf 118210990497927) (lf 891802896575283236) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 1107975676206022692) (lf 16040943787) (lf 16040943787)) (lf 3244399)) (node (node (lf 15637749897) (lf 12080234548) (lf 15637749897) (lf 15637749897)) (node (lf 53331750412361) (lf 134150821412932) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 140753058463812) (lf 2023543) (lf 2023543)) (lf 963877534318641198))) (node (node (node (lf 1237127) (lf 1008916278163537992) (lf 1237127) (lf 1237127)) (node (lf 12819308727) (lf 1130484879457419272) (lf 12819308727) (lf 12819308727)) (node (lf 16980353181) (lf 140749837500424) (lf 16980353181) (lf 16980353181)) (lf 9445881521099734106334)) (node (node (lf 1204243) (lf 9298023791147809767454) (lf 1204243) (lf 1204243)) (node (lf 4362592311) (lf 1130512367651176462) (lf 4362592311) (lf 4362592311)) (node (lf 15906709733) (lf 1153049057485979662) (lf 15906709733) (lf 15906709733)) (lf 3424567)) (node (node (lf 1843393) (lf 9371810775139363586092) (lf 1843393) (lf 1843393)) (node (lf 57729259970569) (lf 16845832240) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135037413930598572) (lf 1153035864822644772) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3219847)) (node (node (lf 59926403915789) (lf 1008906378532208694) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309215443) (lf 1098987171132375110) (lf 16309215443) (lf 16309215443)) (node (lf 136905775440055) (lf 140753059381352) (lf 136905775440055) (lf 136905775440055)) (lf 918844288233209928)))) (node (node (node (node (lf 548871) (lf 17047249022) (lf 548871) (lf 548871)) (node (lf 26941189365801) (lf 136352327729216) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804250415255) (lf 138004548747372) (lf 135804250415255) (lf 135804250415255)) (lf 136905775554745)) (node (node (lf 1155085) (lf 7379454321087469649950) (lf 1155085) (lf 1155085)) (node (lf 1116998273120780468) (lf 1130534357481406472) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 23623114832) (lf 1153051256106614792) (lf 23623114832) (lf 23623114832)) (lf 1157563659344150720)) (node (node (lf 2080563219) (lf 7379472340983537303592) (lf 2080563219) (lf 2080563219)) (node (lf 1441187619047702576) (lf 1071941933398343700) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577781959) (lf 1153030366324899862) (lf 16577781959) (lf 16577781959)) (lf 3391821)) (node (node (lf 1026919682362613892) (lf 9297978763947629002798) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13758980235) (lf 138001998348358) (lf 13758980235) (lf 13758980235)) (node (lf 16577896691) (lf 14497022020) (lf 16577896691) (lf 16577896691)) (lf 138551552606332))) (node (node (node (lf 2483101701) (lf 11275567144) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 1135019264605536332) (lf 1482805) (lf 1482805)) (node (lf 16711885001) (lf 140753058881640) (lf 16711885001) (lf 16711885001)) (lf 136904835801273)) (node (node (lf 7527046286980775231620) (lf 8264925058224903012382) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 2056381) (lf 137998104920076) (lf 2056381) (lf 2056381)) (node (lf 827427) (lf 1062950676525318156) (lf 827427) (lf 827427)) (lf 3178765)) (node (node (lf 963870386419851410) (lf 8265042157312772997160) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11953940561512800755778) (lf 1071941933532561430) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 136904835670185) (lf 891813892295540772) (lf 136904835670185) (lf 136904835670185)) (lf 3162467)) (node (node (lf 126456052433030) (lf 7896026217641687826484) (lf 126456052433030) (lf 126456052433030)) (node (lf 1062970472097464460) (lf 108862053597252) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662517) (lf 140753998643318) (lf 16443662517) (lf 16443662517)) (lf 918841537642201128))) (node (node (node (lf 1543577607) (lf 100066027749430) (lf 1543577607) (lf 1543577607)) (node (lf 103915996881045) (lf 136353804124246) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056395) (lf 7674584199774221926408) (lf 2056395) (lf 2056395)) (lf 139104664527037)) (node (node (lf 783713206178758790) (lf 7527091324072197799966) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8389107765) (lf 1130534357749841932) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 7674584203072756809742) (lf 1990851) (lf 1990851)) (lf 3457321)) (node (node (lf 1302559) (lf 9150593959243499175976) (lf 1302559) (lf 1302559)) (node (lf 1035937878814244998) (lf 118758262923300) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 68726792233005) (lf 8560181053094384680996) (lf 68726792233005) (lf 68726792233005)) (lf 3482023)) (node (node (lf 128105521160329) (lf 123157382692916) (lf 128105521160329) (lf 128105521160329)) (node (lf 1513262256791076936) (lf 17181139012) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 66528440148023) (lf 8560226107782356140102) (lf 66528440148023) (lf 66528440148023)) (lf 107214463942708))) (node (node (node (lf 2751537159) (lf 117658213859406) (lf 2751537159) (lf 2751537159)) (node (lf 12282388631) (lf 85221278351368) (lf 12282388631) (lf 12282388631)) (node (lf 6510338079) (lf 1044909887320522760) (lf 6510338079) (lf 6510338079)) (lf 9408965512754617893054)) (node (node (lf 14161191059) (lf 9371864810638310735902) (lf 14161191059) (lf 14161191059)) (node (lf 4228309023) (lf 1044920335231418382) (lf 4228309023) (lf 4228309023)) (node (lf 15906676901) (lf 7674584206371291693076) (lf 15906676901) (lf 15906676901)) (lf 3440961)) (node (node (lf 29140078370853) (lf 918828887218683948) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614601) (lf 138001997414448) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135037413527748780) (lf 8781695104366632828964) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3441021)) (node (node (lf 130303739076749) (lf 9298122883533751631926) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443482329) (lf 118761215713360) (lf 16443482329) (lf 16443482329)) (node (lf 140204310323415) (lf 9076861061328427384936) (lf 140204310323415) (lf 140204310323415)) (lf 13422362659)))) (node (node (node (node (lf 1204357) (lf 819742004069449758) (lf 1204357) (lf 1204357)) (node (lf 11215908654132681343016) (lf 9372062987713613070400) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8191327264458147414166) (lf 135254427000950) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 136905775456473)) (node (node (lf 13758472331) (lf 9371702681051725103134) (lf 13758472331) (lf 13758472331)) (node (lf 516157) (lf 1130538755527983112) (lf 516157) (lf 516157)) (node (lf 17248821471) (lf 1153003977374351372) (lf 17248821471) (lf 17248821471)) (lf 3219847)) (node (node (lf 5838921751) (lf 94569274638376) (lf 5838921751) (lf 5838921751)) (node (lf 175926223011888) (lf 137998776008726) (lf 175926223011888) (lf 175926223011888)) (node (lf 66527500509225) (lf 9076861016248450646038) (lf 66527500509225) (lf 66527500509225)) (lf 3244369)) (node (node (lf 15503581353) (lf 112161863598126) (lf 15503581353) (lf 15503581353)) (node (lf 59928820162629) (lf 16846094520) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577880243) (lf 936857586492899398) (lf 16577880243) (lf 16577880243)) (lf 918841536971112478))) (node (node (node (lf 4630618117) (lf 1116987276057837612) (lf 4630618117) (lf 4630618117)) (node (lf 11363716799950764670996) (lf 136353133035596) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1827037) (lf 1099008061853302892) (lf 1827037) (lf 1827037)) (lf 1024123)) (node (node (lf 43433863667727) (lf 9371729702649489375262) (lf 43433863667727) (lf 43433863667727)) (node (lf 2056383) (lf 137998105083916) (lf 2056383) (lf 2056383)) (node (lf 876579) (lf 972891878117212172) (lf 876579) (lf 876579)) (lf 3211535)) (node (node (lf 1543675913) (lf 7896125290236420390952) (lf 1543675913) (lf 1543675913)) (node (lf 11953940561512599404548) (lf 140747891458070) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9150634525732254580904) (lf 1062950678135930916) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3228009)) (node (node (lf 57727112224777) (lf 9371810779537410097204) (lf 57727112224777) (lf 57727112224777)) (node (lf 52232238784527) (lf 14496784452) (lf 52232238784527) (lf 52232238784527)) (node (lf 16712114405) (lf 1062958370958917700) (lf 16712114405) (lf 16712114405)) (lf 13087604776))) (node (node (node (lf 4764917767) (lf 1144014371380248630) (lf 4764917767) (lf 4764917767)) (node (lf 9002857885867424759956) (lf 138553498501216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101305037) (lf 891787497708060680) (lf 15101305037) (lf 15101305037)) (lf 9445872513899808129212)) (node (node (lf 1171593) (lf 100066161770526) (lf 1171593) (lf 1171593)) (node (lf 16980123837) (lf 698140415144149006) (lf 16980123837) (lf 16980123837)) (node (lf 7852597349) (lf 9002749776382260445198) (lf 7852597349) (lf 7852597349)) (lf 3457327)) (node (node (lf 10671546511) (lf 783720898397323308) (lf 10671546511) (lf 10671546511)) (node (lf 44535120453701) (lf 1130533259848810532) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127639757) (lf 9076689887159191650340) (lf 139104127639757) (lf 139104127639757)) (lf 3162487)) (node (node (lf 11611234443) (lf 139650057355316) (lf 11611234443) (lf 11611234443)) (node (lf 15101206733) (lf 118760544624710) (lf 15101206733) (lf 15101206733)) (node (lf 113039213249465437307715638) (lf 1153049061244076102) (lf 113039213249465437307715638) (lf 113039213249465437307715638)) (lf 878307492667850806))) (node (node (node (lf 11342520453) (lf 138548935098446) (lf 11342520453) (lf 11342520453)) (node (lf 16577388695) (lf 137997836648456) (lf 16577388695) (lf 16577388695)) (node (lf 6375989279) (lf 972886380290555912) (lf 6375989279) (lf 6375989279)) (lf 141304358969569)) (node (node (lf 1220629) (lf 1134993975838097438) (lf 1220629) (lf 1220629)) (node (lf 8523341855) (lf 1130534357884059662) (lf 8523341855) (lf 8523341855)) (node (lf 7449944167) (lf 9076861015148939018260) (lf 7449944167) (lf 7449944167)) (lf 3178821)) (node (node (lf 99517413531813) (lf 11543363628) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668971721) (lf 16846094384) (lf 128107668971721) (lf 128107668971721)) (node (lf 13503584176538450182190) (lf 12348588080) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3383707)) (node (node (lf 1062952877763674252) (lf 136351656640566) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 120960776290452) (lf 1062963871671484496) (lf 120960776290452) (lf 120960776290452)) (lf 9372063017957968363702) (lf 112163272900684)))) (node (node (node (node (lf 1597575) (lf 1008893188419354654) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 13422411848) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1062977065811017832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141303956283609)) (node (node (lf 13758472325) (lf 7895981169550786134046) (lf 13758472325) (lf 13758472325)) (node (lf 516147) (lf 1130481581190922252) (lf 516147) (lf 516147)) (node (lf 17248821469) (lf 7305649320498383061004) (lf 17248821469) (lf 17248821469)) (lf 3416479)) (node (node (lf 118208171532435) (lf 7379517376979811090472) (lf 118208171532435) (lf 118208171532435)) (node (lf 1597507) (lf 891797948437413910) (lf 1597507) (lf 1597507)) (node (lf 108807751456828358694338600) (lf 90164517273636) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3539291)) (node (node (lf 12282355847) (lf 9298122879135705120814) (lf 12282355847) (lf 12282355847)) (node (lf 12248998395249496195084) (lf 138004548485228) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 68727597867061) (lf 118761215950928) (lf 68727597867061) (lf 68727597867061)) (lf 13087522846))) (node (node (node (lf 10000343173) (lf 1008901984512376878) (lf 10000343173) (lf 10000343173)) (node (lf 99517816152213) (lf 14362001486) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810587) (lf 1099009161364930670) (lf 1810587) (lf 1810587)) (lf 2056435)) (node (node (lf 9961593105864873598982) (lf 7896017198347805163550) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1400987) (lf 1130517865075179532) (lf 1400987) (lf 1400987)) (node (lf 1925349) (lf 1153049057351761932) (lf 1925349) (lf 1925349)) (lf 3440927)) (node (node (lf 253979) (lf 9371864816135868874792) (lf 253979) (lf 253979)) (node (lf 98530627489893313900199942) (lf 101166076878884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040960235) (lf 118758262210596) (lf 16040960235) (lf 16040960235)) (lf 3195245)) (node (node (lf 11342749833) (lf 918833285265195060) (lf 11342749833) (lf 11342749833)) (node (lf 100949364644900102929465358) (lf 129752774836292) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664461493) (lf 140751447654468) (lf 139104664461493) (lf 139104664461493)) (lf 918841537910636588))) (node (node (node (lf 13355786375) (lf 1135012669683630144) (lf 13355786375) (lf 13355786375)) (node (lf 1499191) (lf 698134917183275016) (lf 1499191) (lf 1499191)) (node (lf 2072797) (lf 936849886690279432) (lf 2072797) (lf 2072797)) (lf 14093884496544365527102)) (node (node (lf 14026907785) (lf 864777995108745246) (lf 14026907785) (lf 14026907785)) (node (lf 12684992669) (lf 101165472792590) (lf 12684992669) (lf 12684992669)) (node (lf 7315693605) (lf 140749837549582) (lf 7315693605) (lf 7315693605)) (lf 3375413)) (node (node (lf 1581215) (lf 98967589650476) (lf 1581215) (lf 1581215)) (node (lf 44535120453641) (lf 1130538757407031332) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127590573) (lf 8707800041680603316260) (lf 139104127590573) (lf 139104127590573)) (lf 3424633)) (node (node (lf 1417261) (lf 109963377180726) (lf 1417261) (lf 1417261)) (node (lf 5839151123) (lf 1062958374113345606) (lf 5839151123) (lf 5839151123)) (node (lf 140204444672231) (lf 140751985573968) (lf 140204444672231) (lf 140204444672231)) (lf 12885426211))) (node (node (node (lf 900812293645844612) (lf 1135024764311535702) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 136901614297269) (lf 1130517864806744072) (lf 136901614297269) (lf 136901614297269)) (node (lf 17114587351) (lf 972891877848776712) (lf 17114587351) (lf 17114587351)) (lf 141304224751809)) (node (node (lf 10537312403) (lf 9371909846634584522782) (lf 10537312403) (lf 10537312403)) (node (lf 12819292335) (lf 138001058529300) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 7674584207470803320854) (lf 7986798663) (lf 7986798663)) (lf 3293509)) (node (node (lf 125906229469349) (lf 123156845821996) (lf 125906229469349) (lf 125906229469349)) (node (lf 1044953874766045382) (lf 130852286480432) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 139654017663206) (lf 108856349327408) (lf 139654017663206) (lf 139654017663206)) (lf 117660831105059)) (node (node (lf 61026184060943) (lf 109964048269376) (lf 61026184060943) (lf 61026184060943)) (node (lf 134155184308372) (lf 1130537660848177232) (lf 134155184308372) (lf 134155184308372)) (lf 9372058511608756486326) (lf 139651063988302))))) (node (node (node (node (node (lf 286725) (lf 16643981347) (lf 286725) (lf 286725)) (node (lf 16040583343) (lf 117660629778496) (lf 16040583343) (lf 16040583343)) (node (lf 122610110881943) (lf 127557845606504) (lf 122610110881943) (lf 122610110881943)) (lf 206716307144808)) (node (node (lf 13624270987) (lf 17046929534) (lf 13624270987) (lf 13624270987)) (node (lf 136902151184565) (lf 1062934733338279944) (lf 136902151184565) (lf 136902151184565)) (node (lf 193520556818512) (lf 140751984984072) (lf 193520556818512) (lf 193520556818512)) (lf 9482770506747171569856)) (node (node (lf 12147925125) (lf 9298275992726942973982) (lf 12147925125) (lf 12147925125)) (node (lf 17114325151) (lf 138003206012948) (lf 17114325151) (lf 17114325151)) (node (lf 16577847527) (lf 118759605059606) (lf 16577847527) (lf 16577847527)) (lf 3260743)) (node (node (lf 810742502202318980) (lf 9297969756748374245422) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1044953874766045320) (lf 12349300804) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1144045712696983726) (lf 140753058463792) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 112163273539660))) (node (node (node (lf 1089541) (lf 900812294920405032) (lf 1089541) (lf 1089541)) (node (lf 12282388627) (lf 963882476215320652) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930391) (lf 1130537662458789992) (lf 136904298930391) (lf 136904298930391)) (lf 141303956185305)) (node (node (lf 112710479093893) (lf 6641611579735509680158) (lf 112710479093893) (lf 112710479093893)) (node (lf 1548467) (lf 738675560435449868) (lf 1548467) (lf 1548467)) (node (lf 9445746397716005191888) (lf 9076536751577721241612) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3227913)) (node (node (lf 118209782145159) (lf 7527172394363048755240) (lf 118209782145159) (lf 118209782145159)) (node (lf 1630403) (lf 1044920335768289302) (lf 1630403) (lf 1630403)) (node (lf 136904835899593) (lf 1098968476816900132) (lf 136904835899593) (lf 136904835899593)) (lf 3490145)) (node (node (lf 126456052433064) (lf 139649654702126) (lf 126456052433064) (lf 126456052433064)) (node (lf 990906280989769868) (lf 138005219573878) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136905641320629) (lf 140753059119208) (lf 136905641320629) (lf 136905641320629)) (lf 819747494782369827))) (node (node (node (lf 738671712145571973) (lf 12080873524) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 101716973625493) (lf 16912449614) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728715) (lf 140754334695542) (lf 1728715) (lf 1728715)) (lf 1711436586065756220)) (node (node (lf 11745353871) (lf 9371756724247253647390) (lf 11745353871) (lf 11745353871)) (node (lf 4362575917) (lf 1062934733606715404) (lf 4362575917) (lf 4362575917)) (node (lf 1892547) (lf 828752500919402510) (lf 1892547) (lf 1892547)) (lf 3227941)) (node (node (lf 10537312397) (lf 1144006672785195048) (lf 10537312397) (lf 10537312397)) (node (lf 127008023044231) (lf 1130512369127571492) (lf 127008023044231) (lf 127008023044231)) (node (lf 9224444023324234301610) (lf 140748494766116) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3285391)) (node (node (lf 101716168319113) (lf 8265105214304626065460) (lf 101716168319113) (lf 101716168319113)) (node (lf 53331750395977) (lf 138005084799044) (lf 53331750395977) (lf 53331750395977)) (node (lf 69827109511271) (lf 1108015258624950340) (lf 69827109511271) (lf 69827109511271)) (lf 878301994975412276))) (node (node (node (lf 13355901063) (lf 13423050824) (lf 13355901063) (lf 13355901063)) (node (lf 12416639127) (lf 698140414741495816) (lf 12416639127) (lf 12416639127)) (node (lf 6510338135) (lf 891787497708224520) (lf 6510338135) (lf 6510338135)) (lf 9445881521099734106302)) (node (node (lf 1543675923) (lf 109961766567966) (lf 1543675923) (lf 1543675923)) (node (lf 4362592303) (lf 936833944174329870) (lf 4362592303) (lf 4362592303)) (node (lf 16443580645) (lf 9076861011850404134926) (lf 16443580645) (lf 16443580645)) (lf 3350935)) (node (node (lf 123158188507292) (lf 7527172396562072010796) (lf 123158188507292) (lf 123158188507292)) (node (lf 57729796874249) (lf 10402431024) (lf 57729796874249) (lf 57729796874249)) (node (lf 1067481769849749676) (lf 1044953871812460580) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3375485)) (node (node (lf 90673421238059478307651620) (lf 12214452278) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134419) (lf 1107994370387132486) (lf 14430134419) (lf 14430134419)) (node (lf 136905775308983) (lf 1108015265201700972) (lf 136905775308983) (lf 136905775308983)) (lf 109964249645128)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144052856904466556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737416622125) (lf 138551351017536) (lf 35737416622125) (lf 35737416622125)) (node (lf 135804116164759) (lf 130856380489838) (lf 135804116164759) (lf 135804116164759)) (lf 141303956300009)) (node (node (lf 9887797121270128132100) (lf 7527028273677414498334) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1116994424628740264) (lf 1098963530357309448) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 15101321433) (lf 6051171644292049518604) (lf 15101321433) (lf 15101321433)) (lf 3162371)) (node (node (lf 5838659603) (lf 7527046293573482151976) (lf 5838659603) (lf 5838659603)) (node (lf 175926223028284) (lf 140754333892628) (lf 175926223028284) (lf 175926223028284)) (node (lf 2023655) (lf 1153035863883120662) (lf 2023655) (lf 2023655)) (lf 3359055)) (node (node (lf 1026919682631049348) (lf 7896071250339426730030) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15772246155) (lf 114361558589520) (lf 15772246155) (lf 15772246155)) (node (lf 16443662547) (lf 127555697705028) (lf 16443662547) (lf 16443662547)) (lf 878300893987373086))) (node (node (node (lf 4630585349) (lf 819749700650844204) (lf 4630585349) (lf 4630585349)) (node (lf 64324987297813) (lf 1144026463994495052) (lf 64324987297813) (lf 64324987297813)) (node (lf 136904298930377) (lf 140754334580840) (lf 136904298930377) (lf 136904298930377)) (lf 9445854497302812360888)) (node (node (lf 1171471) (lf 95668115193886) (lf 1171471) (lf 1171471)) (node (lf 1564851) (lf 101165472776204) (lf 1564851) (lf 1564851)) (node (lf 876647) (lf 140749837533196) (lf 876647) (lf 876647)) (lf 3195149)) (node (node (lf 963870385950048390) (lf 109962437656616) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11953832472922519257092) (lf 1130534358420930582) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1117020816129425608) (lf 936849888569327652) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3195235)) (node (node (lf 1384489) (lf 8264961099116549947444) (lf 1384489) (lf 1384489)) (node (lf 1062970472298815628) (lf 138001997414468) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 139104933028069) (lf 936857579513495620) (lf 139104933028069) (lf 139104933028069)) (lf 92364211552291))) (node (node (node (lf 4764803079) (lf 1008906382558887990) (lf 4764803079) (lf 4764803079)) (node (lf 134702322458773) (lf 138552827412566) (lf 134702322458773) (lf 134702322458773)) (node (lf 1663131) (lf 1153011673687425032) (lf 1663131) (lf 1663131)) (lf 9445872513900345131228)) (node (node (lf 9597722761) (lf 819741998834958366) (lf 9597722761) (lf 9597722761)) (node (lf 8389107757) (lf 1098963530625744908) (lf 8389107757) (lf 8389107757)) (node (lf 1089999768121016514) (lf 972867688995258382) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3391789)) (node (node (lf 10551960965571011592206) (lf 9371954888128416448552) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8486466154191170060422) (lf 1044925283906158628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788191944845590604) (lf 8707755005684329529380) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3195253)) (node (node (lf 1044936279962452104) (lf 9150593965840568942644) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1513262256791060552) (lf 17181925444) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69826975260759) (lf 1153035867104346182) (lf 69826975260759) (lf 69826975260759)) (lf 13087703092))) (node (node (node (lf 4899282953) (lf 123155772080206) (lf 4899282953) (lf 4899282953)) (node (lf 16577388723) (lf 101165472743432) (lf 16577388723) (lf 16577388723)) (node (lf 8523604055) (lf 1062924286098440200) (lf 8523604055) (lf 8523604055)) (lf 141304359002361)) (node (node (lf 12013723795) (lf 963857187447881758) (lf 12013723795) (lf 12013723795)) (node (lf 8523341879) (lf 1062934733740933134) (lf 8523341879) (lf 8523341879)) (node (lf 16443547813) (lf 936849887495585812) (lf 16443547813) (lf 16443547813)) (lf 3473729)) (node (node (lf 88255274414894044227608610) (lf 7896125292435443646508) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128107668906183) (lf 114359611818032) (lf 128107668906183) (lf 128107668906183)) (node (lf 1957999) (lf 9076843009546522525732) (lf 1957999) (lf 1957999)) (lf 3506557)) (node (node (lf 846771849111306380) (lf 9371909859828724056118) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14832836757) (lf 138003206504528) (lf 14832836757) (lf 14832836757)) (node (lf 140204310323383) (lf 9076870070726705397868) (lf 140204310323383) (lf 140204310323383)) (lf 13423370312)))) (node (node (node (node (lf 1597573) (lf 864778000343236638) (lf 1597573) (lf 1597573)) (node (lf 1369121227842879528) (lf 9372081002112122585152) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 9076798002144061571222) (lf 138005219836022) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 136905775456441)) (node (node (lf 112710479093899) (lf 6641602572536254922782) (lf 112710479093899) (lf 112710479093899)) (node (lf 499763) (lf 140747891343368) (lf 499763) (lf 499763)) (node (lf 141302345474265) (lf 738667307924226060) (lf 141302345474265) (lf 141302345474265)) (lf 3318163)) (node (node (lf 47830836371475) (lf 7379481348182792060968) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953559225) (lf 138001058545686) (lf 12953559225) (lf 12953559225)) (node (lf 13282196222757368004680) (lf 1153051257046138902) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342673)) (node (node (lf 12282306695) (lf 11677581358) (lf 12282306695) (lf 12282306695)) (node (lf 44535388872717) (lf 127555698122856) (lf 44535388872717) (lf 44535388872717)) (node (lf 16309182643) (lf 118760544862278) (lf 16309182643) (lf 16309182643)) (lf 86866653634590))) (node (node (node (lf 4630683653) (lf 1135001674567352364) (lf 4630683653) (lf 4630683653)) (node (lf 101716973740197) (lf 138552156323916) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810643) (lf 1130537662727225452) (lf 1810643) (lf 1810643)) (lf 1040507)) (node (node (lf 9961448981879698046982) (lf 6715425577628246376478) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1466539) (lf 891797947766325260) (lf 1466539) (lf 1466539)) (node (lf 942115) (lf 1153035863212032012) (lf 942115) (lf 942115)) (lf 3244303)) (node (node (lf 18790662164) (lf 8265060171711282511912) (lf 18790662164) (lf 18790662164)) (node (lf 1630279) (lf 140754333909014) (lf 1630279) (lf 1630279)) (node (lf 1117020816129196200) (lf 140749837729828) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3309929)) (node (node (lf 57727649128457) (lf 7527172400960118521908) (lf 57727649128457) (lf 57727649128457)) (node (lf 61028331806735) (lf 16846094404) (lf 61028331806735) (lf 61028331806735)) (node (lf 136905641205941) (lf 140750776483908) (lf 136905641205941) (lf 136905641205941)) (lf 878300894926897196))) (node (node (node (lf 9597689991) (lf 963875883843240000) (lf 9597689991) (lf 9597689991)) (node (lf 9002839869819446395028) (lf 139653010145376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980386013) (lf 1044909887320358920) (lf 16980386013) (lf 16980386013)) (lf 9335178535360133824700)) (node (node (lf 14026924169) (lf 9150404802561591132190) (lf 14026924169) (lf 14026924169)) (node (lf 12685058221) (lf 738675560569667598) (lf 12685058221) (lf 12685058221)) (node (lf 7047258181) (lf 9076536752677232869390) (lf 7047258181) (lf 7047258181)) (lf 3211569)) (node (node (lf 14966579351) (lf 95669054717996) (lf 14966579351) (lf 14966579351)) (node (lf 57729259987013) (lf 1071946881670430756) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127639725) (lf 1153030367264423972) (lf 139104127639725) (lf 139104127639725)) (lf 3252619)) (node (node (lf 15772000427) (lf 9372080995515052818484) (lf 15772000427) (lf 15772000427)) (node (lf 15101206729) (lf 138003206422598) (lf 15101206729) (lf 15101206729)) (node (lf 140204444672243) (lf 9076861042636729712710) (lf 140204444672243) (lf 140204444672243)) (lf 963877534855512118))) (node (node (node (lf 13490004101) (lf 139648446742606) (lf 13490004101) (lf 13490004101)) (node (lf 9076653869361651925142) (lf 891797947497889800) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523603999) (lf 8560181037701221892104) (lf 8523603999) (lf 8523603999)) (lf 141304358969537)) (node (node (lf 3556941843) (lf 8265105202209998159902) (lf 3556941843) (lf 3556941843)) (node (lf 12953575607) (lf 1130537656418992142) (lf 12953575607) (lf 12953575607)) (node (lf 7986815079) (lf 828752501456273430) (lf 7986815079) (lf 7986815079)) (lf 3195205)) (node (node (lf 95119098552453) (lf 117659287601196) (lf 95119098552453) (lf 95119098552453)) (node (lf 119311039013001) (lf 127553751547952) (lf 119311039013001) (lf 119311039013001)) (node (lf 13503516619794991923246) (lf 127555697705008) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3441023)) (node (node (lf 8707709974640019669132) (lf 138550679928886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1098999269854691476) (lf 1130533262801600592) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 9372063017957968232630) (lf 13691805772)))) (node (node (node (node (lf 1204363) (lf 10604478494) (lf 1204363) (lf 1204363)) (node (lf 3691421747) (lf 117661166649416) (lf 3691421747) (lf 3691421747)) (node (lf 15101272279) (lf 1130533264412213352) (lf 15101272279) (lf 15101272279)) (lf 141303956283577)) (node (node (lf 11611119757) (lf 94568603549726) (lf 11611119757) (lf 11611119757)) (node (lf 516123) (lf 698139315498287116) (lf 516123) (lf 516123)) (node (lf 141302345441489) (lf 7674584201973245181964) (lf 141302345441489) (lf 141302345441489)) (lf 3449251)) (node (node (lf 118209782145171) (lf 7527091329569755938856) (lf 118209782145171) (lf 118209782145171)) (node (lf 565315) (lf 936833944711200790) (lf 565315) (lf 565315)) (node (lf 13282196222757367775272) (lf 891802890870849572) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3318163)) (node (node (lf 15503646895) (lf 9371909855430677545006) (lf 15503646895) (lf 15503646895)) (node (lf 130306155323595) (lf 130854233006190) (lf 130306155323595) (lf 130306155323595)) (node (lf 13724936103172250681444) (lf 1062963873617641552) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 1135014319085289502))) (node (node (node (lf 11074084997) (lf 11678220334) (lf 11074084997) (lf 11074084997)) (node (lf 134702322573477) (lf 1135024762163740750) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827027) (lf 1108016360619688046) (lf 1827027) (lf 1827027)) (lf 2056427)) (node (node (lf 10671480971) (lf 8264952079822667284510) (lf 10671480971) (lf 10671480971)) (node (lf 2056363) (lf 118757658820620) (lf 2056363) (lf 2056363)) (node (lf 1990885) (lf 9076861010750892507148) (lf 1990885) (lf 1990885)) (lf 3473695)) (node (node (lf 1286299) (lf 963862685006020648) (lf 1286299) (lf 1286299)) (node (lf 98531217785703672605851654) (lf 138001058660388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726091) (lf 1044925280483311652) (lf 15906726091) (lf 15906726091)) (lf 3244397)) (node (node (lf 15637749925) (lf 112162266251316) (lf 15637749925) (lf 15637749925)) (node (lf 1712209) (lf 138004547862596) (lf 1712209) (lf 1712209)) (node (lf 16980549813) (lf 127557845188676) (lf 16980549813) (lf 16980549813)) (lf 13087637548))) (node (node (node (lf 10134610055) (lf 1144019868938387520) (lf 10134610055) (lf 10134610055)) (node (lf 1396149973036711958) (lf 1130480481410842632) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1810589) (lf 118759604944904) (lf 1810589) (lf 1810589)) (lf 141304358953199)) (node (node (lf 1712269) (lf 7896071241543333707806) (lf 1712269) (lf 1712269)) (node (lf 16980091053) (lf 85221681168398) (lf 16980091053) (lf 16980091053)) (node (lf 7852564549) (lf 140747018371086) (lf 7852564549) (lf 7852564549)) (lf 3391797)) (node (node (lf 1843359) (lf 100067101294636) (lf 1843359) (lf 1843359)) (node (lf 57729259986953) (lf 140748495478820) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307497500845) (lf 8781587017975575740452) (lf 130307497500845) (lf 130307497500845)) (lf 3449251)) (node (node (lf 26941055082509) (lf 918834384776822838) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761491) (lf 1130533262130511942) (lf 1761491) (lf 1761491)) (node (lf 140204444672215) (lf 1153049061915164752) (lf 140204444672215) (lf 140204444672215)) (lf 12885450816))) (node (node (node (lf 1138699) (lf 15033663584) (lf 1138699) (lf 1138699)) (node (lf 106115288719529) (lf 118757658787848) (lf 106115288719529) (lf 106115288719529)) (node (lf 14967038111) (lf 8560226073697495678984) (lf 14967038111) (lf 14967038111)) (lf 141304224555201)) (node (node (lf 12147925139) (lf 123155906297886) (lf 12147925139) (lf 12147925139)) (node (lf 12819292319) (lf 85222083821588) (lf 12819292319) (lf 12819292319)) (node (lf 16040927463) (lf 8560027923010472411158) (lf 16040927463) (lf 16040927463)) (lf 3342661)) (node (node (lf 99517413499013) (lf 136350985551916) (lf 99517413499013) (lf 99517413499013)) (node (lf 972891882211819656) (lf 138004682096688) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1144045712696983726) (lf 127550328700976) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 1597475)) (node (node (lf 11142112670088899674126) (lf 112163071557696) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 1761367) (lf 1107999867945271376) (lf 1761367) (lf 1761367)) (lf 2039929) (lf 14362894422))))))
set_option maxRecDepth 524288 in
private def p28185 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xff66ad8f011e190fe61fc843707f93c4e2f384189e1b35242558c4d1ab634bc7868efb19f93c36786837b1ab13c3602a81cd064201f40138d3b0a0a06ac29a826909a2358c7778ed49e0f0cfc77cc0b90d6e1c12764c4470882104a3adc3f10eb539b613582909abb14ec2a9474b8a060c9c1b78ec88e5f131c01244ab9ab61cbc78084ab035e1344385c5050a6112ae78084aa8b23175c26744ab8e963c1c25542738b220b02137c26f04e60b02255c5051a923c346b1804f09563bcc03886ab0dce1c2c76a8ef919f91d6e6b084df1a751d2e6ae84db1a751cbe6ad8e6d0e9512e63b2872f09711bf627e83211daa100c38485d50e3e1d6a34bc6970df91d563b187549cdb356477e8d49035e34bc02783210a0a39b40d58cfd04d2358c76a87030eca1bdc1908ef31d653c4600f80ac9e0f140c7834f0f8a7a159a786cd2f03863c2e13481aa9e1314f42c0474b9ab61d2c780cf011a5d1d2e6ad85050e963c1e2728d2f038614c2781c40d1cb91d2e6ad8f030e953c1618f802f06653c0e77e8d589e0318a46b24eff83b60b02751cea30ded3bf6281832706de0d323a5cd5d1ab635243a58d589df71414736474b809e3bcc03886ab0dce1c2c190874b1ac63b5467e85051df339b46974eb3866634ea3a5c04f1de601c435586e70e961c2c30a8eb304d234ba759c505035a07ec6b28eb31df213ec6af865f1c313be6190834107fe17dc32c865f1abe15d629d85749def06442c14eb3864217e475983ff1abe13ec1a04ef583f60332779c02f1a753bc625184309dcf3b9c2184eef86663bb671387029dd718ac6b24ee988820e92773c4a31ac91016203840508a13b9628e8ee39d321cc2770c31f09be0cca20dc5f50af2133a20cc419087e106a76fc0691c893b761ef84169db70d4c28e8ed989ae34ea76bc02d0052327a76ac4fd08060d02769c71f0d513b4602c807c9d9f139c31085349d9b139c31185349d970144040800e8d6f1d5c35b4ec988160d3a763c015002204a2762c011025538962c6860d0bf10d26193834884b7018c1a6425784b60a9c12b413180d23892096c131003604b2761c5e11cd13b0602181869d7f0ba42368e808adb03a408445698ada12f42b446d18e9a1b4275ec4f90a39080e0e88202944f03a409548e9944e044c4744ebb8dce1ce20b8c169006607940b84eb98b1a3aca75bc10504a917ee31d86390d0d17de2fb84c50bf53ad628781ac8eef0be471c475f84c21ddc372c75f0dc93ace283865f0be93ac61f085988e9f1d943a74eaf83aa009274ec04f1d390cfe190833e8ea31d1c3a84ead84420b02755c2ab057a07ba754c50b099d3a9e0e0850b00b606a2752c0710d8b1b14751c7650d493a8639a86d98eae1b6274fce990e213a76190833f00e21c043b186a28ed30d9c1ad8a788ebb13fc298430d85ce0c32321c6430d3b1da434e872309111a7e34f875c86630c7c1984e9b86420cea74cc7630e013a5e0b481708c8b18d43224e95863e135c1b083309d2716fc329439d87120e72748c481060e19aa740ce8109113a3e22d83a69d1b18ec23e85f10cd13a2e13486669d1304f4176811102a13a1e09e82f1016a054a731c2e71cc53a162dd85a9099d3a0e167854d0c913a061888e7f8e4e1ca43784e7d8c7211742d886569cf70bec335465588c2195273cc6390ca619542c684eb099d071e01f84ef0492071c0c64695801e1a543494e778a860e421a8c06706a139d631d85d70cd210fc2cc4e738916197435cc7730e4110463af86b886a30c9c208850d06a139c6182866c9cdf13a40df85329cdb099c0e181aa9cd713640b84e4f864e393a734c3010ccd399e27385309ccb08a41604e6385920c42730c40b06a1397e00f812a9cbb03a4097466d8c7619b23a9c3df08a11d0e3b187428d2f1a5c3a94e5b95ea2bcc2284e598e3e1bf272bc7650d893956116828c9ca70dac728c5031c99393e2058369069d1b2e07582c08d371a6c365408b828a022a1a5c32706953936193834c9c8b0c9c7224e3d8356141428883828d7738f435d4e4b8ade082a321c6350c85392629e857c9c8f18ec0d6850b0a1e19b2722c5110699390e28781aa9c8303bc0944e3f81d204a271ec7750e4138ee08180fd004938e60e9820a9c6f116c1fa4e35864e0d42719ce21091538c6193851106a138be22a83d1074d38b61ef83fa9c571be4358c7570d611c3e3ba870e8e7f1d5c39f4e298c721952713c7650ded389628881aa801b003400084db0aa60cc4711c73f0eae1be2367c76b0d9d388670087229c3f1bf438f86c89c3b0b4c70846678c76199a70dc6f70eca1cca323c59d059a191a3b6c53d0ac91b86370875f0ed914e6280852e8a6f14dc25d85389c331314264857c9c2f12ec25e857c9c2b041c1fe4e138ee61d9a708c1d303e9383e31c82df0ac2195a706c6350c8d382e2c2830e9c1305d416b81ee9c0f1bac36fc76b0dbd3816194832b08a11cb611086f383a60b5c16045859c021baa2c1c58309861612350c6a10de51a46348872d09711b563a686d48da71dd43694e0387be0fda700c76b0ed137fe3748dfd8eea1aea6fdc7790d831ca436047738eea1dca479c2d703e10c5618887730eea1ba2189c46908da23ca14ac315052a0c4a6fcc13d08da0ba40a84df787160e926fac2e5062537ce2a382bd08a1) (q (ReplayFast.packedGroup 6 0x355a735c3971d29393e1ad83551a7d390e27c851f0e621cd474c8715067e0f2c0298c8f072e3322294c5290c2a18842cc84ce812302440124e159c3239b26f9c4ff1c91334e1d983b119a5348628581a88eeb352c1aa8d3c8ed7140c1a7441b8a0e106a3b2c0651a411d8e02b8e4c8eb30c0474546fd80aa1bf23abc63f1be51d360328f348e8f0c8476a472982d239aa393c6351d051c7e31c8e92873b0f0c1ce471d88b638520a9c13d02a505be0b4816e82e705a40b9432d863e0cb2197c31f065d0cd618f833482a304f40a8414f827a053a1a0c3210681196e31b865a8c8f18d4323433d86420cf21a1c3210685192631a86488cbb18dc32e46e78e521c9a34cc6e70d311aae37386aa8e131c7c38446cd8e9a1b32347c76b0d1d1c363b5870c8e331dd438c46e38eea1b8a38dc7470eb11c563ab87148d5f1d94357400f8ec6003a219c71d08651c6638c84328d1f1c6c219400f8d1e003a34cc699001d12ae02984aa84b70c9c12d4e0f8c7a3ac20b8c4dd02e135961948e768cab18e432a4d6388ea3a1a6b0c63b1cf5357e0338e4e9ab3141473740f3828603ca2ccc63d0b31199631d86648cd318ec334466b8c7619aa1c8c3290721052e09f814a8a8f18fc2a346538c72194a328c6390ca1193e31c864e869f0c9c1a741598282056232bc6390cad35260328e429a77019477d4d2f86023a32666c63b1d2108e62308e0e83f307e46a4823900a63332690c12d018e069267ec2090b050cee27c83211dca0cea5a5c3df082507e62028b4b03f234ba676c6b30de933367988ccc993f02fc01241f983821d6a0f9c1f3055207e25a5c40500b635645a58b4904712d2e2028d5900b633f402a8d49169314441b88e4c8e93135c28d4693810202e2122c5091c9908e611c8d491e6609146ac426b8a7a158a122c2451e6e34bc1358ced1a7600dc76c8d4906423bbc79742458472352479982451a4112d6776833e848b33f47928ced1a5e039c79b85ff0472352427c8321080a2d2c5a48f2f1e06070438187091ac61d9438f86010d261d246b28d6106320a4c69d8245006e081c6af80d501b6333464f8ecb077207f425a85769e4b3cdc69785ff080a07047818f251ac51cb617e872c9e6f08e46a48f371e670d5c69d42078382016c753850b040a081c7994f3581d23cd279bc2391a9213e46978f2f0e121c7c39b82391db2145a797c4051e06358c0e0805b0472352427c832106823b541ff8cfd04ce06ac0d2850b1e5e357a76cced904713c0e02d81c10e0109ae202823900b20fc46b086011ac609ac7814f3584ea04ba799c1ab04c7098c1604f3181aa1012736c5071cd93cbe0fd812d029a031c66684ab07721c1435b80bc9e5b11f47384e4384ea390a790cee30a353c2e1c38e4c9de307ec096814d01793bae1348ee78a1e069a76dc62b1de10cce18f84d70665389628782691c4910162028d209d670c7c1994e6d8cbe17ca730c06504ea3ad2626c1470211101e22984a6880b35642028eeb1a5d10166268239080a0d9469d4405880e35646268edb19da10142058eb2880b31346ac8405080e3b6c6768d2f1cc200ac11c81b7026a33f47738e6d1ac601c478586aa9cdb019c2868e6d04d60c5c147812f1c4a03bc12c4f0b8dce1ce47854ef384d204c276dc4071ab210146268239036e34bc79084090816358c67e84f7009a3c944988ef31db53c9611c86011ac23594125831905253c8679384069e1708e40db8f209de73cb469d4e61809a33f43adc26702611aa626b84f50a35101e6ac8c4d047206dc6a4835f1cc234bc30c86251ac6358476b87370e3e1aa420385ff009e08e41af81b70eb634ec7968ebc9daf13543008ebc9cc33524626804f1de51c062878f0a8def14f432f857c880b08e428981cf1dd61012203cf3119d910167928cfd00ca101419385111cc1101611c8513039e3c9467e8c4d1a920e04027823906be13e4190826700ca3cbc1ff83410e021d8c3518f3119da03a4203804f16962d241f784051c0a1bdc0138ed7010a0092798c04f04720d7c0db802b00e13cbe218815f02593c9611c8c4d036e013479280690a2239341a98d3b09ae3c9c2048d6309ee146c796c02f047206dc795c7371e531c7c35480709e4f01a47184f25989a0134779c2390a260e047738ef30472352427c832106be0ffc1a087010ec61a8c791c1b700e11bde11c84f906420d7c77383ff0dee0d02790c2391a76135c1a984f70a353c6632585629d771aac75d851a9e033aec355474b80ce1d2a1f5c3eb08a1356e281834d864e0d3211ccd5b1e02140c193823906a63c621fbc45b07ed0d361a9834c9e3301a41a64e7388d639ca39ec7650e793c066ad8f011e313c7e0e2807c9e37137c2d04f199a923c6469746b38ec61aca3a2c7570e893c666ad8f19039a3c6a78ec1e309b60e6c6ae4f1b84720d4c29b8d5a9e33313411c83591a753c5e0fd82169d6704d467e43fd807a01f20aac155025508e61fe806907fa016c6ad823907f9090e2c685f2847331346ac8061199a019467e8d2f038614146a480491de618b409a8ced04720c841348d630dee3b5211cc32116962d241478291034e08e412182f9058208146af84ab0def1c0c3b286f71d653c562728f0e9d671d6c75944ab89f60ee419f43fd895631346ad83fd1e1b0c9c28183730699) (ReplayFast.packedGroup 6 0x13fc2994cd189d2062a665ce570e66146a664c3b31cf5330e37f869b02e532960708de0994706cc6f68ca19a7636a264fc4e31d2e387c7594c9d8a0a13a464dc1ab03520634396818a991f017478643af80723aca1d4c3a908720eba4fdc65f1c291fa601b832e8f53082428581ac8d2703a464f8a268c87082469044b59c3639aa1f7c2ff04ed0fae1f783ea8063168c26740038006333c0fc84b5000635346658031198601541a9837b19a233246638f0319ae100c7778eec8063000c4fd8d4d199607e425a8ccf00b60d4c1bd8cd1199200c4669850b0356099c66342078e421222018c0db191e0e5c74340038006071402d80db0a0a06a40fd84b506f60d4c0fc80310766014c69e8ca101020e5c01a87a88063000c25a85131a95000e25a835303f2081c1d980530c863c0c06d80031ade328c27e8081067e1c1435b80b903f63a9c6b681fd1a49000e0fc82070766014c25a835309f20cfc38286b70e06389c321805b0382036c19b8ef1193a33fc3f4803119363a9c0fd86930172000c7594c9b8766014c27c833f0e06389c67d8c9b194a3acc00183b499f70ecc02984f9067e1c0c71380811cd60ed46a0403181b612b426a84d71a860fc40184c9d83f20ecc029835309f20cfc38286b701b6348c6508081076a02e46b481fb1d4d190e0fc84b506a6081c3218d3f00a60ecc38980db19451c4e01a83970c991c46244868f0e4519361e587130e22389c74c8e768c87014c1d984f9067e1c1438a83cb01b63b2a1dac053095607f477c43178a1e06a2103c05b096a0d4c0fc8f3106e233ec6a58b45168e135c6968f0301b6355464e84f7010239ac01a83970df2389c35887150e66023c68f8e2b07960f3c28b851b1a9e0ed46a886010426081c6a98643062e19345074d2d896a3cc41b88d2c9e6312d46a6837c99f308a4707469399f2326c0288692817b076c26740bb817a002405d4d519c623542792c7330a2d3bc61338ef10349359e26185629a9b016c7184d4b9ace35341bd8d4a9acf0dc41b98d669ddb036c6474edb8b720fca746c10d0d293a1e1e58e6f8eea39aa721ce27065938ae26d8081006a078c0478e2b066134e63598f249a6312140b34d2b9c2e1d72693c4ff19d3139429840319c4e014c1908ce91936039c04080310d2934761ca8e9499f734f41b88d3899ef139c280860b0a6133b618082c0806339ac0188ce899ab38642fe4c9989a6145a64bc059144d324e2848e3493f701ec25a486388a60fd2290c455074912d60fc88630a42016c1a584b51986332c02a89fb00fa009c01d803d1992323c1cb8c9319a2141467b8ecf198e335478184df19ae0cd4776874699270154777840319ae1c0466349fb8382331a25ac05b069607e425a89fb076639bc6a549fb83f2218c290805b069612d40e2807d004e00ec28281a903f6324c01e8929192e33dc64c862d0a6a10c4272816503e625a410989fa993301440fd81f91a5632647658081017233b41974cf78a0a07146988ecd07f1325e0288d1d192e348c04083971d9e02e469386b509be389c19a4c9399f633e464983b300a602041cb87a99d1a02e225ac05b0696148443181f919ee0144721807d004e00ec01e87a9076612d47438edb1ae213e419f87051d321c5439883cd090a10c42ff86250a2e135426b8d429d0f34f46b384f9067e1c0c675ce27066512d66998c99096a34aa3f4cd251a3a12d464b47a980a2353469c8c9d19d60c7c73583970102039c37a86f90d66003c35887e90f52023c08980b7041a347a721c1f910c6148467b805100b60d2c0d781c11a5a0ecc06d8d311a6613e4721833f0bfe3a1a797c0ff01e539ae01a8e6a99ef016c1a58cf700fa00ec67f4cf7838233da792c10d016d232e08a811311953a1e2188705090a3a1a77dc92b02262232290c52103f2016c1a58f25038a3bec31685369e4b016c1a58e4f9c9e07e2290c52103f10d0e08983429df734b41aa8d2a8487140430582429ddf00d427c8e6b1dda0d0276cc3f51d07111c1d344b5806a39ac27c84b499ff324c67f8cfb19f213e41d98053006a12d473547758e2a1be2290c77500ba1dac69e83611acd147e29084a90a3d355e39885169aa30edc1d98d509a8f12040ac4d45871a022a653cb45168e1142431c1f900b23a0c00a80270076218c6a3812b029a3b646ab8ca71a893b96713832e9a8b34ec6634ca78766014c6a48505035207ec05e86b50d6e389c382833f095213f46a28ca71dab0e5c1984e8d8d6a1adc71387051cef0cc4254833e9aaf3b6474180591a8e218c3b5803b004e07e46658c9d1a7202041cb8d1f0a0a0cbc37c86b1011e078c6a784e50a65351e02c88630ed607e43ba8e7703f2355c1aa8d4690c73a0c00a805903f23b54097886304ce331c1d98d2c90c701647418015025607e4746815b10c53a3602c8e8c9db301d47414ed580b20d2a70dce1b0e913b2e695839719313a361a58e4f9c9e3a32741c0591e3e016403e8059069607e40d78e8301b607046638d331a5a014c27c83b31c860cfc2ff87050e2a34c41e6848508613ac63a484d7006e3a4e3998e919c4e3aca741c059069607e40e08e829d1b35341b08d389d1713e419f4e878e2a0f321a7c509069d3a0e699835b1a5939ee27c833f1d3e0f3273bc4a30c4e10c2737ce6f0862189c6ab4e6f8946))) (q (q (ReplayFast.packedGroup 6 0x36ec63f83591b993e3629f83909f170b843294f6b88ca3daa7c4c4ef031d3e1e2ef8f8588fa19a27c1ce330e4d3e06182866a9ee7115c7b94f7f89de062a7bec3e701e53dee16a8e289ef310dc20b4f7785ea11dc32e42cb859605b411a4f7589da062a7b9c67f1c51392e0578e4a9ee313b40c44f6f8bc219a27b6c4ef09da195a776c46b1dd93dae1708e289ed319ec2d986529ecf13ac7874f5188de3d427b2c2eb0cb53d7e04d8f5e9ec7074c182820a9ec314142974f5f812600927aec22104a93d6e2d88f5a9ddf11dc7774f5b85be19ec22b86528dc30b343708e0c9eb31b9435e4f578a16069a7aac06104153d4e3b9865c8ec31a843b04f518b92196a7a7c1ef1e9b13b40c64f4b82ea094a7a4c3df08290ef61c483bc9e8f01840124f45814607d266ac50719a93d0e2b8865c8dc31b841194f419c02191a79ec54d11090fa61f484509e67174432d4ef1822a0982777c2ef1ddb172c32d4ded818e082a669ce1719a5379e27781889baf0e442284da983de075c2b14d15808a34526c4c045030d35ce08585c504ed26064ab8571130135b627481889233250c05a89189a87019c1a54cf589c634f264ec4e9191700fc0c54c3b89ce379a03fc07f0d4a389c6a18f4119e901fe6a18c3b00fe35b2326cea51a7901fe03f864d193a322a075c0eb0455350603087a882ab017c0aa407f80fe33d66b98cf51b5134560768108997f00b47528f3480ff1934645807f1bae013c6f68d411d9501fe270807f01a232fa1a6c04d00e101fe6f6807f0a121384031834d0c9a322c016816b1b5235046c48f35039e1b243d48ed304ce01c40268d149be3136428d4de789fe186c2984d4389c201fc1a98dc71a86375a6e3c063048936a603f84e10c8701843214ca5881638d2270c64d19163ccc6f68da91a7634546528f331bda36a46c4864d1916339c6b981b109c2371a673c0451dd913867998ded1b52070c777864d1916339c02584e10d923b4c03883530a6e18b46f344e180fe3ccc6f68da91e7a37c42708eef0c9a322c6738d89009634f465f8ef11c293d066e384e3075d3cfe02180e29e7b139c0e186230eb93cee0df818c9e73019413381aa9e6f0114277824f03193cce3268c8b1b8e00bc03f850b1e66375c034834d09ae339c0258d89036e3852799cdc70c9a322c1af8d89036e339c0258f329e6b136469e4f33805e3cc626b8e149d233a443524d65810a3592790c6d9042d3b2e27c835f005a136477c4def89b213d46658d3c9bc300a469fc04b00e101fe69f807e9aa306ec3ad407f9d96354465f8def00fe37b427a8d410c9a322c790804b19ce03646f084b51b8d3c86765864d1916354465f80291a8201c2786c249031934fe76987371d9637bc03f8ded09ea350469f4ef99d7601c2765c07f1bda19347658c8a9aa301fc6f6864d19163544765c3651b8d35b66a0864d00e2322a6a8cc3b1a82193464580d119ce012c0388def00fe37b427a8d411da61cdc69fc7491b8d33d60dd8da89877193461d8c8a9943091c08446c389ea0ec469f407f80fe193464586c31bae33d41ae8ca099eb371c6f786c31bae13ec3268c8b00fe35040178e9d0762328606c8de08d87193464586c3193b01346508d148d87354403f836b1bc219346458d6d0d8630ee0178dc68d8701fc1b58de100c635043268c8b00e21a947138c3b0d8632fa61dcc3b008a35cc73b8dc6987730ec61c8dc71cee35cc0df8c9c8d87034403fcd891a8237bc3268c8b19ce012c0fe8da91dde1b0c74c86b30a0a070c77c80b900fe020465f8ecb1bae01a409881a904ca082c0e98cf5028e0104056839301be37846b6807107961c543534cf59b52193467a8c8a9df30edc1dc8de11bae01a472946c39b523bbc3268c8b1b12012c6a086a30d8601c477c8cf599ea04d469d8d149df33bc465f83530c9a322c6e383591bae379c1f88df109be34f47288d7300223bb2778cdc70c9a322c1b180df1bc13bbe3268c8b004e00b40158d7319ea3bb60e484e91dab091c0c64ecb9a8612aa753c4e70c3614ba750c0671ca13a1e271833086d7140c1b54e7789c63b526a6c4fb005235322a3c38b0a8d386e11082769c2b3acc6b7c6ff0d5601c26b6c64d19160d8c6e34d519aa233d26b4c4fb1a9b0ec474e4d419a8235346f6864d191636240d88da91ae634ec0228ca51a29355631683750a6d0dae1b5825a9aa7140c316836f0a6935463268c8b026a34543a58de69a9f18b42984d4d8c9a322c0db8d889a9714440d44d418c9a322c6a08d73036236226a1c64d19160d646e34d419b5206bc3268c8b1b1206dc6f684e91a76063468a8247194b04d467a464d81b635043264ca386b6146a326cca5197e328c68a8dc7063e00d41cb864d01aa339c040805100b6328c68a8cbf1b120ff403e8cf5007e039c6b9816903be003c356808e8c9b379c1a983711bae015432683b10766016c6f7864319cd328e65f8da91bce01646e38ca306a60dc41bb837b1bae37846f683971cd61be438a83cb07620ecc1338def0f52339a651ccbf1a82371c6c48ed1007e35cc0f98ca303be32941df83970752243a6a0c1c11b5134fe790833e9a7b00cc0ef8e969a5b0dec01f81cb1da13496277818c9a47088417e82769a43085c750851e9a3f00fc03e4cff85ae384267dc0a30751335e02d807c99a7) (ReplayFast.packedGroup 6 0x5c40d881b70f76086c5ab8c210e762e7a3ddc2b908962a9c5618aaf0e7713a4282870112dd086e21e844f06f211142258757057a0acc10d800d035e05c40d881b7075a082c0138017055607d40f1873b0f7626041cd8fab06d62eb24c0c44508963ea45a08b87175a13a46a887011c62354c20b47bb97721d061cd89708e771cec5dc84db1e3a0e6c1ac873d8e823964198473b89f60c840f1853b0a0a1cf459e8b8709d2136c78e839b099e1cec3dd85890d211cf628282b9089634ec380873d09d225be26787bd9f42166239ec445066e112c20e8b4116222d6c1cd840312dd05c639e8a5d057a0de4159821b041605c40138fb114e51cf615e82b30436154606a820a82e30354545400d857a086c0fd8379055607d400680270aa205c452e803f15663e9c55384db0f7905c60f182170dae1cf472b8f1d02e229cc01f8b408aa3113c21e8acb1516078c1d68fc11781003610d81fb06f2009c0068fa70aa213743dece970c833c84363400d857a0acc10d820b06f20aac0fa844f087a0eb402281fb004e0504006864113021ef40f182170dae1cf478e8fbf95fe04d458c8b871e53099c76347bd95660d643de498180e21a943538e270db2085c0f18ab309b63b841988abf159e3eac7948ac3037e14144a9c3751d9d19065658bc103c60e6c48781bb173d0036320804d009e050c0a08953001a04a44c08fb584ce2e2a4c0c04d001a35444c0400d8a762a8c0068b18930314ec5578b87001b078c1cd800c92a701340278be1165a35445cf4641809e0d4c3de864104b62f823dec35304b62ada320c1e3042e1b5c39e8f1d175a096e288825a8aa33e9c5538b57042e1b5c39e8f1d1681086e3de89530436154453482ab057a07d41bc8fbf1f4e009c3208981035a3ed47e4c1c316793f162368dcc9f6b009c5348981039e2d3c1338b11009a3ed4038836516813ed627a84d3089e111421e844b0d4e3b4c36c87371f8e146c56b835306be096c653498189e614442828b45169e013c269835f1df119060a28141121607f40668ad68aa329a40d781b7035214145a7421b92a6086c0d781b1036606a42828a8284373ed415582bd03ea0de43de8fbf0a763e9c26e81710d8e1cfc2a983990db23f1c2a8821b1f4e05140a08641019a2b9a320c2ab057a07d41848641027e11141598871130219b4723866b0bc212943464fb592a60aac15e81f506f21ef47df8fa7154e29740d88fb5154e137401381b11d2e395c3998fc51586070c5574fc589ea146c1b28ab29f6b0aac15e81f5028a05047da890a92a70aac15e81f506f21ef47df8fa712a62a9c7e281af03663e8c5614fc589ba14ec0138e970d8e1cfc36c85531f56035c7e38a9a92a710f42278379075a0aac15e81f50f7a3efc29d8fa712a63f1426e81710d8e1cfc36c8f1d0aa63eac7e380d715bd3f1e0fe82169f8b2d047e0c39b00ea243a4a9c1af12a63f045a04953835e06cc4a9839b1f462ee24a9c1af12a53efe7d3844f087a2b2c5ab8fc5075a2f041cd890f03663efa7e2c4dd159606bc0b886c91cb22b2c0138bc11f870e6c19a47bd85560af40fa844f027e10f41d687bd17822b2c1cd81e310613efe6108fa38a0a06a23dec43d089e0eb41bc803f05560af40fa87bd1f7e29740d484f30a0a2b0c0db8fa29f7f078c7df8fc18736254e4a98445056606a4287866d12e615c44b64fbf83c629cc0d48505177206dc48a47bd804e1ef47d88fbd83762e1a7d8c39b1f53136c78e87411cb20cd23dec1af037e2b0c27a8fa286f30aac15e81f5028605141bc87bd02d63e947d880251f520c9c5638c31177a2f7427d8035035e06f40df8a87183a0d647ddc04f1f7301c478087489f6f036410547bd85560af40fa8143028a1ef40128fa7027e1e0a7dac1fd019a2a6a7d3cfb51f4e2b1a7dac1df03c62d4a7d9c145028203323dec2ab057a07d4227843d16f21ef4555437985560af40fa844f087a0de45bc8aab1f621ef61d68b3903ca1ef41cd8b669f632aac5bc82ab057a07d42278143087a05147d28025075a2d9c0d783270736136c01a8b6b1f661f94198807b0dfe29b43558fb09f670d5c1ac8b77039629b27d2c143028a3e927d6c2e9061d1ef60a181450f7a00927d5cfab07320e545594fab95760e6c5d8437985560af40fa844f028610f40a2802509820eb47d58ac706f22d4c0c587b983762e6a1bccbbd006a130428581df0f7a0e5c5fa87b9183a3eb40d781b10a660de45434fad977a138c0ef8035064e2f743d181c5150e0d647d647b9864e2f745de835703661ca43dc87a30d9201ec7698a871f63013c0384fab9f563ea27d7c1b319961ca27d6c04f0c993eae0f087be9f5313047d481e30f7d3ea6553818b03762aba7d3c1e1154d3ca60a181451e5206bc0db8a5d007e3e9601284c103153ca60a28143156613d47d18025064e130455b818b06ae06f428d8a5d0e6e00bc0278f289f472acc01f804514ba2a7c1b28eb0829f044c0a7471f88ba0b6c38f4fa184920622705c4eb07e51b96705864884bf0b9412f830f0dca1bb27cfc63f0a8611427cec11d024600927cdc3df08393e661ef842107e93e261278f889f2f16ac2de84ce9f2b11ac77686b909113e4e1c3837f0a0638d2776c2ef1dd93e4635d848c814f029c0a54f8f888e110420b4dcd82a636ee35d848898ff)) (q (ReplayFast.packedGroup 6 0x2dcc5368133186201c261ac4d716cd30c63528e27004e3acc5b3496f82fe07ba099c1430282013c0268b6b1626102c099826716c518860a18145004a13040a28143004a0c9c5b58621069a2ddc5b3835701c229b402784d7155600d421e844b1d661bfc3558071035e06d43a58b6316723c341fd474b835e06d45b18ed5167118860a18145004a2dbc1a68b771556113c21e832716ce0e9c5b58361072e1f941c08e6b0df21c541cb836101aa0f2c1d98ada869b113c0a1843d028a0d34012862116de0e9c5558b670e5f0e5c3fb4621869a0de40c4874b16e5137626e862086f3050c0a2872e869b0de41a681af03121414272843d089614c45c185298c360fca1bcc34d035e062428284e506f214c21b5c4c30ad50d365b9850516ce009c0c48aab057a0aac1b5803d008a29b40f78b390a522df41a68b6f0e970de44b4434d86c6353473b8b6b0dfe1d2c355834d162514a6272844f087a14f4294856706ea0e9a1b5cb67004e0624555836b0a520d4c1b7837506f62dac5b78a6d009e0e5c3b1c0711dca1a921b5cafb16ce06245558b7d0ec600fc536837912d22dbc1b18d4d06d62daa4b4c4e506ea14ba3b1c18909ca011c1bd83790a5d14a600b84e50572112c29e852f0a5214ca310c6270ca50626004818916cd0de63138b8286d71d2c10dc135162506260048aab16f20de415582bd03ea113c21e839b075a086c0f28b3916e6011421e844b06d618840c484ef07f518860dd8b6286d700fc536804505560ae40bd81850c420d941ac8b7716d6140c6a9836b04a9188609f8861008a2bec01f8a6d028604fc0a0813516262d8c763812b04f210940b3436b86a63b3c5b9421b887a113c1d6800915562de41cd82ab057a07d4418400986f20aac15e81f5089e10f40048ac7075a2ef410d8a87007e3e9c1b5807717ba188457780d717ea0e5c1aa89668c4303845ee8bf506aa0ecc4b4436b80120de410d8a8706d601dc122436b80120de410d8a87007e2d4c7d38bbd158e009c618862119ea0dac36386d90ec630741b08bf51f8e035c577476380120de410d8a87007e2d4c5de8ac70c42009c6ad836a8c430af415981af0366307428281a906e61d8c105436b99ea1b2472c8e7701c22fd210dc00905560af40fa8379177a2b1c013821b16a60114585836b183a06dc1b286210f7630c436dc4f51d61188600482ab057a07d41bc8bbd004e2b1c10d8b53008a0dac60e8365036e135c5778e911bc10eae1b4824486d72ef410d8b5307560dac1a983591ca22f721d5c4e9035e06245cd85050db606aa1b5cbbd04362d4c2748b0b06d61a947138ee1186a06fc7d08b9a86d704d40388c0b1656013c3a58bdc843706c467a86c91da60dac60e821b17ba013c1ac807086d706c467a86c91da60d946f08def15de1eec618421b836233d43648e591da6356c6f08e7715de0dac5fa400d8102023a004c2ab057a07d41bc800d0012086c0f1844f087a18844b783ab14f62b3e1cc897092df002415582bd03ea0de400686210436078c013896f09b60e6c06c8a610102023c35886f9066925be15582bd03ea0de400680090c4229ca4a9c1af036629bc6aa8a828c43086c227843d075a03840f18fab1061086e0138a5d007e00f45598fa7154e086c56184ff12de18841bd8ecf039a2aba310c43d08960fd226ec4e70c4214ba10dc4db03661ca43648e571cb21ccc68e8abb157e0ddc1228ab706ae13e428d4009801a0de40048953156e086c56181b70a12009c26e85091c9a0da455f44dd95660d942698abb1a3a389c399851b09ee38d455f840915a5086e006800912a62adc2848379087a394c10d80451c9a3e6471a421b801201ac1bc80271f4e2a9c26e81b11ade086a4a9c009001a0de40138ef9158613fc75d895306b22aca4a9c0271df22b0c02780710d4a389c72b8acf037e254a567caa709ba086a4a9c0271566136c1988ee11f562afc4a98ace9d772b0c15582bd03ea06bc0d88aa7155e06ac27481890db709f4298421b9f4e3a5c5534009801a0de401382ab057a07d4004821b0db63aec77c8fa98f762bb2790c35917713be602784d3036e0d7c27c8ef89d771d045dc83590e751d0626981b706be13e475d8de08db7009c36d81e3089e10f41d6874117591b6e227843d0a1239341a983ad0db603647d446db83c61cec7908bb903f606dc10b8de11da61b6a7d4c1e30e822b7a790c73b00962ee426981b7035219347de8b4084373eac10d4d6f8d8e1b6469ec21703f63ecc071421b889e10f41d582ab057a07d40f18970801300341bc8027043613740d88d6f0012013c326835913030d745d8400980d6009c004835301c6371c4c040098362137469e86c70d62078c32680091f56023a6b7c21b0362137469e86c91da600341bc8027028a05047298d6f0c9a3784027875715c535be1a9898106b235bc5da4e2b8c522e4a6b7c43d089e0eb45e6849f07b126060d884dd1a7a1b2472c802713012d6e3138be893033f0c5d64831827e20c24b7c43d08960fea3decd6f06611eee0a281410eaf0824066421b843606fc7e4421b801a13fc15582bd03ea190c0d5821b09d235b42988d5904fa0d4c56e8b870e770e6c715421b8c8601ac59e80e31aaa2d320b8c2b908961c043de400d86f2005c15582bd03ea113c222843d0572112c3ab800d035e) (ReplayFast.packedGroup 6 0x1a2a5f3c1af0e022e5a5f2c04f005201c478486a703f61b6410a4b238c322e5a58cc7570266062415582bd03de13b410d84ff16462c6430a89689647394c27f818909da14f422282b3170219a4591862712d12c8e27f8abf17aa3054014804f17ca01c43518e990e8e2c8c69d8b9297cb06bc7158530970313fc2be4b1989fe062415582bd03de13b458c8b5b837e14c258cc43d0896182c1f945d78bae15f23abc13303121d5c5414aa388261ea609582768eaf29fc27f86c712d1086e1a9824504362a0c27f852f14fe1b1e3138a9684370d4c10d835917b22f5427f8b5b0a5d086e1a98bb909fe14bc5da8627179904ce099821b0d8e0d4c122825b06ca0d7c58c46c7843604cc1a986c714f60d6c7868a768d8f04cc10d835306ce0d7c7868bd08bab175453d836114e517561b283671761096e53b835714e5086e099835300f20af4159821b151629cc1ab8a7704b6298410581fd027e20fa10dc35300f20d941af8bad04b62f0415e813f0566082c56f81fd107d04ce03c85d5036e1b1c3ab87a90052086c0998aa3009e01c435286a31da6389c74c873701b21ce45b9c33317811ce635484ab15bd04ce10d85d500f21b1c3ab87a9036e2dcc5a687390d5603640994b4d981e1aa45da4133805237840388aeb009a04cc56a4aa38052050c0db814117c22eb435487371da601c428ec04d163a3ed4094421b8d8e1d5c5518b190baa01e43d4818909da06dc5a6821b0756142c26b853d0052160437b8be709ee2e043528ed31c4e1cdc198851d072618042b1864b17c92e066f0820915c5086e3ab8aa30a262f5410d8244969b14f4276844505662d345ea83270a12133c71a857d0bd219a25a6c3ab17d12c665da83ab17592a8e0c4853d0baa01e436387570f5200a427681b709f2013c03886a50d461a9c76986af1d321b6439b882907fe2a8c5da8b1909aa2f145e681450282127c30e864b0aca158c34681dd07260c2400682151dea2b7a58cc4f90286050428e85ff179a27ec5e4874702562c62551c5d500f21d5c3d481b700523b923d4cabf1ab601e23abc6c700f217540db875700522a8c3d48b731d9e2d325b9c3691c892a8e27c804f0e0e01c476987370e922d023abc079036e2afc55384d9005a1c6c03c81b707562b2c27a851b1e022a8a363c0790baa06dc3638b81157d1b1e03c85d51dae113c21e814502861b1c1d3818909da175403c81b7064e00943ab853d0ace07740bb8b731c4a1a9c36c8d3d00f12dce2898387125d1d5e227843d0d8e0e9c03c85d50a261d5c5b98bb5070e0e5c50d4b7380f2175476586c68eaf2fb45b98bb08d8f01e42ea87570f523c643638ece9e3301e42ea81b703f23c645ab84f5096a2d0278cc07903f22d342ea87570f5206dc71286a51c4e39ac5a04f0d9b8e038a3abc029036e05140a084f9009e3a7465f81f91a9a0ecc5ab875715ad1ea60db8513089e111421e844b194e32fc6f7804b009a2f845718b1d0c861ea413381ce9df32eb43838b409daf00a40db8513089e10f40a28141074e0e0476b8bad176213e474e8d4d07662f043ab8ade9daf00a476b8bd11dcb13e47dd4ed7827e0e5c4304ecf836e32fc6f7804b181e1eec5754ecb864e050c0a28025008a2dcc75dcaff026604d458c4b73864e06dc5b987331c4e3aec735813502662c7a5b9c6a90e9213cc27b8b73187d3aee0a18145004a01145818e6b15fd38960148de100e2013409987bb15a91b1e0db81df1e6a32fc363804b009a1b6410b81fb02663ecc56a4b819702356c553802d15461a947138ab3154e00b426c8eb2954701c40268aa29ab706dc5c08327028605140128045153e04d4551c13315452e0655b84f9009e2acc0178fb88e372a9c55b8707809e3b2a2eac71b0baa2a2c27a807914e629fc52e844505662e0453d84b5152e06bc251870714dd2e061b480d915160af41598a61041607f44c9471b80f217545458a5d0a2629dc1da8a6101b229dc5458a7314ba113c21e8a7b074e0e041cb83b114311c1e380862b0cda0c6434543b581020ee41da45d594fe01e40c48445089614f45c081af036629a453784ed0a1606ac32187011e7209745308a9314ce13dc02880e3075629dc20e84030e8e1c1c2be871b0cb217542c487ff099d2e060c48a9714e629fc52e80791ab629ec5c084b49ab714f40a28141075629dc27c8ba91526356c75d80cd14c2014c7124ebb9c4a014c1048a609c4b050c0a087470682299c6b7c3ff0255356e01a84d70e061c247138e570e6e0cc45b78ed7072629a454784ed1e312ea628386f6970313cc27b84f9152629dc5b9c4091c692dbe0d98f3496931024712421b828610f422581450436009402283f49557142c2878c3e9053013c1a04621973e2e9437b8ba887072a4c37b8a96869b14f4754421b864e0e0a03cc34d16ee2aac0a0862100f220a45b584f9043629b45b3835701c22d8c5b78f031cd63ca45c086f516263a6402a84030681086e0da8b3916c6011457d81411e52086a414c0790c420d345bb8b4914da06d44148b39008a2bea5a4cb4916e520a60da8b3916c6354410d4079869a2ddc03c882914da0d945b34c318986159a414cb6706c203845b7413382860504205812a80f31884555844f027e10f409980e116ce2dbc1d38397105201e44304133869a2ddc3108c35004e)))) (q (q (q (ReplayFast.packedGroup 6 0x82428581a903f60de42b783cb175a309427c805301020ecc78343cb828a050c1e5802506f2113c21e83a70e5d0f2e41880790eb60624227843d021a0e9c104850b0356182c3218379057a0aac01f81ef0f520e5c73586f90dfe1c5434d83cb16de2b5c1d98b4490630434104850b028605141938c1500491ea601f87a91a7a01dc486475b8312113c21e810d074e082428581ab0c16190c03c8379057a050c155814517720e5c3ad8327004a00fc0f78b4f03be20c23adcaed1772050c0a28bd906aa0ecc3fa8c2d1431182e285853d088a0acc30543798412142c0c4853d089e10f41d3844505660de40d5875b1586182e2728d270c16158a3adc07904120de43218a9b0a1606ac0868ab30312050c09f814502820d843ad84ed007e06340128327156e0ecc0298e7b090a059c13c8aae8eb72acc1b08a9b0286051455381b30eb600941938ab707661ec23adcaa703662acc01e8a9f155e1c0456984f71d610de608681c1155d0826227810d087a0e9c10482ab057a06f40f7818900ea2cf2104cc07021a01e40a181450eb60de455d8bf104120c9c6a5802503f600fc0fc81b30c8319045b74209980e0de45f88bf9021a2ec455d807917a20d5c1da820886f3043415e82b312da00fc1bc8bfe92db01e40868c070eb6113c21e83a703120af415581ef167a25b42888c1580ee39324b6c44f087a0e9c60a896d122234f41cb8aa703662b0a69ecbb903662d0260acd3d182a0e5c03b896706aa0d845ec4c15975a0ec45e04b3d8286051401284c10996159a3adc1dd167a1d6c58f4b3d807e3e923adc7a90eb60d8456181df169d1d6e3d48143088a112c0a28c1516060c9c2888025007a356c0ef8b3d0eb61c0471a8e4d06e2105a6adcaa715862b2c54f81b30db530563d48143028a0cdc60a8aa7158634f40d987b1125230b603b8024982b077c1cb8b4f16ae39bc60a4c07821a0af415981c50a0a2ffe2a881a8963f2aec0ef81f88f531ea45594b03889e111421e844b156e077c653491380ea0092430c35517711ea60ef8b408f470ecc56f4529807e0092104c0d515cd04ce0a181450f460092086c10d180e29ec2948079157604cc43082bd055608240f787a903862e3a3d4c1f903be2f44581844508962e3c69d8701083a2c7c5ff84031225082603c810d026614a44308c0714f62f4425b8b030a0a08245fc84fb009e062427281bf176206ac1ac80710d463a6441483ff185a1ea45f686150a611ea60a182b3057205043d44c2d9a761c0458f874717fd2c0e0d881f9171e339c69d8b03026a2c7a104c1890a7a04cc086852910c213fc2c0820901c5301e6038133021a14a443081891ab635b41cb8ab7185a34f26b6cbad07620ecc5e08adf0a7a13fc10485809a7b34f455b4d5b827e21c26a9c4dd0a5d34f61d88aca985b0ecc3dd8a9a984b2f043218ade982b0ec41e54c07821a113c21e83a7180d2c365ab8b9f19ce2c32603c13f10d521865618a8317e22f64603835d089e04fc21e83a707022182603c397177114a603c8133021a14a45f88a83158605140a18327004a009c5dc81ad169e01145848be7028a050c1938025004e2b0c5f881ad169e35445cb4be7826a2c9a0d6c363035a086a51ac5a30b311dae0e18be48a530624272810d088a112c29481c30eb6354c38084171f261daa294c10d1ca20dbc15582b30a520c6c21e8445094e04fc0a081668a532abc0868b8f021a39441b7844f087a0e9c2888b87072e10f42258be70a5228d25f3c18909ca01e415e82ab0bfe14c40df81ef12e2077c59e4be589ca0ae4225853d1a4e133c31186170b3106b670f8e76821b04cc0d6810d1c8a0da4603410d826606b40868bd895473ca4593410d826606b4541810d18422b0c03c8bb906b20ed406c8aec835b141406c82bd021a0acc10581a9057a0aac0d681bf03dd12de014802f156506b608682bd05663edc5f284b703120f4c2728e5302860aac22282b30572112c0a085050352070c0d6852f0636183c3138aa297cb12dc09f814107aa059a25bc43d096e112c5f2837507e52f9625b818909ca159c2b4843d0986112c29784dd07e512de06c84b696472c645578b8b170e2cf402784e30c992c660d88b3c896f0af408682b3041606242728567098606a415984b7031215a432582ab027e05041eb81c30636059a25bc1890ad213942b384c30b6214ba0b8c2ab057214140df85311ada3e940d585b3008a09f412a410d831214f408684b702e11fa65ea835917691376155843d09b91d5e0168029154d182e2be866f1edd12de2728f0f0aca13fc1558445056610f42be83d30a5e19bc329860b0cd1086e0d88cf482e30624086813300f22b0c5418bb9005205c410d8b4f19ea1b2476984b71bc23ea225bc35306b209145ec421b950613b410d84b700963ea225bc4ed1e1e0e4c0b88bb900e21a94713833109be309425b87e9161112de0228f8882e314f40d781b1169e2e5c28584ed1f4a05c400b84ce821b06240998079057a0aac0ee81ef09da086c3ab8b191586301c5dc850b07562f64027831f005214f45918c2917ca06bc5cb8643035206ac79c8aed03f6097459380810e8e1c0c38286b70afa02dc32c810d0dfa12dc34a4be589fa013c0a1814100e21a8c74c8747105235bc5934b2387562f645918be717ca0c24616865f093e) (ReplayFast.packedGroup 6 0x2d5a397c72f16d62b6c5bb8b7d09ea2aee1dc8e9c92332a5c3ab8eab021a012405c81890a7a24643978b7716ce01c426b86a51c4e0cc42c0839309763c3a48cca9701723aac0a08589122a224c0ef891915ad2a5e034810c841301c46f0820894db38cc324474b8a12160205cc189035e02e45368a9709da29740868011034e063412380650e9606dc5f38b088e9702e453681af152e297408680650e952a5e54b8b77036a2ce254bc1b703622d3a536c0b9122206bc0028a6d150629740d98a688e9702e40d78b1316ee06d459c84ed14ba0434008874b026a2bea0d3cb97036e2d8a05cc1af034e02e428084e50a6218545c941a7817206bc2728342817302e40d78a9714ba019408640b98a0a2a5c0d78a5d021a0044272818d157602e4298827d057a0acc030820b034d2aee0d784e5152e29740868011031a007415e82b30572112c13b8abb00c2069c105853d099e169c2cc4abb835e33a252ec04314b92a5e48881af0a0a2aec5378ac7152d2aee0d78abb16722c642828b5f158f13945434abb8a0a13940d781b116c62e0c543c6290a61299e15e82b31dd63d5438046978d2e3c6a430c86117e1297627681ed03152866039807890c321845ec496d8286051426580249223016c03cc0e101b601e2454c5070b010626488818917ea22a45438377181525561a98eb291532ef44aa8b5309c600e448883531d2222a45ee804f177a25545a9803912220d4c03881b116f125564888955183a06245fa837518152556488818917ea10f42258955150e0ddc1f98955150e071c5cd4955922206245fa895517ba0da4605495592aa24440278bbd005e0d4c7984957809e00bc70a4955836e2de2488c18917ea113c21e8c0b09420f6406f83ac915322a400e801109c122a60c48bf50f73037c08644e18286051403480248313255457784e116a6062456383bf089e0af4155813f087a05145de83a500721ee45ee83b306aa07c45bc80ad1152004454381b117363a7427c84fd183a30e40e187008f7313845a98bbd09c600e41df843d089e0e944aa8aef03122b1c4548a8706c6012c3dc8e1491530af4155813f028a00ec0f880ac8f7306bc2708b53036a30744888b9a8a53138c01c8ea51d2d138627087b9150e016c2948327177a0d545ee47b991521386270806100b601a40328aef16561ee45bc8957150e2e6c67381351615255e5438c1d036e2f741d983bf070224a2270c189158e010c1df8143028a00941938bdd12aa2bbc1d987e709c206f40df838089c305140a18189158e010c0128327077e2f7457783b301b62e6c38084e112ae34ec1c04957864e2f74222844b083a2cac20187f892ab06240688ac6831302340c48aef12a70184086452982860514294418992a62a1c046805b0311254e05783bf011a244e03580e2922334ec2828445089601a43808e4d1c6a0dbc20b48a986c62ef2418c47702a51ea63ba83308eb737fc187472f96ee0d7c5b5471b86ca2ed237ec6ad076e0ecc5f046f580d2352a368c6d10ddd1ab62278445087a112c5738e5b07622b8a32cc35b1991182e23b8eef1bf63a222c4c71b158515fe2508166895b0d746a643798dee39e21a1c5010c2e14c205cc01d09fe2f92002c10d000a0184530403383c62b3a002c10d000a01a453b4005817229b400281fd1516142c0fd833714ba00cc0df8a83066e29cc12d8378806729745368a6903be00cc53781af03862a0c12d8c9f14e502e6536800514fe297415e82ab028202e40f78a6903be0d0c4a98383911602d448840b994da00140fe8a8b03f63d5c05c8a8304ba142c086806514ce0cdc52e801d14e6096c39d8a870a7a13b42bf8ea90cb216242f586fd152502e608680650022007415e82ab19a21cbc0fa400594ba29cc01a810d14da297453f806514ce02e415e80af0566082c1a1804903420e0c1e98004870729cc25083d906a60dd439d8a83150e135c1c186f50eb50e0e74c874707050016539810d14da297419b8a7f00ca299c05c819306860124002832101020044227843d07260eb4418860b001a1ab400784ad02d20cc43d48a688c17077430548318dea1be400786b102d2023c53481dd1ee900162508081009200140738a6307e229cc54784df0eb634e437a47a99ab2096c5414343815e038a05cc10d00ca299c52e8081009205043d480b90d6e1c144188a8b09f60d0c45448318a163c245368a5d057a0aac0fa8a8703c625523d4c3b91516142c52e8a6d057a0aac78481f5150e078c4ab475b94e63acc19a835307260f62397c53d0a160acc15c84e50ed6349c75485db04ed182e0ef8f7514d10f2e2ef841286f33c2439d8a868413050c09f802b0eae328454f4133894a194a086c07901c2043203cc10d0312113c21e83a70412142c1bc807917e2071430581aa80f304341bc8189087a112c1e5807909da00fc0c68b8f038e091c1fd407986f201e410483cb021a062429e844f087a0e9c15e82ab089607bc58f81f9036604cc01e856709d60fea1e5c10d06f207045c74379821a01e40a1814506f20f2c0d781c5037a1cbc19389128e5f1cbc5dc8b4f17b20e5c01a81df09c63a5c1aa8e1f06611cbe2278445087a112c38a872f1cd612d437f84f90d362dbc653472f975a2d0427c8b6f09b2332a1e5c75b10620f2c38ac35b06c22eb21e5c8310eb6)) (q (ReplayFast.packedGroup 6 0xcc456b840509520cca326c04f017201c43518e9903120cdc5d88d6d1d3a0cf43f387b109fa0ffc2968bc91cda2f3210bc04f017201c435386d909ba077410b45d7803a133a1bcc4ff0a7a13341bc40e78312045c0b980e70707043427284ff003a14f426782b908960e0c69385d70b32169c2d18f3b1d5615922ebc4e509fe007429e85d7099d0e0e27f853d07060432073c71b009e02e403886a5021a0c8426e8117089e111421e844b12a601943b584a9096613ec5658e5b165a1934040869501ce2c323b5c44f088a10f42258e9d0ed6396c1d98bf906ea303a3b5c3b107722b9c1ba8aea8e730184071471b8312045c26e84e50a0a356419b853303862c8a37bc4a107b11626193817309c114761c9873889bb045c0c48b630a0a070c5638b8282e7004401381170172062415e82b302e6141428e84dd0b12082c0d481c317162e7c56e84fb15751b1635286a31cae3a6419f84a909f63a5c5ab4589802215a6068810c89bb1414008810d06a61fa435589690746137404d85688a3b045c2828011021a005c0c484e50a7a3aa428e853d002e0de6155843d0afa0de42c446ab8d560d641b18bd08d5726045d6451d8ac602a42b24173822e05cc5c9844b0022140c00b8189088a070c69d876b14ce105c7184219802239420b9c0111df9045e08b817304320d7c1b2871b175a188400880411d7508660b9811717720d8c06f8bf08413010c012417382e6045c0a08219064e13841048b97009a2a8a104c173022e2ee410c832709c2010c5a784e3041108665dc802f0172062409f814517b2013c10c8b4f03da010c0568393074601c45f886a51c4e0cc406884a915da0cce1d98e9c84332ee4271804f041300bc05c8e1482e7082408b80b90a3a1b14008804100861bdc19987bb0d56135c74986a90e92147c5ab84f70bfe30fc5cf82691d6a07ec3d386f90dfe1b6434d821902e60c2472a47a78d523b8461e8b4916991aae0a08fbe8667010c0208327017206241998b4115fe2b7c26c804b00e21a947698e570e6e05cc28d822f09ee13d45e28bc90f4e2f02199c0b90666050437f8e270d561ccc03887490096013427b8ad515f209d476347a78a7a16342758ea88def045c28e80b916ce30d40688adb00963852362c2090c430c9c270451d84120c9c01384e08413045c05c818904121474013802f00563be457f84ed03da063c1238b868a3b1bdc28e80b903121b1402780710d4a389c3d383930e5e18823d3c0b9009e01c43528e571c4e062409f8145015a07740f6872906662d02362c0b9031204fc0a28bd10746034c0568ae303ba07b40258b4500e21b1439446f781721bdc3528071009e1e8e02580d115c51bde713833301722eb427c8e9d01a21e8a28ec1890a7a026c04e8043008202e40a0851d0d4a01c4027804d163a3ca45c5451d8172062472b8ceb15fe2d0426c81730ace08bc2758bc48413045c05c81430282082437b8be1175a1aa439b8ed300e2012428e46f78172013c27c8e9d00e21a947698e270e6e1bdc5b9473983ba02b237bc0b903120ee41d886a90e0e1bdc0218ef88def188409f814515be02b406981ed03f118861d18bb0841302e40c4813f028a0004013802f00562f045d68ef915fe07b47c480ad178a0e8c26a86c3176105a60f680ac822f04340308a97022e05a41048bd88b13111415982b908961664325866884132b8c5b580b9156e06242c48de10d4a1abc014808109da0434008801d0572112c104853d0a163aa42c0857d032606340c581dd011e0e4c2b186f717d1082655b8ae317c216240fe818909da02e46f086a70db2085c0ee818b03762e2a0b4c117021a012400880b902d20d7c27c8209005201c474e86a50d463b4c71386af1d321cdc3d386210e722bca310c06515aa15bc31047a7821a01940c484ed0022007415c844b01020ee43108b2d0a7a142c75485810afa064c0c6818b03ba023c1c98563166a1bde7cb865f0b31188627c804906820ffc3a38621155606245e08bc90dee2f32310caab031213b4008801d01720ae422584d706623af41c985ff0c4206ec0c682490f4e16641a68c3e8f4f0074155843d14ce27ec29e8e790ac508261af80b9153608243528e27096e0ccc559420984122aba397c4d7066105a6086816900ca2c9a0b4cb7715da2b0c08681170312004441283b51842142c29e804909da00740b481dd03160e0e0c9858082d3062429e8081005202e4155843d00e21a9435186af1d32023c3a3839318520de42b14117952e043402480b902823aac3ab872f00e21a943518e571d32242c190838303f6067403281930f4e2ddc5a78ac315da2c9c0b4864d03be020434a84a91116045c1a047a78642043402480b90eae01c435186b31d3213e41a0891915ae2a9c5888081016e045c08c87a7001d246605c870692172f645b58b030e522d121c1c10d0706066c02480b90eae2a5c39780710d463a6448589190e0e2b3a48ccf090311242e086804901721d5c54b872f00e21a9472b8b77169e2b0c67a8bb88e5f20945ec858986ca2eb21c1c7571d562a5c05c814112321cbc2c4882516062b8c1c1890a904b0d7c790458981722a5c3ab8919089e11140868049027e10f422580710d463a644128589159e329a2c4c7570e5e3aac08680490282162465f81df07062bb2567cad70956) (ReplayFast.packedGroup 6 0x11fc0ac4b458bc209da322c5850c892bbe1108aee968311fc0928158967b112421d83f4967312047024b1989fe2c6211fc2b7047e07c256bc63906f23334240850715ad2cd626384cb0af92cb61f285d90b4e1662595cccd0f4e184c3464acb85ea11dc5658f76964732240d98c4e94df069c5374b1f86ae31ca58ec3451e912c66280866c96230adc0f74b0d8a621d742808666961708f41604b0985ae05fc0808250960701640974aff8416142c57dc05b03552be66fd8f7694330c1450c4af386061bca577c12504ed1e9622f87a495db11dc7444aeb8d22355a573c2e5061d2b8e0eb81f0951f12041838a8e95bf0b247064add8be219b20fbc2d703ee094256dc17503e528662bd857914312b5e7028e78952f15ec28787a6951f2a5c54787a695ab192c12b4ad388e63d0a567c7390ef52b2e6fd81508a3b14746b98150958f10dc22383ac95873ddc7258830957f0e6c6c54abb8c7e075c1604ab785ae06042db825293f702ac4fd40cb8286088c37940c98196032234bc58b0c021a5a559c0650351154e711855281f703ec0808024955f11d47444aab88b60e92553c2e90eb60e8a551c2d91d6d2a7e29e81f095370b5c15b823d03dd2a5e7308e4700c20822549cdfd1ac6290a547cd411c8e01940ac4a8b856e0aa415e80bc95070adc1548252819303240124a7793d2044c4694599844a166234bc697006d29ce129825514d301140c54a678bbe3cb2531c223004929862db862e94331bcc11284ce8dfb116c37e83f293f7118c0a5498194ba09623b5c5ef0ed502f605e82c092db0ba417288d292d30b9c172898892a708941604919897e12ec2fc49118eb63a22485cdff0615222e00f812e90c3164c267482591520de23ddc05b03491ec611b82c08f4f1204183866c8f4b04140a547a38af6133a3b5c5eb099d1d8e1f083f28eaf075c2a34747885a0fe239cc6a1061d1c6e2bc85468e2b0bfc1604713823211c40a847078d420a5237ec447074905f60be81ce8def067c26746e584421a9a0fbc2b703ed17962ed85e5099d0fbe11083ee8db705d40e746c783a607c2362c3550e2518de31b8e728aff117c2bf46c385921b92359c35b0d851ab627c8ca2896b0d8425a46ab89ea326210bc21710c106b601681ac829f11c40a746a785ae3d2a34ac1b31bdd19360da87068a3b11dc28e446f85de11ba12dc2db04b5188601c8e868c2b13bc7d04037806e3b822bbc0550e8d0ee61dc84fb03fa14ec2bb45d585aa3dca2c8c4651f15072e0e58c9c8b130bd46fe877308ee14740a885c50216105a2bfca5d09da0634294c1030295147617a865a88df11bc79944e188d6122226ec2d7027e027c396843b029512de0888df8889f119c244440595822afc22843a388e2044c0a8438389121ae432d437989020c1c334425b8b661942117c2b7054e05d40f840838416020c7a3421b8ac2195210cc5dd0b2108261838d4682e7140430a853482e3016472e41698286051410440e78a1215f205cc49f0d0501e62e784b8809716c432940059222012c0028a7e804f2f545da835517d9001600280e700ba01e2002c04b017205a41a980e714e60dbc541832709c200140208a63004e1b6c5454027809600140738327017205a4270809d028601a47af818906a629cc1b78a8309ae009c0208a63008629a40b88f67151d05a602580e702e6012c002816901be17520b4c04b01ce05a40b9ca83043218820b4c04b14e6039c19380b909c2135c008821b0e661aa428d8a8b09ee0d3c2048a9281cf012c488800501be2444025817301ce096c53984d714ee13e405c8a7b19461ccc3988e9902d2086e71384d7004e3aca0b4c04b000a086c0248169067d086e10d8169876605a210dc143028a1f9c01242178e2a2f441ab8bb081cf039c0258911150505ce50c80e70702012c06f800482e33b841178cc282d3034453040e78096039c1bd818909ca29bc08bc5050386353a073c18909ca012c28285330a5e0714363404b831205cc0258589022e1fa4282835309ca01ac15582b30a6614bc6a981c30c4e0c6c0b4806102e2039c071417186a61aac1d186f682d304344b6856307461aaa073c13f028215fa025c1730c4205cc0b880e7175a012c0868061088a039c21e844f0896062408b817302e22eb40258ab709ba05a405c810d009201c43528e570436329c35186b3063e0af41598ae3070602045f0820b03fa02dc0df80650f4a3a3458e404b8172062409f81450746034c0568ae303da012c1bc8b4482e316240738189022e05c410b8b4502e602e45d687a306f300b403886a51c4e04fc0a285290a3a3a1a199c02f0ec505c6086806b0e71039e08b80e7005200ac0b88757153e339c557417181ce00b40178b410312085c08b4169805a00bc09f8145096e2d041d1816881cf013c0b980b9031204fc0a280e702e20ccc1d180d3015a07740f680710d463a64567852915be12ac5e0433382e2039c027833702e6045c05c8189042e034403886a31d322b3c19986ad0dfa12ac5fc4333809e02e403886a51c4e04fc0a28e9d0d8a13ec0ee80ad07263a1c5e04217837e29720b8c0e70312045c272853d02e2158c051856482e3045c27f81890a7a039c027817309ca01ac05c813f028a0de42eb80710d4a389c2c081fb01a23aa410b80ad02e20e4c1d1864d1d0e))) (q (q (ReplayFast.packedGroup 6 0x17f275ec63d0c763e2a26ac4d51d7a17fc7a14f8b8a1e17ca7b7c63d0c7618647b74f898e66389c7b44f73887611241f94f7186ae00da7acc63d0c723d627b7c50d081217ca7b4c4d706ca3c122e1c63d0c72092431285c29ecf00bc7954f598492170a7aac63b0b0517ee18c85fa9ea717246234f4b8c7218ec79686831e8f12945f74c398c7e18f41938c389e872e547968baa9e770e6c1984f3586be3cce1b28bae9e632fac797cbcf06b22a62796c6390c76128c3414f2995022f5c1ac8bb69e432edc1b08bee9e3b038478dcf1b06b60d845d74f1b97a60d5c5d94f19944228741e18a1a9e1f30cc3548bbe9e1b2f6c5dd835915093c1e26b84d5178d1ea61ca84db0f520f3a780c4d706ae3af2075c23d01d53bfe22d8e839d060fea760c2eb1d81286631d8a188f630bf43d84efd85b6115c7b44ef982221af47444ef5805e136c7594bf184922fc2778c2d70de62aec2c04eef80b20ff2775ceeb1ba53b967728dd29dd7321c1ac8dc29dcb370c1aa8ddc8e7b0e6c01a873d1e3935366a689cc8873111c21c83f29af3114c1f98d35887e129a631cc631af206c469a4ee187aa115477484a685db04441768dba9daf087c08a4ecf88d60b241758ecb9d76122a760c2c909c23aee39c872a9d7316cc74b4bf9861e2fe43784d478cfa351a333c3050ccd3ade28183489d6b39fc64e46b98d7212322a3c5550a8d3aae2ad85bb0cad3a96162830e9aff19cc6974d7d9afe0d941af8d7c8cb3014c32c45af85be16ba569c6091d711c6e0ed871a85e70bcc5694e9d857a00142a482ab03e91a4e02f86929d2311ac74884889ca731ac1b08c829b33006400880ac9b1f11ac236846711f9360617483a29aeb14442674c5798ae06dc1b28d749aff35fc1ac8d8098af363c1ac8d9898ab39446358e531905314e62b8c5306ae315274bc2db0cad3a467a98720854b0abc15282529d0f123473dce7f052939de1128e0e9ce716e41fd4e6f88ca195a1c2c42d070918de17586369cb7396c5b24e6d802a088c07f8b928f4b0b643d24e2b87c638aa1f6c22507d939861b28db88e2b050438a4e5b94e206dc5cc4e519ca236fc1ac8dd09cab39446358e5386ae31d2728c35f06ca36c2725c5490009391e17a8fc484770b6c31c813f08ca0b0411d86569c8b139c27482529c8337fc188423f85ae08fa719c2db1f2e195a1c1c46b070538c604e80249c57088c7974c8b89da322a1b5c4bb06d5389612483fa87db16b470743e987da0fa2336c2a50cd92afe55f8d9e9c470b241874837858e0b2441b4dbb88da36ec0a847b18ed619b2120c2410f6133b631d822119d9387e53182c09c2b11b4174848b0d76054a709c46d1f05380e3ad81529b9b11b41748dcc97f31b9c246488b8032222a389c7731bfa074c17e87128b4b16945fc4c3588ba30d26f7c45d1d0a194a6f3c3df0b1137867098648938f17344e34a77977a29da6b7c4e50ed9170e27785c29adb117c1fa48619c0a218422845af8aba16bc3284ad782822b5a6adc47d1f01355e2ca822a82330bb408c49fb88ba0fca294c2dd13f5029622f82dd014a14a26a9c0651c81353e23f8edc8a3b0bf428e4d4d929605b44be4d4b9bce3dc47608d891789351e16a804a84670b141194d41859219225a7c2f5169e3d4210dc2df043534f616f85a30ca534e616f82c09a6f13b42b14cf5810e0e42675c5570aba1daa64fc5df193d332e22d83fa999305ac2a481f2998703d41fd428b85f619dc1454cbf8b2e0f9c1154ca397ea1942576c2f515d92b3e1758ace84bf087c12f4ca19bfa1dcc3894c298a5a10b41c34177858a3272025c45d009502a60bb80a903e5045608a8c28993f108c76e4c9d85d60c3a639c6e90ee63d42628c113026d30f62308c3c987f16342fa428b85160c6a61ec55b0b5e193a56ec30115b900c623086550ca615542ad803084ff0bdc13f831a9873140c2674c358b62193a5a0c2ff168130b62cd8b4c98530bbc2e8875f08dd309611382c0984308a42d28e0e8a3b37f43b9851d056e1c4a60ec531182b139c1fc4c0f89d207ca2dac5b50b4a1e8a561c6eb15cd1c4e17a8ac288e30bb438942618036042208cc11908e209847ac8150981705b469b4c0789ce170a5ffc2f906352fe62da84ce97eb07d40f88bf1808634925f6c1b3036231825f3c32b07e52f96021804104a1079e16381e68f4715e43d14be1824208225eec50b0af92f6616d8b530cad2f5612a804504a52f4616d85bf08ba195a418c2f510612f260838e36978b116c1d6844707f518861a9862095db0c3c6ff8aec978310fc0ac409783b2025c6a24bbd822a044447b4bb98992130c2fc4bb588420f7c71b4bad89d61592080c101030b061412b4b9f8a1e17e2567cacf0cb92e6e23e866c972f06d46284b9384a22d8c0c54af995f22bb22dbc4ed0ac9169e2db85a70ded2e3e31f8efe97170f7c2108b8788b60fca5c1c4e50a62130c2b24b7d8242046c0124b7980ca2dca4a9c63d12a52dde020804304ad2dce105850b03551d4e22d875296d716cc337859095af118432a855515ad2d9e2e68ef086230b1c1884aa38b7e2a8a35ec6bd082204da5afc5b908be2d7a28ec47705ea37f43b9851c96c7094427782548e2b088438a4b5f820a2d325abc7330a312d4e12984ed14e52d3e3bc86c107452d362118e029693) (ReplayFast.packedGroup 6 0x12d6216842912990cbe4a2842d12510cb6210892e848705f4026863b04860cb4197892b085225241e1893e865f18ec2e489330852253c1e18946865b24f42e48934848713bc31f86390ac618ec60f824300fd05ce27c8eb080030ddc257817d009a10ec31d84490b3e3cdc1f98751000200d41cb89270f5a24f4197842d0842389c49d89350e66172419684d502e613e425a44d58c7e18f431c84e9099e14042b1807e865b05f426a876902e73af461540018ea201342cf8f37089210ec1f98377095e05f431c863b02e6137c0008395124e0cb421684291c4e1ccc26a8683185d135627c87488003013479b817309be05f431f863b09aa175c12384bb09da362460f81dd16f61ab439987351c4e1b6475980010d6630cc78b858689ab013479b861102e6173c5ce817d009a297452f84d5158918460268c3714ba2b4226fc4d709be309a0b9c04d1e6e0cdc3b481730c221ecc52e84df186d05ce67384e902fa013422182b50c760aec224837b1a5a24cc1fe8173083a015c13b892b02b2247446585d116651ece0be804d0c2229744ab8a888ed313a40be804d0c7e18f431c863b072a249c3d6893d085a108421484cf127624d428085c90d06311a3a8c59f06ee1d445f98ce717211d462cf8377095e1a445fb84f9009a3cdc5fe84df02fa146c3998e271e0a1d3c3a88a7c89ab3e2426a475181b62af23a7c0351e751a4631f86391a6d1846274863f0c72158c56445cf81b62ac22cfc43b08920fec59e85c315f9127e54481b716f50dde2cf8b950b9e167c1bb849f0c6618445d346338c7218ec34145cf9756167e2cf83770b9e02e462345fb8c5617ea2e7c5cf0b3d183621d8449198517d631e863b0a1e09a42fa45cf8b8610ec22483fb0c3201341238269051d167e1bb843b0892305c1f9860d1eb1152e21d844907f5101626b858b0c02145c3998e270e9e3da4759832d0b3e152c544437786ee101205cc62b017115d631c863b063212943444405880a18fc31d8bdd1885101620284bb0aea0ddc60d85cf09fa1da40be804d0c663c1c28b87331756389c2eb8c45179e3dc458745d7808a3b522e7c5c317550dde2ba85c5066e13f40be844308920ddc5db841309ae173c2eb85170e661cc47138e990aee2c9403282671cba2c1c01b8c130c3e3d622ebc6010ea2304a2e7cb9506ef1da405c862b02fa01341bb8e5b085a24ba1bbc03f06ee335a2bac769181230bc2e780b8880b18fc31e84050aea133c2eb85c3009a1da40be869106ee1fba2ebc04d0c7a18fc2678017031a175c3b487b30fda1ef434847ed82fa1da431987ef10120ddc3158a988f671da4319804d0f66202413e81aa8f6701343b487b28f7b0ddc03e47b380d61a4672d87b48aeb1da420284ef0c6613b426884fd02fa15d460f85170e623a6425580d915e115d63b4840509de18cc26884fd064205f4026853b0aea2eec5e385170b161ccc39884b91d321fb43d9857706ee2c6c79c8e5a8aeb1da420284ef0c6605f42ba84230842288a319c5ff017230bc3008c44817318e431d80b88aeb13bc26884050ed205f402686390c7615d4617849f0d06173e3158b988aeb14ec27e83210a2e1cc474c87430aee12ac31986910b162cc457b805f0f7a173c2ba81fb03511ef650f882906ee2a42319c4fd0a2e1ccc7138007800e3aca202c4fd0b8a1da419b832102fa0134221844918122edc20984d7080a13b42778c0d182614ec2c586010a2e1ccc39884b91d32201c2bb86331e722c92202c4d702fa013431f844d0c7a110c21d86390c76112426787bd181a29742b18405072600d4198880d0ffe389c2e48f248f7b14ec3bf880d0ffe17242e78aea8ed335641ba8f730ea3013479b8b3c8df7148c267454f8c7e18e42b144af809a113421d83a714ba0e920bec4af02fa3ca42a7804d06a614dc3138f308a9f153c257817d1e19167679a859d14f1171e3b48a7d06be2f4a2a7c4af0a9e0d7c2cec35714e9153e0be84af1e6629e2257c05b06a612ba28fcbb717ae0d545f74187809a0afc1568187031a13b40fa44b18bfe18045c48f59178d12be0268d1e837f013403e41bb89d230e20bec3531dbd013602683531dbe153a026cf0103762e3428884af02fa3e2c0dd81af09622e4402681bf1e8501360348b17009a3d9c3548ba107562e52258cb911abe2e52257c1bb171105f678081bb02fa13bc257417d9f1606ec0df81bd035e05f4258854f095213442ce85c70a361ccc713851f1711171e5dd8b29005e0e5402687bc8b3b01a42888ca50b3916865cc8b891d622bf22cec3bf0a2201a4785454f9e0206ec5c6451f805e3472258c1bb096213b45ce44b19e0206ec257cb8d095318fc31e83271ae905f60df81bb1f1613cc0de817d077e18fc31e8b9d09da133c19383810fdd05f622683bf087615241d284f3035e18fc31e8b89072a12a40be84cf064e0e043f244a9889a0efc21d8549074a12a4257802f072a0cc437c86fb1c4e1cfc3a887330a9e2e6428f8ba30b3a12c4254843b0c7611242d089c3136e17fc2e383f308423af45d34f8b837606f45384f01837606f47808a709e9718fc31c85b70ac607b41c98a5f006a1cba13ac40d04e9152e2a5800709713c060df8f011e8706ec5cc4f0186be013c0dd81af1712135c7b38f010d5a17fc7a58baa84eb18f431d850f04ea)) (q (ReplayFast.packedGroup 6 0xde3008a9515023dbc5384033800e00cc53a8395063e2a1427a8549077e12bc0be804d127201e472d80630e02015c54a8405152100ce00383bf095e05f4026803709a6014401983950e7a286c1b88079019e2b0203cc56f057e0ad406b40338ade0afc15a8033019e035a019c549057e0ab40fa8033156901460be8007077e12bc25484ef087611245b4839514360dc41f94037800e2eec1ca8007077e12bc0be843b0892286c1b884a909de0fca003c037000201340038bdb09d201e42828a8717d5001e0dd8037173201440034037800e000401b807900ae3dcc05c8bea80f300045c64037800e00dc1b48ede806f00dc31f863b01ce304201bc007006e2d94028807880af013479b805680f300045b64037800e01e401b803f00ba0db40df4037800e01e401b8b8900a3013422184490a2204c40348d5104d2393471a8369082d00de003807900a2134c2a4817d009a1cf406e803714be2fc4548831f09ea05f402684051de62a5201bc17d09a61cf42b78549009a06dc35487331c4e034c0be804d057e0ab40fa861515a200dc55082471b1103760be85131cb61aa43998e27000e01e427a8051009a10ec2248ef51d62299479b8edf06d20fca069c2bf056a034c06bc20b0de901e602884d3000205f45d7873d157201e435487331c4e037477a8a7880f30004028817d09a62ebc39e8ab9036e037453c4051800201445d78bdf009a061c53c8c8b03ba297455c803500f22f6c0be869107261cbc37c86b1001a035c572418780f22f6c5b6817d0c7e18ec0db81870d522f745f1418789ae013452e8ab9006a05f4749407989da153c1e98d5880a306ec0288079183d014631f863b01ce014425484ed1dbe0db424f405180a201e45df405182fa0144787807989da12a2028c7331c4e135c0be804d125e0da41b68c0d09da1a447a58393005e0cc2003c63f0c7212bc1218b9100022f4c0dd8bf300f22ff40058bb309ae05f4026813100d2354412e8269164230042c584f7000e2fec3218b7115d2014428b87310e6e1d5476985d307fe0d3c5f7837114fa00bc791400789ee162c26b831f0a761aac3998e27000e12e203cc04d1e6e0cba02bc5c31679002e3008c0117223dbc5f7400186ee000402b807906762fcc0e38bfd030e002c026854b1b12091c5c8418782fa013452e84ed16e206dc53e8b91007e3c0c2eb818718020cb4582400b83ba015c1bb807906762fcc26b817d17ee12d45fd853b00162af41cd85530e9d002e03c837717ee0cec5f984b517f614ec0008057038e2ff426b84f9064205f40218b71036e29f45c88f031802162c30086ab0e661cc471384b91d3200dc005877f068215dc2558b0507fe2c843498ae8896b01e41bb800100ae0cec5f981c717fa135c27c817d009a2dc40db8a7d17223c0c2858c011e72180459085171dc615da0e3cb71036e29f40e38b9086770ddc25784e90a9e13a431f863d0772013400b8cd100f20ddc15f82ad087611240fa8b9119ce0cea03cc079096318fc31d8bdc82e7014c1d986c480f301e41bb8057095e18fc31e869118660e540b98c2309d21fdc1dcc505099d05ce02b807906ee12bc3488c33072a0cdc0be804d0a2628a450d83b307022bd401f81730976062c15f82ad019e07d20b9c51306ee0cdc0be84af14360e04026844308922e8479c8f03083a2cbc6208403146101e61bb84af076228a41bb84af00ae0cdc0b983b102fa01e43488a1d07020e5c56483b90976013415f82b500b606a4067820a8773015c1cb8377095e1a44564804d087611245ce85d706772fc41fd432d845a1a5a0b9c3b102e501e61ca8a2880af0ddc257863f0c72015c5dd84e9065a0ddc5d9807917860ec419d407980f20134321433b80ae2eec0b9c4e90a0a18fc31e87fb099d01e602b8bbb06ee2ecc0be8ae1076605cc382807916d105ce029863f0c760cfc25584f30afa2f0a03cc63f0c761d141dc8b811785015e1bb8bb3000205f427c805715c212d4384873716d205f402681b7171229d40e3805b0e023c1c5e584b10a2d015e03c84f9000205f40268b69036e2e2453a8057038e1c047838bcb0962145c3988e991d3615dc1ff8b1b04ce1d9203cc377176601341d883b31786190c570400186ee05f40268001176601e45808f3702e62eec27c8f0706762ad428d87311d3212d40688ae0896b014c1d98e8a867702340008079160201140c3824717110cb62b18bbe80f30ddc00084af0c7e18e403c8d37177d01e60be804d125e00040b98bbb09f205f41bb8337070201e41968bcb01ea3c0c2d0432d800212ec0b98bbb09a613e40be851b0e623a6407a804d0aee2c6c79c85a080f305cc1bb8001177605f4026863f0c7a0cb45e584b100f21ed4754407989a613e45d9851b0e621d0c399832117860ec429d857306761ebc03c432d8c7e18f4196850f099d0cb602687b482e700041bb817d009a13a40b98bb30c7e18f43d584cf09fe2f0c1d8892882e713a4026863f0c7a05cc02684e90bfe1c2a0b9c7b50df62542000c377095e01340b9832d000203d41bb860d065f2cf42e18b90865b0e5449c417386ee12bc31f863902e6090e69b8bf682e7000407a8b3d000203d41bb84af02fa013421d844907f605cc1968243065e249c216893a865f01340be832d048612d41e1832e896b12d4498842b1259) (ReplayFast.packedGroup 6 0x2014330843502c208ac08b8577899613042b38f7b0951045e2658b3508f62014134824308fa10c417d822b09820c9c19483d31d1e2aac06d85650702045c36c44d388be381423e843084571e2c59a82dd027e18ec26584c7099a160418281d3058208ac04f814b0f4a07bc70880eb032215fa115c2dd027e132c260846308ca158c11543eb813e052a115c1d30582131c2608023003a005c26681f1193606440ba822a866b115c0df432b8ce6086a18ec32906560fac1f484d284871e2c26584c70afa05841a08243100a09a433084af0d19090e12180d901c2037c0ad863b030e132c260832719c6374c6e18c871b0a32ec02980810e7637a418e85d7095e158a18ecdc3005e0c9c6e98187063a008c00e847d0cc604ac6f58d110aee100c381877d1d1a1e6a121c341100a131c2608327166a09a412183348db30b54339831a84870dfc121837c8d5b11842b2458788c6161a134c2690b86117c3c54269803a008c13481290df61b14356866f0db21ab2370c2c515cd1b66242870102cd09a636c86c5060209a47c386e10f391c06170804a8dc31f843e7854b0ffd09a636c86c50cde09a4243c80b0f16121c16482cd0f91121e2fd86e1038e121a370c3290142118c1d683a70a920efc53646d98d8a008c00e86d90cde1b84011801d04fa137c0958269884609a2370c1290df61ab236cc6e104fa007401181290df61b62370c6c500460074370830102521bec38f86ac8df70c9c195847d0bbe1072370c023003a3e1c09584df0db31b1424286ad16d6059a356c5fb0f3a1b646ff86ac8db31f843ec849f10151ab674486ad05d21f52243c79d0fc2121c3ff46c582c21e2a143c2d1050d1ab674483a30fad173e16e85ce8d570d7c63446978612059a243c4871b011a4e0898dba8d23122430ac2c91d7518461e1848a8b8705042e14553820a154a306c3071f0d18067a087228bf711a42368798890f1aec24345d7827e118c7024287850e0c6a2e9c0011935173e04f8e108b8718ec59c45a182da084c68d413b82761044376830e8b3f360408986bc8b171b843b8829d0e71161e05083a68b0b02843d245738b0a3eb22a9c32b08be39ca2a7c4630142052a2a5c2c5154d14ee04f8e0889730bac25c451f865635b228bc2e1029514561648aa68a1f027c3d244df84420c045a244d5865616fc269c45d07f512e61628c73193912d622e83f4895f18e409f84651c0912a63c3878d0996130400b8021015a15ac3c187270a9a1dbc6e48cc10dce0e5c246449f85922b9a24dc3c31f051166144817504ad101e75a84e0880b0bac1c143fd8216171420c43cb88f6101a1bbc45708f619c42534369827e11640df434182c61e2a19ac1870fdd0cbe3fb854d0f7d0cb623c841484c70e4c19a418786820cbc196818704c607346c683551b390d3e3048ccc86830c9c6d8832d030e0cbc6e5836106810cbe0708186865b061c1a9801d002e01f2190c0db03e5098e1318db906ae3762131c35b06aa36fa0c3c263030e0c9c6cb83591b19098e19381871ca20d4c26084c70a5e18a477541cb88fa11420c3c353098e0c9c0c38e550642320a0c3c26306a6072c0c383d886433a9c775426988fa09a20c3c3271e52061c0e5832906560d3a0e5c327039631ac63a835518f9072e19381cb06ba0d8c6d841cb864e36e41ac8dca830f0c9c3f48a7e804f061c19383290656009c19784a3091e12641aa8be917d61142013c3270642072c196802686430c9c28f83bf0641072e19383290656072c772834f8936124c2284187864e0ca41958187077e0d3c772849d092a147c0138450869f128c2478499179e2f3470243419ba207346cb433b86ca2c7a145c2d305150cbe25084a3091e12646018c051c090cb62528c1886433d1c60d431f88b60f4c1d34269864e0cac1e5426587a60ea2131c45b17cd061e13184a50936061a131cdbd17662ec40e5425d894636f2121c07b0a61072e24a849d1c09071e3fd83c30fed06fe31d847b1c0906ee2a48bc4830f2f345e784931c0905f62238aaa81cf099413140dd8a7a150410540d7897630c2069c05b07f902e671e82fd1f4501ae6be8c5280a307cc4b5404d878e0f14514403789b206cc356403394a6252c28a8a20800f128c2fd4001800201a428881bb006601ac00383bf1dbe38d42108386800300cc0358007077e12bc000817d009a2ebc01b8bdb070201445ef8a5d15722db41cb81b7124d01460008baf006e2f6c00383bf006601ac1c084af02fa01341ca8927036e2db201bc03300022ebc017806b000e0efc257817d009a18fc31e84e9006e2f7c26d839506621be439f805103ba35745f184ff099e1f943ae8beb0c4e0dfa028c4e9009a18fc31e8cd1002e0ee2019c007077e12bc00082bf055a00cc27481bb175e29e40e5803717be07d41ca805117c628a406780b880a318fc31e84ff0fee133a019c0010066014453c40b9876e2b92028c001009a05f45d78bdb006e2f7c5b6805100f3036c55c405189ae1cf439d8be30c862b9201bc007077e12bc3484033800e0efc2578033006e1a445444033806600de01f804d006e12a42778f72806f01741b8807c806700cc1938007077e12bc0be804d0c7e18f45428a8d14ea134c2848395099e13bc548803700a2326402bce430e65014654284f7152a01a43808e5b1271))))) (q (q (q (ReplayFast.packedGroup 6 0x25c2263c0090c7e18f42634057802e016403f843b089a0e9400082bf055a07c430f84cd00ae13dc26984d5072a259c0f085f516b913562fa8c0089a70d8478d8f211ede3002266c01700b212be0038c0880af10ec22683a500020afc15681f100ae0d8478d836503f229f40d9805d095e0e6c03ecabd0076070403e44af86520704487405789b6000424381f9072a259c0f18aa900ae06dc06d8a6a80af015c28d448789b600e40f08fae80ff00045fb8b55183e138c0d98361095e187c24384f70bea01fa257c009183e000431f863d09e212bc263c4f3099d12be0008b5509c6121e3a483af875e1cca241cedf175d11ce0f18aa8882b22344998917004e24a202cc059002d0ff651e899b0ae2294202cc6390c7618a418c8684802f005c6178bab00b20ff40d7843b089214142394059802e30bc5d58edf17d601645e78f2f06aa07346028d551835016600b8c2f175618ec02c83ff082a070c75e89331ea624c220ac62d1835016600b8c2f1dbe2eac2418443089234ec20e80590829120e00b8c2f1756070c495401798362eac00b80598c3217d200bc0171532120c76f8beb06be13e40008b611be20d7c0008b61009e00b4795401789062eac15f82b5090e01640e082671da21eec00b8ec6890f311c76f8beb0886112459b841d08063b7c5f58bab038224ac1ab8bce890700045b081b3170911ce76683fa875f389c1d743fd970a06bc0008b610362034c54c436987be107c1f9414580120bf4110872d0196051474e8be5033a00921a0c2fb17350cd615b82a904a10c9e0d981df0c81026600480951c6102460048099012109a662d8c6106b63172121c00909da0d32115c0151d8901360268a1a838f0f1c1e18a1c830f061c0e38cb5072a32c20e3c399073636e20c3cddb19720e5c6e0402785e637ec6b140238d161c7a010c0c7060638e2004c00902b61e2a004c6c50fc21e74004802706d2201422f863b027e381423e80210aee071c24687211bfa36043ff40218012009c36280230f2600843ed40278d8a0d040b340218c7604fc1b4845f1c0a201423e80210fd6123435d8d808047002431d86c5030e009c402816704d204fc26940098d8a1f840048023083e201421186c50842059c010848d0e561a8411582eb04863b0418782c5058e0c9c3c742438042123439586a11f5a0b2416282c7066a0c9c3e54021877e0084121433585920b1416383270f9a1f443db83c50c1612343e386370e4215c438987c2864f1e94082809f09aa1f02115c00900461b1420f880502ce10843f187fd0f421fcc17483c5091a1cac350830f05920b1440787d3020a1352011c6c5030e0d0440281670bf6147c082802304561f8c3e987f3058a15dc7d68e7f0afd08ae01186c50682059c40285fb0012159c17a851f020a0d044028187064e08ac3748721066a3a943e543358aee15fa115cdfd0ee637e41fe8f6480471b141a081670a3e041440285fb030e1e443d087930f1e0bac2bb82c504563b2a004c6650012008c4028429004e1e4a011c6c500121e443d082eb0f3211cc2428167090612bc348879e803b3aec24440098d8a002400e87f90cca008c4028167090604fc22f8e05066a0ad415f80af016a082c3e240238852009c3f5401d8cca0074402842b0852009c3f88b4f0fe50076011801d02561b142428167090604fc22f84af1c0a131c2a98486898f1b142638327099a1a1c2f98beb166e100c62346658d8a0d0440281670906147c2578105090d198e1758e228baf0c0c6f645c39b9a3afc0fe8e908b0f11ec332457f838e122a2bbc3d30041159e36287e08a430bd47c883a2892f0bdc24b44cb85f61b62260c09f03dd12a63398d60892f09e470d43ad863235da19ace4710010cbe068820a865300040fc81e116e10c761ad836718cd0aae0638b408487090c3fa83c70fcd090e1e183c50fc908ae3cc83c30f2906fe4858d80831331c43318c7a822f37847bb4017818e2dca004c01700120efc010878a802f005c40281c7001100861948586802f090c59a8009077e10a43f784c709820c9c21584530a5e085c0df40098012132c1158b350486005c1948021022e0da40c4831d015a0f54290418988ae0cd41558e28822f1e2c08b8b3503120024265822b06520cbc23180a107590cbe7b5813f100a18ec1978de308be381423e80df0f4a121a0c4c00904562cd40af880502b6170c22d85c308ba12a2004c4cb022e08ac59a82430cc2002424b880504d2117434640098c76007400b80210b86381409f81890ace02b419780090ce22014246872b0d421f843ce82e906221e0a2b3c01d065215fa265c22b166a18ec2a48577099619842eb44cb8456132c26085650ace090c33c82e10b220fc42a746798456132c26085650a922cd433c8805000a0cd233ccb35045615dc2e181171a61198e1ab8c888baf00147024577899613043568566863b18ec23d8499099613042b283291c0a0eb41978188822f058459a822b0c76132c260801d0652045c18e86790ce615940ae85771c0a0624197857f8f720e922bbc80508b61e0c3c087871c261e32197c32f10150c7608b8b350c76090c2bb831d08ba392c7bd45778456132c260856502c215dc229845b095220122bbc57702ca20122bbc22b022e2cd431d8e0502c2007419487b9155615da08bcb3508f6) (q (ReplayFast.packedGroup 6 0x1a4032841914ae29dc56588f7022a234a0b7c1d3028e23cc0c0806105760be406580430106098c168831b02de059434180db01be015c034838482df018406882f903a60aec39686f300c2051c117816516e6016c034816101be21944158c5704d1051e03080a300d601840f6825709d60be42b180d101b9018615d872d05f21bcc0e982d11c1207bc0bf8061076a03045b9406185a2074c17c8953048601843bb406b83a60aec16882f900d62a6c74e82c080d7028c17c81d300d623cc16882bb047a0b040b4805b02ea093c21e844b028a060402080cb0106051c0b280df0a1604c41f9816f0842108c29a821714de209a0b7c13102de10c4385838082df050417c82d1063610b4313821702de069c78c8a7a80d7037c035416f923a2234176892c80d70be416884f909ca12ec26882bb0a920014396831b03da077411681fb00d6036c36d406b86122bec0988381075a01ac10a86d71cae05bc727892e80d701ac49743ad8a320eb45cb8d1a8a332fb469981b7189513e617c82bb0a9200140e982d112a6010406581c101050aee16882bb0002094c17c831b0c7218ec0b285b90d0513de3ad815089eb06f457d44d383b6151a0a4c4f505c227dc0b089d909a61e944d882c508be056c0a488d5154e3eb44f586eb1c02191c56f8c2d13e913d60b089d909a61e944d882c508be058c4f889e708d2052c0ad88d505d22a9c7d689eb0dd21bc46fe86e71ac605440a9848b1316042c05783bf07860f144f089dd012e3a3c210805908822c72269c16313e2056c46a846d013e257c05089e109a6122c1e189e689a705844ec82c709a513ce6ff8d62861b083c1864025804a19a2278c3e7023a105a26dc5ed0bd2005a26cc15b10a1135673f8488814f0b842328103014d134e39586a102b63eb446a424383a6090a267c1d31c72090e708824303dd133622e85b107e5131e13a83f28963166c1f944af8d7a05420f5c47b08ae19a4012866a83d307a40f582c086d3114c1b444ad88f6160a255c653086a078433443438686185c48c41e383c6023a243c5bf1c59069626184c509760692241cc8b075111ce16f8d3d0b5e38a4226c557002d00962838e290a7a0092221c063069510ee29e8509002d106e23c8b4a882b17e467685f2810b14fc0428390801300243d843b9801238ca1dac00914c50ebe0048e1e874b00246f740fb801203ea1b5c0090b490d360048cea862f00245be4031801200c215ac0090b4d0ab600487a284eb00242da40c980120322131c009143102f600480bc8433002454541e580121daa041c00901050786004821882d300240b441c180120d320d2c0090ded03ce00485e480fb00247ce407980123e5a02cc0091c75015e0048f5e80a3002420d403b80123aba01bc0091d0900960048e78802f0024267400b80120092003c00b0a26001c0008017039e016401b8ab30a1601f431d8e5b1266245c76f89290ae22f8c5ac864d151900de0058513000e000400b81cf1cb601f402c8443056a18ec15d80f300c2056420a401780b601f402c80070016005c76f82b5057600ec07981af00a2036c0708001006e2cec5bf8b6d16e2069458a4037800201e45f18b59159a2fec02b803680f3000403c81f90d2a2af203cc001089a110c21d844900f2329c55483b501aa2b6203cc4d90d2a2ae403c8aa4834b136403cc0550d65014602c8f5480773d5413a8edf007606bc06a81a516ca01445d040578e66395c5b740518002015c39980511cae2d1c5b7807880af00046f88b3e80a3000439987311cae3a642558ad916de036c54e403b80b606a4768803b01c20afc156800103de113421d8639074e0dac02b805080fb01f40058edf1e3901f60058edf0b39016625881c100020ab4003800b1dbe144c15f82b50416035472d80d901a2171c0f7890d16ca016403e41c1800e002c2898001057e0ad40e78551001218f431f8195099e18ec70b41a589ee13d462040f3862e09dc0d240e981d2313200bc0071729002e005801701e6005c00386390c7a07840e08f7283c3002431f863d055a0aec72283b88383186c60341b389ca159202bc00100ae2cec55681e516f503ce3138f2c81a714140e28afa80172e64003c0070aea005a003c0170016001c5ba407f8382335a03ec00103f22d445358b4715522d640db84ac80b3077c5628a5f0c9a2ae202bc00100ae11cc5aa405783c2077c564400b80b2002c25780168017015c000807f03f22ecc27181b309622fec079800103f206cc2588bfb01a613d45d98f1b06ca29f402e800b16de01f2005c00103f2138c01c863f0c721b2472b8e590e6614640058bfd09d6098c2b540d3800207e40d98bb300720afc15681dd03de1ca472b87330d520d940698a7c80ff005c03f83610c72005c31d83190d120ca60b1886681e70ebc354407f80022d0c03f81df156a03cc06d8a7481e700040798b4280ff00045a1807f14ea03ce326848280ff0afc156800100fe07bc069c00900760aec22481c101a6016c76880f31ebd01fe194896a80af016400b8057177601fc194c0071e4101fe0008b43177e078415f82ad03e225aa02bc43b089a0e9402c8017000201fc26d805709e2131c26684d303f22ff419480390366121c3948f1b1cae002c5ab44d3899a0e541b08a1a899b000415f82ad03e22d445f981e1072a) (ReplayFast.packedGroup 6 0x38743cf80dd0ac5050e0a186ca8f4336a40f9472f82161cba3cfc1f509da07ba2afc63d0abd11262248cbf05811e76166885c8f3711f42ab855d04c6136c73842bf8cbe0afa3ccc5c1170d1e5e1ef841300ce3b723cac2eb05ca236a3c9c2eb05ce26623c8c46107710afe15f84da8f130ab42b344cd88460f7c266440988121e22302c1d30c091836337860c8f1f37f433c478d83ae07d228cc63b03a614623c5c0b51b991e263d38dc704111e1e13180828a87150c67a4127824e047c00545e384220a522ecc4650bc61764239478384f6386a2afc55f0ab2005a30ec61d0c5609523c0c00116151c060458f8f071e1c02355cc7f06761aac6d74609936a28543238a168a47148c29380168bb31764304878081930c0c06446459a4a0fca0c4c64503111e0622685b48eff1a2c2c8477d9eae3b9c1a0475f868a0dfa2e5c5cb0ebe3bb23bbc1751c1207cc3258a828ee30f44214837e8ed70b7c02547698b5e0782372c1e10ccd1af6113800a8bbb19bc2d784731a7a0ab42ee86668b2b0f8c35e444d8aba1132141c2830b661b92137c26f0b2a2e7a3b2cdfd1ac6280a39fc2eb0e7d105620a82b71de11d86236846911dd1d7616b84148dfb0f4421486fc8eb70bac17289ee8c7b18f4732475785d60ba447e473d88ea244234cc2e90e790c8e1918698801f0c8c007475583aa0c5a3a8c2e905ce22aa3a7ce3507011d266b18a3c8e8b12846434743894a12846e1473f85ce267a097c0cb0e5a04ba20ac95308291cf617288d08e7712dc4f646018c020ae239bc2df03d503be07787368e7315c4567431585d60b1c179820f06291a7634e86468e6f01940974735878615c431b473385d2083c7208d628d7b03f471b450d88b6026476c43518a1a0d42092c5f1024a1af2398c5f1092d1cbe2f384968e5316e45c5470985aa0e92327c45d006e193a1a8ce3506a2018c1044703845228d2380c5e30bb2005a37dc27900c11bde06b8f088db71174329864f054e156c2aa81e500d6383c15646d985aa19cc329459987ca166235ec7a707be120410486bd082d0fae16e83ea8daf11fc03e81588d93075c0ea8dd682df05bc6a046c787a610e41d3458b8592162c56f46a99cfe127a191c3230d52200a0e3c105038d1b1623e83df060e01f43d381591a9e1af620e84211b8d1ace2b08e1086471e240b087df064611a4236879702b61e2224dc46909350c9618385f115dd093e1ef85b1049d02fe06180bf00150c8e192832309121acc390829b05321c62222c4450c8d1aee2b08cfa8d670c94191801d053e0a84388402589020092312c6250c56194a30bc4790c2d1ab62df82388d53058c3c446958a92166c2da4687852e2d9a340c5890cf31ba426a467180f630a20f6c45503d919ae23d8675094d180e09b8d730c0519962d68016819303240ac464d97a216fc4c046458c8a37141ac8dd48c8b0d941af8db68a2f37f43b985168c83155400b44a988ba12a2012c2fb05aa1184012460f83b2022a2c3c6750b0d1406280860f0a5d18fe0f4818a84e709cc32946278bbe1e9a30fc2c715d9186616b8cec8c2f0f7c20f84168c0b0c0c28d45fb82f21b1a2fac36b0be7117c02c8b4c876b05fc1da427184e209b416045e5844e3df22e3c2c90c8910ce1c484328b6b0b847374015802a004409745a78286015c74e44cf85fa074c0ce863905be133c02b81431849133e16f863905fa074c74e8e65099d169623e85df0cde0c14334459d99e204d462f457f815614a42bbc56104723cdc0f941e9800207a20e3c45d090d01360e3804c8aeb0504579433b86c20cea15dc4530575069e22e81a68837107c20d44f188fe13c2074c04101d1137e13e84de8ad711847554219856208621d0c14910a102161d08084857f15643ab425f858a097a120c0010481086615f82188acf11f473884d309b5154e23e84db0cd112a623e82d505f60096339802509511546337804a8a8f0bec33b8f868a7f0a5c573416982d214d63468d2e83d719c40f5451f85be15847a2451b8c7234e228cc3050581130616e84c08a2f20c40fe8f7689f3092c14644eb9ef2129a1e5c675079513561648fac89a30b242b98646888b388422743c19bce1ba21d6c5cd0c050e166438d11026a33ca15dc479083e129a15cc46d091109a61ef824f88460fca11ec6e9062108be2328516842f0c3c3b08604842b114c21584a683db0f4425341c1816a336a0d3c5b1169905be3b886a11d4905a623e8c9e822b135414a406b83ca39a2030c2bb05f20b4418d81fb03ba074c065806b00c2050422582b9088a3a745f2825104aa020c0ba8169028a30ec02d806915a629bc5d281650146037c032841d022a069c0b78937124629dc4a083c10b9a2c4c6908b2682df05bc1e1889105da24820b7c88f05da247a08ac935127e25241e181a680c3018405182bb05f2074c0b788f30302018406580430106098c2b781150e5a05740e081ed078623ac51c8af913c107b652489e715f223c20e0c2bb00c20be4065806b01b6037c02b8065034f3414677813518b905be03082f903a60b444a9806b03da095c27580d1028f0704105411580c201ac17c82d1063604540a381ed15a9051e5e8811580c20be415d86f3043a1cb416880cb03a60c6c0a388f3045e060402180830ade098c0b7870b0d02183c313815d00ae))) (q (q (ReplayFast.packedGroup 6 0x3bb44614203840606a440f854708da1fac1068dfd1d120e84140851d110d08363b3820c8fd7151c17c81d3110e1fa62368ca10e42184443847e38c2223c2101c1a91106080c40f82b90e461f4e700820d8e4e20ca101c81f05da080c03082790741080e10187231c02191c423420389120ae414d41fd841a080a0d4c1a9132a1fa40d481fd0fa6151c51c47d383fa06a43f487e305e21f4c3f58a2d095228ba3e9c2f10fa61fae05a8fc48fa728ac51782b905da36ec39189df021638042f887d28fd306a44ca81a903fa1f8c0d4802714511f8e0ae88ea8fa7125c32389bc83531f4c0d447d992121c9c45247d192061c9c44f441982ba207a0d4c1a903fa057413bc161103d05463878dfd027a0e241dd8337082610641ed810b0e320a840a841a983fa1f9c0fe816103fa1f443f187d908da122c3908dfd05e205440858d630fd225d469785f10f6a0bec169831904ee142c0d482270f66065c02b47e98e4638043938a468fb311b424587211bfa358c0b087d88fcf058441f47e585da21523ecc7d910ed17060ae87de830b170408381848fc712343908dfd1ac61f86176884c80eb01d407147df903e1f6e17683a08307094c2a4800503d100ee02b844d03ea07cc0eb803b0306005a3ecc48d0e421dcc17947d18fa21f4e1e181fd02c221c23e8c7d303fa1f440b0883f091a1c843b98dfd0fb20bce17988708fb324146b18a488fa712a40fe47d182ba07f23c0ca3b11da11b434845cb85de172a363c45b0d8d193616d864c886718d4219463f89da18fa1dec3c3077910262058408849b09343c047698cde1da23e6c26d1aa51e76162879c8f2b0ba43ca47038bb61c0a255c66f095513de17484f6828b0b5c0a2478f86ba35a2383cea51376127c4d5466385ce0ba4458454585ce0bac17488b489b30b9426c41fd83fa28a438381fd0a8a198c4ca8a370f1e358a3e3c46911d628dc3c9c2e90d211c1e0fe87931451145e390872b0a2e1c1a3dec10b0ef91e4e0fe85450cc60ba44ca886b1ac637f437481c71d4a26fa331c1fd0cc623aa3c1c46d003908ee1e188f083fb08ec1e189970a8a08ec1e186630f061e4c1e188f114923a447e284e103fa39ea3c1c23b0786265c11d854505ce34c41e188f108da0bb400e89e7058e0b143de89748cc7198c3e3473582b6180a331c15b0476180e1e1887084032384176814883ff08041db81fe8bcb0b6c03c86528a8b08ec158c9ff0786281211dc23b05621f4c2a287350bca180c3c182e908da122c39586a11d4a1f3433189868f9b11b4245872b0d420ba428786630f9a25623c1c46d09161cac35084d51351180e45a8ecf11651796409846d09161cac35084d5108515163e982b10a8a1794174846d09161cac3508ea5038e26122f2c7351a6115163e982b104761cd445a82eb08d6122c39586a11d4a229c0e3881285631f4417382b10e6a15142358637091615c4390872b0d421794235848b0e561a8475288bb16be2062158c7d10e6a15142358637091615c439082b10c06145c743460388d6122c39586a10cc623d2158c7d10a8a08ec39a82e708d6122c39586a11d4a178c18687250d3e104439087730562179628b82948563121444f8901112623047768175103e0e84260877f044209ec15883350b3603d430145458fa208ec39a89051c2a137e05a8a4885331794048423b8fa60a6423682e904761e0c24587210e5637f43508151021612dc752854509aa263426f89868a8b13542428535131908ee3c187d3053211b424587211bfa12dc23e898b15ba17c418082e908da122c39586a11d4a1c846fe81510216261470d850b0b023c2441f854504751e0e3e9829908da122c39586a10bc60c341748ea50e4237f425b815102161f644af85f1060225743c189148fb30a643e98e15016a0ba4236848b0e561a8475287211bfa12dc43889e70f7b1ef44e242998e6a23ac39a88af0fa61cd414c87d68f971f2c45147d785ce1f563e5890285331f4c39a829911e211a4308872b0d420c3444f453b913e083c74342998fa61cd414c829b88d223c214cc2e709161cac3508ea50bc61c84478889307122fe414d8299103e1c6409f846507b6072c3ea853b11811f560ea81d707211f4e4c887d18e6a1f423dec13f060211f456e863b0f791f463e7848b0e4237f44708d6314091f3e234846d11b91f361638bf88f970b245fc47ad893e0e8239ac15b0f5a1cd441c887108d2122c390877305e628e23e4c2c719391cd643887ad0f8220fc39a88868f5b1eb40ad88708f5b1eb43e3c15b10d51f161638ae68f5b11a430887210e1e1eb454747c3860e026c04980d10dad1eb623f8add168215bc3d647c182b621623dec2210a163bc2186c2c706191eb605783bc831f063c0228043045d112622481ca8efb108476e41b5836a34a20d4c2d308fa1df456e85f10a162acc0d487bd0b02125c00887ac8f7b1ef42c0478d802e11343c647bf836e06c46b842738c723dac232827308990ef623483bc8f7b075c54f47bb8b0622a47c2465f88fa197c20e4241848207ba0e5c63b039512d61ef84b48f73139460747b7886a3ba23d9cf090f651ed623e8adc8f671e342c047b19166229c32388b08f5f07d43cf85628bcb047c2f247ad897a06323d5c1d305a63d3c70e47a38976359a225c44b08911b2e17c81d305a6) (ReplayFast.packedGroup 6 0x8845968787033a2e3c00b811f056a2d8c080800b04a60764126444982b6270445c82990cf105460d4817902b601340a885a514ce15e41064151835205e41f2803b02a2137422482c5007605e40268b5f137d11262a9830f0dd237f422581c782922bb4475415183a6027c16e81f50a920ac42a986c3146d014616382c512b501360bc815b07ca05e4028803b0352121402684f50892054416382c5038e256a0a8c553061e1ba46fe88eb08da0542225c9e3096e23b2224c2e108ca18e409f81d3013e1a8c0fa822f0aae13e423e83050bf61d9c22484db0286112c1c88e71003204a432f877d048913e604f822f0d161dfc27c83f11b4913d601d83e5009a154c475846d09e9154e17282e9119907be1748910809b0f940bc803b035207bc26e855312e20b1c51c847d0be217a402688eb08da1ef427b45e9858e2fe417488ea8aa706a40bc81ef09ba0f9401d8971058e327426288ea83df0f94028803b090a1a3469781ef08d60bac27ac7c70d2228b2262c2990dd10f9601d805113fd0f1e26c830e87570b9434841ef940223b4174878082f300ec435405180760584435403b80761cd4028403b807601440d480c71682056c2f481790c1a07bc41b829b15ce1bac3788e010dce122c23483e512e90a6e4af884d08d23e0c4fb41ef818e0824091810b02b62d0418181d30f862dcc70483a104be07bc24f884883df1bc4373848b08d227120bcc5e900a206a40638b4102f207bc16384d917f107be0ad883282f3014401d81a9018e0824091815d16820c0c24281d30f863d8c5b98a970af2382414681790d1a0b7c0f7844b053505e62a98da10f7205e407081ce853713d4071829b07b100ee02881a9018e2d040ad84c50bd200ec26c84cd10663cf4361888480770c0c0638b49024604745a081d31c72015c5b9856f1c1200ec1e383aa8077142c5a4811d024600ea1d5c0c71682074c1818b49023a048c02b8b731c12042c0ad83aa8bd301442f2c15b0ac7057442c44c580a206a4063815b02ba2d042628563110e20cc16384068ac706a40288303018e2d040ae815b1692047409184c503a638e402b8b730ade142c70486030ac600ee16f8e190075158e5a4810b02b62d0431b83aa898b27645068f9514210f963938874878f11ac17586370cba0efc1e3877b01c61a8403d87068757215412f887713ae11a43548610866f0b8409f87b5040a33b214dc45d006e10841f9428587ca28d2136c28517fd080e44f854d120503ae45088a30c8e225a044c2fd1d590146044829b04da0cdc044879b03521cac350805101d6299c2d285790406083616e809f1c221a8c2b140eb8e561a84075420382921f1444f40eb8f2a3a945af88c080a31cac35087210ee609b419b80890f36080c0d4820d00a203ac0a481c70dc22b9c163889681d70b84232830508fa18ec09f81d3013e38443b385190bf6155c35e86a30892112c117864b09b60e440758e71003203042628e3f09ea10e432f83ab01c50146182847d090a1a346ad86690bd201442f286a385ba074c04f879e841b08ec3ca86a31d4a0832351c1c70d451af60e984c08d471e543ea45e58bca127c47a83c30bca0b9457382c70f95179644c88d90936233a106c20d118d0cde044833705370a6c3f1433784da1cac35087231c0202243cd81a9066e179414a86098426064444945e589ba227a19bc2b10fa10ae634888a285630bf409f82dd03a6027c2608e110b9e0ae40f4426d8112080c470400f801e1a8a081c10301fa054e06080c5001502262368489011211b43cd87211bfa05467448148811311b4244808905d211b43cd81a90e421cac6fe86a11bf2054c752810b015e173c0a885e703221e1c4ae83110426246a0a8c1a90f3611b404482e90e4237f40a980af0b9e0bf409f8203090a054431c82e104da08845c782c103961a2c10287b484db06a43cd8721011211b41748dfd02a602bc2e7872b0d423a944ae82c70039054623682e90e4237f40a980af0b9e12143468d2f05321822044c79b02a2080c23680890911072e2328f6b01ae1792044c2b103521c8414c870f05c2119431c82fd08da04fc1ef8a050712284423e85f10f6a072c2b7857907220eec0448337058209b47cd44dd85fa04fc0e984cf0a360ae605280c1018a1af20a8c46d0f36080c0d482b909ba1c4c39085e708da108c5af82b1140a1fac3f28a1708fa299c2b781508fd70b740e9809f014a130470881911e991376236820303521374389c61114091376389872085731e6c10181a9090a1a3469782b90e421c8c70084dd03521c4e389846d0fd30ac450787e59f06258a304c01d0d220b1c4c145cf85fa04fc16e81d3013e173c31e879f028d137617e813f142e1824393896503a6137412684c085330bf422f8ca1055207640ce80590532052a3cdc2031a611e1e13e8d22828b09f40a245fb860a11f47c085790aa619a42f4857b0c72074c16f8767089a17ec651476785be0c140e980cb0ece10f40028e9d0a92026c4798657010606042d582ac8ecf0c140e9879b19fe23cc04d81810f0d080e0b082028e1323c444f849b1205080e101881e895324047ca88d48407080c38487670fd212a43f247e985da214a3b3c8851afe221a384c46d040606a417c87e905721c846fe8e89110a0e8428e819f03b60c64384420d916e)) (q (ReplayFast.packedGroup 6 0x34c2026c467005712241738614801f01343e0804d01660804007802b0166039e11081050f4a2a8c13d864c81670134698402b809a039c01d802b08ce12243918e0112c61c9c507402b91be25840158a08809b000400780e7023e06940b0804c811b19dc143404d88ce12243918e011066013439383c310e901367c18884801f003c0ad8001001e05840268101011a02c61708550811b23844d986930542119c24487211bfa053c089813d0e4a1a7c20887230e1a1f745028a0d071202cc058871118a204e41ed83dd01ea03e40cb822f0646166c04686ff0c0e3da41ce4101809a039c007816108ce1fa207bc3531a7d013601d800f02c2281a015c46d0201003e2b1848502ce039c000803b0536351c43c8467091219cc392869f09960134096828f07de06bc007881510420eb42cd845d0db1003e23384890e4a10443908dfd090a044c176814f18a204e46888785108a02cc058802b086203dc1a9800e809b21e416a8673009a20fc26581a30eb110160d88d6a809b013440f429b8076000443c8467103e1a4c244872105420bb409e870f080a21c41c483c30e320a6c33b85e105023b0c2b783bb080236b2202c03b10f20d362338489069a1c8a1f7c7e110310d367008885108e191c441433587b6065a12dc2d70cde16cc12d85af0aae12aa097c0c7025e08220d2c6730e3d039e07381a510b2056c4ec82ed11c10946337876a834b039c0b085c0834715e42bd83a481cf000431d848501ce08840d186fb0e5a15d409f816683470694073803b140e0b5c000863b04a2068c38a83e503d307540f442b5844209ec19a41e9844216fc1f7825883470004128846709121c9420882d7060200ec2df8bd10aba155c1a68cf9002e07a47ae8e1b0346289a0f4c5bf04420b5c13d81e9056a09620f4c24717a2193474e81e884a3088416b83010c76121418881410e2a0f9455d81d504420fbc128827d16561a3441243e582ea0f921f7c10701fe0c5c05f820887cb18ec16b871503aa0c041108141157606040bf81e5062e1e9c3218208866b1a9c0cc8078834b058408f815d0505047e0b0803b10f1039e08f87eb10b2047c01d887902ba00040e982d30c76069426784cb018a15a407341a588ce12243908dfd05a6207c0a780af0d96067402b85a7044e146208fc03b034a058408f815b062323840268990856b03d462888e0823f263c08f846d09121d9439041a58076158c0d2400f801e01c20d2c1a50507207c026883e834b06943b08488834b1c846fe881b1076358c436419788be0fea0bcc5451d4900060d2800102f200ec0cb8283056a119c24487210e5637f43508d8102b622943e288da856b25ec163875b13de0c3c3748dfd096e056c47e42838a1e0a0c0ad879485070a0c2338693003a0b1418842838506272a0cbc1a5000205e401d8197066a0ad423384890e421c8c3958dfd1c021a846c0815b114a1f6411082950426225413d8aa2856b25ec15a82c702b61d5c00e4335807605e400081a5066a119c24487211bfa36040ad8904866b272c141815b0ead0a0e15a8282832f065c23384890e421cac6fe86a11b020cd407d815b056222d42f18894866b065c23384890e4237f46c083350b9e031c4824335832e119c24487211bfa360439586a106223a940ad85448623056c4634197813e0ad418882830f4a272a07dc09f04f605d4704833503aa065c07d43118e7e1d5c06385ce856b056c6c742839d4a1bc43738611148106960008886828b088417f81410a36075416b8abb034900060bc84e10e561a843e4817900020514141805102b6227a141c4e10e561a8420285d105061f24417428389c21cac35082eb10660c34188883f04e3084c0c8882c828b00040bc846b007605143e4897680030ad40bc803b00020f9420285d10741051613886f08003000431c82b502f200ec1f28051080a13842e4872b0d42051409f872d02b60fbc480828311250fbe2f188ae828b0f94270872b0d4210142e48639028a0c240a88283105905162f1883f028a220a000c2b502f200ec00083e5080a17440a4844a87cb143c43c4001856a08840bc82d700760f9402884050b8a172424b809f1d82112413e8ab716121e8416b800112061c543aa83ee892f3b0444243e587ca1bc437384e0889710142e882eb08d61a44429444982b6241a1f2c50f05d60c3c164887c856b05e401d82a3056a014416cc84702b6230215ac9c905470bac23582c5003909c6373824d8c2228f210cc2c5042605b40f382a30461071e08981388353125c1158065144e2e4a0bcc1790352058450841a9835205e401d815b11c2014450341a982c205e20d3c72712ed05e60bc8886834b09f42d98ab717aa03cc18b8e1a82f300ec42c815d10f2014440f412f80ca04ba0a8c4850045047e0ad88de82033e0c1e18a02812301cc071405185ea1a4a026c2f10d2500ee0268179035200ec53383df08be108c263403b82a206a40bc815b009a0f9401d809100a225cc163811e80a300ec0bc83e5009a05440808b5f00a1040601d817907ca06a40ad8151009a071c048c10105c2119431c813f07be108c2d881a71cfa1c0c07e80d71c160864081819d04e217cc0488700820328e40ad88eb020211242628176823f047c47689e308da244208fc2eb05d223b2080c5e705fa04fc16c827d034a) (ReplayFast.packedGroup 6 0x63e17481b9146608f4018897d058e0c2c3748dfd0746292c129818f139908f6147897d1342098c173823d1526268214bc0d101b20ebc23085bf020e3a0a004c1e508c23a5c3c885bd0af60022137c71b0db6193c2dd857b00d5079624085550ab607940048379055a192c67c425384a615542ad878909b616ac2cc425388c23a5c38d87910b7a15ec2b342358b762e1a10cc56b060a118431c84d304160adc15e8195017a00dc1f083fa80630c143378c3d043200c41538235055a134c00b42358cde168c73a4219898615ec37241e58aaa156c0f241e7840a0b020dcc87f0372072e0ad88fe837325f416381cb0162295c0dc8aed13e106e60e580b105c211944be81350b663ae4110827d052e152412989a102d6098c0e8830d0da2079a09aca5708ee0ba44be82c7139a3a9427b86eb0dde1b3c36f86cd04de06444a58d4d042606e409a82190d2a08d2137c2c704dd0a5e11085b304fa06445ec41cb83960a3e47f828782b621fa0e5c1cb05d225f44f882c70e7a290a142c14d1312069c4f241cb850a0c241c982870d1625f45218a57139a0c5416d8221134221fc17e813f171e072a143c28505d225f452189cd058e0c3c55386e9149621fc6fe83371ac62682142c285058a0ba418786e91bfa0e845578a42850b0a140c7c22d061225f443f818f03220a4c2d0894a831f0b842328f6d031d0a16162826f9342099e0a681a71485098e107897c834f13cc0d342519102009c437424d855e08fe15b823b844a051a113c64b16a508064d0802714850606337820081070b7c0e981f11c220c1431d80cb0302020c2bd857904c610f41dc4201860a177421a8f810cd215e43b441a79f5a0c3c17388ac834b09ec12941a38d4210ca0cbce070469053e1578284829708fc5fa413985be1574273865681130a4c0448290825f0e1c281837e823f177c2c3404d88ce0452021c6e9043e1b8c5b34001809a00ec00080431462058422787211bfa23ac6c089fe820b17843d3850b04420504180863b1de10076000801d147103ee17785d1070503ae22e85bf17b1007600e804d82b6010e000886a803b000400e805111d50076000803b1461003e0ec800a8003010c0ad803b0002003c021801d009a03ac22787211bfa3604058870881d703ac3918e01034e02c4527404d8086056c021801d001e000401d80fb04a2013207dc6e90de237f437380eb08ce36043f140eb8ec20932026c09f05ba04fc026846709121c843918dfd1c02360407588af0a32083435e8e110af23d8c2a48105018a03046a083b5118a1b8446c40eb88ce12243908dfd1b020b9c2f18ea501d61eb448140eb918203ec449404d813e0b743b0824d0e421c8c6fe8e0101d6266c1068e110af215246a0804d020b18ec18085e10b9e031409740eb8ec209343908dfd01d502ce44f82131125013639d88fa803b010c0ad8043009a003c000803b020a119c24487210e5637f437186a11b0224040598149001e00ec0008043009a041423384890e561a843908dfd1b02007414a823b0a7622bc3048dfd1b02227a00ec03b0002003c021804d020a119c24487211bfa360439586a10dc6240400e80b307410076007804309ba119c24487211bfa3604457846709121c846fe8d810e561a8437182e70bc600747528893052e23045b380fb074104163b0810509121cac3508977058e3eb447c41058ec20b8409f809f049a08bc390872b1bfa1a8408284dd0a321a6454d8ea5117a12dc4d641058ec209343908dfd133603ae3a488f8809b010c007803b009a03ac0ad810508ce122439087231bfa38046c087d0820b0b1c3b0801d05d223bc24d88fa81d70134021800f0076056c08f846709121c843918dfd1c02360407582b91146226c14f82a115be0e242cd868f020a0cd208fc979113a1d843c9404d8086056c026800f08ce12243908dfd1b021c8c70080430612000401d84850d1a08ec3eb811f056208342bc8bb90ccd04be738843503a60b7404f86bd0182052c02281430015047e28787b0809b010c00780010076056c3b082dd027e0c2431d84850d1a013408f81d3041a14642bc826f0ccd047e4ce87510d21013617387610d2223ec3c58a3e8087010c007803b10f2119c244872b0d4220cc1638ae70742119c244872b0d4220cc1868603107e09c4743404380020134128804281f30b7c07c40b385ca1a1c573404380760004007804d10f2047c23384890e421b8c31d80b30282010c441883f0aea1cb410e83a105ca2d9a021c467107e11740a082df0a32122439586a1108e1b841d0822703a60c1c31e8ea505420a7c240863b10e20e2454b871107b611442268e1103e235940218082823f119c24487211bfa360440f8141060e180c23384890e561a841738ea5108e119c244872b0d42178c17387210dc60b7c441882d17f20a5c5b380f90741040618381410c7604ba07cc22115760ad2026c00f000200ec43c804d110a119c24487211bfa360439586a10e46380456f859b020203e440f410188ce122439586a1093e18d43908dfd1b021c3c40f83a10bc21e9c2b7884710e2180c7528389077a0a7c38883bb015e100419c820910ce099c2168da281f31eb40a0861904fa0f94541404d801e000401d8885061212143468879016605041838ccd06f2141c026883f03a61d741a640b38612)))) (q (q (q (ReplayFast.packedGroup 6 0x3c9c03a417b81ba2eb203ac15b0046001c242843107a6116c1168151018e0c0c01d815910da011c04e8095062e066a023c21d1d1e0ea41c58bad0aca3bfc272810701fe0e0418b8b0280770f4c22087b7074e036c06e81b30701001e1168151018e0c0c0a0847f00762d24091811d0132087436b8211045a054401d8099016e0874205804700ea001a05bc1d305ae25ba003c099016e001c3a9845b04de041c1c58bad1c5902de02283a917060e02023c03b090a1a341df80e107a6123400387250ea6116c083869f073e38b4023859b049205ec29b818910d2181c66e8caf1af636ac6cd874118c9023e6718dd307663772014c39319c6374c02980df01c232ec6c28c87010200a405b86b50d5e023c0f181df1bd216dc6b5419b88d2281c26c819a80470004242802305b608b40a880c715ae08f4104414f80ce053a10ec1d91a8908461ef8bc8841f12fc25d85fc83ef143c0b341bf910e009c438415182a206fc0c1816103d307a405a887083d30bc47e241cb91e215c448241bf82a2013413b41bd9ac621c20ddc8e7078a23c20cdc691149d0636470820f113d060e4c287e702a3013400085851a61053e1a88c930f4d013602685e48297111c665414581c20ea2082c571140903e607a81ba809b01340ad884681871184127407d81862f82026c04d02b620fa026c1050002053c03e86ad02b6069c026887880fb05140ad8309029e03e40d38e87077e0b6c24083070c7605042df8bd10ad61d4c0a88b8b029615541c681070812136c03e414f829e056c17381bd0d22119c43c415188c2121a0a7c145061212142ff868d037d05160a283090bfe05420a2c15b05ce05143488884828b11ac2348876820b051400081050d5a060a07cc2390146158456d819b0b7a0b6c56b80f909020c1c0a782bf052206343d3419b814615da0c6c0a30ac20b6c0fb817f0a3e1ecc0ea850900f9060e082818302b6220a0c1c2db0b6619bc3288ccd15ae1bda082c00103060b5c183863b0612050424281050d1a33341bc8507037e1052082c1bd031a04140ad83a101ce21e20c1c19b030506fe6668481060e18ec0a0875307161eea0cdc00102b606340d381bd1cc61bc4373819b091106f60ad8884834f083c419419b88ce11a451e418d828218ec24085df0c4e1d4c39484230f2e0914764418385ce056c41b8873106a11a41078e808303046c715414f96821ed4192827b0c85052e240863b02821d4c1c6838b07be1e6426d86c50f2e13c4083850c828b05140ad8886817f16e41f180ff0c3a0fda03ec6d700fa10741f380be828b056c17388710ae23a42088c5db184103e6183825a81cf119c1d540c985d206fa054ce5318f9011603b8073001500ce019815d01ce011401982df01461584708832b02c2053c40e403381ce01142b082df1cfa039c02280330d16086a019c0e7008a15845e880a90192120418380e7008a147c0eb823905be028c2b08e11043619bc01b8b1903020a4c6bb8cfb07a600ca054c0c901ce01142b080a90a3e075416f80a31c2203e406c8209062e2a3a07cc0e70d760112064c0e7008a03242bf81668193039c02280a30472147c0eb81d5006e059c117819b00b1011607382df0c720114088814101f2074c2eb83030c0a254c12180cb0136015c285819300ca1134064814b086a3a5a07cc11102ba011438f80e70222056c07c8045030605140c084cd109e19bc088815b141637d43748773110211bc5254183808a1c7c0c1868b151e04420c1c0e705be0114345811107ca18e40f4871481f3039c02282df0c7205d407c85b30512116454182a50286063207cc0450e3e039c022811101f22a3c34540f982820bfc07c4111808a1c7c08881830cfa19cc47f89f104c6295a0c6c71f17a216fc3bb86a700ae08940cd844c8307039c0228221022209e417b82df0b7e060c5e8418194162684108894a829f094441e411182ce011428780e6813f0044084404584a6282c43f8111034e039c04f822f03a6130402286a3031a056c26e82df1c22053c4e680e7013e074c260816b045e03d4162821f04621b7c561414f830225b40e989af11a627cc162830f0a96065437489e9089a32842ec814e834f039c08881d3098205ac0ad84dd12da027c11780f5051a069c0de877f0b36080414388be837b039c04f822f03a6130402286a3031a13740ad813f05be18e40ca83050a3209cc0a18d57020638e433081bd0f9a038c1ec877d177a097c68489c7139d069e09f82df135e0b1418782010dd6166c36f877f0462087428c41119416273443f81cb01ce069c04f822f01ea0b144b48ea50dda10441428111026d08061628197061d069e1478201051e282c133883d139a053416281a710dd099e073809f045e03d42cf8a4b08ca04fc174826708fa34bc3da83df1f3e1604284865f021612bc23a8a4284cf27444d182c504cd0a1e4e7860b13a109be04c83a884c7182c52940e781ce282c129c16110fd08f62df8bd10ad608643d38d4905b62b5c2df8bd10ad60864063818e84332ea473b82ac831f094c10482db0f4e1d3410c400983b6002209ac42d0d8d039e14780e713e2063c4be861f14ad039e14388ff0d2e039c09a818f92fa0b1c0c789f1051e290c109c47503dd063e147897d031e084c4a58191047906e613786db0aaa156c2d482ad00d5) (ReplayFast.packedGroup 6 0x15940a24015845a0544004803f090a001c2c28167004601fc17c82d10636116c1ef85370262008400880150242062c27782471c5900860988537035612ec00a812114d2389200ac537031224ba004c007045a054401f84850b0a059c03f82f905a20c6c010812d1c561c7c04a804501120264024809d07a60d4c0118393001230646438dc3002a00a41994009845a054401f8485000e16140b382f905a20c6c010809500fe04b4715804507a6008c0238009017d011e003822d02a200fc242858502ce01fc3ed804681130f4c74783a901c60e2c2b284e5018a12ec3a7407f85fa0b4413c831a80f30f4c048403f8b0a12143198007045a05440b380bb007e01e418c819104420be416880951cda01fc2f585ef033a0264086800b030a02f203cc485045a0544003858502ce02ec11083190d060644075403f84420c6417c82d1012a02243da8731007e15e403c8126812b0764060838d012a022a06ec0c5047d034e2338760817f3c9c1c040bb8b0a001c3ef40898c661a0c5e885bf0a92001404480eb17aa095416080ff028d02265e88549000a15ac15b823f0182031414b407f84420b440d440478952241201fc57b0bda0d0201dcdf70af900865c5824b176900567bf80be80132c341a18d5509ca1edc3344007800208b40a88021000208b40a88007018e0054104803b04fa0c0c1448b7902ba1214004820516550056003803b051209f41168151023a031c1818f270112005431685051a7614cc0ac843f0f3100561168151000e00ec13e8303023a031c79380890b72005403f822d02a2001c01d827d060604740638f27011212140ae80090d1216e400a8289028202ec1df80bf0242011c01f40bf88b608dc123863f02fa0fea05dc22d02a2001c01d827d023a3c9c044848502ba002434482890176037c6e78c811b06377c1af81b7007d02ee01d8007045a054413e8303023a031c242815d00121a242dc80150512056c0a080bb024220b205dc237048e18fc5e2401588b6041c00a8bc107f5022621683d306fa034c1bf4009800e00ec144827d045a054422d80c70b720c0c16d871f17a215ac2aa8625017e184c38e800907da068400b403f824624aa01dc22d02a2001c08e80c70b720c0c24280dd020200fc104888b00760c0c2dc80c701ba116c0c9800b07c603fc1fd403b845a05445bc82a91cda019401d403f860616e406380dd020200fc08e845b02ba1a2404480bb056e088c0778159032611040058099011502ee18185b9018e0374080811d017603fc3a3825704aa0aa41058d59029d02ee0638193017504060638181033a02ee080800a811302242eb82b7055202ea044c089029d00fe18185b9018e03740a0863905b61c7c5e8856b017e08fc01f82c1028f07640c9800a81bb116c083818501ba052c1fd83e1028d047621182110239053e66a862e817729cc05d820f14c102fe11180be8297041c5bb8bc48247247407d8932805300a46c2412182421efc59141219b0e06d462c411d818e0c0c5a48123023a1b5c080c0990439037615b82a917a902ee7228a72811313fc6b78cd319aa15f431883751bed011e1e28942807f062c1138a83047500ee5b98009056e2f52014c405190d003e01f8f3e8013003c5b94007845a0544063815b045a05440048047000e0ffc18180290412056479381910bee1c7c0448001086a0c0c010803a81130ffc242817a805308b40a88009008e008c00383ff03221c7c044863b199a0de40a781010af215ec2fc85ad00020ffc2fc8593123217140ab84850282116c0148861029605c41f984310702144c42c883709b2085c52c80e713e90226000800707fe08b40a88047090a00240c885f70e3e0534010802901123c9c0fd8ce31bd6374c047805309fa02ec35b87051dca0cfa044c45b032217dc1f68303086201ec793838100ea03746fb40758a4a14ac00b4047845a05440638047041200246a48378808f08b40a880c7000208b40a88303008e0564220800707fe01d40ae8009004200a404482a9024105ee2188d111ba6100c6f540899c560ffc18180210052056421a843f1e4e0504242808904422e3c0bd85651c1600ec218417b833a09ba044c4410522022415b81218416385c3b68aaa811302245a987b6811305ec3db4047808e000203ccbd5030a1992023c0750012001c1ff822d02a20c0c0108029008e0aa410580650a162dcc79c811b013208740718317028a120c01e817b04ad011e1168151000e0ffc0048075004200a418181411e4e01e4110812102362e3c137809902f616dc02380e31dde0962014c48507a610c40144079845a054400383ff02ba00841488015111639b4032800a80eb1c7c004c001045a0544063822d02a212140ae868d0d1600240c8846105b6001c1ff8303028208240778b8f00ea3a5c2ad8219031d01d60ca8078801308b40a880c7045a0544242815d0d16120434682db0c66001c1ff814100ea0a44004808880eb121434582090d1a11842df8bd10d5a2f640f280ee800f0574003402385a209b2003c00102b6008c003822d02a2008403a8f27090a1a3401480c7011e21b2014c0c7060605340fd80df01c20f4c76f8dd30052338c65d8d85190e12f426180dd0a5e37a43a08de480eb08b40a8807500430c0c0a081d305ae00840518953048501d60ad8023000e)) (q (ReplayFast.packedGroup 6 0xc6021800b000200c400a8884808700ac00080150016010c0a28878808712040a0863b0085012600a80788087177c313875308460e2c3a58ec8805701ac00ac15b002a01bc000800b0086034c015869105d223e2015c00b000201bc02180d3002a152c02480e7089e00ac39586a111aa0a544578191016501be000800b0162010c05a404988ce0b14000844f0a5202ac348872301ea0a7436f8e010462332432440158016000400a80438bbe11f409f863b07be1d4c211841307160e343cb85f500b21424336854e802b056c00a8025140e0094166800b089e1c8c3928e01082238342cd831111c20bb44ec8191124a31440e380f500de1d1c4fe4015801602c4051400b8016220c000800b002a18ec09f815b05c202842a7856b062601fc162804312fe2404522854b03de1ccc5268149134a0c043da81e704521e22021c2c501ea158411c86b30b36198c0f98ea502d6065a005c015001600040ad807f0086012443c80d9084221c41e2886680930b145fc8879024a1362021c015001601fc162800102b6051402483bf01ba13641d08043078d037606380dd041101260ad8145018e082408583ff000212145fc848d09b21c9403e811b0822026409b80f50091037603e81e5023609ba06cc481028218ec1ef8753046a0e2c26d87a71d9210e4284803680ff002c0ad8079804a2162005c485004a059c00a8001004a0b842a780a701fa055c16280d901ba01e40818e8700fe02540ac800a820702841df81bb063e0e340a788f880f3005417080010a9e055c06e80d9058a03f405380a1022a0254081800b02b201e40dd415997f20b940ce8148822b119c012807f0229037616280f5000208e435d859b077e2fe406e848c81b303640abc157004a23820abc01500020b8401287cf0a9e03d477c815701fa0b842b580a7027e009431d8a0708fa0f7c3a9838b071a136c005879707e216d42c881490f6a049c67c843b0cbd055e62884110e4a113a06ec723053a1b7c11940d9858a000400a80a105c2153c07a82e901ba2fe409d80af011b0efc4894023863e0e340a74015802a056c0468023002a009424280d902ae056417482e50a6a235a0acc00101420b34187816f0de21524373831309160efc1d44157804a1214471853505da276a06cc08d0046036406984890e561a8426a890081b30094506408d802a056c01186470ede1b9c24484690c0223c2011c01502b6036405182c5002a00040128485011a14d40118bf9077e02540ab402385d2008a046c08d058a2fe41df800108fa04fc31d8753071a055e07f814f976a10842ca80450ebe0162046c2e90119036600a80b582b6028c481854b149d028e0128a0e802b00040128485110a028c06c80b500d6053c00a80c70412103420780eb828211f431d8753087203ac71b414f81b221044398469005503ae07a859b0b1502d605180b510f50366012885a81472214323876f0dce1224234887080d734c4012c0250002057407580a3000e01ac06c814f11820bb44d840d9814601ac0e982d303ea15643cf800705f619dc14581e10cd21eac21a844100220e9c06c8b72829f03ac000832b029d05460ab888480d70bec0cf806a81d7054400080250ce605840ae881f05da03aa0a8c00302a205740ac854701a61224000816102b2151c33b8003004a05743908dfd10f2207c419847107420644140882d1a96302a0acc14f000605460b0884681d706e41d040b5910a1114441406b83a60b4c70e8e9d0abd0096075806b004a0002035c0eb000219cc16a86550ab6155410d80eb02c219cc16a883f103e20cc43882f105da358c05a83a10d7e09fc03586d5105a15bc0fe40eb817e0544026818311820bc40758fc482a305840a8814f0a8e21e20a7c15d029e05840abc81f0c02220a0a8c15d02c20a0a0a7c1611109052e2cd82ca828f0c7c216838b06d610e20a2c467107e0514442802b0ac505160a2804d107e0004012885905ce3a9437486f10da61b9c2468871077e1aec01f883303a207fa0a2c871009a158c23382c5110e1ce441f404983ca0ea402483d30861048e051856105be3842090c3d30ce1047642d84071111041e08388e5169e284a083c54b0972241a080c1cb115d037e06f8a0481ff291c1e28a2481df0f144c940eb816a271206fc3c513f9037623682e91c05020e31d8305016e032c04181530a92157412680050de502de04d80b6817f08b40a840bb85ce170a04ec2a9194102462a68a0e811b0b9c459408985c23dac2aa83a480ff0634457406180c209d43d3406184ea0d3a024cac71c6d011e10f85ca807f069c41f402985e620fa011c2e511b1008617482c70f0500563468378800f18ec18280cb05ae028c0038e9d0a31001e16b81d30146025405b81f50f3e03740054003890a08b40a88007000600040fb82d703a60be403080a31d3a0902004c2eb0d21000e0008585000e12140b3822d02a2001c0018009002a207c443805110f1005611681510006002444380070006207c17a82ed1b761cbc1d0400985f20232001c001045a054401f8485000e16140b38023001214dc03f81fb002a04b42188d111b0a37940108c8701aa036c070848300060c9c65d40219b0a06dc77d835f1dbe374a00ac22d02a200fc24280070b0a059c011807f05f21c7c00a80d515fe076c06d8afb0976) (ReplayFast.packedGroup 6 0x164164814d154e3eb40b3806b0dd234bc0188dfd0532013205dcf61039d02d622b800081670594058c161008d02be1cb8e6b0eea01e2055c55b0c8102a6298812f0a6d029e16482128007000c508409381261aac19d831c814b36446cf83971959024e355809306c60d5463b409398da0d746d9408b857a1b2203ec1d50126022c1c787ae807f2164441803f10f10126024816310d500fe2ff80a3007e0004030851500f900fe051803f074202940538163103d029e2e68d811bfa0464374853e814b058c441403f8146058c441881f05d236046fe86c10dd21de47a88887007e1354442403f860207ac39b82c310660324138803e8147057c050c15b008d0276000807c809719ec025409987be11e422986750bbe047c7c3841b0a120acc1f98f9f06d500ee724803a812f080c475409590663cf4435408d85ae0b041d783b501360a9c588404d809a358c028403386c60232000c0010065023600087a88113000432c407f80020f2203ec00114a901e600083ce80df00041e6406b8002292a030c00111fd01660008a0a80a30004521404d80022682024c0011465011e000887e808700044f840318002295a015c001144100a600089cd02c6211a012c5f10049009e0458044804713941354021885e0f5c1e5400988ae002200ec4e916b500561918716801702a40058dd906c636fa005c3671cc1002633d8472800704144c84001800600544238023002a1064010801d004600a4004846b05de00c4013830301f600ac0638b490216011c00a879d0002002c2448407023a1c8c42e8e0108b60f7c21184b11c1900c600a88230d22205a015c01510fa1a4442b400988d600544298009109500a60158001002a009c1d0821f01f600a40188303018e2d2408585cb04be030c42d4029802a21e2011c7db0043008c01580270046007423580210502147410340218042053400a815080470074151802280430084014802b82ba00c2014c02b0002008416a856b004e048c00e846b002a064402186dd0e4212344198879105a21c41e2802910cd010e17a863905fa1dcc650865b056e0af40ed85c5033e02f401b8cf8805700840ae801d0042351c0158031802a207a015c015169e220a010c02b004e005401082ab10f100ae00080270246007423580150056008406381911a96008c1628177159e1bc4373848d106620b4438816d076e331c66c862b199d00ae00a80230972220a011c01510b1008600a8d30803b002c443801582b6008400e80150006257200ec00b003a0284013809508c6000c1f586bd014a00c402c81931e9900860118015000600844604023800605844d9801580460054005801d02b600ac23581770de21b9c02183ff0206122a021c015005605dc37886e702b6008c22788f88057002c0ad890500470054162846d03de0524005801d002a0b147d686e908da008c17480271c0602bc04b82fd033a016404e854e80470054162846d09ee042c0f7854b00160074015806113f2108c0118edf1e2500ae005801d0142009c2368015058a0ba470180af012e3eb437886e70a960c24242868b00c2008c348848d01fe022411781a100b100560b0801480532ed45c580f502950056021802900560b34506846b0016007424487231c0238342cd804908c60052024c04300a2056c470403185ba3842014c15b0052283c005801d014208bc07a88e1008611ac77c8148805300c4005801d004e00a450780a1012a0b84053856b045e16c473e80590aaa03cc67c8017140e108c09383471e2500a6005801d004e12143458029141d00c60218ed70062056c4648b4f0092276a018c15b008600c44708049801600742908a0f014216c409a80de8063010c005801d004e121434581070053067c044402780d6009c026804900de05dc01886e90ee600a2037c991004e05740248027009a00c4179877b0d4205dc42c406b82ba009a030c00b14a1012600588870063056c013c031004e207a018c0bf004e2304018846b004e002c024816111c101261628101159d00c6013800b1209009e0188027107d00c60138031030611b4000800b02c20124030802300d605e437886e7091a03bc4cb406b82c22642030c1610306002c4c782c507fa2b3a024c1830a962642018c0270016269a013c031004e02fc4e280490062002c16681bf004e058405d8a048063002c0188886809307a40188027017e01244e28a470002028411780f505e211b416285171c0602bc09d808d091901260138161000201240308023020a037c35c8f7680c30584501404982c2044c0828aca8063058405f800b00622754178846d00160b1426f8e02804702841e9802280870584018c00b142100ae235869c804b049c20b400b8006002c16c800b138a11a4012802b0f26274a015c00b108e0004015800b138a11a4012812312ba0b1c0ad88c105d22a9c27b81ef17f2272408583a1078a11f42f8877d137100960058025136500ae005804d017e23040058183005602fc018846d05ce1a444e94031806200ac05f800b0306257439989c48063000405f800b030627146b18dfd0e4212341df86ba8057002c01280bf136500561348a068017000400a800b009200ac02180c70412042c018806100d621e422780e70e461c941d08e01082201f408d8d41026e026407c406b8002002c21183df01d5))) (q (q (ReplayFast.packedGroup 6 0x3742018c071006104ce37e8030818b031401840a5814a00c205fc0bf006102a6054803080b30164018412790c600c2092c1ed006101460288030809b01340184123842a00c2010c021006100260048030823f0974018411d8cd600c208dc6170061046615d8030822b12b4018411386d200c2085c377006104266bc8030820f3b8401841058baa00c2081c41f00610406215803081ff10a401840fd884a00c207dc453006103e623d803081eb0f5c01840f387a200c2077c675006103ae253803081cf129401840df893a00c206ec49900610366249803081af115401840af815e035a069c48f006100b63108ea3005903361d884fb0135032e01884530c8903260b18030818f128c01840bb8ee200c203ec53700fa14ba053c0db04c9026e053809a816f023405b407187a211541bd84a701b61104717402d805a06c4038407d8176031c2958edf038a070c03e40b7816e36f203ecd8b1b2a01f462e40c781c200c4250852b1dbe1294062c7450e8601f46e940c3894200c2060cdb918fa01f46e540bb89ca14ac01880c1009202ec1ca80c5039a030a062c031072a0efc06180db00d502ee062852b018201241df80cb0192031c06d80ba818f036c06340c989ca061a063c031018e0322065c52b006203140e284a30119031629584bb09ce0312064c0cb0061030627284e70a5612ec06083bf00620ea406d80c9003a01840668edf0119033606d84a31dbe31d2064c031077e0ea406d80c918e2032e2518c6a819300c41df83a901b60314063c087011a128c6d840c5818a00c2060c4e5077e00c41d484e70a5612ec06d80c1018b0da41a440c3812632342518c8481830304030808718dd03066da809318f102fe217837e814b19ec61a408d811a01840438c70811b31ec0498db680d70294046806a8123258c0488048817b0b1c41940bb9b8637740498c86816f320403e8dce8163135c01a895480df13ec1d8806e815f000c3d1406f80de026a04cc0530766029c04c40a980a20cb2037ce9f00dd029e74f807e81430b3c419409f82a6183a038c35300e101fe1a9807e80f30d4c03c406f86a601ba04ec3530661026e1a9833e81330d4c19e402b86ca00aa049c3630055022e1b0802a810f0d74015408386b600aa03ec3590055019e1ab802a80c30d54015404b86ce00aa012c47d004900ce1b080ae803b00bc019401b88ba018200cc5050039004e05a8e9680033bf400040118036027a002c031084e0262001c00301c2000400183d70056058c00280130032129438f8eeb0696350c00d8011021200da009c00100061284000847900060f5c16f804b07be27ec0418edf0056104c29c8c54800b000400180b505be04cc00080030926019c2df80190002000c1ea8163016a18e41fa807d0a92155c00284510722004c042c01f021101f605a800100060b7c03e40838002000c1ea80b505be18e42ae84ef1c5207c4248808a80cf000c00080b505be019c03ec4a51c51019e033864b0ed5019e325858f089a02c438f828d03320a4a00cc0010942000e050800102c60594001841f007d000e35d801900ce000424a800301b602d416f863907be022c04181f4803300640004067800202d42538479003305940334003800200640018165096a019e0508092806f16746834003816a0064050800b027200dc0e1800280c316a43b140378152002a001c0010032000c05a800b027202840b182df00ce00dc26484c30a5e1e347c9809b04c100de005807d07e616a401b80750a060184015407d87c2345403a80ba80cf02d45e885bf02ea1a9c2ab83f30176165c05b400380ce03d405a8019001604e4000815f06ee1aec05082df0c7211e415d836907be020c7a486170cfe166c2df85a90116140c67b8501187e01d40f881f5014e0d140b580d10b4e015c2678f9f02860b8c01482010006264450281c111c1019e03386bb016a000416f863908f20da41ef80830b7e022c07481f480cf000400c815f0142058c16f8a27045604b4033856d06fe16fc110807d034a027200cc0b500020b7c31c801901c6128c2478e290ca61524042800507d1006600c80c50182000435d80a1016a10a476f8065027214bc2618391091e169c05a800105be18e41f480bc8033000420f8429088602d400082df0032169c0af8639019a021c251848f017d006605a80650272000421480a10a5e130c35d82df0c7200641c880d10946123c74e80bf87d2194a05ec4a30ca502de03a81ce8163059400040a785be072403a855715c502867ad80008017002c1c3802a813b00ac29b800a8127058c01f408d87322afa041c3690c960aea03ec17502fe14dc768806480d702946548395195501961c080930055018e62a802a80c3365c6ce835d18bd00ae194802a80b310ac1fc4051886e34d2026c47909d5011e23c80308087018c64940078c7602dc18280070106032c0a98e390af20834442800701060c1405b863b0196054c71c8579041a074c16b807d00860674018816510e2019410488590742029c40f40438b4e0232018c0b1008e01640ad8031009a1ba2018c09d0062127c021404d8062010c0308dfd00a23a22018c0a10162027402680010d1200c4030404d809a02c402c404d813a0b240508061009a042c27b805188ea0142026c0a100c2027400082c906122a9c0b4806a8063) (ReplayFast.packedGroup 6 0x365538878800b002406480b310b20004442800b009204f4002800f110e0f6c23b84d503460032007c0c90166216400088850202002c02380050d02221a005c0c90146207a004c0090166032442c40098016152406b80c9014600dc031881f01fe002444282c9002204740908887105a2bb400781110741004606488850146207c059803f0226166c2e384d48013002c01b806301fe006c055812f0012036c32586c6801700dc07f800a801b0324438400b80c600dc13280db001604bc083817d01ae37dc06481331c6e186c73380750b5a1634074801102363e4a004c00900c6014405180210012018c00c80631bba002603180130046005c1bd80630026377c6de8c051806002407e807700e601ec05180db01ba034c0958cb7003e03c4006839b08a20e4c7c68de28027036c004801d002e03f41bd807301460354095802501ca014c1d980891b8a32f401a83970102004c00a807e8013035400e8009002e0dec03b807300f6018c06d810d0056377c6de8ce1196e00341c9839b1bc600b437f80b0805b018c6ef8d830d362dbc0fc84ed015e174a006c081006a135c0318d83013a1be437f86b10d3600340f18b6f03ba378c7ba81f88057015401283b30112371465e8035072e020404c801300fe043c00ac4b3002900966728c910066337a00ec01706e20dec0318dcf1b6e3754019801c804703546704021824e046464b4019802e00846e180190152002406d80d5014600c465d808f072e23a2010c01906fa005a00ec0db1965006600b836d06e6036c00c8f03009a3c9a00ccda7195e36840198d92802f005c00c805d00c6030200bc03d0202018c09a8016803300f40618019003a00ac0258dbc803b32040458c7080330074640808d003a0064644401d803a00846ef401d803a008600c80b6803b024c07340098012018c68740098012342a00cc1191d6d004e029802e8013002401183930076340c0188c49003a14b4009836f1a1a013c01680191a01007601d8009004600c4624801d1a2e035c1df80251a32349c0108df2804b0024011803b0062312401c80251e4e343201dc009077e024c0418c8f189100960278025004500260048d1300663252017c3b30135002606d83bf018e344c6248009005e0e4c74a877500f1008e0048023007a036c64a803b06e600cc689403b8012036c64a80d5198a05cc686402380120efc01180c7191e020a011c37106f634346898089198a00cc0678c9480133124049802f003a345c009810101fa008c1b780091a1a06bc036806f1a4e3462011c3bf1e4e0192004c36f1a1a1e3c68c80090045004e6818c49005e024c1df800b070a36946738d01035a138c0d88c9501a2331407b86a51c4e004a01cc04701fa049200bc06100e1003e01b800f002e02ea012c3930199003e0318037002e003c06c837c801f06bc00780e10079003e007806301b63a3c1c58523035e1c2a00bc511006e005c13281af007202ac0a3831f071a111c07981af1e4e04c407e800b008200ec03b8024808303cc06b80670f6a02cc34240398a060c7c132838b0a4633a200bc037007200dc00b80db01e6002a00bc03706de140c64780f301ae06bc02080171bee150429e80690dea02e4197404189ce1394099403981fa3c9a01bc0d90079009e03180f901de048a010c1010239004e4aa8039005e313a007c4e5014d0026007800900063c540e184ff020a399c0098292801f009c03184ff001201f401080fd021634ac02084ff001201f4031802101fa028c0858003001e33f4071400f81fa032400780371dee36647638f11025101060018f1517a100860018f1517a20324010402780c6000c78a80db00d5008627f800900fa03fc010802700f63072013c0630146042c0018037045604b401380eb01c5009e00480b50c72150c068805f02aa34ac08683e308a2064408a402180063c54031806b001f010404280ac8013003c0048f150149003e0648009004e003c0518096801f002478a8027020200f4010852d0146010c30d80df1022003c03b80db00b20fcc22380ed008a160a007c629020200f4296806318c63344321800e80870404031805b1b55009e080803d004202cc004856f004e032404a804308ee021a021ca5b017a15cc32440278ade024450780c90142045c42f400989fe00240118101007a14b407d8027008601dc76d80cb0641010e080803d00c6009c05f80fb020200f4296806307e630ec0338f26804f040401e84ff0a4e111c1ef83e307c2005c0eb80270086015c034844700c60f8c01380be8087018c0718043017d009e06d80d5004d011604f804481d702b46cc8e5e81cf31c40258dc4818f343c0458d12810704dc6864067808e03f4075403b81ae142401d4061818e019c063808300c2022c6ea4067823e019c6ef4083823e36dc0418dc481c3040429b406b80d60122033c0671b9d036608181010166032401f4087817a2b3a02dc623021100f676f8063010e01c428281c500b614cc01e8c1480b7016c78f40c5817a0c3a031c0c3018a03d476f80e100c5031607080f50186039c06c8139018a3b7c7a440c581ea3a8406241399d6e031209bcd0b00c2343a09ac50500f9030608c834a810f03040438c6b00c231d2043c0c1010e024c6d8407180e236e46d880831b7d01c60388dcb00ce3762038c0610116)) (q (ReplayFast.packedGroup 2 0x221426a84d10dd21bac0148dfd0fa6001c0de883e8007000406480b3007e221c01b80fd008e216400582e900c604641ef86850b12000c37480c48003002c06480b310b20ba408080010052009c4438005008e0f047524005819202cc42c800100520b14006800a8003032405988590016000444282c9000a) (ReplayFast.packedGroup 0 0xb001202cc064803700c621640248001110600fc07e80030216))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28185 : (runProg 6 (evenMask 217) (s28185,get4 s28185 0) p28185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h46 h56 h64 h72 h76 h80 h83 h88 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s28185 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4692,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1170 u19 19),Z5724,(R Z1170 u19 19),(R Z1170 u19 19)⟩,⟨Z2203,Z6624,Z2203,Z2203⟩,Z3054⟩,⟨⟨(R u1 Z195 1),(R Z5186 u14 14),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1446,(R Z6004 u44 44),Z1446,Z1446⟩,⟨(R u109 Z2424 109),(R Z6862 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3309⟩,⟨⟨Z502,(R (R Z5307 u56 56) u120 120),Z502,Z502⟩,⟨(R u93 Z1592 93),(R Z6196 u98 98),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2603 113),(R Z7319 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3642⟩,⟨⟨Z927,(R (R Z5505 u56 56) u120 120),Z927,Z927⟩,⟨(R Z1867 u98 98),(R Z6486 u88 88),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7654 u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z4124 u14 14)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5070 u14 14),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1281 93),(R (R Z5779 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2270 106),Z6658,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3092⟩,⟨⟨(R u72 Z288 72),Z5219,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u29 Z1476 29),Z6036,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u80 Z2479 80),(R Z6952 u44 44),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3339⟩,⟨⟨Z555,(R Z5355 u103 103),Z555,Z555⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6264,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2654 u56 56),(R Z7504 u88 88),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3758⟩,⟨⟨(R u83 Z981 83),(R (R Z5577 u56 56) u120 120),(R u83 Z981 83),(R u83 Z981 83)⟩,⟨Z1960,(R Z6520 u28 28),Z1960,Z1960⟩,⟨(R Z2970 u42 42),(R (R Z7711 u28 28) u64 64),(R Z2970 u42 42),(R Z2970 u42 42)⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5112 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1344,(R Z5827 u103 103),Z1344,Z1344⟩,⟨(R u109 Z2319 109),Z6696,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3158⟩,⟨⟨(R u72 Z329 72),(R (R Z5243 u56 56) u120 120),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1499 93),(R Z6076 u44 44),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2509 113),(R Z7030 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3465⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5392 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1789,(R Z6362 u98 98),Z1789,Z1789⟩,⟨(R u113 Z2714 113),(R Z7527 u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3816⟩,⟨⟨(R u83 Z1023 83),Z5623,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z2031,(R Z6554 u98 98),Z2031,Z2031⟩,⟨(R u106 Z2992 106),(R (R Z7749 u44 44) u98 98),(R u106 Z2992 106),(R u106 Z2992 106)⟩,Z4364⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R Z5148 u14 14),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R Z1383 u28 28),Z5958,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2363 109),(R Z6833 u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3245⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z5264 u56 56) u120 120),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1536 93),(R Z6132 u98 98),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2531 49),(R Z7151 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3566⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5458,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1830,(R Z6400 u64 64),Z1830,Z1830⟩,⟨Z2780,Z7543,Z2780,Z2780⟩,Z3864⟩,⟨⟨Z1108,(R (R Z5676 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6586,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3032,Z7810,Z3032,Z3032⟩,(R (R Z4540 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4712 u56 56) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u83 Z1193 83),Z5741,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2223,(R Z6632 u44 44),Z2223,Z2223⟩,Z3079⟩,⟨⟨(R u65 Z239 65),(R Z5191 u14 14),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1454,Z6012,Z1454,Z1454⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R Z6873 u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,(R Z3314 u120 120)⟩,⟨⟨(R Z506 u76 76),Z5312,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1606,Z6210,Z1606,Z1606⟩,⟨(R u113 Z2613 113),(R Z7351 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3649⟩,⟨⟨(R Z931 u81 81),Z5527,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u45 Z1873 45),(R (R Z6496 u28 28) u98 98),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2893,(R Z7680 u88 88),Z2893,Z2893⟩,(R (R (R Z4175 u14 14) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5079 u14 14),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1293 93),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2279 106),Z6666,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3096⟩,⟨⟨Z292,(R Z5227 u103 103),Z292,Z292⟩,⟨(R u93 Z1486 93),Z6048,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),(R (R Z6982 u28 28) u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3357⟩,⟨⟨(R Z559 u76 76),(R Z5374 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6272,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2669,(R (R Z7511 u64 64) u88 88),Z2669,Z2669⟩,Z3763⟩,⟨⟨(R u83 (R Z985 u81 81) 83),Z5586,(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨(R Z1973 u98 98),(R (R Z6530 u28 28) u64 64),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u106 Z2978 106),(R Z7725 u28 28),(R u106 Z2978 106),(R u106 Z2978 106)⟩,Z4273⟩⟩,⟨⟨⟨Z88,(R Z5125 u14 14),Z88,Z88⟩,⟨Z1348,(R (R (R Z5834 u56 56) u103 103) u120 120),Z1348,Z1348⟩,⟨(R u109 Z2323 109),(R Z6778 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z340,Z5247,Z340,Z340⟩,⟨(R u29 Z1504 29),Z6084,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2515 113),(R Z7085 u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3495⟩,⟨⟨(R u80 Z709 80),Z5403,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R Z1812 u103 103),Z6370,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2734,Z7531,Z2734,Z2734⟩,Z3824⟩,⟨⟨Z1030,(R (R Z5639 u56 56) u120 120),Z1030,Z1030⟩,⟨(R Z2052 u8 8),(R Z6562 u98 98),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3005,(R (R Z7762 u64 64) u98 98),Z3005,Z3005⟩,Z4428⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R Z5154 u14 14),(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u83 Z1395 83),Z5974,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u45 Z2384 45),(R Z6840 u98 98),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3260⟩,⟨⟨(R u65 Z434 65),(R Z5277 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1556 29),Z6140,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2552 113),(R Z7205 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5465 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1849,(R (R Z6456 u88 88) u98 98),Z1849,Z1849⟩,⟨(R Z2784 u120 120),(R Z7548 u44 44),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3874⟩,⟨⟨Z1128,Z5693,Z1128,Z1128⟩,⟨(R u106 Z2165 106),(R Z6598 u64 64),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3037,(R (R Z7826 u44 44) u64 64),Z3037,Z3037⟩,Z4565⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5057 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1206,(R (R Z5749 u56 56) u120 120),Z1206,Z1206⟩,⟨Z2235,(R Z6640 u44 44),Z2235,Z2235⟩,Z3084⟩,⟨⟨(R u72 Z275 72),(R Z5200 u103 103),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1464 u76 76),Z6020,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨Z2469,(R Z6900 u64 64),Z2469,Z2469⟩,Z3318⟩,⟨⟨(R u12 Z518 12),(R Z5319 u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6238,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 (R u83 Z2617 83) 113),(R (R Z7382 u44 44) u64 64),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,Z3689⟩,⟨⟨(R u83 Z967 83),(R (R Z5538 u56 56) u120 120),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R Z1920 u103 103),(R Z6504 u28 28),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2928 113),(R (R Z7692 u28 28) u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4212⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5093 u14 14),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1328 u28 28),(R (R Z5803 u56 56) u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2293 u76 76),Z6674,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3101⟩,⟨⟨Z315,Z5232,Z315,Z315⟩,⟨(R u93 Z1490 93),(R Z6060 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2496 49),(R (R Z6994 u44 44) u98 98),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3375⟩,⟨⟨(R Z563 u76 76),Z5379,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1735,Z6284,Z1735,Z1735⟩,⟨(R Z2676 u120 120),(R (R Z7515 u28 28) u44 44),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3793⟩,⟨⟨Z1001,(R (R Z5594 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1983,(R Z6538 u98 98),Z1983,Z1983⟩,⟨(R u106 Z2984 106),(R (R Z7734 u44 44) u98 98),(R u106 Z2984 106),(R u106 Z2984 106)⟩,(R Z4284 u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5134 u14 14) u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1354,(R (R Z5859 u56 56) u120 120),Z1354,Z1354⟩,⟨(R u109 Z2328 109),(R (R Z6818 u28 28) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3206⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5252,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1527 93),Z6092,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2522,Z7089,Z2522,Z2522⟩,Z3531⟩,⟨⟨(R Z747 u16 16),(R (R Z5412 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1817 u103 103),Z6380,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2756 u56 56),Z7535,(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3847⟩,⟨⟨(R u29 Z1044 29),Z5646,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2067,Z6570,Z2067,Z2067⟩,⟨Z3018,(R Z7776 u44 44),Z3018,Z3018⟩,Z4460⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R (R Z5168 u14 14) u56 56) u103 103) u120 120),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u83 Z1403 83),(R Z5988 u28 28),(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u45 Z2395 45),(R (R Z6847 u64 64) u98 98),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3293⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5288 u56 56) u103 103) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1567 29),Z6152,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2574 u98 98),(R (R Z7241 u28 28) u44 44),(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3618⟩,⟨⟨Z906,(R (R Z5477 u56 56) u120 120),Z906,Z906⟩,⟨Z1853,(R Z6464 u88 88),Z1853,Z1853⟩,⟨Z2807,(R Z7556 u64 64),Z2807,Z2807⟩,Z3879⟩,⟨⟨(R Z1143 u88 88),(R (R Z5698 u56 56) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u106 Z2178 106),Z6606,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3044,Z7846,Z3044,Z3044⟩,Z4580⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5065 u14 14) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5753 u103 103),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2239,(R (R Z6650 u44 44) u64 64),Z2239,Z2239⟩,Z3088⟩,⟨⟨(R u72 Z284 72),Z5210,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u29 Z1471 29),(R Z6028 u64 64),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u80 Z2474 80),(R Z6948 u28 28),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3327⟩,⟨⟨Z531,(R (R Z5336 u56 56) u120 120),Z531,Z531⟩,⟨(R u80 Z1651 80),(R Z6254 u98 98),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2650 u56 56),(R Z7394 u64 64),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3733⟩,⟨⟨(R u83 Z971 83),(R Z5565 u103 103),(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1940,(R Z6512 u28 28),Z1940,Z1940⟩,⟨Z2942,(R Z7699 u28 28),Z2942,Z2942⟩,(R Z4224 u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5106 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1336,(R (R Z5813 u56 56) u120 120),Z1336,Z1336⟩,⟨(R u109 Z2315 109),Z6682,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z323 u8 8),Z5238,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1494 93),Z6068,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2505 49),(R Z7017 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3434⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z5386 u56 56) u120 120),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z1770,(R Z6354 u88 88),Z1770,Z1770⟩,⟨(R Z2680 u120 120),(R Z7522 u98 98),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3800⟩,⟨⟨(R (R Z1010 u19 19) u28 28),(R (R Z5613 u56 56) u120 120),(R (R Z1010 u19 19) u28 28),(R (R Z1010 u19 19) u28 28)⟩,⟨Z1996,(R Z6546 u98 98),Z1996,Z1996⟩,⟨(R u106 Z2988 106),(R (R Z7741 u44 44) u98 98),(R u106 Z2988 106),(R u106 Z2988 106)⟩,Z4332⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5144 u14 14) u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1358,(R (R Z5869 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u109 Z2359 109),(R (R Z6828 u64 64) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3211⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z5256,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1532 93),Z6116,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2526 49),(R Z7094 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3547⟩,⟨⟨Z776,Z5429,Z776,Z776⟩,⟨Z1822,Z6388,Z1822,Z1822⟩,⟨Z2770,(R Z7539 u44 44),Z2770,Z2770⟩,Z3855⟩,⟨⟨(R u93 Z1082 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6578,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3028,(R Z7797 u44 44),Z3028,Z3028⟩,(R (R Z4500 u56 56) u120 120)⟩⟩,⟨⟨⟨Z183,(R (R (R Z5179 u14 14) u56 56) u120 120),Z183,Z183⟩,⟨Z1440,Z5996,Z1440,Z1440⟩,⟨(R u109 Z2409 109),Z6851,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3300⟩,⟨⟨(R u12 Z473 12),(R (R Z5299 u56 56) u120 120),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1581 93),Z6162,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2578 49),(R Z7310 u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3635⟩,⟨⟨Z922,Z5497,Z922,Z922⟩,⟨Z1863,(R Z6474 u88 88),Z1863,Z1863⟩,⟨Z2828,(R (R Z7638 u28 28) u88 88),Z2828,Z2828⟩,Z3885⟩,⟨⟨(R Z1147 u88 88),(R (R Z5704 u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u106 (R Z2186 u98 98) 106),Z6614,(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,Z3049,(R Z4628 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4695 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1172,(R Z5726 u103 103),Z1172,Z1172⟩,⟨Z2209,(R Z6626 u64 64),Z2209,Z2209⟩,(R (R (R Z3075 u28 28) u44 44) u64 64)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5187 u14 14) u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1448,Z6006,Z1448,Z1448⟩,⟨(R Z2433 u103 103),(R Z6863 u44 44),(R Z2433 u103 103),(R Z2433 u103 103)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u106 Z503 106),(R (R Z5308 u56 56) u120 120),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1593 93),Z6202,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2604 113),(R (R Z7342 u64 64) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3644⟩,⟨⟨Z928,Z5508,Z928,Z928⟩,⟨(R Z1868 u98 98),(R (R Z6490 u64 64) u88 88),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7666 u64 64) u88 88),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R Z4132 u14 14)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5071 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1286 93),(R (R Z5783 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2271 106),Z6660,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3093⟩,⟨⟨(R u72 Z289 72),Z5220,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 Z1477 29),Z6038,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2480 80),Z6953,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3351⟩,⟨⟨Z556,Z5358,Z556,Z556⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6266 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2662,(R (R Z7505 u44 44) u88 88),Z2662,Z2662⟩,Z3759⟩,⟨⟨(R u83 Z982 83),Z5580,(R u83 Z982 83),(R u83 Z982 83)⟩,⟨Z1966,(R Z6524 u28 28),Z1966,Z1966⟩,⟨Z2973,(R (R Z7716 u28 28) u44 44),Z2973,Z2973⟩,Z4256⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5113 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1345,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1345,Z1345⟩,⟨(R u109 Z2320 109),(R Z6700 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u72 Z331 72),Z5244,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1500,Z6078,Z1500,Z1500⟩,⟨(R u113 Z2511 113),Z7054,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3488⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5393 u56 56) u103 103) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1791,(R Z6364 u98 98),Z1791,Z1791⟩,⟨(R u113 Z2719 113),(R Z7528 u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3818⟩,⟨⟨(R u83 Z1024 83),Z5624,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z2032,(R Z6556 u98 98),Z2032,Z2032⟩,⟨Z2994,(R (R (R Z7753 u44 44) u64 64) u98 98),Z2994,Z2994⟩,Z4372⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5149 u14 14) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u83 Z1388 83),Z5962,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u109 Z2364 109),(R Z6834 u28 28),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3254⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5265,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1553,Z6134,Z1553,Z1553⟩,⟨(R u49 Z2532 49),(R (R Z7157 u44 44) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3572⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5460 u56 56) u120 120),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1831,(R (R Z6450 u28 28) u88 88),Z1831,Z1831⟩,⟨(R Z2781 u120 120),Z7544,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3866⟩,⟨⟨Z1111,Z5679,Z1111,Z1111⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6588,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3033,(R Z7811 u64 64),Z3033,Z3033⟩,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4716 u56 56) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1198 u88 88),(R (R Z5743 u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2224,(R Z6634 u44 44),Z2224,Z2224⟩,Z3080⟩,⟨⟨Z244,Z5193,Z244,Z244⟩,⟨Z1457,Z6014,Z1457,Z1457⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6876,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,(R Z3315 u120 120)⟩,⟨⟨Z512,Z5313,Z512,Z512⟩,⟨(R (R Z1627 u16 16) u28 28),Z6214,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 (R u83 Z2614 83) 113),(R (R Z7361 u64 64) u98 98),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,Z3651⟩,⟨⟨(R Z932 u81 81),(R (R Z5528 u56 56) u120 120),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u109 Z1905 109),(R Z6498 u28 28),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2895 49),(R (R Z7689 u28 28) u98 98),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R (R Z4176 u14 14) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5083 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1304 u81 81),(R Z5793 u103 103),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u106 Z2280 106),Z6668,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3097⟩,⟨⟨Z293,Z5229,Z293,Z293⟩,⟨(R u93 Z1487 93),(R Z6054 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2493 49),(R Z6984 u28 28),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3359⟩,⟨⟨(R Z560 u76 76),Z5376,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6274,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2670,(R (R Z7512 u28 28) u98 98),Z2670,Z2670⟩,Z3764⟩,⟨⟨(R u83 (R Z986 u81 81) 83),Z5588,(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨Z1974,(R (R Z6532 u28 28) u64 64),Z1974,Z1974⟩,⟨Z2979,(R (R Z7726 u28 28) u64 64),Z2979,Z2979⟩,Z4276⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5127 u14 14),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1349,(R (R Z5853 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u109 Z2324 109),(R Z6795 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3195⟩,⟨⟨Z343,Z5248,Z343,Z343⟩,⟨(R u29 Z1505 29),Z6086,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2516 113),Z7086,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3496⟩,⟨⟨Z722,(R (R Z5408 u56 56) u120 120),Z722,Z722⟩,⟨(R Z1813 u103 103),Z6372,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2742,(R Z7532 u44 44),Z2742,Z2742⟩,Z3825⟩,⟨⟨Z1031,Z5642,Z1031,Z1031⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6564 u98 98),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3006,(R Z7769 u44 44),Z3006,Z3006⟩,Z4432⟩⟩,⟨⟨⟨Z141,(R (R (R Z5161 u14 14) u56 56) u120 120),Z141,Z141⟩,⟨Z1396,Z5976,Z1396,Z1396⟩,⟨(R u45 Z2385 45),(R (R Z6841 u44 44) u98 98),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3261⟩,⟨⟨(R u65 Z440 65),(R (R Z5281 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1557 29),(R Z6142 u44 44),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2553 113),Z7206,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3615⟩,⟨⟨Z883,(R (R Z5469 u56 56) u120 120),Z883,Z883⟩,⟨Z1850,(R Z6458 u88 88),Z1850,Z1850⟩,⟨Z2785,(R (R Z7551 u44 44) u64 64),Z2785,Z2785⟩,Z3875⟩,⟨⟨Z1139,(R (R Z5694 u56 56) u120 120),Z1139,Z1139⟩,⟨(R u106 Z2166 106),(R Z6600 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3038,(R (R Z7832 u44 44) u64 64),Z3038,Z3038⟩,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5059 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1212,Z5750,Z1212,Z1212⟩,⟨Z2236,(R Z6644 u44 44),Z2236,Z2236⟩,Z3085⟩,⟨⟨(R u72 Z276 72),(R (R Z5204 u56 56) u120 120),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1465 u76 76),Z6022,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u80 Z2470 80),Z6918,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3319⟩,⟨⟨(R u12 Z519 12),Z5321,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z6246 u88 88),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2628,(R Z7387 u64 64),Z2628,Z2628⟩,Z3690⟩,⟨⟨(R u83 Z968 83),(R (R Z5547 u56 56) u120 120),(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1924,(R (R Z6506 u28 28) u44 44),Z1924,Z1924⟩,⟨(R u113 Z2933 113),(R (R (R Z7696 u28 28) u64 64) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4216⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5098 u14 14) u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1330 u28 28),(R (R Z5807 u56 56) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R u45 Z2312 45) u46 46),Z6676,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3102⟩,⟨⟨Z318,Z5233,Z318,Z318⟩,⟨(R u93 Z1491 93),(R Z6062 u98 98),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2498 49),(R Z7008 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3382⟩,⟨⟨Z564,Z5381,Z564,Z564⟩,⟨(R Z1736 u42 42),Z6288,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2677 u120 120),(R Z7516 u28 28),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3794⟩,⟨⟨Z1002,(R (R Z5604 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1984,(R Z6540 u98 98),Z1984,Z1984⟩,⟨Z2985,(R Z7735 u98 98),Z2985,Z2985⟩,(R (R Z4297 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5136 u14 14),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1355,(R (R Z5863 u56 56) u120 120),Z1355,Z1355⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z6819 u88 88) u98 98),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3207⟩,⟨⟨(R u72 Z383 72),Z5253,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1528 93),Z6094,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2523 49),Z7091,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3536⟩,⟨⟨(R Z748 u16 16),Z5422,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1818,Z6382,Z1818,Z1818⟩,⟨(R Z2757 u56 56),Z7536,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3848⟩,⟨⟨(R u93 Z1070 93),(R (R Z5648 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u72 Z2069 72),Z6572,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3023,(R (R Z7781 u44 44) u64 64),Z3023,Z3023⟩,Z4468⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z5169 u14 14) u103 103),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u83 Z1404 83),(R Z5990 u98 98),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u45 Z2396 45),Z6848,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3294⟩,⟨⟨Z455,(R Z5289 u103 103),Z455,Z455⟩,⟨(R u29 Z1568 29),Z6154,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2575,(R (R Z7277 u44 44) u64 64),Z2575,Z2575⟩,Z3619⟩,⟨⟨Z907,Z5480,Z907,Z907⟩,⟨Z1854,(R (R Z6466 u44 44) u88 88),Z1854,Z1854⟩,⟨(R Z2808 u56 56),Z7559,(R Z2808 u56 56),(R Z2808 u56 56)⟩,Z3880⟩,⟨⟨(R Z1144 u88 88),Z5701,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u106 (R Z2183 u98 98) 106),Z6608,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,Z3046,Z4588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5067 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5757 u56 56) u120 120),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2240,(R (R Z6652 u44 44) u64 64),Z2240,Z2240⟩,Z3089⟩,⟨⟨(R u72 Z285 72),(R Z5214 u103 103),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1472 29),Z6030,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u80 Z2476 80),(R Z6949 u98 98),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3328⟩,⟨⟨Z550,(R (R Z5348 u56 56) u120 120),Z550,Z550⟩,⟨(R Z1654 u88 88),(R Z6256 u98 98),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2651 u56 56),(R (R Z7501 u28 28) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3735⟩,⟨⟨(R u83 Z972 83),(R (R Z5573 u56 56) u120 120),(R u83 Z972 83),(R u83 Z972 83)⟩,⟨Z1943,(R Z6514 u28 28),Z1943,Z1943⟩,⟨Z2946,(R (R Z7704 u28 28) u64 64),Z2946,Z2946⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5109 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1337,Z5816,Z1337,Z1337⟩,⟨(R u109 Z2316 109),Z6684,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R Z324 u8 8),(R Z5239 u103 103),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u93 Z1495 93),Z6070,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2506 113),(R (R Z7021 u44 44) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3460⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z5387,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z1786,(R Z6356 u88 88),Z1786,Z1786⟩,⟨(R u49 Z2682 49),(R Z7523 u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3810⟩,⟨⟨(R u83 Z1017 83),Z5615,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1998,(R Z6548 u98 98),Z1998,Z1998⟩,⟨(R u106 Z2989 106),(R Z7742 u98 98),(R u106 Z2989 106),(R u106 Z2989 106)⟩,Z4333⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),(R Z5145 u14 14),(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1359,(R (R Z5871 u56 56) u120 120),Z1359,Z1359⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6830 u28 28),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5257,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1533 93),(R Z6122 u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2528 49),(R Z7124 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3550⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5434,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1824,Z6394,Z1824,Z1824⟩,⟨Z2777,Z7540,Z2777,Z2777⟩,Z3856⟩,⟨⟨(R u93 Z1083 93),Z5660,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2083,Z6580,Z2083,Z2083⟩,⟨Z3029,(R Z7798 u44 44),Z3029,Z3029⟩,Z4516⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5180 u14 14),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1441,Z5998,Z1441,Z1441⟩,⟨(R u109 Z2411 109),(R Z6855 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3302⟩,⟨⟨Z491,Z5301,Z491,Z491⟩,⟨(R u93 Z1583 93),(R Z6186 u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2587 49),Z7311,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3637⟩,⟨⟨Z923,Z5498,Z923,Z923⟩,⟨Z1864,(R Z6476 u88 88),Z1864,Z1864⟩,⟨Z2831,(R (R (R Z7642 u28 28) u64 64) u88 88),Z2831,Z2831⟩,Z3886⟩,⟨⟨Z1148,(R Z5709 u103 103),Z1148,Z1148⟩,⟨(R u106 (R Z2187 u98 98) 106),Z6616,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,Z3050,(R (R (R Z4636 u56 56) u103 103) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4696 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u83 Z1187 83),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z2219,(R Z6628 u64 64),Z2219,Z2219⟩,(R (R (R Z3077 u28 28) u44 44) u64 64)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5188 u14 14) u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1450,Z6008,Z1450,Z1450⟩,⟨Z2435,(R Z6864 u44 44),Z2435,Z2435⟩,(R Z3312 u120 120)⟩,⟨⟨(R u106 Z504 106),(R (R Z5309 u56 56) u120 120),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1594 93),Z6204,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 (R u83 Z2605 83) 113),(R Z7345 u28 28),(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,Z3645⟩,⟨⟨Z929,(R (R Z5517 u56 56) u120 120),Z929,Z929⟩,⟨Z1869,(R (R Z6492 u64 64) u88 88),Z1869,Z1869⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R (R Z7672 u44 44) u64 64) u88 88),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R Z4141 u14 14)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z5074 u14 14),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u93 Z1287 93),(R (R Z5784 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2273,Z6662,Z2273,Z2273⟩,Z3094⟩,⟨⟨Z290,Z5221,Z290,Z290⟩,⟨(R u93 Z1484 93),Z6040,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u80 Z2481 80),Z6955,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3352⟩,⟨⟨Z557,(R (R Z5369 u56 56) u120 120),Z557,Z557⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6268 u44 44),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2664,(R Z7506 u88 88),Z2664,Z2664⟩,Z3760⟩,⟨⟨(R u83 (R Z983 u81 81) 83),(R (R Z5581 u56 56) u120 120),(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨(R Z1971 u98 98),(R Z6526 u28 28),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u106 Z2975 106),(R (R (R Z7717 u28 28) u44 44) u64 64),(R u106 Z2975 106),(R u106 Z2975 106)⟩,Z4257⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5115 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1346,(R (R (R Z5832 u56 56) u103 103) u120 120),Z1346,Z1346⟩,⟨(R u109 Z2321 109),(R Z6708 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u72 Z332 72),Z5245,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1501 29),Z6080,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2512 113),(R Z7067 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3489⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5394 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1800,Z6366,Z1800,Z1800⟩,⟨(R u113 Z2720 113),(R Z7529 u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3821⟩,⟨⟨(R u83 Z1025 83),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z2035,(R Z6558 u98 98),Z2035,Z2035⟩,⟨Z2999,(R (R Z7758 u64 64) u98 98),Z2999,Z2999⟩,Z4400⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),(R Z5152 u14 14),(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u83 Z1391 83),Z5964,(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨(R u109 Z2365 109),(R (R Z6838 u28 28) u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3258⟩,⟨⟨Z406,Z5266,Z406,Z406⟩,⟨(R u29 Z1554 29),Z6136,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2549 113),(R Z7162 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3575⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5463,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1834,(R (R Z6452 u28 28) u88 88),Z1834,Z1834⟩,⟨(R Z2782 u120 120),(R Z7545 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3868⟩,⟨⟨Z1114,(R Z5682 u103 103),Z1114,Z1114⟩,⟨(R u109 Z2121 109),Z6590,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3034,(R (R Z7822 u44 44) u64 64),Z3034,Z3034⟩,Z4556⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4720 u56 56) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1202,(R (R Z5747 u56 56) u120 120),Z1202,Z1202⟩,⟨Z2225,(R Z6636 u44 44),Z2225,Z2225⟩,Z3082⟩,⟨⟨Z247,Z5198,Z247,Z247⟩,⟨(R Z1462 u76 76),Z6016,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z6877 u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u12 Z513 12),Z5317,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6218,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2615 113),(R Z7369 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3672⟩,⟨⟨(R Z933 u81 81),Z5530,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u109 Z1906 109),(R Z6500 u28 28),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2921 113),(R (R (R Z7690 u28 28) u44 44) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4184 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5084 u14 14) u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,(R Z5794 u103 103),Z1307,Z1307⟩,⟨(R u106 Z2282 106),(R Z6670 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3098⟩,⟨⟨Z298,Z5230,Z298,Z298⟩,⟨(R u93 Z1488 93),(R Z6056 u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2494 49),(R Z6987 u28 28),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3372⟩,⟨⟨(R Z561 u76 76),Z5377,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1733 u42 42),Z6278,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2674,(R Z7513 u28 28),Z2674,Z2674⟩,Z3765⟩,⟨⟨(R u83 (R Z988 u81 81) 83),Z5592,(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨(R Z1975 u98 98),(R Z6534 u98 98),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u106 Z2982 106),(R (R Z7732 u28 28) u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩,Z4280⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5130 u14 14) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1350,(R (R Z5857 u56 56) u120 120),Z1350,Z1350⟩,⟨(R u109 Z2325 109),Z6798,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3202⟩,⟨⟨(R Z352 u103 103),Z5249,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1507 29),Z6088,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2518 113),Z7087,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3512⟩,⟨⟨Z724,Z5409,Z724,Z724⟩,⟨(R Z1814 u103 103),(R Z6374 u44 44),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2754,Z7533,Z2754,Z2754⟩,Z3830⟩,⟨⟨Z1035,(R (R Z5643 u56 56) u120 120),Z1035,Z1035⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R Z6566 u64 64) u98 98),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3009,Z7770,Z3009,Z3009⟩,(R Z4440 u103 103)⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z5166 u14 14) u103 103),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u83 Z1400 83),(R Z5982 u88 88),(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R u45 Z2386 45),(R Z6842 u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3263⟩,⟨⟨(R u65 Z441 65),Z5284,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1565 29),Z6146,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2555 113),Z7207,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3616⟩,⟨⟨Z894,(R Z5473 u103 103),Z894,Z894⟩,⟨Z1851,(R Z6460 u88 88),Z1851,Z1851⟩,⟨(R Z2786 u120 120),Z7553,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3876⟩,⟨⟨Z1140,Z5696,Z1140,Z1140⟩,⟨(R u106 Z2174 106),(R Z6602 u44 44),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3042,Z7835,Z3042,Z3042⟩,(R (R Z4573 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5061 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1222 u8 8),Z5751,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2237,(R Z6646 u44 44),Z2237,Z2237⟩,Z3086⟩,⟨⟨(R u72 Z277 72),Z5207,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1468 29),Z6024,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u80 Z2471 80),(R Z6931 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3320⟩,⟨⟨(R u12 Z522 12),(R (R Z5323 u56 56) u120 120),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z6248 u88 88),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2648,Z7390,Z2648,Z2648⟩,Z3691⟩,⟨⟨(R u83 Z969 83),(R (R Z5555 u56 56) u120 120),(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1936,(R (R Z6508 u28 28) u44 44),Z1936,Z1936⟩,⟨(R u113 Z2934 113),(R Z7697 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4220⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5099 u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1333 u28 28),(R (R Z5811 u56 56) u120 120),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u109 Z2313 109),Z6678,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z320,Z5234,Z320,Z320⟩,⟨(R u93 Z1492 93),(R Z6064 u98 98),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2501 49),(R Z7009 u44 44),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3384⟩,⟨⟨(R u12 Z567 12),Z5384,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1737 u42 42),(R Z6290 u64 64),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2678,(R Z7517 u28 28),Z2678,Z2678⟩,Z3795⟩,⟨⟨Z1005,Z5607,Z1005,Z1005⟩,⟨Z1986,(R (R Z6542 u44 44) u98 98),Z1986,Z1986⟩,⟨(R u106 Z2986 106),(R Z7736 u98 98),(R u106 Z2986 106),(R u106 Z2986 106)⟩,(R (R Z4300 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5137 u14 14),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1356,(R (R Z5864 u56 56) u120 120),Z1356,Z1356⟩,⟨(R u109 Z2357 109),(R Z6820 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3208⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5254 u56 56) u120 120),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1530 93),Z6106,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2524 49),Z7092,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3540⟩,⟨⟨(R u80 Z755 80),(R Z5423 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1819,Z6384,Z1819,Z1819⟩,⟨Z2768,Z7537,Z2768,Z2768⟩,Z3850⟩,⟨⟨(R u93 Z1076 93),(R (R Z5649 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u72 Z2071 72),(R Z6574 u44 44),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3025,(R Z7786 u64 64),Z3025,Z3025⟩,Z4472⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z5170 u14 14) u103 103),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u83 Z1406 83),(R Z5992 u98 98),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u45 Z2397 45),(R Z6849 u44 44),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3296⟩,⟨⟨Z459,(R Z5290 u103 103),Z459,Z459⟩,⟨(R u29 Z1569 29),Z6156,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2576 49),Z7285,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3632⟩,⟨⟨Z920,(R (R (R Z5484 u56 56) u103 103) u120 120),Z920,Z920⟩,⟨Z1861,(R (R Z6468 u44 44) u88 88),Z1861,Z1861⟩,⟨(R Z2809 u56 56),(R (R (R Z7633 u28 28) u88 88) u98 98),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3881⟩,⟨⟨(R Z1145 u88 88),(R (R Z5702 u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u106 (R Z2184 u98 98) 106),Z6610,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,Z3047,(R Z4592 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5068 u14 14),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1254,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1254,Z1254⟩,⟨Z2241,Z6654,Z2241,Z2241⟩,Z3090⟩,⟨⟨(R u72 Z286 72),Z5216,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1473 29),Z6032,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u80 Z2477 80),Z6950,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3331⟩,⟨⟨Z551,Z5353,Z551,Z551⟩,⟨Z1659,Z6258,Z1659,Z1659⟩,⟨Z2652,(R (R Z7502 u88 88) u98 98),Z2652,Z2652⟩,Z3741⟩,⟨⟨(R u83 Z979 83),Z5575,(R u83 Z979 83),(R u83 Z979 83)⟩,⟨(R Z1946 u46 46),(R Z6516 u28 28),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2959,(R (R Z7705 u28 28) u44 44),Z2959,Z2959⟩,(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5110 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1341,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1341,Z1341⟩,⟨(R u109 Z2317 109),Z6690,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z325 u8 8),Z5241,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u93 Z1496 93),Z6072,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2507 113),(R Z7026 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3463⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5389,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1787,(R Z6358 u28 28),Z1787,Z1787⟩,⟨(R u113 Z2708 113),(R (R Z7524 u44 44) u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3811⟩,⟨⟨(R u83 Z1018 83),(R Z5617 u103 103),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z2001,(R Z6550 u98 98),Z2001,Z2001⟩,⟨Z2990,(R (R Z7747 u64 64) u98 98),Z2990,Z2990⟩,Z4336⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5146 u14 14),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1360,Z5954,Z1360,Z1360⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6831 u28 28),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u72 Z392 72),(R Z5260 u103 103),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u93 Z1534 93),(R Z6126 u28 28),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2529 49),(R (R Z7127 u28 28) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3563⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5439 u56 56) u120 120),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1825,Z6396,Z1825,Z1825⟩,⟨Z2778,Z7541,Z2778,Z2778⟩,Z3860⟩,⟨⟨Z1095,(R (R Z5668 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u45 Z2096 45),Z6582,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3030,(R (R Z7802 u44 44) u64 64),Z3030,Z3030⟩,(R (R Z4537 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R Z5181 u14 14),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1443,Z6000,Z1443,Z1443⟩,⟨(R u109 Z2420 109),(R Z6856 u44 44),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3303⟩,⟨⟨(R u106 Z492 106),Z5302,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1590 93),(R Z6192 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),Z7312,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3639⟩,⟨⟨Z924,(R (R Z5499 u56 56) u120 120),Z924,Z924⟩,⟨(R Z1865 u98 98),(R Z6478 u88 88),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7643 u88 88) u98 98),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3950⟩,⟨⟨Z1158,(R (R Z5713 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u106 (R Z2188 u98 98) 106),Z6620,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,Z3051,(R Z4648 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4709 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u83 Z1192 83),(R (R Z5739 u56 56) u120 120),(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2222,(R Z6630 u44 44),Z2222,Z2222⟩,(R (R (R Z3078 u28 28) u44 44) u64 64)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5189 u14 14) u56 56) u120 120),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1452,Z6010,Z1452,Z1452⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R Z6868 u44 44) u64 64),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,Z3313⟩,⟨⟨(R u106 Z505 106),Z5310,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1595 93),(R Z6208 u44 44),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2612 113),(R (R Z7346 u28 28) u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3647⟩,⟨⟨(R Z930 u81 81),Z5519,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1870 u98 98),(R (R Z6494 u28 28) u98 98),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2839 u103 103),(R (R Z7677 u64 64) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z4156 u14 14)⟩⟩,⟨⟨⟨Z35,(R Z5078 u14 14),Z35,Z35⟩,⟨(R u93 Z1292 93),(R Z5790 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2274,Z6664,Z2274,Z2274⟩,Z3095⟩,⟨⟨Z291,Z5222,Z291,Z291⟩,⟨(R u93 Z1485 93),Z6046,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2482,Z6957,Z2482,Z2482⟩,Z3353⟩,⟨⟨Z558,Z5373,Z558,Z558⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6270,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2668,(R Z7509 u88 88),Z2668,Z2668⟩,Z3762⟩,⟨⟨(R u83 (R Z984 u81 81) 83),(R (R Z5583 u56 56) u120 120),(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨(R Z1972 u98 98),(R Z6528 u28 28),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2976,(R (R Z7722 u28 28) u64 64),Z2976,Z2976⟩,Z4265⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R (R Z5123 u14 14) u56 56) u120 120),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1347,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1347,Z1347⟩,⟨(R u109 Z2322 109),(R Z6712 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u72 Z334 72),Z5246,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1502 29),Z6082,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2513 113),(R Z7084 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3491⟩,⟨⟨(R u80 Z708 80),(R Z5396 u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1811,Z6368,Z1811,Z1811⟩,⟨Z2731,(R (R Z7530 u64 64) u98 98),Z2731,Z2731⟩,Z3823⟩,⟨⟨Z1029,Z5638,Z1029,Z1029⟩,⟨Z2041,(R Z6560 u98 98),Z2041,Z2041⟩,⟨Z3004,(R Z7761 u98 98),Z3004,Z3004⟩,Z4424⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5153 u14 14) u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u83 Z1394 83),Z5966,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u45 Z2383 45),(R Z6839 u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3259⟩,⟨⟨(R u1 Z408 1),(R (R Z5273 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1555 29),Z6138,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2550 113),Z7165,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3613⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5464,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1837,(R (R Z6454 u88 88) u98 98),Z1837,Z1837⟩,⟨(R Z2783 u120 120),(R Z7546 u44 44),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3873⟩,⟨⟨Z1117,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1117,Z1117⟩,⟨(R u109 Z2122 109),Z6594,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3035,(R Z7825 u44 44),Z3035,Z3035⟩,(R Z4560 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4732,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1203,(R (R Z5748 u56 56) u120 120),Z1203,Z1203⟩,⟨Z2231,(R Z6638 u44 44),Z2231,Z2231⟩,Z3083⟩,⟨⟨(R Z270 u8 8),Z5199,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1463 u76 76),Z6018,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u80 Z2468 80),Z6887,(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3317⟩,⟨⟨(R u12 Z516 12),Z5318,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z6232 u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 (R u83 Z2616 83) 113),(R Z7376 u64 64),(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,Z3680⟩,⟨⟨(R Z934 u81 81),Z5536,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u109 Z1917 109),(R Z6502 u28 28),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2927 113),(R (R Z7691 u28 28) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4204⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5090 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1327,(R Z5795 u103 103),Z1327,Z1327⟩,⟨Z2285,(R Z6672 u64 64),Z2285,Z2285⟩,Z3100⟩,⟨⟨Z300,(R (R Z5231 u56 56) u120 120),Z300,Z300⟩,⟨(R u93 Z1489 93),(R Z6058 u28 28),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2495 49),(R (R Z6991 u28 28) u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3373⟩,⟨⟨(R Z562 u76 76),(R (R Z5378 u56 56) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1734 u42 42),Z6280,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2675 u120 120),(R Z7514 u28 28),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3767⟩,⟨⟨Z989,Z5593,Z989,Z989⟩,⟨(R Z1976 u98 98),(R Z6536 u98 98),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2983,(R Z7733 u98 98),Z2983,Z2983⟩,(R Z4281 u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5133 u14 14),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1353,(R (R Z5858 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u109 Z2326 109),(R Z6805 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3205⟩,⟨⟨(R u72 Z380 72),(R Z5250 u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1509 29),Z6090,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7088 u44 44),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3528⟩,⟨⟨(R Z746 u16 16),Z5411,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1815,Z6378,Z1815,Z1815⟩,⟨(R Z2755 u56 56),Z7534,(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3843⟩,⟨⟨(R Z1041 u88 88),Z5644,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z6568 u64 64) u98 98),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3011,(R Z7775 u64 64),Z3011,Z3011⟩,(R (R Z4456 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5167 u14 14) u103 103),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u83 Z1401 83),(R Z5986 u28 28),(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R u45 Z2394 45),(R Z6843 u98 98),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3291⟩,⟨⟨(R u65 Z446 65),(R Z5286 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1566 29),Z6150,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2557 113),(R Z7240 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3617⟩,⟨⟨Z905,Z5475,Z905,Z905⟩,⟨Z1852,(R Z6462 u88 88),Z1852,Z1852⟩,⟨Z2787,Z7555,Z2787,Z2787⟩,Z3878⟩,⟨⟨(R Z1142 u88 88),Z5697,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u106 Z2175 106),(R Z6604 u44 44),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3043,Z7844,Z3043,Z3043⟩,(R (R Z4576 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5062 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5752,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2238,(R Z6648 u44 44),Z2238,Z2238⟩,Z3087⟩,⟨⟨Z282,Z5209,Z282,Z282⟩,⟨(R u29 Z1469 29),(R Z6026 u64 64),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2473,(R Z6947 u88 88),Z2473,Z2473⟩,Z3326⟩,⟨⟨Z525,Z5330,Z525,Z525⟩,⟨(R u80 Z1644 80),(R Z6252 u28 28),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2649 u56 56),(R Z7391 u64 64),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3696⟩,⟨⟨(R u83 Z970 83),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u83 Z970 83),(R u83 Z970 83)⟩,⟨Z1937,(R Z6510 u28 28),Z1937,Z1937⟩,⟨(R u113 Z2939 113),(R (R Z7698 u28 28) u44 44),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4223 u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5100 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1335,(R (R Z5812 u56 56) u120 120),Z1335,Z1335⟩,⟨(R u109 Z2314 109),Z6680,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z321 u8 8),Z5235,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1493 93),Z6066,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2503 49),(R Z7015 u64 64),(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3385⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z5385,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1765,(R Z6292 u64 64),Z1765,Z1765⟩,⟨(R Z2679 u120 120),(R (R Z7521 u28 28) u64 64),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3799⟩,⟨⟨Z1008,Z5608,Z1008,Z1008⟩,⟨Z1987,(R (R Z6544 u44 44) u98 98),Z1987,Z1987⟩,⟨Z2987,(R (R Z7740 u64 64) u98 98),Z2987,Z2987⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5142 u14 14),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1357,(R (R Z5865 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u109 Z2358 109),(R Z6823 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3209⟩,⟨⟨(R u72 Z386 72),Z5255,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1531 93),Z6114,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2525 49),Z7093,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3546⟩,⟨⟨(R u80 Z757 80),(R (R Z5427 u56 56) u120 120),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1821,Z6386,Z1821,Z1821⟩,⟨Z2769,(R Z7538 u64 64),Z2769,Z2769⟩,Z3854⟩,⟨⟨(R u93 Z1077 93),Z5652,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u72 Z2074 72),(R Z6576 u44 44),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3026,Z7789,Z3026,Z3026⟩,Z4492⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z5171 u14 14) u103 103),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1409,Z5994,Z1409,Z1409⟩,⟨(R u45 Z2398 45),Z6850,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3297⟩,⟨⟨(R u12 Z462 12),Z5298,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u93 Z1580 93),Z6160,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2577 49),(R Z7309 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3633⟩,⟨⟨Z921,(R (R Z5495 u56 56) u120 120),Z921,Z921⟩,⟨Z1862,(R Z6470 u88 88),Z1862,Z1862⟩,⟨(R Z2810 u56 56),(R (R Z7637 u28 28) u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3883⟩,⟨⟨Z1146,(R (R Z5703 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u106 Z2185 106),Z6612,(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3048,(R (R Z4608 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5069 u14 14) u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1255 29),(R (R Z5775 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2269 106),Z6656,(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3091⟩,⟨⟨(R u72 Z287 72),(R (R Z5218 u56 56) u120 120),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u29 Z1475 29),Z6034,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2478,Z6951,Z2478,Z2478⟩,Z3333⟩,⟨⟨Z554,Z5354,Z554,Z554⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6262,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2653 u56 56),(R Z7503 u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3756⟩,⟨⟨(R u83 Z980 83),Z5576,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1953,(R Z6518 u28 28),Z1953,Z1953⟩,⟨(R Z2967 u42 42),(R Z7707 u28 28),(R Z2967 u42 42),(R Z2967 u42 42)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5111 u14 14) u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1342,(R Z5826 u103 103),Z1342,Z1342⟩,⟨(R u109 Z2318 109),Z6694,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u72 Z328 72),Z5242,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1497 93),(R Z6074 u44 44),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2508 113),Z7029,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3464⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5391 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1788,(R Z6360 u28 28),Z1788,Z1788⟩,⟨(R u113 Z2713 113),(R Z7525 u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3813⟩,⟨⟨(R u83 Z1019 83),(R (R Z5621 u56 56) u120 120),(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z2030,(R Z6552 u98 98),Z2030,Z2030⟩,⟨(R u106 Z2991 106),(R (R Z7748 u44 44) u98 98),(R u106 Z2991 106),(R u106 Z2991 106)⟩,(R (R Z4356 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5147 u14 14),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1381 u19 19) u28 28),Z5956,(R (R Z1381 u19 19) u28 28),(R (R Z1381 u19 19) u28 28)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z6832 u28 28) u44 44),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3242⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z5262,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1535 93),(R Z6130 u98 98),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2530 49),(R (R Z7136 u64 64) u98 98),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3564⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5450 u56 56) u120 120),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1828,(R Z6398 u64 64),Z1828,Z1828⟩,⟨Z2779,Z7542,Z2779,Z2779⟩,Z3861⟩,⟨⟨Z1107,(R Z5672 u103 103),Z1107,Z1107⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6584,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3031,(R Z7807 u64 64),Z3031,Z3031⟩,(R (R Z4539 u56 56) u120 120)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5183 u14 14) u56 56) u120 120),Z194,Z194⟩,⟨Z1444,(R Z6002 u44 44),Z1444,Z1444⟩,⟨(R u109 Z2421 109),Z6857,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3306⟩,⟨⟨(R u106 Z495 106),(R (R Z5303 u56 56) u120 120),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1591 93),(R Z6194 u98 98),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2602 113),Z7314,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3641⟩,⟨⟨Z926,(R (R Z5503 u56 56) u120 120),Z926,Z926⟩,⟨(R Z1866 u98 98),(R Z6480 u88 88),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R Z2835 u120 120),(R (R Z7646 u88 88) u98 98),(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R (R Z3958 u56 56) u120 120)⟩,⟨⟨(R Z1169 u19 19),(R (R Z5721 u56 56) u120 120),(R Z1169 u19 19),(R Z1169 u19 19)⟩,⟨Z2189,Z6622,Z2189,Z2189⟩,Z3052,(R (R Z4680 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28185 ok28185)
