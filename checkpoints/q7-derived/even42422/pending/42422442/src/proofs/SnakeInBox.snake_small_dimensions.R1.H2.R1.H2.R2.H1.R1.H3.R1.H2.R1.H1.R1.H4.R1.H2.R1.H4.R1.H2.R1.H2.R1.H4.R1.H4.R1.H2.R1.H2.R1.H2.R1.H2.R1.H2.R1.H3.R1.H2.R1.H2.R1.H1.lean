import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s32968 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9445881521099197104318) (lf 8560172056890246201400) (lf 155653)) (node (lf 88859811120685952352403462) (lf 963880284506996808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8389107741) (lf 1130484879457419272) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 6789149491433807593480) (lf 8389369933) (lf 8389369933))) (node (node (lf 4899020807) (lf 3522861) (lf 4899020807) (lf 4899020807)) (node (lf 130303739076749) (lf 1144013269854748688) (lf 130303739076749) (lf 130303739076749)) (node (lf 12027736542807803314182) (lf 1130512368053829652) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547813) (lf 6789194529629104635916) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161207443) (lf 3457393) (lf 14161207443) (lf 14161207443)) (node (lf 7717969971) (lf 8855211860285916020764) (lf 7717969971) (lf 7717969971)) (node (lf 15906480325) (lf 1130512369932877872) (lf 15906480325) (lf 15906480325)) (node (lf 9298240007368015970476) (lf 9076861015148939018260) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5973155865) (lf 783715955829489692) (lf 5973155865) (lf 5973155865)) (node (lf 9076653869361651826838) (lf 131955086458956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215052822) (lf 140754334449752) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443547829) (lf 9076861023945032040484) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1204363) (lf 1157563658807279808) (lf 9076897063737167347768) (lf 1204363)) (node (lf 7046897703) (lf 810731499300257808) (lf 7046897703) (lf 7046897703)) (node (lf 8523341879) (lf 1130522262853320712) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 7305739390291907379208) (lf 15101321431) (lf 15101321431))) (node (node (lf 11476770955) (lf 3440961) (lf 11476770955) (lf 11476770955)) (node (lf 91277957880799342247591950) (lf 85772107743256) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57730333745221) (lf 140747891458070) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 1153040261258608652) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516071190661) (lf 3375485) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593222676) (lf 100067101294636) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14966907023) (lf 972878684984377400) (lf 14966907023) (lf 14966907023)) (node (lf 17114718383) (lf 1153030366324899862) (lf 17114718383) (lf 17114718383))) (node (node (lf 972878684850651272) (lf 13087801408) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 3825639449) (lf 8855220876281263800364) (lf 3825639449) (lf 3825639449)) (node (lf 9076770979996205891734) (lf 1108015258960576620) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050111280234678) (lf 8781478932684030279718) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 10000343173) (lf 3244301) (lf 8707836089169320017990) (lf 10000343173)) (node (lf 7181033515) (lf 1144000075715018768) (lf 7181033515) (lf 7181033515)) (node (lf 141300197728433) (lf 738667312957390860) (lf 141300197728433) (lf 141300197728433)) (node (lf 106994141370981130044981282) (lf 9076689871766028861448) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293049477) (lf 3490121) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 8264916047727113371672) (lf 1450033) (lf 1450033)) (node (lf 15638012101) (lf 1130533259848810532) (lf 15638012101) (lf 15638012101)) (node (lf 1080992019110461640) (lf 8781478919489890746382) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 100615582834835) (lf 1335312) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002839869819446395028) (lf 138550143057966) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728659) (lf 1130531062973005892) (lf 1728659) (lf 1728659)) (node (lf 16175194345) (lf 8707610890496253411364) (lf 16175194345) (lf 16175194345))) (node (node (lf 4362313753) (lf 17046683715) (lf 4362313753) (lf 4362313753)) (node (lf 499755) (lf 7896026214343152943150) (lf 499755) (lf 499755)) (node (lf 14564384921) (lf 8559919828922833928200) (lf 14564384921) (lf 14564384921)) (node (lf 1693418338057388088) (lf 1153056755678101542) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 4764852231) (lf 3178789) (lf 1153055659521900632) (lf 4764852231)) (node (lf 90671650296583557193433100) (lf 900814488306286608) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1613893) (lf 792718756098211854) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 7305550241306580729868) (lf 7315726437) (lf 7315726437))) (node (node (lf 95667109314694) (lf 3473761) (lf 95667109314694) (lf 95667109314694)) (node (lf 62125695672337) (lf 95667980976156) (lf 62125695672337) (lf 62125695672337)) (node (lf 1663115) (lf 1130522264866586662) (lf 1663115) (lf 1663115)) (node (lf 68726792233005) (lf 7969669061156398088212) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 31337759301653) (lf 131952334995472) (lf 31337759301653) (lf 31337759301653)) (node (lf 105015777091751) (lf 139650191573046) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443285653) (lf 1130534361642156102) (lf 16443285653) (lf 16443285653)) (node (lf 7986913395) (lf 8781478931584518651940) (lf 7986913395) (lf 7986913395))) (node (node (lf 1466531) (lf 900827139937992756) (lf 1466531) (lf 1466531)) (node (lf 1466523) (lf 8265105215404137693238) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 6789077433839769534472) (lf 2056413) (lf 2056413)) (node (lf 141304224653501) (lf 9076689893756261417008) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 286731) (lf 141304359002305) (lf 8560262128882793775160) (lf 286731)) (node (lf 1035927981531652258) (lf 1080976071694614604) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16980123837) (lf 1130493675550572552) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 9002758780282980319240) (lf 16980386013) (lf 16980386013))) (node (node (lf 4899151881) (lf 3424565) (lf 4899151881) (lf 4899151881)) (node (lf 8707709976289488486540) (lf 1080969471201902608) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 127008023060679) (lf 1062934734143586324) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 8707691942095406694412) (lf 7449944167) (lf 7449944167))) (node (node (lf 83417800140907063963435012) (lf 3178869) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388627) (lf 9371765730346996776988) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 1062946279485440048) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856929839) (lf 7305703369191469744150) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 101715094462613) (lf 900827138327379996) (lf 101715094462613) (lf 101715094462613)) (node (lf 3825655861) (lf 131955757547606) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881943) (lf 1130534363923857512) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800631) (lf 6789194543922755797030) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 7158066364012550996100) (lf 3227907) (lf 9002902928456405270596) (lf 7158066364012550996100)) (node (lf 7046832165) (lf 1080947480969019408) (lf 7046832165) (lf 7046832165)) (node (lf 17114341567) (lf 1130533257969762312) (lf 17114341567) (lf 17114341567)) (node (lf 17114587351) (lf 8781478916191355863048) (lf 17114587351) (lf 17114587351))) (node (node (lf 7453250302387237781643) (lf 3178821) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 95667712540696) (lf 97318524510351) (lf 97318524510351)) (node (lf 12101532535098123534404) (lf 792723704772952100) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16577781927) (lf 9076861010750892507148) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537312389) (lf 3473789) (lf 10537312389) (lf 10537312389)) (node (lf 134702322573477) (lf 117659287601196) (lf 134702322573477) (lf 134702322573477)) (node (lf 1843405) (lf 1062950677531951160) (lf 1843405) (lf 1843405)) (node (lf 62129856946225) (lf 1153040261929697302) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269907) (lf 13691543628) (lf 1269907) (lf 1269907)) (node (lf 106115288719541) (lf 8855247897879028072492) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348809) (lf 1130537662861443182) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986913369) (lf 8560172046994641551398) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 11074117765) (lf 3244303) (lf 9076843028238220197958) (lf 11074117765)) (node (lf 11745452171) (lf 12214255632) (lf 11745452171) (lf 11745452171)) (node (lf 1153027620231151800) (lf 882790748511567884) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 8781623031379431981064) (lf 1876163) (lf 1876163))) (node (node (lf 918820095354028164) (lf 3490125) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 62125695688749) (lf 7084360455804573614104) (lf 62125695688749) (lf 62125695688749)) (node (lf 128106595131529) (lf 1130537657895387172) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 7969876223440722624526) (lf 7449976939) (lf 7449976939))) (node (node (lf 118209782161559) (lf 94562496643088) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772796951) (lf 109963242962996) (lf 31339772796951) (lf 31339772796951)) (node (lf 16443449555) (lf 1130534361507938372) (lf 16443449555) (lf 16443449555)) (node (lf 16175194289) (lf 7231916400593078714404) (lf 16175194289) (lf 16175194289))) (node (node (lf 6510092317) (lf 819749701120606252) (lf 6510092317) (lf 6510092317)) (node (lf 417819) (lf 9371954891426951331886) (lf 417819) (lf 417819)) (node (lf 15101272217) (lf 7969633025762309292040) (lf 15101272217) (lf 15101272217)) (node (lf 1007723) (lf 8560118009296671146032) (lf 1007723) (lf 1007723)))) (node (node (node (lf 9597689991) (lf 3227943) (lf 9076870068527682142312) (lf 9597689991)) (node (lf 90673421238057828838834188) (lf 1080958476085461008) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 11953940559313576148996) (lf 1130531059349127182) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693637) (lf 6493920523659648335884) (lf 7315693637) (lf 7315693637))) (node (node (lf 1140973577) (lf 3195235) (lf 1140973577) (lf 1140973577)) (node (lf 62126769446929) (lf 109961632350236) (lf 62126769446929) (lf 62126769446929)) (node (lf 59929625468997) (lf 1130533259983028262) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127639725) (lf 6493992585651732906004) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5972893719) (lf 734172511369134104) (lf 5972893719) (lf 5972893719)) (node (lf 135802102669479) (lf 123158187999296) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098997070428668052) (lf 140754334302278) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16577880243) (lf 7969876235535350530084) (lf 16577880243) (lf 16577880243))) (node (node (lf 88255274414894044026257412) (lf 963877534721294388) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 2056347) (lf 8855355995265201438784) (lf 2056347) (lf 2056347)) (node (lf 2056415) (lf 8781325793804024987656) (lf 2056415) (lf 2056415)) (node (lf 9335178535360133824700) (lf 1153040263674527792) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1138821) (lf 141304224686305) (lf 8707908139066776682552) (lf 1138821)) (node (lf 3288653861) (lf 1135019264605519939) (lf 3288653861) (lf 3288653861)) (node (lf 12684992669) (lf 1130500272620437512) (lf 12684992669) (lf 12684992669)) (node (lf 1810589) (lf 7305703361494888349704) (lf 1810589) (lf 1810589))) (node (node (lf 83572078723204) (lf 3424567) (lf 83572078723204) (lf 83572078723204)) (node (lf 26941189316623) (lf 1008918473160097808) (lf 26941189316623) (lf 26941189316623)) (node (lf 8486466154191170060422) (lf 1130494776001740822) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 7969876222341210996748) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321931657363) (lf 3408249) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638579237) (lf 8855355975473992138780) (lf 31339638579237) (lf 31339638579237)) (node (lf 1663119) (lf 1107982275759226928) (lf 1663119) (lf 1663119)) (node (lf 132507192090799) (lf 7305739397988488773654) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 101715094446217) (lf 1134996726765027356) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558553) (lf 138553498501216) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164807) (lf 1130538761970434152) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310421687) (lf 8707655927592038826022) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 1153040265016705092) (lf 2483101701)) (node (lf 3825606665) (lf 783712100156669968) (lf 3825606665) (lf 3825606665)) (node (lf 1581121) (lf 1130537656016338952) (lf 1581121) (lf 1581121)) (node (lf 15101321433) (lf 7305793433487435923464) (lf 15101321433) (lf 15101321433))) (node (node (lf 42334217707533) (lf 3293509) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403519221927) (lf 109961363914776) (lf 131403519221927) (lf 131403519221927)) (node (lf 110514274869385) (lf 882795697320525860) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584161893) (lf 6493992582353198022670) (lf 7584161893) (lf 7584161893))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 98967723868206) (lf 101716973625493) (lf 101716973625493)) (node (lf 1974497) (lf 1130537659237564472) (lf 1974497) (lf 1974497)) (node (lf 13577312605488510992432) (lf 9076861016248450646038) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 4093878285) (lf 15033720928) (lf 4093878285) (lf 4093878285)) (node (lf 864792845495992472) (lf 8855301941074556616748) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48934106505241) (lf 140753864188020) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986683961) (lf 1153040263003439142) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 13221798021) (lf 3277077) (lf 1153056757825585222) (lf 13221798021)) (node (lf 1417261) (lf 14362001424) (lf 1417261) (lf 1417261)) (node (lf 565315) (lf 1130531059214909452) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 9003056017858387312648) (lf 1892547) (lf 1892547))) (node (node (lf 1171471) (lf 3178841) (lf 1171471) (lf 1171471)) (node (lf 35737416622097) (lf 8264961083723387158552) (lf 35737416622097) (lf 35737416622097)) (node (lf 128107668906121) (lf 140754334023716) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726059) (lf 9076689875064563744782) (lf 15906726059) (lf 15906726059))) (node (node (lf 963853893275631750) (lf 100066497314832) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 65424633159703) (lf 131953475846196) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443400341) (lf 140750642962500) (lf 16443400341) (lf 16443400341)) (node (lf 17248952557) (lf 8707655926492527198244) (lf 17248952557) (lf 17248952557))) (node (node (lf 6510092305) (lf 918841537910636588) (lf 6510092305) (lf 6510092305)) (node (lf 1548459) (lf 7527136372163099492404) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 5534689829625983565832) (lf 761931) (lf 761931)) (node (lf 2056427) (lf 9076626843361478115376) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134610055) (lf 3424553) (lf 1153056760107286632) (lf 10134610055)) (node (lf 130304007577771) (lf 1008901980485435408) (lf 130304007577771) (lf 130304007577771)) (node (lf 13490495621) (lf 698140415546802196) (lf 13490495621) (lf 13490495621)) (node (lf 15906709733) (lf 6125057699778824273932) (lf 15906709733) (lf 15906709733))) (node (node (lf 26939175837705) (lf 3178861) (lf 26939175837705) (lf 26939175837705)) (node (lf 132504104607917) (lf 131951865233436) (lf 132504104607917) (lf 132504104607917)) (node (lf 12249124496039062568972) (lf 1130538757541249062) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507057627309) (lf 8707691946493453205524) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1677893641) (lf 864780748853870616) (lf 1677893641) (lf 1677893641)) (node (lf 135801968418967) (lf 112163608428616) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254343) (lf 1062968269717995608) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566517) (lf 8560262117887677497380) (lf 8389566517) (lf 8389566517))) (node (node (lf 810742502000967812) (lf 963870386754863158) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4362575917) (lf 9298167931624653324364) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 6789140484234552836104) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902398014) (lf 1153049059767681072) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1138823) (lf 1157564759124345056) (lf 1153049060304551992) (lf 1138823)) (node (lf 3825606695) (lf 702645106632753168) (lf 3825606695) (lf 3825606695)) (node (lf 4362592311) (lf 1130511267736879112) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 8781442887394336833544) (lf 1826911) (lf 1826911))) (node (node (lf 109961364447366) (lf 3522875) (lf 109961364447366) (lf 109961364447366)) (node (lf 61026049810471) (lf 1080987063388209168) (lf 61026049810471) (lf 61026049810471)) (node (lf 40136939708425) (lf 882790749182656534) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 9076689873965052117004) (lf 16040927463) (lf 16040927463))) (node (node (lf 10537312403) (lf 3506553) (lf 10537312403) (lf 10537312403)) (node (lf 64324987297813) (lf 9298167905236374257692) (lf 64324987297813) (lf 64324987297813)) (node (lf 1958031) (lf 882806692436803640) (lf 1958031) (lf 1958031)) (node (lf 17114718443) (lf 9076626829067826954262) (lf 17114718443) (lf 17114718443))) (node (node (lf 828746454143238280) (lf 12080144436) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362543157) (lf 7084333445201925619756) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 1099008061853302892) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310192311) (lf 7231952430489609371686) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630618117) (lf 3211529) (lf 1153049061109858372) (lf 4630618117)) (node (lf 10920940896786848202760) (lf 918820090991050768) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 141300197744825) (lf 140754333794312) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248821465) (lf 1153029265873731592) (lf 17248821465) (lf 17248821465))) (node (node (lf 81000834017446539126980612) (lf 3227975) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010555477762724118670) (lf 131951596797976) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 128107668906183) (lf 1130522264732368932) (lf 128107668906183) (lf 128107668906183)) (node (lf 860233) (lf 8707655914397899292686) (lf 860233) (lf 860233))) (node (node (lf 10256777027746147745798) (lf 3506559) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 134702322458773) (lf 112161863598126) (lf 134702322458773) (lf 134702322458773)) (node (lf 16175079625) (lf 1130512371275055172) (lf 16175079625) (lf 16175079625)) (node (lf 132507192107241) (lf 7231871364596804927524) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 990895282651873428) (lf 16107044931) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 105565532897432) (lf 8265105209906579554348) (lf 105565532897432) (lf 105565532897432)) (node (lf 5973286937) (lf 6051162634893771505672) (lf 5973286937) (lf 5973286937)) (node (lf 7047159865) (lf 1153049059096592422) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 2617319431) (lf 3490073) (lf 1153049062452035672) (lf 2617319431)) (node (lf 59926672416805) (lf 17046683664) (lf 59926672416805) (lf 59926672416805)) (node (lf 1614019) (lf 140747891376140) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 9076861008551869251592) (lf 1990851) (lf 1990851))) (node (node (lf 9961448974183116652550) (lf 3318163) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3288702993) (lf 9371909843336049639448) (lf 3288702993) (lf 3288702993)) (node (lf 1679563) (lf 1130504672680280102) (lf 1679563) (lf 1679563)) (node (lf 62129722712141) (lf 8781695092272004923406) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 963870385950048390) (lf 112161125400592) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93696104730989123407757334) (lf 117659958689846) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564237461) (lf 1044943975603830854) (lf 14564237461) (lf 14564237461)) (node (lf 141303419314353) (lf 1153018272636338212) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 417827) (lf 819750800632234030) (lf 417827) (lf 417827)) (node (lf 1564843) (lf 8855355988668131672116) (lf 1564843) (lf 1564843)) (node (lf 778267) (lf 8707529810309797806088) (lf 778267) (lf 778267)) (node (lf 14020088513050675216444) (lf 8560172052492199690288) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13355901063) (lf 3391789) (lf 1153056760375722092) (lf 13355901063)) (node (lf 103915728511117) (lf 918833285130780688) (lf 103915728511117) (lf 103915728511117)) (node (lf 1630279) (lf 828747553519894548) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 1153011673955860492) (lf 16443613413) (lf 16443613413))) (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (node (lf 131954281685166) (lf 7379472334386467536924) (lf 131954281685166) (lf 131954281685166)) (node (lf 13758980237) (lf 1130504673351368752) (lf 13758980237) (lf 13758980237)) (node (lf 139104127393965) (lf 7969885233938512265236) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 48929945329673) (lf 963853888912908312) (lf 48929945329673) (lf 48929945329673)) (node (lf 7010591510958326464662) (lf 138551887888456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 1130537661385048152) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662517) (lf 8781695104366632828964) (lf 16443662517) (lf 16443662517))) (node (node (lf 8412526040113556504708) (lf 1135012670153392192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4094074909) (lf 1130480481410842632) (lf 4094074909) (lf 4094074909)) (node (lf 1810525) (lf 9002749773083725561864) (lf 1810525) (lf 1810525)) (node (lf 140204310388959) (lf 1153052358302613552) (lf 140204310388959) (lf 140204310388959)))))) (node (node (node (node (node (lf 90119) (lf 9408965512754617893054) (lf 7969885253729721565240) (lf 90119)) (node (lf 100617059360903) (lf 1008916280780783688) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559221) (lf 698140414741495816) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 7969741112153366380552) (lf 6241755165) (lf 6241755165))) (node (node (lf 1677860873) (lf 3359023) (lf 1677860873) (lf 1677860873)) (node (lf 6936768500368374268044) (lf 1135007169977434128) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 98531217821732469624815622) (lf 1130522263658627092) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 8707655913298387664908) (lf 15369543845) (lf 15369543845))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 8264952078723155656732) (lf 12282405043) (lf 12282405043)) (node (lf 13758931085) (lf 972874286937866288) (lf 13758931085) (lf 13758931085)) (node (lf 9298226494919463764140) (lf 1153051256911921172) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 48932092846089) (lf 810737553593761820) (lf 48932092846089) (lf 48932092846089)) (node (lf 9076653868811560468630) (lf 138552156323916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 1062977065811017832) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513980596) (lf 1153051257985663012) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1335435) (lf 3187075) (lf 7969885260326791331908) (lf 1335435)) (node (lf 7046750217) (lf 864774695634010128) (lf 7046750217) (lf 7046750217)) (node (lf 8523341871) (lf 1044920334828765192) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 7969822176946659196936) (lf 1843423) (lf 1843423))) (node (node (lf 13624254603) (lf 3473729) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169870) (lf 6346382606463792283672) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933166948361) (lf 140754333909014) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 8781695091172493295628) (lf 16040911047) (lf 16040911047))) (node (node (lf 10268876933) (lf 3391869) (lf 10268876933) (lf 10268876933)) (node (lf 101716973740197) (lf 105564659515436) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040648847) (lf 1130522266074546232) (lf 16040648847) (lf 16040648847)) (node (lf 9372026984762366017710) (lf 8560262110191096102934) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 237595) (lf 13423108168) (lf 237595) (lf 237595)) (node (lf 532537) (lf 7084360466799689891884) (lf 532537) (lf 532537)) (node (lf 9076798002144061472918) (lf 1130538762238869612) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1112522164304265398) (lf 9002839861568947552294) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11074084997) (lf 3260685) (lf 9076770970644182138950) (lf 11074084997)) (node (lf 11745468587) (lf 11543085072) (lf 11745468587) (lf 11745468587)) (node (lf 141300197695665) (lf 747682759690207244) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892581) (lf 1153030365385375752) (lf 1892581) (lf 1892581))) (node (node (lf 112710479093893) (lf 3391821) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719405) (lf 9297933715856727310360) (lf 3288719405) (lf 3288719405)) (node (lf 13490495625) (lf 1071946881670430756) (lf 13490495625) (lf 13490495625)) (node (lf 128108541542600) (lf 9002839848374808018958) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 118207768879251) (lf 548880) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 139649654702126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 1062957274601717828) (lf 16309215443) (lf 16309215443)) (node (lf 132507192074417) (lf 9002758795676143108132) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6509797401) (lf 783720904101576748) (lf 6509797401) (lf 6509797401)) (node (lf 516147) (lf 8264961095818015064110) (lf 516147) (lf 516147)) (node (lf 123709622509721) (lf 8707493781512778776584) (lf 123709622509721) (lf 123709622509721)) (node (lf 1693417238545760312) (lf 7231952435987167510576) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 2617434119) (lf 3227941) (lf 1153056759033544792) (lf 2617434119)) (node (lf 90673421238059478307651620) (lf 918828887084204048) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 11953940561512800755778) (lf 828747553117241358) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7852597349) (lf 7969633027961332547596) (lf 7852597349) (lf 7852597349))) (node (node (lf 9346855575561) (lf 3490145) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477585) (lf 98966515908636) (lf 4362477585) (lf 4362477585)) (node (lf 15772246155) (lf 1044926383417786406) (lf 15772246155) (lf 15772246155)) (node (lf 110016382146554406048989228) (lf 8707538824106122330132) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 48929945346069) (lf 138549404860432) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091735) (lf 109964048269376) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269854691524) (lf 1130537660177088582) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16577896691) (lf 9002839860469435924516) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351717) (lf 918833290969448500) (lf 1351717) (lf 1351717)) (node (lf 2056371) (lf 8855401025763917086774) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 7969669054559328321544) (lf 1810587) (lf 1810587)) (node (lf 9445872513900345131196) (lf 1153030368069730352) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 286739) (lf 141304358904033) (lf 9002983986652628320312) (lf 286739)) (node (lf 1035923583015338118) (lf 1080976068271767619) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12685058221) (lf 747682759421771784) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 1153012773199069192) (lf 15101304989) (lf 15101304989))) (node (node (lf 79791760533807327459983364) (lf 3506485) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709974640019669132) (lf 1135012667535654928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15503909063) (lf 1071941933398343700) (lf 15503909063) (lf 15503909063)) (node (lf 7047274567) (lf 9076626823570268815372) (lf 7047274567) (lf 7047274567))) (node (node (lf 10182728842672787832836) (lf 3277173) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16308953267) (lf 9371810766343270563868) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 1130533260654116912) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574767) (lf 7969786155846221561878) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 101715094462601) (lf 918823944650850332) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772813337) (lf 138552827412566) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415303) (lf 1099005862830047336) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 7305703377987562766374) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1089541) (lf 3260675) (lf 1153030369411907652) (lf 1089541)) (node (lf 3825508361) (lf 1134990677302771728) (lf 3825508361) (lf 3825508361)) (node (lf 12819292335) (lf 1071941932593037320) (lf 12819292335) (lf 12819292335)) (node (lf 2089183) (lf 9002839845076273135624) (lf 2089183) (lf 2089183))) (node (node (lf 1155085) (lf 3195205) (lf 1155085) (lf 1155085)) (node (lf 131403519221931) (lf 98966247473176) (lf 131403519221931) (lf 131403519221931)) (node (lf 99135754527523827993837576) (lf 1130500274499485732) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15503777959) (lf 7305586271203111387150) (lf 15503777959) (lf 15503777959))) (node (node (lf 12147990677) (lf 3506557) (lf 12147990677) (lf 12147990677)) (node (lf 134702322573461) (lf 123156845821996) (lf 134702322573461) (lf 134702322573461)) (node (lf 1974477) (lf 1130533261190987832) (lf 1974477) (lf 1974477)) (node (lf 62129856913457) (lf 8707908120375079010326) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269899) (lf 13690830915) (lf 1269899) (lf 1269899)) (node (lf 101717107974297) (lf 9297969755648862617644) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288983) (lf 1108016360619688046) (lf 6510288983) (lf 6510288983)) (node (lf 7986913337) (lf 8560181054193896308774) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 13221601413) (lf 3260687) (lf 1153049061244076102) (lf 13221601413)) (node (lf 15772016811) (lf 12885426192) (lf 15772016811) (lf 15772016811)) (node (lf 1153027620231151792) (lf 891797947766325260) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876131) (lf 9076770936559321677832) (lf 1876131) (lf 1876131))) (node (node (lf 918828891447050372) (lf 3359063) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362477615) (lf 8264952076524132401176) (lf 4362477615) (lf 4362477615)) (node (lf 15638143177) (lf 1107975678689460260) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133265261412394) (lf 8560172033800502018062) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 118209782145171) (lf 95668450738192) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772698647) (lf 112162266251316) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564352149) (lf 1130537660042870852) (lf 14564352149) (lf 14564352149)) (node (lf 141303419347177) (lf 7305703376888051138596) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 4362280977) (lf 864785697394393132) (lf 4362280977) (lf 4362280977)) (node (lf 94905178124558540946620442) (lf 7084369478396991160372) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14564270233) (lf 8559928836122088685576) (lf 14564270233) (lf 14564270233)) (node (lf 2072827) (lf 8707691961886615994416) (lf 2072827) (lf 2072827)))) (node (node (node (lf 10134560903) (lf 3260711) (lf 1153052362060709992) (lf 10134560903)) (node (lf 90673421238059478307602444) (lf 1135001672419213328) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 11953940561512599404548) (lf 1062934733740933134) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315693605) (lf 7305586270103599759372) (lf 7315693605) (lf 7315693605))) (node (node (lf 26939175854089) (lf 3228003) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751783085) (lf 112160655638556) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928551661581) (lf 1071947981182058534) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 8707655917696434176020) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 31337759301641) (lf 10939990040) (lf 31337759301641) (lf 31337759301641)) (node (lf 135802102669463) (lf 131954281152576) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269451923604) (lf 1044953867785797659) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16309182643) (lf 8560172045895129923620) (lf 16309182643) (lf 16309182643))) (node (node (lf 99517413499013) (lf 1080962877555081268) (lf 99517413499013) (lf 99517413499013)) (node (lf 9224227824150015983770) (lf 8855446067257749012544) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826971) (lf 1153003977105915912) (lf 1826971) (lf 1826971)) (node (lf 2089087) (lf 8707908134668730171440) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204357) (lf 141304224686273) (lf 8781695115361749106744) (lf 1204357)) (node (lf 3825524773) (lf 1135024762163740739) (lf 3825524773) (lf 3825524773)) (node (lf 16980091053) (lf 828747552714588168) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 7969786148149640167432) (lf 16980353229) (lf 16980353229))) (node (node (lf 900803497552822404) (lf 3473719) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026184060967) (lf 1080976068271767568) (lf 61026184060967) (lf 61026184060967)) (node (lf 1646665) (lf 792718756635082774) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 8560172032700990390284) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516071190675) (lf 3424633) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 9298077833243826683932) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827015) (lf 1130538758212337712) (lf 1827015) (lf 1827015)) (node (lf 17114734831) (lf 7969822184643240591382) (lf 17114734831) (lf 17114734831))) (node (node (lf 119307280490633) (lf 11544059948) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543159) (lf 139653010145376) (lf 4362543159) (lf 4362543159)) (node (lf 118211661586583) (lf 140753058881640) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805995245751) (lf 9002803832771928522790) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 8707908145663846449220) (lf 4630585349)) (node (lf 7046897713) (lf 810733698323546128) (lf 7046897713) (lf 7046897713)) (node (lf 4362543153) (lf 1107970729612066824) (lf 4362543153) (lf 4362543153)) (node (lf 17248821471) (lf 7969876220142187741192) (lf 17248821471) (lf 17248821471))) (node (node (lf 42334217805837) (lf 3342661) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155279) (lf 112160387203096) (lf 105015240155279) (lf 105015240155279)) (node (lf 14564270279) (lf 891802896575283236) (lf 14564270279) (lf 14564270279)) (node (lf 7584161865) (lf 1153012773601722382) (lf 7584161865) (lf 7584161865))) (node (node (lf 47832447000599) (lf 3408255) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702591025317) (lf 100067235512366) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101173961) (lf 1130538758749208632) (lf 15101173961) (lf 15101173961)) (node (lf 1657386792662171696) (lf 1153056754604359702) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 85837127663780156267462668) (lf 15033172035) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105565532897460) (lf 7527172396562072010796) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973401625) (lf 140754334679156) (lf 5973401625) (lf 5973401625)) (node (lf 7852597337) (lf 8707908129171172032550) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1105927) (lf 3162391) (lf 8707908156658962727000) (lf 1105927)) (node (lf 26941055131661) (lf 15033171984) (lf 26941055131661) (lf 26941055131661)) (node (lf 581699) (lf 1062926485121359884) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 9076842994153359736840) (lf 1892515) (lf 1892515))) (node (node (lf 25839664226315) (lf 3277145) (lf 25839664226315) (lf 25839664226315)) (node (lf 62126769446959) (lf 7896107267041817853976) (lf 62126769446959) (lf 62126769446959)) (node (lf 8560262138234951729288) (lf 792724804284579878) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 8560262105793049591822) (lf 16040943787) (lf 16040943787))) (node (node (lf 963870386017198226) (lf 105564055535632) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 93696104730989123407855654) (lf 138550545711156) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443482329) (lf 140754334285892) (lf 16443482329) (lf 16443482329)) (node (lf 141303419347121) (lf 8781442902787499622436) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1297089473536032792) (lf 1080958479508570156) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1548443) (lf 8265006135112823734324) (lf 1548443) (lf 1548443)) (node (lf 761883) (lf 6789068426640514777096) (lf 761883) (lf 761883)) (node (lf 2072701) (lf 1153022671488221232) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208351879) (lf 3457321) (lf 9076870070726705397868) (lf 11208351879)) (node (lf 103915728511141) (lf 1080959575597105168) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758931077) (lf 738675560972320788) (lf 13758931077) (lf 13758931077)) (node (lf 16443580645) (lf 6493992581253686394892) (lf 16443580645) (lf 16443580645))) (node (node (lf 3288473613) (lf 3309933) (lf 3288473613) (lf 3288473613)) (node (lf 105564995961004) (lf 138548935098396) (lf 105564995961004) (lf 105564995961004)) (node (lf 12249124504285601153036) (lf 140748629696550) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127590605) (lf 7305793440084505690132) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3825410069) (lf 878307490654584856) (lf 3825410069) (lf 3825410069)) (node (lf 105015642742935) (lf 117661166649416) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 1130533263338471512) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936101522781798452) (lf 9076770951952484466724) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1026919682631049378) (lf 963877534855512118) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4362575901) (lf 9371954913417183887446) (lf 4362575901) (lf 4362575901)) (node (lf 2056395) (lf 7969732104954111623176) (lf 2056395) (lf 2056395)) (node (lf 14093884496544365527102) (lf 9003074054247129382960) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1204359) (lf 1157564759124345024) (lf 9076861034940148318264) (lf 1204359)) (node (lf 3288653833) (lf 10200743952) (lf 3288653833) (lf 3288653833)) (node (lf 4362592303) (lf 891797947497889800) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 9002803816279254106120) (lf 6510338135) (lf 6510338135))) (node (node (lf 109961364447364) (lf 3350935) (lf 109961364447364) (lf 109961364447364)) (node (lf 34637770711055) (lf 1135030259721961488) (lf 34637770711055) (lf 34637770711055)) (node (lf 57730333745223) (lf 1044920335768289302) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 8560262104693537964044) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321931657349) (lf 3539321) (lf 86321931657349) (lf 86321931657349)) (node (lf 93089501971846011145191444) (lf 9298239962830412316700) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16040681671) (lf 1130511270958104632) (lf 16040681671) (lf 16040681671)) (node (lf 16040943791) (lf 1153022669743390742) (lf 16040943791) (lf 16040943791))) (node (node (lf 972861642219094152) (lf 12215148598) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362543157) (lf 7527055302971760164908) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061571270) (lf 1130537662727225452) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805189939383) (lf 7969822193439333613606) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630683653) (lf 3227913) (lf 9076861041537218084932) (lf 4630683653)) (node (lf 10920940896786848186376) (lf 1008892084880637968) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 141300197744817) (lf 698136016963354636) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564942040) (lf 7969885227341442498568) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 81000834017453136398098436) (lf 3260743) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781505959783715651750) (lf 138548666662936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119310502125705) (lf 1044925283906158628) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789388489) (lf 8781442890692871716878) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10256777044238889312274) (lf 3539327) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 6936804533563976614036) (lf 117659421818926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 131956429390024) (lf 972885282054144068) (lf 131956429390024) (lf 131956429390024)) (node (lf 141303419363565) (lf 7305658340891777351716) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 990895282651873420) (lf 16912769148) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 105565532881048) (lf 8855446056262632734764) (lf 105565532881048) (lf 105565532881048)) (node (lf 12691792317210438467608) (lf 6124949611188743929864) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1693418338862825560) (lf 9076861025044543668262) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 4764803079) (lf 3391773) (lf 9076861052532334362712) (lf 4764803079)) (node (lf 33538393350157) (lf 783720896249823248) (lf 33538393350157) (lf 33538393350157)) (node (lf 1630403) (lf 140754333827084) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 1153051256106614792) (lf 1990819) (lf 1990819))) (node (node (lf 1215997189231337478) (lf 3375457) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 7583703085) (lf 8855446045267516456984) (lf 7583703085) (lf 7583703085)) (node (lf 15772262603) (lf 882796796832153638) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930637) (lf 9076861011850404134926) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1253401) (lf 112163272884240) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 123157516910646) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443449493) (lf 1130531063107223622) (lf 16443449493) (lf 16443449493)) (node (lf 16175145137) (lf 7969822192339821985828) (lf 16175145137) (lf 16175145137))) (node (node (lf 1351843) (lf 864786796906020910) (lf 1351843) (lf 1351843)) (node (lf 1564827) (lf 9298077846437966217268) (lf 1564827) (lf 1564827)) (node (lf 104576584825608356753915930) (lf 9076464691784659927048) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050138345532) (lf 1153029268558086192) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13356032135) (lf 3440941) (lf 1153056760912593012) (lf 13356032135)) (node (lf 130304812916909) (lf 1008905279020367888) (lf 130304812916909) (lf 130304812916909)) (node (lf 56630687899719) (lf 1130504671472320532) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676933) (lf 6494001588452941152268) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013707411) (lf 3375473) (lf 12013707411) (lf 12013707411)) (node (lf 131954281685164) (lf 7527046286976412385308) (lf 131954281685164) (lf 131954281685164)) (node (lf 112713566560397) (lf 882802294390292528) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167116) (lf 8560181044298291658772) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 48932092846101) (lf 10940022812) (lf 48932092846101) (lf 48932092846101)) (node (lf 9076653869361651925158) (lf 139651399532616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 1130538760896692312) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549861) (lf 9003056033251550101540) (lf 16980549861) (lf 16980549861))) (node (node (lf 1368103) (lf 1144019869408149568) (lf 1368103) (lf 1368103)) (node (lf 8389107765) (lf 698136016694919176) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 9076536749378697986056) (lf 6510321741) (lf 6510321741)) (node (lf 9445881521099734106334) (lf 1153056756349190192) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 155655) (lf 141304359002353) (lf 8560181064089500958776) (lf 155655)) (node (lf 127005875364007) (lf 1135017070347386952) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953559213) (lf 1130485978969063432) (lf 12953559213) (lf 12953559213)) (node (lf 8389369885) (lf 8560036922513145774088) (lf 8389369885) (lf 8389369885))) (node (node (lf 40133852274697) (lf 3457327) (lf 40133852274697) (lf 40133852274697)) (node (lf 8707709976289488486564) (lf 1144014369366392848) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12027736550504384708614) (lf 1044920335634071572) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003074085041038983332) (lf 1153018271025725452) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1220629) (lf 3506545) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 7896026204447548293148) (lf 12148170899) (lf 12148170899)) (node (lf 15906480269) (lf 1044931880975925296) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007367613317292) (lf 6493992586751244533782) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 84628054252196339615170568) (lf 864780749122306076) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1515577) (lf 139651667968076) (lf 1515577) (lf 1515577)) (node (lf 119311441748119) (lf 1130533264412213352) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 1153055656032239652) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 3195139) (lf 8560181070686570725444) (lf 1335443)) (node (lf 3825606693) (lf 963853888912556048) (lf 3825606693) (lf 3825606693)) (node (lf 12953575607) (lf 1130531058946473992) (lf 12953575607) (lf 12953575607)) (node (lf 17114603743) (lf 8560117987306438590472) (lf 17114603743) (lf 17114603743))) (node (node (lf 11476787339) (lf 3522881) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 7895909108658213191704) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 57729259970569) (lf 747687708499165220) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 8781713105571002810380) (lf 16040911015) (lf 16040911015))) (node (node (lf 12147957909) (lf 3416479) (lf 12147957909) (lf 12147957909)) (node (lf 101716973740181) (lf 109962706092076) (lf 101716973740181) (lf 101716973740181)) (node (lf 1071978770662473870) (lf 1044936279022436408) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1974385) (lf 8781623039076013375510) (lf 1974385) (lf 1974385))) (node (node (lf 221203) (lf 13422362691) (lf 221203) (lf 221203)) (node (lf 4362543129) (lf 7527082324569524437036) (lf 4362543129) (lf 4362543129)) (node (lf 9076798001593970114710) (lf 140754334613612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1144050110474928310) (lf 9076626837863919976486) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 13221568645) (lf 3162383) (lf 1153040265150922822) (lf 13221568645)) (node (lf 11611234443) (lf 11677319184) (lf 11611234443) (lf 11611234443)) (node (lf 869299194305118384) (lf 792718755963994124) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925349) (lf 8560262102494514708488) (lf 1925349) (lf 1925349))) (node (node (lf 112711552966797) (lf 3440973) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416622125) (lf 8264925054926368129048) (lf 35737416622125) (lf 35737416622125)) (node (lf 128107668906181) (lf 1130534359360454692) (lf 128107668906181) (lf 128107668906181)) (node (lf 131957033582792) (lf 1153022669206519822) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 100615582834823) (lf 1597456) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857885867424645268) (lf 100067638165556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 1130533261996294212) (lf 14430134419) (lf 14430134419)) (node (lf 17248952559) (lf 1153012775078117412) (lf 17248952559) (lf 17248952559))) (node (node (lf 4362313745) (lf 878297596391964716) (lf 4362313745) (lf 4362313745)) (node (lf 516139) (lf 8855301942174068244526) (lf 516139) (lf 516139)) (node (lf 119311441666201) (lf 9002641686692668473352) (lf 119311441666201) (lf 119311441666201)) (node (lf 1024123) (lf 7305739412282139934768) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4764917767) (lf 3309861) (lf 9076861061328427384936) (lf 4764917767)) (node (lf 90673421184014633310388236) (lf 963864884028997648) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 11953832472922519257092) (lf 1130512367651176462) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047258181) (lf 8559928838321111941132) (lf 7047258181) (lf 7047258181))) (node (node (lf 1140973581) (lf 3514795) (lf 1140973581) (lf 1140973581)) (node (lf 7583834161) (lf 100066027552796) (lf 7583834161) (lf 7583834161)) (node (lf 1679437) (lf 1130531060959739942) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 1153003977911222292) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1677910025) (lf 138551552344080) (lf 1677910025) (lf 1677910025)) (node (lf 135802505339063) (lf 112163071557696) (lf 135802505339063) (lf 135802505339063)) (node (lf 990910679371776148) (lf 1130538759688732742) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16443662515) (lf 9076626836764408348708) (lf 16443662515) (lf 16443662515))) (node (node (lf 3557138469) (lf 918833285130903604) (lf 3557138469) (lf 3557138469)) (node (lf 1400987) (lf 9371909859828724056118) (lf 1400987) (lf 1400987)) (node (lf 1827027) (lf 8559964864919107715080) (lf 1827027) (lf 1827027)) (node (lf 9445872513900345000124) (lf 8560262124484747264048) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358904001) (lf 9076770962947600744504) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 1080976073842098252) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12685058205) (lf 1130494775062216712) (lf 12685058205) (lf 12685058205)) (node (lf 1810637) (lf 6789194527430081380360) (lf 1810637) (lf 1810637))) (node (node (lf 110511187370119) (lf 3359031) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707709976289488437388) (lf 1144019866924613648) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430036103) (lf 140754333892628) (lf 14430036103) (lf 14430036103)) (node (lf 7047274535) (lf 1153022669072302092) (lf 7047274535) (lf 7047274535))) (node (node (lf 10182836931263069331474) (lf 3252619) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 8929043885775664726162) (lf 7896125283639350624284) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1663175) (lf 1071953478740197424) (lf 1663175) (lf 1663175)) (node (lf 13503521126143666995246) (lf 9076590800270807924758) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 119307280507017) (lf 963877533110681628) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825655861) (lf 139652339056726) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 1130537662458789992) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 7969786164642314584102) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 872488965) (lf 3326211) (lf 8560262135479863541828) (lf 872488965)) (node (lf 7046897701) (lf 10469212176) (lf 7046897701) (lf 7046897701)) (node (lf 17114325175) (lf 1130534357481406472) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 9076626821371245559816) (lf 1843297) (lf 1843297))) (node (node (lf 24740957921293) (lf 3227973) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015240155303) (lf 100065759117336) (lf 105015240155303) (lf 105015240155303)) (node (lf 13490512069) (lf 828752501791981604) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 7969669057857863204878) (lf 1908841) (lf 1908841))) (node (node (lf 12147925125) (lf 3539325) (lf 12147925125) (lf 12147925125)) (node (lf 103916265447589) (lf 131952938975276) (lf 103916265447589) (lf 103916265447589)) (node (lf 1843401) (lf 1071957876786708536) (lf 1843401) (lf 1843401)) (node (lf 62129722695729) (lf 9076843001849941131286) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1286173) (lf 14362001475) (lf 1286173) (lf 1286173)) (node (lf 106115288719513) (lf 7527136367765052981292) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287348761) (lf 1130538762373087342) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986815065) (lf 8560262118987189125158) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 11074183301) (lf 3293455) (lf 9076861042636729712710) (lf 11074183301)) (node (lf 15771984011) (lf 13422362640) (lf 15771984011) (lf 15771984011)) (node (lf 1153027620231119024) (lf 1130512367516958732) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925351) (lf 1153040260990173192) (lf 1925351) (lf 1925351))) (node (node (lf 918828892453707914) (lf 3424599) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3288719377) (lf 7084369463003828371480) (lf 3288719377) (lf 3288719377)) (node (lf 14564270217) (lf 1130538757407031332) (lf 14564270217) (lf 14564270217)) (node (lf 16040960235) (lf 7969885230639977381902) (lf 16040960235) (lf 16040960235))) (node (node (lf 118209782145159) (lf 107214061027344) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424767508519) (lf 117659824472116) (lf 65424767508519) (lf 65424767508519)) (node (lf 16443400389) (lf 1107993270875504708) (lf 16443400389) (lf 16443400389)) (node (lf 16175177961) (lf 7969786163542802956324) (lf 16175177961) (lf 16175177961))) (node (node (lf 6509764625) (lf 918828887084204067) (lf 6509764625) (lf 6509764625)) (node (lf 1564861) (lf 7896026217641687826484) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 8707502788712033533960) (lf 778333) (lf 778333)) (node (lf 2089211) (lf 8781478938181588418608) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11208302727) (lf 3309863) (lf 9076897090125446414440) (lf 11208302727)) (node (lf 97318390292645) (lf 864786790262095888) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758963909) (lf 1071941932995690510) (lf 13758963909) (lf 13758963909)) (node (lf 7852564549) (lf 7969669056758351577100) (lf 7852564549) (lf 7852564549))) (node (node (lf 3288473615) (lf 3342691) (lf 3288473615) (lf 3288473615)) (node (lf 132503030849709) (lf 117658213859356) (lf 132503030849709) (lf 132503030849709)) (node (lf 12249124504285601153092) (lf 1130534359494672422) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104396091597) (lf 7969822183543728963604) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 48929945346057) (lf 10201096216) (lf 48929945346057) (lf 48929945346057)) (node (lf 100617327796375) (lf 138551351017536) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269854576788) (lf 1044953871208480856) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 9224480056519836713138) (lf 7969885242734605287460) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 125906229502117) (lf 1144013269854871604) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548349) (lf 8855446071655795523656) (lf 1548349) (lf 1548349)) (node (lf 1728715) (lf 6125057697579801018376) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902529118) (lf 9003056039848619868208) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1335429) (lf 141304224555201) (lf 9003056044246666379320) (lf 1335429)) (node (lf 2617548809) (lf 1135039058432458864) (lf 2617548809) (lf 2617548809)) (node (lf 16980091037) (lf 1130504670667014152) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 8560081958509419560968) (lf 14832738461) (lf 14832738461))) (node (node (lf 109960357789828) (lf 3506487) (lf 109960357789828) (lf 109960357789828)) (node (lf 61026184060943) (lf 1135019264605519888) (lf 61026184060943) (lf 61026184060943)) (node (lf 48933166964805) (lf 828747553654112278) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798663) (lf 7969885229540465754124) (lf 7986798663) (lf 7986798663))) (node (node (lf 10268876947) (lf 3449251) (lf 10268876947) (lf 10268876947)) (node (lf 64325255864357) (lf 9371909845535072895004) (lf 64325255864357) (lf 64325255864357)) (node (lf 1958087) (lf 140749300785200) (lf 1958087) (lf 1958087)) (node (lf 140203907735727) (lf 8560117995003019984918) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 119309428007061) (lf 13087637548) (lf 119309428007061) (lf 119309428007061)) (node (lf 466999) (lf 138554572243056) (lf 466999) (lf 466999)) (node (lf 135804116164759) (lf 140754334580840) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310323415) (lf 9076590809066900946982) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 8781695121958818873412) (lf 1409392645)) (node (lf 7046832137) (lf 819740897712504848) (lf 7046832137) (lf 7046832137)) (node (lf 11806208975238779568176) (lf 1130538755527983112) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101305049) (lf 8560172030501967134728) (lf 15101305049) (lf 15101305049))) (node (node (lf 80999653353768227677749252) (lf 3162439) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218744414351) (lf 117657945423896) (lf 96218744414351) (lf 96218744414351)) (node (lf 15638012103) (lf 1130512369127571492) (lf 15638012103) (lf 15638012103)) (node (lf 925801) (lf 7969786151448175050766) (lf 925801) (lf 925801))) (node (node (lf 47832446984211) (lf 3441023) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702591025301) (lf 105564793733166) (lf 134702591025301) (lf 134702591025301)) (node (lf 16174915785) (lf 140754334187576) (lf 16174915785) (lf 16174915785)) (node (lf 1657386792662138928) (lf 6494001601647080685604) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 846763051944411276) (lf 15033983072) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864792845495992472) (lf 7896125292435443646508) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288969) (lf 140754334695542) (lf 6510288969) (lf 6510288969)) (node (lf 7852597305) (lf 8781695105466144456742) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1006706695) (lf 3211543) (lf 9003056061838852423768) (lf 1006706695)) (node (lf 59926403964965) (lf 16107044880) (lf 59926403964965) (lf 59926403964965)) (node (lf 614467) (lf 1062934733606715404) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1153049057083326472) (lf 1990891) (lf 1990891))) (node (node (lf 25839664226311) (lf 3391835) (lf 25839664226311) (lf 25839664226311)) (node (lf 62125695688721) (lf 7896125281440327368728) (lf 62125695688721) (lf 62125695688721)) (node (lf 1663051) (lf 1130500274633703462) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 9076770939857856561166) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7896026202252887867526) (lf 107215269134352) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 105565330604086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832836757) (lf 972886381565771846) (lf 14832836757) (lf 14832836757)) (node (lf 16175177905) (lf 9002803831672416895012) (lf 16175177905) (lf 16175177905))) (node (node (lf 303139) (lf 1080971124496269356) (lf 303139) (lf 303139)) (node (lf 2056381) (lf 8855301945472603127860) (lf 2056381) (lf 2056381)) (node (lf 778323) (lf 7969660047360073564168) (lf 778323) (lf 778323)) (node (lf 14020088513050675347548) (lf 7305793455477668479024) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13355835527) (lf 3522857) (lf 9076897092324469669996) (lf 13355835527)) (node (lf 97318390243469) (lf 864790088797028368) (lf 97318390243469) (lf 97318390243469)) (node (lf 15369543813) (lf 1130494775867523092) (lf 15369543813) (lf 15369543813)) (node (lf 15638241477) (lf 6789140486433576091660) (lf 15638241477) (lf 15638241477))) (node (node (lf 3288473609) (lf 3162479) (lf 3288473609) (lf 3288473609)) (node (lf 1080969475564880044) (lf 139648446742556) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12249124504285601103884) (lf 140754334040102) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 139104127590573) (lf 7969876226739257507860) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5972893717) (lf 900827138058944536) (lf 5972893717) (lf 5972893717)) (node (lf 135802505322663) (lf 123158724870216) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254295) (lf 1071975468972752984) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549875) (lf 1153040262869221412) (lf 16980549875) (lf 16980549875))) (node (node (lf 1026915284114751620) (lf 963875884313002048) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8389140541) (lf 9298240000213807661152) (lf 8389140541) (lf 8389140541)) (node (lf 1663131) (lf 8560027915313891016712) (lf 1663131) (lf 1663131)) (node (lf 115457101795695841518534718) (lf 9076861030542101807152) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335431) (lf 1157564759124213952) (lf 1153051259327840312) (lf 1335431)) (node (lf 7046832167) (lf 774702701744422928) (lf 7046832167) (lf 7046832167)) (node (lf 8523358271) (lf 1130512367248523272) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 1153018270757289992) (lf 8523620447) (lf 8523620447))) (node (node (lf 1006739467) (lf 3375425) (lf 1006739467) (lf 1006739467)) (node (lf 61026049777679) (lf 1135039055815114768) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933166964745) (lf 1130531059885998102) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 8707836057283482812428) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516339658901) (lf 3187075) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593337380) (lf 95669054717996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 13624729743) (lf 891813891691561016) (lf 13624729743) (lf 13624729743)) (node (lf 17114718439) (lf 1153029266813255702) (lf 17114718439) (lf 17114718439))) (node (node (lf 972878684850667668) (lf 12886237248) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 3825639449) (lf 7895990184446622285868) (lf 3825639449) (lf 3825639449)) (node (lf 8191327264458147414166) (lf 1108015258624950299) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050111280365782) (lf 8560118003799113007142) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 4630814725) (lf 3326217) (lf 1153051260133146692) (lf 4630814725)) (node (lf 1400875) (lf 1080949679992307728) (lf 1400875) (lf 1400875)) (node (lf 106115557171377) (lf 1130484879725854732) (lf 106115557171377) (lf 106115557171377)) (node (lf 843811) (lf 8560181037701221892104) (lf 843811) (lf 843811))) (node (node (lf 95118293049483) (lf 3342663) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959783715651726) (lf 139648178307096) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128106595147913) (lf 1130531060825522212) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 1153018271159943182) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 84023517546404981246148614) (lf 107212852920336) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759972) (lf 123156980039726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761491) (lf 1130522266879852612) (lf 1761491) (lf 1761491)) (node (lf 16175194349) (lf 7969741127546529169444) (lf 16175194349) (lf 16175194349))) (node (node (lf 8117414155484147122316) (lf 16912449603) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516157) (lf 9298167914032467279916) (lf 516157) (lf 516157)) (node (lf 15101272279) (lf 7305541231908302716936) (lf 15101272279) (lf 15101272279)) (node (lf 1693418338862825528) (lf 1153051258119880742) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1543626759) (lf 3490077) (lf 1153052360986968152) (lf 1543626759)) (node (lf 59926672416781) (lf 810742494416699408) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663171) (lf 738675560569667598) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1153056753664835592) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745222795) (lf 3408225) (lf 11745222795) (lf 11745222795)) (node (lf 35737416605713) (lf 9298167903037351002136) (lf 35737416605713) (lf 35737416605713)) (node (lf 13758980235) (lf 1130511269750145062) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930605) (lf 1153052356020912142) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1677910037) (lf 117653515821072) (lf 1677910037) (lf 1677910037)) (node (lf 101717107957911) (lf 131953610063926) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443482309) (lf 1062958374113345606) (lf 16443482309) (lf 16443482309)) (node (lf 17248952497) (lf 8560118002699601379364) (lf 17248952497) (lf 17248952497))) (node (node (lf 1368227) (lf 1008901984982138926) (lf 1368227) (lf 1368227)) (node (lf 2056383) (lf 9298239976024551850036) (lf 2056383) (lf 2056383)) (node (lf 1827037) (lf 1153002877594271752) (lf 1827037) (lf 1827037)) (node (lf 141304224719085) (lf 7969885249331675054128) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 7305658333200028598407) (lf 3457325) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304007577741) (lf 1080962874132037648) (lf 130304007577741) (lf 130304007577741)) (node (lf 47833655336967) (lf 882790749048438804) (lf 47833655336967) (lf 47833655336967)) (node (lf 15906676901) (lf 6789149493632830849036) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161191059) (lf 3408241) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 7895981168451274506268) (lf 1466419) (lf 1466419)) (node (lf 130305886871693) (lf 1130511270421233712) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167084) (lf 8560262109091584475156) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3825410057) (lf 10469531676) (lf 3825410057) (lf 3825410057)) (node (lf 9076653869361651925142) (lf 117661435084876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 140751984590875) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664461493) (lf 9076843009546522525732) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3691372583) (lf 963880282359513160) (lf 3691372583) (lf 3691372583)) (node (lf 4094009373) (lf 1130481580922486792) (lf 4094009373) (lf 4094009373)) (node (lf 8389402717) (lf 1153011673687425032) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099734106302) (lf 7305793459875714990136) (lf 9445881521099734106302) (lf 9445881521099734106302)))))) (node (node (node (node (node (lf 155659) (lf 141304359002337) (lf 9076689898154307928120) (lf 155659)) (node (lf 819750800901554310) (lf 1144024269602144328) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12953559197) (lf 738675560167014408) (lf 12953559197) (lf 12953559197)) (node (lf 1843421) (lf 8707610875103090622472) (lf 1843421) (lf 1843421))) (node (node (lf 4899086345) (lf 3391797) (lf 4899086345) (lf 4899086345)) (node (lf 8707655931444491223180) (lf 1008911876090232848) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430052551) (lf 1130531059751780372) (lf 14430052551) (lf 14430052551)) (node (lf 1892455) (lf 8560117989505461846028) (lf 1892455) (lf 1892455))) (node (node (lf 29139004497941) (lf 3539313) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308936883) (lf 8264961085922410414108) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 1130531061630828592) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 6789194535126662774806) (lf 1957999) (lf 1957999))) (node (node (lf 84122774184073) (lf 878307490923020316) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558581) (lf 123159664394326) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610110881991) (lf 1071984265065775208) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800663) (lf 1153056755543883812) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597587) (lf 3219847) (lf 8707755023276515573828) (lf 1597587)) (node (lf 3288637449) (lf 1008889885857349648) (lf 3288637449) (lf 3288637449)) (node (lf 12953575599) (lf 1062934733338279944) (lf 12953575599) (lf 12953575599)) (node (lf 1827031) (lf 8707691939896383438856) (lf 1827031) (lf 1827031))) (node (node (lf 13624270987) (lf 3547567) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510375) (lf 94568200896536) (lf 97318524510375) (lf 97318524510375)) (node (lf 57730333745161) (lf 1130494776941264932) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 9003074034455920082956) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339626117) (lf 3441021) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 112161729380396) (lf 99517816152213) (lf 99517816152213)) (node (lf 1679561) (lf 1130531062167699512) (lf 1679561) (lf 1679561)) (node (lf 62129856946281) (lf 9076770944255903072278) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1286299) (lf 13423370312) (lf 1286299) (lf 1286299)) (node (lf 466969) (lf 8264952087519248678956) (lf 466969) (lf 466969)) (node (lf 1777753) (lf 1099009161364930670) (lf 1777753) (lf 1777753)) (node (lf 7986913385) (lf 1153022670817132582) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 10000375941) (lf 3211535) (lf 8707908146763358076998) (lf 10000375941)) (node (lf 15772000427) (lf 12080021520) (lf 15772000427) (lf 15772000427)) (node (lf 9445602264933595545776) (lf 828747552983023628) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1990885) (lf 8707836055084459556872) (lf 1990885) (lf 1990885))) (node (node (lf 774704907278172292) (lf 3457357) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941189365777) (lf 6715425574329711493144) (lf 26941189365777) (lf 26941189365777)) (node (lf 119310502109321) (lf 1098968479434702884) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957033566408) (lf 7305793436785970806798) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 118207768879239) (lf 94568939094032) (lf 118207768879239) (lf 118207768879239)) (node (lf 1499191) (lf 105565196386356) (lf 1499191) (lf 1499191)) (node (lf 14564352197) (lf 1071964473856475204) (lf 14564352197) (lf 14564352197)) (node (lf 141303419363505) (lf 6789194542823244169252) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 6509797393) (lf 810742501865848876) (lf 6509797393) (lf 6509797393)) (node (lf 417835) (lf 8855446057362144362542) (lf 417835) (lf 417835)) (node (lf 15101272265) (lf 7305550239107557474312) (lf 15101272265) (lf 15101272265)) (node (lf 1040507) (lf 7969822198936891752496) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4765048839) (lf 3211559) (lf 1153051262549065832) (lf 4765048839)) (node (lf 90673421238059478307651596) (lf 1008900880973791248) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 97926681079912863791333380) (lf 1044920335231418382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 8707502790911056789516) (lf 7852630117) (lf 7852630117))) (node (node (lf 26939175854093) (lf 3162467) (lf 26939175854093) (lf 26939175854093)) (node (lf 7583703057) (lf 105563585773596) (lf 7583703057) (lf 7583703057)) (node (lf 59928551710789) (lf 1062940781927301158) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639757) (lf 6125057704176870785044) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 3825410071) (lf 139648916504592) (lf 3825410071) (lf 3825410071)) (node (lf 101717107859607) (lf 117660629778496) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269854691476) (lf 140750777180230) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16577880275) (lf 1153022670682914852) (lf 16577880275) (lf 16577880275))) (node (node (lf 29140078338053) (lf 963869282075697204) (lf 29140078338053) (lf 29140078338053)) (node (lf 2056363) (lf 9371954895824997842998) (lf 2056363) (lf 2056363)) (node (lf 1827019) (lf 8707538817509052563464) (lf 1827019) (lf 1827019)) (node (lf 9445872513899808129212) (lf 9076770958549554233392) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1106053) (lf 141304358772929) (lf 1153040264211398712) (lf 1106053)) (node (lf 8486322024707295297670) (lf 1135019267223158860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16980091061) (lf 792718755695558664) (lf 16980091061) (lf 16980091061)) (node (lf 2072797) (lf 7231916385199915925512) (lf 2072797) (lf 2072797))) (node (node (lf 110511187370117) (lf 3408183) (lf 110511187370117) (lf 110511187370117)) (node (lf 1433647) (lf 1008916274136809488) (lf 1433647) (lf 1433647)) (node (lf 15503777927) (lf 738675561106538518) (lf 15503777927) (lf 15503777927)) (node (lf 7986864231) (lf 7305793435686459179020) (lf 7986864231) (lf 7986864231))) (node (node (lf 10182836931263069331460) (lf 3375481) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1482805) (lf 8265060165114212745244) (lf 1482805) (lf 1482805)) (node (lf 1958091) (lf 1130537658700693552) (lf 1958091) (lf 1958091)) (node (lf 13503584176538450182190) (lf 1153018271696814102) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 119309428007063) (lf 1080971123422527516) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362543159) (lf 131956428636256) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415255) (lf 1108013062084804712) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975031351) (lf 8560081975002093977638) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 8707836088069808390212) (lf 1409359877)) (node (lf 7046733833) (lf 774704900767711248) (lf 7046733833) (lf 7046733833)) (node (lf 17114325167) (lf 1098963530357309448) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457348696) (lf 1153022668803866632) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42333143965709) (lf 3260741) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524477583) (lf 105563317338136) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595147973) (lf 1130504672546062372) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161895) (lf 9076473702282449567758) (lf 7584161895) (lf 7584161895))) (node (node (lf 6641530511650192507012) (lf 3359103) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447573) (lf 138550008840236) (lf 103916265447573) (lf 103916265447573)) (node (lf 1974473) (lf 1130534360702631992) (lf 1974473) (lf 1974473)) (node (lf 1657386792662171752) (lf 1153049058022850582) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1946329101) (lf 15033172003) (lf 1946329101) (lf 1946329101)) (node (lf 106115288703129) (lf 8265006130714777223212) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973401673) (lf 1130538762775740532) (lf 5973401673) (lf 5973401673)) (node (lf 7986815033) (lf 8707836071577133973542) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 13221666949) (lf 3195157) (lf 1153051260267364422) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 13690830864) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1153027620096901296) (lf 1044920335097200652) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990887) (lf 8707908112678497615880) (lf 1990887) (lf 1990887))) (node (node (lf 918828892453707908) (lf 3490135) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7583703087) (lf 7896026202248525037592) (lf 7583703087) (lf 7583703087)) (node (lf 15638012041) (lf 140748495478820) (lf 15638012041) (lf 15638012041)) (node (lf 15906726091) (lf 8560181040999756775438) (lf 15906726091) (lf 15906726091))) (node (node (lf 819738705199775878) (lf 98966985670672) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 65424633258023) (lf 123157382692916) (lf 65424633258023) (lf 65424633258023)) (node (lf 14161584277) (lf 1130538759554515012) (lf 14161584277) (lf 14161584277)) (node (lf 132507057856689) (lf 8560081973902582349860) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6510092313) (lf 918828892922937388) (lf 6510092313) (lf 6510092313)) (node (lf 1548467) (lf 7379562419573154644020) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 9076437670186895654920) (lf 761939) (lf 761939)) (node (lf 2056435) (lf 9002839867066505691184) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355786375) (lf 3326247) (lf 1153055660595642472) (lf 13355786375)) (node (lf 97318390292621) (lf 918829986595848208) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713432342661) (lf 1130534357884059662) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 9076473701182937939980) (lf 6778560549) (lf 6778560549))) (node (node (lf 1140957193) (lf 3359083) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607919) (lf 123155772080156) (lf 132504104607919) (lf 132504104607919)) (node (lf 12249052438445024641036) (lf 1130537658029604902) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104396091565) (lf 8560117993903508357140) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 48932092846103) (lf 13087473688) (lf 48932092846103) (lf 48932092846103)) (node (lf 135801968418983) (lf 139650862661696) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 1130531064315183192) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 8560181053094384680996) (lf 2007157) (lf 2007157))) (node (node (lf 125906229436549) (lf 1144021519816441908) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362575925) (lf 8855446073854818779212) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 6493992579054663139336) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902529086) (lf 9076843016143592292400) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1597573) (lf 141303419248833) (lf 9076843020541638803512) (lf 1597573)) (node (lf 7046750245) (lf 1144052852273938499) (lf 7046750245) (lf 7046750245)) (node (lf 1564735) (lf 882790748243132424) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 8707655911099364409352) (lf 16980353181) (lf 16980353181))) (node (node (lf 900803497552822404) (lf 3359035) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 25841409253391) (lf 1144026463994478608) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259987013) (lf 1130504671606538262) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 8560181039900245147660) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516339626131) (lf 3473785) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864341) (lf 8855446047466539712540) (lf 64325255864341) (lf 64325255864341)) (node (lf 1630351) (lf 140754334122032) (lf 1630351) (lf 1630351)) (node (lf 16175194287) (lf 8781478923887937257494) (lf 16175194287) (lf 16175194287))) (node (node (lf 119309428007049) (lf 11678277678) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825655833) (lf 6641611587432091074604) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068487) (lf 1071986464089030764) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310323383) (lf 1153018272770555942) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2483134469) (lf 3178761) (lf 9076843027138708570180) (lf 2483134469)) (node (lf 7046897673) (lf 864776894657298448) (lf 7046897673) (lf 7046897673)) (node (lf 106115691389105) (lf 140747891343368) (lf 106115691389105) (lf 106115691389105)) (node (lf 17248821469) (lf 8707745983091911983112) (lf 17248821469) (lf 17248821469))) (node (node (lf 81000833945388945089052676) (lf 3211591) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403384938639) (lf 123155503644696) (lf 131403384938639) (lf 131403384938639)) (node (lf 13490512009) (lf 972867689868099620) (lf 13490512009) (lf 13490512009)) (node (lf 7584161865) (lf 8560081961807954444302) (lf 7584161865) (lf 7584161865))) (node (node (lf 10256632912558071889926) (lf 3473791) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103915996881045) (lf 109962840309806) (lf 103915996881045) (lf 103915996881045)) (node (lf 16175079629) (lf 891820488761327684) (lf 16175079629) (lf 16175079629)) (node (lf 1657386792527921200) (lf 6789149506826970382372) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 990878240020267148) (lf 16107462768) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 101717040857240) (lf 8265060173910305767468) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510288921) (lf 5239505895649074839560) (lf 6510288921) (lf 6510288921)) (node (lf 7852466233) (lf 9003056034351061729318) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1543577607) (lf 3277079) (lf 9076843038133824847960) (lf 1543577607)) (node (lf 26941055082509) (lf 16912449552) (lf 26941055082509) (lf 26941055082509)) (node (lf 680003) (lf 1071941932861472780) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 9003074032256896827400) (lf 1925283) (lf 1925283))) (node (node (lf 9961448974183116652550) (lf 3440987) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362477613) (lf 9298077831044803428376) (lf 4362477613) (lf 4362477613)) (node (lf 7181279307) (lf 828753601303609382) (lf 7181279307) (lf 7181279307)) (node (lf 1941613) (lf 1153040261392826382) (lf 1941613) (lf 1941613))) (node (node (lf 963870386017198214) (lf 109964249595920) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 93696104703966975552176150) (lf 109963377180726) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16443449541) (lf 1130522267014070342) (lf 16443449541) (lf 16443449541)) (node (lf 17248952553) (lf 9076590807967389319204) (lf 17248952553) (lf 17248952553))) (node (node (lf 319523) (lf 1135001675037114412) (lf 319523) (lf 319523)) (node (lf 1564851) (lf 9298023803242437673012) (lf 1564851) (lf 1564851)) (node (lf 778315) (lf 8559955857719852957704) (lf 778315) (lf 778315)) (node (lf 14020088513050675347516) (lf 7969876242132420296752) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11208417415) (lf 3375405) (lf 1153055660864077932) (lf 11208417415)) (node (lf 130304007577765) (lf 900818886352863248) (lf 130304007577765) (lf 130304007577765)) (node (lf 8412634141899923931268) (lf 792718756500865044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 8560027917512914272268) (lf 15638241445) (lf 15638241445))) (node (node (lf 1543675923) (lf 3211631) (lf 1543675923) (lf 1543675923)) (node (lf 131953275027628) (lf 6641602571436743295004) (lf 131953275027628) (lf 131953275027628)) (node (lf 13758980293) (lf 828759098861748272) (lf 13758980293) (lf 13758980293)) (node (lf 130307497500845) (lf 8560172037099036901396) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 31337759285257) (lf 918817891968114712) (lf 31337759285257) (lf 31337759285257)) (node (lf 135801968320663) (lf 131954818023496) (lf 135801968320663) (lf 135801968320663)) (node (lf 47834326425623) (lf 1130534362850115672) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664576181) (lf 8707908128071660404772) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1026919682161262724) (lf 1080969474624847936) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4094074925) (lf 698134917183275016) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956932425629850) (lf 8707601867903835865096) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358953199) (lf 1153051258790969392) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1597575) (lf 1157564758318907584) (lf 1153052358839484472) (lf 1597575)) (node (lf 3825524745) (lf 783709901133381648) (lf 3825524745) (lf 3825524745)) (node (lf 4228309039) (lf 972862740790706184) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 7231952413996934955016) (lf 8523604055) (lf 8523604055))) (node (node (lf 9597722763) (lf 3408193) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943850287122169894) (lf 1144052852273938448) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729259986953) (lf 1062934734277804054) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 9076770938758344933388) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537345173) (lf 3219847) (lf 10537345173) (lf 10537345173)) (node (lf 93091568025198314593337364) (lf 98967589650476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16040681615) (lf 1130512370469748792) (lf 16040681615) (lf 16040681615)) (node (lf 16040911023) (lf 8560181045397803286550) (lf 16040911023) (lf 16040911023))) (node (node (lf 972878684850667656) (lf 12885450816) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 466997) (lf 8264925065921484406828) (lf 466997) (lf 466997)) (node (lf 9076798002144061571222) (lf 1108015261108060268) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050111280365750) (lf 8707691956389057855526) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 9463472261) (lf 3195149) (lf 8560262136579375169606) (lf 9463472261)) (node (lf 3154485291) (lf 1134992876326060048) (lf 3154485291) (lf 3154485291)) (node (lf 141300197728441) (lf 738675560435449868) (lf 141300197728441) (lf 141300197728441)) (node (lf 942187) (lf 8707754990291166740488) (lf 942187) (lf 942187))) (node (node (lf 112710479093899) (lf 3424585) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 7084324427007554584600) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564270277) (lf 1062939682415673380) (lf 14564270277) (lf 14564270277)) (node (lf 131957033582820) (lf 8560117990604973473806) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10256777044238889312262) (lf 286736) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9002857885867424759956) (lf 131953073193006) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1990867) (lf 1044942876092203076) (lf 1990867) (lf 1990867)) (node (lf 141303419363561) (lf 8560036937906308562980) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1946361873) (lf 17046986878) (lf 1946361873) (lf 1946361873)) (node (lf 499763) (lf 9371954890327439704108) (lf 499763) (lf 499763)) (node (lf 14564384969) (lf 7969624018563054534664) (lf 14564384969) (lf 14564384969)) (node (lf 1693418338862694456) (lf 1153052357631524902) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 2617368583) (lf 3211553) (lf 9076897081329353392216) (lf 2617368583)) (node (lf 59926403915789) (lf 864785690750451728) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728707) (lf 747682759824424974) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 5534662810227242549260) (lf 1876069) (lf 1876069))) (node (node (lf 11745222791) (lf 3440993) (lf 11745222791) (lf 11745222791)) (node (lf 62126769446957) (lf 94568469331996) (lf 62126769446957) (lf 62126769446957)) (node (lf 1925323) (lf 1130512369261789222) (lf 1925323) (lf 1925323)) (node (lf 62129722466349) (lf 6789077440436839301140) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13745439023113) (lf 123156241842192) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669491) (lf 138550679928886) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832672917) (lf 1130533262130511942) (lf 14832672917) (lf 14832672917)) (node (lf 1990771) (lf 8707691955289546227748) (lf 1990771) (lf 1990771))) (node (node (lf 1400995) (lf 864790095440904244) (lf 1400995) (lf 1400995)) (node (lf 1466539) (lf 7896107283534492270646) (lf 1466539) (lf 1466539)) (node (lf 1810643) (lf 6493929528659879837704) (lf 1810643) (lf 1810643)) (node (lf 141304224653533) (lf 8560181059691454447664) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1122313) (lf 3506477) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 1135006070465789968) (lf 103915460010125) (lf 103915460010125)) (node (lf 12027664485213765386246) (lf 891797948303196180) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547845) (lf 8707610877302113878028) (lf 16443547845) (lf 16443547845))) (node (node (lf 12013723795) (lf 3441009) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 8264916049926136627228) (lf 3691421747) (lf 3691421747)) (node (lf 14832738501) (lf 891809493645049904) (lf 14832738501) (lf 14832738501)) (node (lf 8855504637150434525356) (lf 1153040261795479572) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5972893705) (lf 13087506460) (lf 5972893705) (lf 5972893705)) (node (lf 9076626847213796245654) (lf 123158993305676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511405016791359471638) (lf 140751985139800) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16980549813) (lf 1153049058962374692) (lf 16980549813) (lf 16980549813))) (node (node (lf 56628540203047) (lf 963880277192015939) (lf 56628540203047) (lf 56628540203047)) (node (lf 8389107757) (lf 698139315229851656) (lf 8389107757) (lf 8389107757)) (node (lf 6510321693) (lf 6494001586253917896712) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099733975230) (lf 7969876246530466807864) (lf 9445881521099733975230) (lf 9445881521099733975230)))))))
set_option maxRecDepth 524288 in
private def p32968 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43a445b51d78f421e8c35085d09047208c45445898caa1c8a2c2c5890b0a17da2d1c4510cda11a22d0c5a10bca168a8eac5c12259474e2288065092e15e48e891d3027904e622984830272474e8de88ba95a705b42b98ad2a3a31a542bc8482a39f06348e6c06b012d0e06353806f09210dfe1bf83d70701472e01f918ca393017409c51c78ce61b0a8e2c90d1091470e2c68490a383004c007814ea37f003c0a851bd91f2215a1a2c4d101310d061a283cf068146ee31384870b35439e03d90e6a373047c3088566a1ef10bc87b51b7898219d435e415782ae2f5c1ff8ba282af0fd41f783f11755054e0ab801b02a546d60ed804903e146ce1d383a315911c1607c812e8e031c143228700a363133431d51af8f8a180405891410dc2099c8d6c92910fb240c43e51ab925a42bc440c8a7110146a634181f8a34f18440db51a58a9e17da8d1c09f018d46863b18782a33f1d8c33f8782a337466c55c519d92d6072c4ce519b83962daa8ccc42b06f1465e07c8150a32b190c8c9c6450e45425e55481cd16790a8e15187c7212d06ee0d386110375464604f80e0a31f189c2fb518d813e032a3d2c7cd0f9620723d0c7a10c9e1e928c5c11922fd462655c9187839a2e3a8c1caf1037e2ae227ac42709e924ee89e9182913324ec1e588a7113146161aa8935112324544485183956e46060df8aeea2ff184483f517da2f645f40e88aaea2fb2adc8bdc1cd03962da28bcc79f0f3a0ddc2ce517786d616728bac1a7037545ce8b981cb038a2a828b9caaf037e2b9a8b8c09f019144d60d581a701913f467e89134a2df077c1228028a2db30bc3d48c1e916b109c2224823904622d4240516b803a197282fc6970903114c2405021a0421ed43d9900ca04340843dc905ea2d3114c0338482921723e4485516786060faa3d5c7ab0f5240228b2c1dd0d4a19728b1c91f107145862a385f6a2bf22d448e8836a2bb090c15c508f8f8a423a3b3c65d0f9e1d9c2fb515b8d321afa432c1d510ca07a28acc41b0869244e49387bf105f20bc489446788a2119a8abc91d11691f5e3e287d69dbf05c40b2817d1dbd45562a485f6a2a732ec1088ce28fab1f143ea5151990a05c40ae8c2300d6326a8a7cc71180605745ff4c7182e20594638514d8f8a0fec3eb514b8d321af28a4c243014a0382067c77f0fc903360668011019d451e3bd87750cb945163e387870fd945061ff86e10fb51f9e3e684290c4a203c3ff86a1081218243f386cd089d1746312914089eb090c17582bc89e313c42e884f4a287180436d908ea2831f34407913f8852200289ec1cd038e2a8289dc6130fcd113e3e587e50fce1d8c33c865c889b076c0218681066607da04dc44f079a113204cc09b001e0262413c06b013120960068827104944e605184f9019544de84588daa1970bac86551359fca3f243d88fee9fa33f447e387af1fcd3f463dc87ad1fa144ce2178802a26319dc360512f83ba44ba887c45b221d44be1b3820ca25b14f42cf512b8eb612d4362455d8a9a15742fb512983ba1a7c105512786ee4442892c0a5056a0382891c6730d7d44861b587a2a23f0c2c1f5511d88b612d434e8490a2370c0c1bd511981f20552401c7cd1005445e22c81db00a200a2637c53d0bed23d630685f6909f247c4274593923a23d2289c50d0a26164c2fb4c6d98de31b42fb51158d06014423b48b191b222c2889c75b05f144463b187a2a21f16342598490a21b03ec1f540a9835602a2156c2ad054e0faa469c8f911a5442e28b85150579442647d8736a20f1aa4106420f83ba083a882c0ff029d440e07c814e90bb182c42e5101882206e287fc129023200a287ec115024600a287dc243057906e630881b8a1f318342b250e5834e439287bc7cd0c561c8440050f583ba1aac10750f3880e112a878c8ad1083243442050ef8812112a871c1a721c543b6457885191f22142875c7cb0fcd43a648f88aaa1cf1aac10648cb9262232a43cc92510f1233e47288cea1bb069c86e50e58c2a438e20381ba90cb22c446c8864a1c3184c28550df880a4302841c6152105437630b90dc8ffb1f343fe50dd882a06ea86dc77107f61f6286cc6b503ca3d3a86bc6cd0df924064808732a1ab222448a8926a1a7090c15d50d18d361af2867c6730f06193c35e46c78c861e7a362c6c50c861b1a497c8fd0e6d2406497893111f520c64188900a15b0ff485650cda1162482865c405088942e61fc90b8a1930ebc84350c7870643161ef82bea187077c0f083eaa183090c14450bf8292066a85ec7cb08261be43f450bb8d6a1cd284dc7c5213542e63e286050ee21f6284ec4192139216e492885aa16f429421a50b5913e221e4928886a167117422f85f6a163423439b50af8dba099a856c6050dba1f6a855c3032153090c20583eaa14f1f141cd8771086a1f5c852c923113d428e5748ab116924286206811d20fd427e0e28a4ca13b0bfc1aa509b8c0a1f6284cc1250341229649d8435106b20d445248e79046239c32050978fe624dc442c9031109425615188fb110724c4441509381f200a2848c53d0acd423e39987db211b23f4491c9251245422e498892ea1130f3c1bd508788061112842c92f12622272841c1a7018a217620881ba906720cc42e5081882a185c0dcc1a7023e06e283fc1a7037141f636a83e50bed) (ReplayFast.packedGroup 6 0x111a907c06123fa0a5490752a786060cea952c6a904154a8e2b0833ca543092c32e485781b6215c09f529f8c9a1bea94ec0a1049d036e02e80daa5371ee47a352998f663d52878c669013a00e412e80b921e2119a94bc6990ce24a5639c86bea52708747b851c981ee4722948c67322b54a3e2b98a50a51b1d0c8ad528b851e0bda944c69b23e14a1e0b4857314494a1621683ea8e8f110c3a382f8a507110c17d486d90da0802940c3350ac549fe3038564a4fb16dc2d58a24a4f70f341c15267a4ce036293cc04524ef19d423b52758d361b0a939c40720fd49c601d85a2a4df00fc04a526d8e7e1af2935c06d0129481e9038f5d1e6e08747a352698c2a06da933d1c5105147668ec8482a4cb01b48fb526388ee19fc2b35261872a2d5a3acc7590d89497e0379142a4bb13740544cb5996632d42fb400da37a0032863c42b218d496e0358150a4b343a423452578d46124292ac18b012d494633d8476a4931b14915c8170135484e30581b6a40f481c11082331e69481e7a782191e7d47de15891d18d4a082a8d7c6730ad10426084918190a200328bcc6710d7945163558490a2871a74248514182c6481a86dc6a922f104e60328138a15f1f148a145898d421622856c17524252b4e24e8ad2a13b0ffc8d7507d8fa241f2498c3ff215d249622c9250923f00fc04849158d3248aa1b2c72906c9240e33891f691df114c8e847ab8f4e1eaa476c1cd230123ae3e29140819f1f2c06747e78fce1742472c61f228907a60ea81e88367068c0d9446388a2118a232c45108c911ae228846a91c70e1c84e420183ae0802241c45309051fbe3e387ee8feb1f1c3fa47f18f8e1fc23f6c7c70fd923663e290ac91ab1f1486d47d98f8a1f62242c45309091f6e3e287da8fe71f1c3f948a78942492243ac8a710e9232647288e291832394464489b91ca230242cc8e510b120b644d882c907b226c41e484d91b22132463c903118d21ce4818872917f245445f4889922a2222438c91510e1176e49285da9187249446146cb92621b2a446c931111920fe48f883e8d9723bc365464191da1902415c8eb0c81176e46a85da801b20ac006482990520032416c82d0019494e32a86fca34f069c8d351fd80c247f21a2c19706890e0622d8380a3f312748fc51a983b646a282fc06720bd44ee3e5913aa197109c865513f8f9a44fa897c077225d443e03c910ea2631a7c898512580e6449242ec1a710b9040e0d481028edb1f3c3b6424f83be093a3fdc7cd0ff51ffe3e687fe90031f34400420b83ba082a104c1dd041106d60d381b4836f069c0db41bd834e06f20fcc1db03f107de0ed81f683e7076c0f941f583b607d2103c1dd040d1b563e886d48fcb1f2c3f247e38f961f8a248c45b09210c360f0830c83e3076c0f847e98f961fa284dc401213511de22c8476a20f01dc88351338c5644ca916c6a72459478603b91e0a40301cc90050f580f643d288ac459222942f630990bca4a3140c23b524f87be0f641bd524d8a7a166a413c18b104d23e603681dd055e082a146c4e10bed0a1e14383d10519215e42b88f91095235e25088d6a497027406c52498076235a923c12f0042031a922c4bb08b6162c1c045078cf6141a855c42b2155490e03691ea90df226c437524186b60faa05bc1af016d48ee350923aa47f011426391cea20f07741bb9106a47b0a3c06c510386ce01dc881523583ba0da43548208841b0774106820b06b60ab28f5c1dd23d546962299234a2231aa41b491108b1316243ce455f8abe4692234c45108d148ee3fb879ca4731a2c240523383ba48ca91bc0dd005148d62b98482a1cf07741b490e691af11443328468919b15ec2ed88cd122a235a919c36721cd47ae35491eaa4631b3c2fb51338e4244ca90ec0f702c604f22cbc191243916462cb8590a45f1e8c32386c2a38701e48e1454b8a9617da290c5210bed48b622d80790b321242915c7430d81247606c8845923a21121b2c25d0cd213ac1b24007800e04da44bc4930d850f2e4988897079521260b48848a45310a4406844aa44f03a40455225a41e47f2910d2210115488e1a38136a44320f444d88bd08ff114c23f521f832648760208092a43707748735219830e025a2b6c041012115a62b485df0ad9485e33992158e7e456a909c03901ee06bc085490d800e035a424c06108a615cc24181391172001c486884901ad4846240920f81b2471445c520d8ce6482e34d86bea3e717b42f3859a8e231afc32e824b0e220af2455c8ab123e019c8f95209884a0de41e78444a3cf13248f35207807603dc234813d1152214e48e8852a40b0dac0aa450788b2012c2835203851e1c32197c32f064a0faa1b2c6c90dc50d7e1af836504dd470e34e845b0972470a900c2af2251142632886530051141e284847689f7141c27d85f6a3db19d48f645918b2217da8ffc6910e1947f63488480a3f705240cf51f980b647728fbc74f0d7d0dd61b7837507d51c3e1b183ea8c7f18fc38748e9923e23a432051f58d3a12bc8f35163a2c6022a8f9c8b720bd47c633886bea3df1b3437f51ed895e1af28f5c369041944660c49118a3d31d2c35f51e78cea1b0a8f1c45123c5458e8b188aaa3cb00cc2d151e3806611a28f0c69f225d477e0ee820ca3bb114c34a85710905476e0cb809884df09e413783eaa3b3)) (q (ReplayFast.packedGroup 6 0x94c7dd8063105241342b98697090622dc874821920360644780821100be3e04832844d099241d4938903a905300347fa84bd043a4192129c069006a3aa401f8091013e0774129904d08b61aac90d8029041610ac184837d032211962a0810284a701a42aa9073006a3aa401f80950926027c798905b001a368c6cf80650ae61a4424188b721d2017c83284c904b61a7c81d8f81041619bc01e8467056a1394065917108220a120eac69924d900d682d80351db6075403480ab001a3fd404a8045008640ec7c0828704ae4ad40798a6083ab416c267906500bf00347fa82330452474201ac05f1e620754047808d082e3c0407b803504a5105e0068ff51b46367c0c8901b044a08cc10c8f810693419412d8fba84a702340068ff501ce027405582531e0206bc8d38a2c84b71a7c33b91df041607dc85581f484a7056c02e800d1fea064480d893f128608cc10c882520ca3eec42a869f2446477a0eac05f001a3fd40738f3120b612dc82685a1250d042634181f680bf00347fa80e701563cc482d805f021216840378093008601047c082871e02095c0b18a1c821329342dc85af1449017e0068ff501ce02ac02f8f010082064480d843314960424085c405088a0f641444109801a3fd40738f310866292c0848f811b3a3684521825b04a6042c86481f08217105c2138425085229145248a59052a0d2444c87ee8213039c05581e304ae0a1c521405f82b600347fa80e7013a3cc402e80ab01ee00d40d7805f1f020a1c0ea8257129202d4420882880bf3cc407b905b00860254037904d0b42042c229857312ba4602006c05f1f7601b4006884f2076042482d84a1092a41940c6d12b209904262328edb001a124c02f8fbb00da025401f8ea9013a010c7c081d5109e40ec228809902b600ac8a08f0123b6063480d8f31062606bc02e80f7021100364168ea908ca3b6c006905b099a0394526400d80be3eec036884f20764504780882d1d5200d42328edb24ca41cc006904d23fa22dc87488d708d2419432f869f099e1d6c360482d88ca3b6c02f8fbb24ca41cc006904d23fa22dc874806d22823c0401f8095099e1334261906520b6229c81d48278d0607d2006c05f1f7601b40068ea9097700fc95f400d80be3eec90d834700da450478084651db6027401a84b7228a025404c856f008a010c0ad814920763e04798845103aa017407b800d0279017e4169065099e017a09cc27503e9017e02f806b012a209c021901b04263e0202fc82d20ca12ec798805f209a01bc34e84bd0922189c896405fa2823c0425d905b02c603dc02f86970ae604e2416c4bb2559131e035818b012112ee02f91411e0220b426384bb09a240ec82690650076199445551af808607c2416c05f03f6476c80d8099031a3cc41bf834b16ad017e02f91af1f01017e8a08f01247e40ec01d8451092620b48ed901b08ca3b6c02f81d7008602548e7806f1e62413407b834b092e04dc83288550cee20940fa809d04ea3aa291fc493105a476c80d81fb22823c042328edb235e3e0488a8503247e3aa4798837f234e0d2c07281af146946be249882d23b6084c80d482d8926416c416906509361284826903b00de011404a482da0b6124c8a0875b105a40ec24a904d0d3a46bc360482d8eb6124c2328edb00be075c8a08f01008a19d48e589250d8201bc0358ea90d0e4134798809d006a114c07b8573105a22f42425141a282416c0c992c101314b160368090a5834504266905aa28301048a08f31256701ac958c1870121450609885a70082450482685a10ae64ac483284cf24d602647dd819120360dfc1a58b58a563450482685730b4e04c42d0816925622ad28a0c04100de4afa876c06f215b12f404a446580d2119481d884f808a130c04a446580d243b424992c7203645047dd92c1012206440cb818b1e02416c7988465116e213c4578851215a3aa49599065097a413434b91a4909f4b1c80d8069258202440c88f01032e416c45392c520c91196963901b00d24b04048818b1e62065c82d81911e0243b424990e9109e11948568ea8a58345047dd90ed092600ac0218f810cde085c9609064915722ac2345141a58e406c876849300d2480447c82af20ca1aac1038665209a0d1c1b38f3122820244964c01101c1450603284510322065c780905b0ae64502963d0ed00d2368c6cf92c71f02010c962906504423eec47c82af0c86081c0fa81f7060609cc13683eb084a14bc17c52c5899e43b2961d2c3115d43b60348099012a00ac0218041007e3e047808ea90cde4b14876901b258f08b4109906524023eea876c197104e416c79890ad21da11a2962c069012a010c7c08099258a41949008fbb0426406c0cb905b256b125495a52c5845a128480d819720b54b0e42881af021d4b0625e8469115641328e5c04509920252232c03b08ca11a4272866f239609d47c052bf896e025295ec06901214aee15780e0a567027c01f8069256602447c08275236a032c06392b9823a103495bc61520fd4ace034821725654ad628b904ca5673eec1579190a5631ee40c8901aa55b4ab482d52af807a11a2956c217044247467c0901b089a1ecc83a42b79042206421c8802841f0adc352820e8aab0adc8e8454b8aaa152a09bc0f702c204da8d2c0652349449e3549126a5570eb422252a9884a) (ReplayFast.packedGroup 6 0x39646d18d9f046e08bc80d8f8106b6110c85686bb05e9212600382b10d4a082c0078209001a39646d18d9f209a419411b822f20363e041b0835b109141368ad80069e630abc17b4f01866607da754c50d0b0f161c2c185f6924b1394233491d8cea1304290c04b1249147628e8520907319dc349c33103ed136e33986bc87731304360436389b61b5213cc69d0d81096e181837c841b19d401ac4c50d85001e839800d1cb2368c6cf8007001e096c83283b9006a3aa40248f81042a089c1158fbb1fea406c34f820d087a09e43ad82fa806b096c832802b001e003472c80351fea086c118822701e23eec80d8f810d3e4784026867723be3cc4780834700ae057c07b808b106e214c09e856f223a41342b9905b09961b0a01ac25b20ca00ac007800d1cb20d8c7dd82151f020134780891d06c63eec41c904d0d26003472c80590eb63b6c82d817900693b6e26586c4923b00340778e589073003472c883901c6247241ccedb001a396402c8839011540ee34e84b90d853b6e0068e5902be05e479891c320b520e641b88451072247628b8eda9073003472c8059013a0a7406c4363801a396490091291db60a3c02a809d01c6489482683630116247441b4363801a39641b1800d1cb247848e1901b0306416a12dc02b001e00440068e59044608dc11a822f1f76406c7fa8f8100a20134024903b1e023aa4252825b209a016c41c8f3106ce081c14782af1db6027407192249073003472c815f082e4aec76d425b8cca003472c84a5046e406c1118fbb20ea48cc76d8f3100aa038c0af808b031b496441c4007a0e6003472c8da31b3e001c754825b031a3e041dc9065044608dc11a849f1f76406c7fa911320990ee60c68f810cee124c0068e5907723fd410d8fbb1b3b1a7c36143b989260ace3ad86c4831b003472c822f042a089c8328fbb1fea1a7c0c6800d1cb2126481d875b236d096e0068e5905663674832825b1f0208541158fbb203647841b1c1651e61096e0068e591b46367c33b81f703ea102c8558f3104b63eec10f821b20363fd4136836284b701dc12d4363a1563cc40ad8da31b3e0c8c1f5843706c60ee2855c00d1cb205ac0af901b06623c026cec00d1cb20acc041815b005a368c6cf8223046e08d41178fbb20363fd47c08d9d003601ec03b8073209a3cc476d815f013a47f478088b7066220fc0f8812f04a206b405a4d9da15a083432181f703ea0c8c13682ad07d60d8410342b3801a39640168da31b3e367482682b31db60154071808b106e21148559065044608dc11a822f1f76406c7fa8f81222701ec355820d215b09cc19681f0a157003472c80e3013a01548558f81042a3eec03d923d225142ae34e800d1cb2368c6cf8677096a1b043ad8ff504363eec03d825a856741d41599064a0eb01d40068e59044608d47dd8ff5055e3686355820a9b3b003472c8da31b3e105c76d82b320ca088c11b8235045e3eec80d8ff51f0201cc157820704160d6c1b08643109307dc0fa832d0d7709b41f542b3801a39646d18d9f0d763fd49008fbb042a087c7c0901b0cee07dc0fa827304da0c8c1f582b3086e444a35dc00d1cb2368c6cf821b044e3eec7c0807304b5105e01680e305e500d61298480800f41cc0068e591b46367c01a8f81045e0854113822b006241947dd8ff5203648048f0869f1db63cc40038279041a01ec82684171b4203a41794417801a39642498499082d0bce02a8d9c800f003472c80351f0208547dd82271fea08bc83292011db608ac80d91e11e6200c400380e902ca003472c822f20ca19d481d822b2036089c7fa82151f76286c52181e5148e0ebc1d582fb24361aec82684991499001e0068e5924023b6c02a91e11e621a7c074816505e60a3c42491df068e001c41b889701150bce8f08f31001a39640b292011db603a434f820905e60eb450d4da1801a059472c4849a0e6480476d807b209a1a448f08f310d3e0a3c42440dba38a036a424c00d1cb21d6c36084930996416c0748848806b003472c9075203600d47dd82230436368283ac00d1cb208c411b8da19fea419413a8828806b003472c8da31b3e00d47fa823520ca19dc34f86bf0a5e1b0a01ac03504ea07d48da86430c8a0c8c10682ad00320824127836107d536768fe8253a2be022a01ac32d04a5003601a800d203625760cb882d899a0262006c00d1fea20b41128f80905b25740068ff51b46367c41682191f752576832800d04663fd24a4c68103ed24fe34f91c691af049484848ab8286040a42ac06b24a920b6021806d04b520a633b81f4898f19b401d88aa81af14f48c7400780ba2114429800701ad018e01e866f24b100d60318034869306bc517427f80d60242031c06b001a3fd46d18d9f00c63e0402184c7203608cc10c834880c708a4108822520ca3eec8f0901a80bf01ac04a4035806a3aa401f8063209a01bc02f90ad20c9094e13f81f080bf017c82d40639e62018c76d80351d5200fc82d8253105249ac7dd48298ae6017401f800d1fea1a5c10e9065105222ec8de8219203602640ad819123923c02414c5730906125420bd03b0cea2492129c00d1fea133c8328253043a3eea129c4931e6215cc76d805d099e41943458483116e43a403684c32076229c78084170121018e01a8ea9007e3cc482d800d1fea01a404a80910926))) (q (q (ReplayFast.packedGroup 6 0x41fc0828335213e2d22083c76f110e21e442d8409102a4cd49658ae90166180c0d992ff261e2ac408380cf16914c3e1c29073075e2d5c5a482ff03ca0c7297fc09b08920b04213930f04cd4b2e2049335102a1dbc86e80ab20fe0414443811f256a2ac45a483a1213f4bfc18f82c105fe112c2128b56a0eb1aec9658a4d213e056c0e88ae916ea182c851839b20e94ce620a90eaa66f18044755075964a293416e90750a522dc283ad07521022de299ac6d70dbe43ac4088b76a0eb180446a86e120e94cce133831f10f7222443d52ff90f2221c97f533187e20b7c49883c5214d4cbe8d6826aa65b10d4995c3c3063d4c3e11f8b36a5ff099c1e3831ea58f14c45bb507587e2249c494892d111221f441a8435078a0f0c13380ab20ea484c206810516921dc418f46bb8d764b1c96552fd824a066297cc20323314b1e35d909f22022ba295dc41d2557187c97e52618ede426a8cac41d0fe11aee9638ae90d764b5c5ba4f798136111440983d716f223547bc909a9f6b109495546bba5762dec9638ae916c6101435d8b79102a4bfc3048b7721d61f9436b876f1f6a2d5c8398ab1037e29327dad287166e1c2c96087890fde24d449b882f10623ed41c292de9f6b026c16087329db31dc498746bba5762dec9638ae916c6101452681bf15621aec76c8b77102e48ac9439073166e2d5c166878903fa3fec91a8f969db318142028ed92196111459b92c107ae10943858b570f121fbc4998923213642e47bcc76f25c22d2276cc385075a0ebc5ab8b490d6a1e243b891c911a91aee95d8b7b16c60bc45bb82eb166e1c2c9638ae9149a06fc55887d3080a1b1435a9261088610ec97c8b571db21aec7bc830306162d243b8839f202a46543c14f7986f20dec0a485888d7736246c390131f6a0e7c1098b491ef20c0c35d4ed996c60bac59b92bb16f60bc45bb870b0d8a1ad422192f916ae10ec9638ae9149a06fc558840526560e7c5a48303265a36246c3826f07d63a8c89280e51db14cb635291f724ca1c8c0a28655033e0df42e1923aa657404c2aa92651d7e03a471252f9868e07f41ca8f9d2616404a930cb3720e62d5c930878903fa406483892351f714aee9638ae916c61014214932b16ea4aec407862505e20bac22487ff16ee293459b9235037e2ac48398b570d8a4be2995d2c726532ba496bc1c714994b1e5b18611258d4b3e843923f16ad4b1e8808ab1149a07345ba853125ae4ca496c8b7b250e2cdc5bb870b080a293416a9083258245d4055907f258e4b3c5bc52c796ee2dc430092c7259b4b4439985d7259a23f2994c405149a420c5b88815102e2de45bb92c70c024c9c46a92b516914c9e494883125e94c9631788c912314c8e35a8736a6430bfc1c692f6a63f1c2c857531d8c3a48fa98dc2f124514c1630484130c4a201c21690eb0ffe20043749304a633104c97f53178e161fca85bd0b70fb1429636d8435214a1f6a276d18f09d94c5635a87c0a623182c98853138c4a201c31d531190ba41fc02380bd022200a2987c2ff25ef0fec97b52ff8c124bfa986c67f08ed4c2e3528208a613182c83f53078f121fc494687bca60b1a8422747178e2e0aea981c30908c94c0610a8f8ea5ff204496a52fd8f0e1fc297dc92111a94be635a81fd1f714b5e20292bb034e41e430592d720fd4bde18f8889124e1f6297ac6b505ce1cda979d0b10fa94bc621484051012112c977d0dd0c2e09f487552ed823a0cfa943c40505d64a1a975c53d0b394ba60fe8352a5cf18842e1863aa5cb169c3df52e3824a0f5c19f52e1824a0cfa96fc6b50f794b760398028a5b71c2c96850ad8c8e42b296cc6230c754b5e20287cd08521894407826f0ffe11243b480fb064a0d7c18652d58dde43aa969c92b119218ba968c9010fe54b3e2ad87e4a59b230c27952cb9562072c52652c796ee1b6c5b852c188462cda95fc9331246235295dc429101e112a95ac12b20fd2c6e3708b1aa55b1efc946c82f12694a1e213844aa4db109c15e525f8c1649ca92cc78f0fe149560998354a47f10843c487f0a4470bfc1e551d18c4216f431d51c98f7a470e4178926a31f230449551818d0207ca8afc927105e1f0a8a0c929118e13ca895c283048e1bea88ec5670ac6444e0279250a1c719e43c190ad8caa1bea843c4250752421a855c04d03e1424e33b81f2a0f3182c87150758c1645d2839c425075a1122832d15f0905416e02181f4a09b12f492f501b80e2424a7fac0fb0619083e039820e9f7718943ff4f818d0612fc290455580e6155272cc7410d811d0e341805103e9093e02481f4801b10ec1f54007801a39641278fbb000e088c8324007801a39641278fbb000e08547c046d38e8246da25cc49308d10bd625c86c4800f001c33b82f5251a3fd217ac00d1cb2093c10d8fba849f003472c8007049e3fd417a86d320ca089c3a14da3809a20e2424c66f255d1d963b2830c8e873e0433b915a8da7003472c824f046a3fd21adc04d0d020ce40fb42f5849e3fd400382f520ca1cfc83c42f5801a08d472c424f800e1a940068e591b46367c158820b0412006400782f50e86419411b822f20363e041b0835b215a0fac13686d3049d0bd600382b10d4a08240068e5910921914391862b085a1ffc17a90650cee3e04115874720350bd600382b10d4a082c0078209001a) (ReplayFast.packedGroup 6 0x192490a8c58a723192422c84eb272234fc90a8d50a723096422c872d13aa1d146a8538f8c9211649c7825d13a213ac0fa8cb0a71f07d461f49c5835206ac4e289c300514e3612c8c3ea71719240fa40cf8c1e103c067538183a24e029c4c33303e54e1e33d86790ac54e1644888a0a6f7437402393688efb14f42df856486730ce49bd47778eee1df432e5383818606f2135c5ed0bce167a132c26b078209929b9c5c126e54e060e38ae6a6ff136428551ef8e7a47ba9bec4150fc94ce630b9338a6d3185c9b4537587e20b149ba4df79bee3ddc1118f40a5af222496b537b8d0207e29b5c61726d54de60559377823e469a967c40d259d23ae2fd92d311d54dd611f8266a6df1c549b75373823e15929b8c147033d4dbe2178800a6db182c850536b823a4da620a907ea6cf105486e85052275421621a90850fe14d9605581052425436630490d8a6c71c1c0fd842705754d863548208a6bf17f446a535d847e0b1c84e41038a8a040a9adc42705ed4d660f2839f0d6a41d42218f5ca6af06749aac04101294d4e204881520e54d46311934f8b9218ea9a6c40921d54d2e20381b8a693100c1d78448a68f01cc1035345859208fc36f80b304cd41ae35a906aa6871dc43df52ff8c4a18ea976c6b510621cda972c4291012112296bc3f703ca0e7c19040a989c202a2967c11d03694b2e36d92d0a3a319f40fa50d9902a43aa86ac6010fb5428e19a8782a0eb0b6c86c4f798f8e1e2417f88990fe12dee10183b696f31dc497b4b778f9a035a5b8c2c925b52d8e2ad92d896af1da47fa4b258f7e4a343f84ae98c5644fa398cf591fee1aee33e81f2820f2d5c08383a71561041e5ab83850e622ddc35d8b25020e2de483a8b6315d22dd491582c105de293459b823f213a4b2a574c15b16ae1cc45bb86bb164a041c5bc83ff20ea2d8c5bd82c105de293459b81c7047e2ba484e8b710c2a0e7c8514b7b8bfa0e1404d880d16f618741cf8b4908064b3c864893307ae248c3ec8f790ede4bb45744b57a5ae24a443e89271112248484586bb20ea2d8c0838b790e622ddc8e8853116ea4b944068b7b0c3a2c9455890d507fe2d5c16082ef149a2cdc0e3823f15d2427497f8b7104c218540f290a296af48fc5ab842507fe111486483cf169207943b8831d07861fc43c2878706fa05245b952d78e622ddc35d8b25020e2de48e8853116ea17f446a88eb16e2183496b52e58d762c9483a8b63020e2de48e88ab10e622ddc2988b7521aa026c1778a4d166e071c574840720e62d5c0fe8fa7040e01b40398e2f01d23b1286ac5fd07fe0ebc1d68b4916ae0bfc0f2877111aa435418e52cb8a6e2dc28e8c73116ee4b2c2988b748feb181c8e847318d762c940838b7907fe41d45b187250dba1fd41c2873116f64d0c5a483af07524b945588b570d8a2dd43c482db0d6a4d1441787c10b662dcc30391d10a52110c3808feaa68b24d4493923f0b9a1f6a9a1c385267b1b741ff87710fae249c494888910fa4cf29a0c40722fd1cc639892e516e94cfe27985d70c5d4cf616d81e504c64c3e1e3831ca5cb041c5bc86bb164a1b741ff85fd0fb624a4960c83113470b6c9914731a0ea2d8c3fa8725101e1cc45a483af15621b1452680990d6a268a398d07516c61744383810716f21aec59286dd07fe1dc416d86b50fae423439847f58d762c9483a8b63261e4b049728445084e10a43fa8b7aa58341d45b1810716f21aec592840316920b6c9608a4ca6771c2c3f7532f85fe0e3418e530f820e2de416086bb164a1b741ff907516c629349608b4908064c3c3ed88d90bf24ad4574530f925220c435d8107149a2de459286dd25e94b0636e83ff03ca269c57492c1125221f413592ff815602c48728b70a5831dc48a649a78dba0ffc46c80ad265d1fd635d8b25166e041c5bc86dd07fe1c2c96092db0b9a423a083d07516c61aec5928409020e0fdc1fe8b4915d2185c95a4107a0ea2d8c08386130fea20545ba92cb134e4b5e96b90a2934f041c83a8b630fea20545ba92cb1562184c35d89a6a5cb0b041648445084e2cda4d3c30f10262ddc4048409164a1b1416d839f0d6a07944d38f5d258f07cc7f7c6810cfa1fa24d3cb7b08860eb47a78b5703e61e2432386430f3e3fba3fac10720ea2d8c204913b0dda184c36b86bb0fea1aec5bb8b25166e0b2436286b505ee3fc23facb6316ee10243f2876f164a109c52684490d8a1ad43fa8887261e2ac404c89a3810639523fac8fd25e9041e83a8b71020e24cc48892ff16ea2d8c40a84090c121f943b789a3134e1f9c5bd91d116e6187c3c387f5084e112496c838525c91fd659b92c1258e1fd299ac42705de112a963c70b258d21ee135887b06414bfe08388dd20ea2d8c20486bb164a183c96b8ae903724ad483f8ab116924cd45bd880921d61f9433c855b03e64bfa99ac5fb0c3a16dc31752ff8b6e07947ba4107a0ea2d8c083881516ea4ca45ba907516c610240dc8ab125970734526509f847e0b241334107a0ea2d8c20481070dae43ac304861726522dd2083d07516c61024083860f0fc9041e35d8b2520ea2d8c204887925964bfc443876f261e2ac408386090c2e2dd40e18ae8820f1aec59292cb20ea2d8c2048107213e2dd2965c0ab01664374574509f8ede221c43c907516c61aec59292ff070a4c3c55881c315d2)) (q (ReplayFast.packedGroup 6 0x167a388c6d307a60f9414483b9002a005c38882351b051c461138cbf0cee17d41f283db043608c46738d290d3e082c478865d0daa1554388486380a2011462f8cbe8da70ee447986d30be2178c371c04500821592369c3b90dc6225c4e6886309d64e3460b86d318f9218e44b86e307720f4c1f28289139a23cc4e785151836307c12e802b18fe4e3460b804f17fe315c4318841017214645fd40b9813a039c05c4c7f8bea178c23084950a162eca4e7c3b90dc6225c4e685f50bc631fc23084eb0a16273a63fd38d182e130463ec2291845273e1dc86e3112e0f4c1f28289139a097428c8bfb01ce298a479c89707a60f9414483b90dc6273412e85f50bc623cc23084eb0a162c9a479c3d307ca0a241dc86e3112e23cc4e6825d034e305c02789cf17fd2e6e1148b9b1845315e33581e304ba07a49c7822906321a9461191c7185d23ce4e6825d034e011402088f318fa273e079834891e7178c2fa80450a16010412e84eb272613ac2f185f50a16133428a8bb318fe125c64286990e82136c47949cd97ee01140218041187e08a4627869911e6265426891c6932b178c2f88564912f225c37189cd046a313c34c8c4f0772005400b83d307ca0a241ed821b044e08c46218c3f132a082c33b89ce939b086c2aa8c42912f1b8c1dc889718ae273411a851918cd273611a89cd1a7e0144645c2271975273607884991399315e28a82351ab1225e113889697371d0476d46d38d321b4a479c5e30be215aa44bc89700fe4e3c1dc83d307ca0a240d485e30be206ac88b804d0cee08c44798a65a71215aa479c21b19ad225e11886e30d3203c41dc8015002e0f4c1f2828907b6155410588f30cee225c4e7c6550e21273627590f091e732b48f58ccb0e823b6c9488cb70f52331a44bc5550d32005c0d481ab222e19dc8b288f118c63464275889721e123c61f085f123d6315a371c3b9002a005c1e983e5051217d42f583db0bc60f842f8907d139e0aec3718227046a08c44ca88f11986361c4798d2c932b0f842f88c3f189e311c479c6770d3e47ac64548f18bc617d41dc85eb0be241f41f283db139e0aec3718227046a08c44ca850b057a00ac00a801707a60a2407888f111e613ac5cd48f384ba298a478c8f11a7e19a41b284eb093222c647988b108cd23c6348845304ba1b2434f8a65195a346433b866906ca13ac32e88f1139a1d7c4734a658d3e0f842f891e123d6299433b8c8b8cba315e9c4876c94cb17ac23c85f10b4a32c46478ccb09d615e45da4995802a005c1f085f100a232ec5328cac8dc70f941ed89cf0576178c2f585f50be241f41dc8015002e0f84371899508c24e3411482251846304c532c69f0cea47ac32e876d0982471a4cac6e317ee0f4c1f282890772273c62b87290d920a3c60b836511e2164c8ff93968dc70ee40218c6d0bc617d4022850b07a60f9414483db139e0aec62b81a70bd617c4371938d189208a41128d3f1a32490c8f083451a9a326469d859f0aea2bf45da80af14c91b8e1f283db139e0ee40218c6d0bc617d402087290d920aec147802b0bd617c43718c3f06ca23c42c9870d0d22442c65a46e38e52178c2f88229044a1b8c2758c4f188e133c34f91c7068a159a371c6690d9226543714c578bea069c2f18c571856097402280410a16351c64584eb27214e5e1f283db2216306a9c6d38d00a20114603538d982e010c6584cdb86ce47025cdc5171a6d273e4e78b9b19b64e329caccb1093232ca9c6cc07271e08d4105869f1975336e5cd89cf271e089c114820b0d3e308a5cdc9cf173630fc1148211189e44a46214b9b8bc617d41dc80450a160f4c1f28289139e31b40228b9b271a32c25cdc045045208445cd84eb1a7e44a466d5393834e4e460d78afa939f178c2fa81ab0352445c28583b900860f4c1f28289139e2fdc10d8c4304161a7c11a8c4e939f09744e7938d89d62e6e5cd82cd14c5273e60b821b19b6082c34f82351a7d27162c5837c932b23cc458846a87730f4c1f2828913a20ee41e983e5051206a41ed81ab139e31b44e282bb03ba26540144c5f844e309a4e2cc6d138a48542fa81a90bd606ac62f81dd0052116c2924c6d98da4e3462a4c6d84ae097465f4c5f98be0a541488cea98bf17d42f585e30be2317c1498c6ca42b06ac07049cf87720f4c1f282890bea06a41ed85e3035634246228d0d1952273c12f850b08b200a40ee82bb19a6271414e89d581c231821dcc3d307ca0a242fa81a90bc606ac4ea8d09188a485465489cf0a16116401481dd19a6194c32582171a0a1d041dc49cf9952097c0d481ab139e13ac67d8459005207743258cd308ee130c9c5c215181d48561e983e5051227424eac3d307ca0a249c5851907b6485415c9215035206ac9c8825d138a0b3c4e8915313aa00a43a089d293ab1d044ea49d1835206ac4e853919886084410e8c3f1052313a4e8c1f503b6192401449cf835206ac4e789d100514e3e9c78211044e302a9c7cca50436301a8a9d15304520874652538b87a60f941449215035206ac673938b0052076c9c7538b87a60f94144921519ce4e2c9c7c211197d48560d481ab03ba00a43249215271e07d465f538f8c921a941148d830e82089c36084cf184d48562f185f508b2142c9c7825913a24e4490a8229189d48562f185f508b2142c12c89d12722) (q (ReplayFast.packedGroup 6 0x29ce539846f0bea17ac57c869d0a492be6539846f00061d34338898d096a1b02569cd1d09323462539c3e500061d34338846f07b648542aa82ba94b70f4c1ed8444931b17d42f585248e7b1cf44208a5f05922a22420c2c505a629a239eca5b14e60b7c53645558d3e1afa237c0030e7a11bc2aa867123de1a644204555800611bc1dc80350aaa308a479c49915a50ce6026833891e3149c08345558d9a086c113823119c632ec69281dd0d4a19f44e888f1002e1972237c003077200d41f283d3050623cc4c68c4f0e7a19f4237855495ab134c0834ad38a2a35622aac5550d4a086c67145558a2a356402d80f115aa363c34a821b19c615541058c67051e2b4a56ac21b0462338c8f58d2495a70274908498d8d32000c39e83d307ca0a0c33e86be91e70ee400183d307ca0a0c61186990cfa4a52237c1ab0352445c249851508de452c611446f892611bc24c914b1ab111be249914b1a7d0ee600183e503520f4c0d583b908de263488b828311e5263628a89cf094a127c4c649cf9836125c60b446f806a08d423789cd006911be1dc803507ca06a41ed81ab222e11bc60b84971836145c15e821d1b42302a1dcc035046a0ee2479c67b11e50ee649283b9186d24962978106877300d449283b9183e000c10e8c0b139e08cc60949cf8c7217ac8f58c33056e1f743d38c2e81cf0274073920e924b000c61b89cf182e2fdc01a80390a2a306c3458ad318661a2c39d86cd0cca14645fd87a700c230bc24086790fba22dc37d90e912492b4e39d86cd0d421fdc28c872317f60a3c04e80e713ab018490849cf806a06a40d589ce877300d40d481ab077211bc60b89cfa22e27361148c06931b145469b48f38a0247ba237c23500690ee62d38035000611843dc87b30f5a08d42f185f1182630bc61b8c330cf21d8c3ee90a30ac9094e3669164806b00d4682825307721ee467b43b984a600d46828c45000606a40d381ab077211bc4e688f31a2227546498ad315aa490c0c88cd318ee06bc4e7802908b626342b98cfe939f076c4e74ad5800600d4682825308de27340838c45077223cc68889d50b4e06a40d58c0f03362b54014864b11592b5622c845b09a52b4e62280351a0a0ee4001825308de27344798d1113aa169c2f585f10b3a121c08349d582b606a40c5836b181e056401680ef0ade166467f868b00b6419404548f38f5a3412237c253006a34144798cd323d611ba1dcc253006a34140d483b9029e0dac23743b984a606a40d583b915a611644ea802903ba334a569c5a70bc617c4530c565144b06a40d385e30be24a0409749d5806a34140d481ab222e273e10b8ca8939b124c2508cfb127f19ec36943b984a600d46828c450772334c479c217044632a40218c0e877334141dc924308df1eb468843b988de33fc64985a707ca17ac1ed85f1181e05b48f58d110b3e15d488583b9144914261178ca888df00ac64985a71a0a069c2f585f108f21a2c24d8573234a01942ce88b7117a43a441e8509181e05b45698aa50116134c23780af15a91426022804119f6229c63b4253806a34146228d030a1223cc67f8253181e011467d8497112d094e015822f046e127c111805b195233dc669804d23d631dc688893f02b6063c64980ef04a623ba49fc05b005603bc66d8c9311de057c12948f3806a3414479893f181d23ce28480351a0a010c654821711e524fe11188f399a61aac10583e507b6442a411c05b00b2015c67f8cd32466324a284c1ab0352340c284802908b633fc01a8d0500061c4467d8497112e303c02d868b0cca311401c882308d122b611b822f19ee1a4c6544509806a14246824897899a041a388c67b097e1b4e28084768a13076c0ee8ca9042e334a01ac035098a225c00144c5835206ac2844035800619c462283e507a60f6c015803519f6131460786d31a06128c3a68711112e193434c869f0d3a1a6c37f8cd3057633fc688828300b20ee48fc804d117a31dc41e81790115225e3a691f08e231d3433887111083149c360471187ca0f6c34c869f0d3a343466982bb19fe01641dc921518c2027414e9224816f02dc35f46d3895e000a262c0350006131468184d10e9a1b12262c0410bc617c42d38564895f1d3476d4035800619c40288045009e32a4607803518ed0ee60d580e313a902de3a58d14806b17ac2f8822b042a33dc66991eb23c21a7c8ef8d1119260d1c02b80351a06167c2ba921d237a22ec8fc8cff095e450a001c3b90da6000c67d8051008a32a460780b7045e08546828cd308e319d42628d9c816f011460780511952013c2f185f108e2159c11782151a0a24fc66940038da6311468483b907a60f9414485e30be2118433484eb0e22097c654804d0aca013423085e30be2000c0f986810ad5000e0218c0f03de000c25284991a0a40ec67f4003809a31dc0218c0f0056119c45688b3108220f444b80ef0116000c05b4897809a31dc0218171181d218e34093888e23178c2fa84610a161b4c6228d0907a60f9414484eb164d1b4e1dc83d307ca0a242fa85e30da63154431850b1a861c44613804318da32fc44b88f3099e08a46c148f39aba010c0d388f314c22be40578bb291e732fc24a84971ae2360c1a282251a51225e36983b90e22309c0218cbf0bd617c410882250452339c6948d832466490c25e904d23b6) (ReplayFast.packedGroup 6 0x3452003c3191a8600cc03f86ad00fa124c23c84d31a2a08d411b8d091a52315c64480071b2e08246cc85a31152455c8fe8c6b13a301cc413c2af242908263408f00800f0c646a191f70d4a0ac403b8209246a327c1a3800701ee057c8e94471a2ae47fa18cc07d0986309c2608d83097e178c2f88319197e01443418471046e34a4780856688e301f425f8d710982360c3d985611b3111be3d98d98868b1ee4694431980fa130c61384c11b3901f6237800f068a350c083847119ce01f4635807500d23574613849f093a360c6b8882713a101f62388ce7020e0d146a1846f001e0f941e983db07c2034403e8c9f00d601e46138d5d093e12746c18d71123a15642ab8c891b32209c65f828b06860c648f78d0905720a446368b96904f24741f283d3104e47bc144407d80fa309c81d813108e2339c1a28d43034e0f6c1f091f10132315451681af1912064469483790696292281dc3451a8647c40728c5480fb11c4098846f01a201fc03e83451a8640ec68a869d0eb647b281dc47120fa339a238c107068a350c237807b00da3574613849f093a360c2388d70868b041c1a28c27094a12642518d831aba35c481d846f003e003c8788ce713a3085465f434588de003c2fa83e507a617ac034806d00de339c6ae8497092a360c6b889d10cee20a41a28289214724542924345a1460d1468482191a5127466738cbf23de440a237c3d3034e0f844e88d83241e315400192251a8611bc4e18c6b020e12942508c271ae2010402191db191232fc694833b035e03941898a32938706ac07082af19ce088c10b8c27008632fa237d20f000627446c181ab08de03841578ce704460254613446fa44a350c9078c5513a2360c1f281a907a606ac0838497094a3574613845b0a2a00a4237828b18d6077467383e5034e0f6c6cb82bf053a252c4c080ad138548964e88d83035606a488b8cbf08b2489401481dd042e339a912c1ab0352445c65f89d11b0601141178c26a41f27446c191f11a86483c01f8c2724231294083520f93a2360c9078d5d08b606a40d590f10052339c0ed8217197d483e4e88d83241e041a8f8c04b23e1483e24f8497184e350c01f91f18a0644d26aac3e507a6069c0d580c9019a012414249d1a3e227449378c2693a347c46aa8ce7043608546848cbf009209d44e84d55a3e224741f283db0bc617c434f820b241e116c88590f10eb6011c6aa86c0a41f47c448e8d43229635728ffc499090147c61598002a3df1d6c76d514b8932041a881c2111a1143c60d481ab03ba01ec01450a38092069c0d58275018d41f610d8d08a07719dc81d50658d3a1afa6cec22f1b0511be0d481ab08dd3556339856a9a9b01dc1b382069a8f0cc42b34d1599ce088c6c14d118c0a10043ed4d039a0a127c67f4cfb8eaa1d343a8852f020e00d40078d03107233ec6c94d0381ce01bc04c81970da533ee25284a7046a33ec3888d029a1b12942538d3a996301ec6d04c99998608bc6c34c6198c2334c11a8ce298c3086c1118d04973708c466b4839806a003c41c8bfb00e632641e983e518c20a245cd8c0e98c3326401a883917f601d403980710ce2302c60783e507b64a5c61582bb0526318434d874d0d7d326601a883917f601cc63fcc0b181e08746114c619806302c60d85eb07b60f842f88c33070616942bc835117812e6e414938e907300d441c8c1b181e01ec605829107b603441f282b918c120e65cd8839183e2fdc6078c2f07ca0f4c0d383db145a0b0c16581af1486292c5ff828318ae11125cdc839183e03445fb8c0f185e0f941e981a707b6318415e8a2d173606bc6038bff18ae11146098433149531f64e78c2298c330bc522483981a22fdc6078c2f006a003c1f281a707b6312c03b8c0b05720a44518938f043a08640d78c23182620e45ff4c4b8b4e11e42f585f1180631262ce928e985f00d46178c4501de0394607806918c130be07a80f301da2fdc0348c3a945f312462784971895263e25081068da7263c3698497094235524c7cd371a7e126c69d46d3931e35621a4c6490c9600a2073c67b008a130c3694035985e00d463f80e7193201040218349006a08a461f8c7307a60f940738043050600d407981af006a000c1e981a707b631f4517875105ae112c51b4c99985e039c01a81a9035600a43248091128a0b8c4d084c507a60f6c8648fb503ee477c8a94349869230bc01a8c7f83b607748a94c7d81ce00d41f281a907a6069c0d58a3d127a0b6c0148a2f00860a0a4c7c4951ad90d266178c4f01ce00d40d481a703560d2401480950a4e14bc4a282e7131e02bc506434981ce30bc627803507ca0f4c0218041050632ec642825701e6069c1a44c5f835e3212617c0e7000617d41f285eb07b619c43a684cf0d821a6434f869d057648542924af980820672539c1a903561164022802888df076c02180288773125c08340f1835e28e2073c035077229cc61180e707ca11bc1ed8517057a086c6d08ce281cf0ee45398c23006a313c23783e503520f6c0d58d5901ce0aec57c8d871ab21a4461180f1005a34fc24c8c2e98af06a40d3804d066206540974c2f80b6120411888bd1a4a20f4045815b02e20594642910319352ece1188d2481cf0ee45398c2308de361c6278035176634fc24c80e7242a319a5d9c035035206ac57cd1171915))))) (q (q (q (ReplayFast.packedGroup 6 0x59450d8a2d032a317a13cc85704f202024a5cd25045e32b205ac2370169245607480ef1875215e237808109961d5447c800704ee0bec48a800f10ad245626583d307b61124479863902fa172c18c48f991f2338c10a8cba91f3088c1178ca491e734941118cd690af09dc17d867d03e6001c02681a907a6178c9c483a9075e110c0a787e518e21c04299831888df020425f84cb00fa178c2f88c2308de302c11082171826301c33e827718ae2992237c081099601f4611875504f2003c03985a317f62fdc07286b514a909e625985f50bd6209c8fb8524810311bc040827888e3302c10b8c0684f3041c13c807d122902062378279020e1d54043808908e202043888051129911c61ed83e1070a08dc10f8ce30d56486c03d910f138a1242040c1070d72041c0448087010209e43aa83e507b6349469f847119c6085465d827705ee23cc28b82be88e348cc65886ab243601ec64d828f055e12441a38c670ade215a237c1070eaa01f423888f91296021c044894d08de08bc8f789c39ab2126469f494d87a6178c1f087110a02155c02786c50a760d0c31c85c90fca288451586b90ee2362a4a5c10700fa47bc48ac6b9184523e63aa807d0cfa001c13b8051009a01240f982fb11f247bc63e48f9834e021c0448ad323de0ebc5178a190d72317a238c75500fa17d41e985eb07b60f841c284710cfa001c13b8051009a07cc17b82fb067e11243ac87dd0dfa1b3429282af18fa12e611b821f19c511c63aa807d071e1b1405a446fa72a301a1c7c22d046e301a05acc23045632ea03ec5f50bd60e3c05a806d24ca01f435588270a4901f61c7807d016a01b42388107068a11bc93285f50bd623e48ef852500da0f6c1f0894b097111be0ee806d14e61b4c22d921b097243c40208099029206721a2c74f0d3e45e205ac471016a0e3c237807d13860d144ea4471816a0e3c237807d08e2270c26789d488e312dc1c7926500da209c4c640d198ce039462740b5871e01f40688915129a041c05a84b71a3a49946968d250d121d5417c82fb051e0abc13e8c6308e2311a4a6cd2500da07745398d1907b60f8463684a1243612e4690894b8b1a271205ac06d03ba29cc2f180b508b612e487880410ef902d624983db07a611243a992650bea17ac68e80b5055e149205ac46f195a01b40ee8a731a3200f49328d2d0356082c07082f7098a318c128827d008247f46238c79116e027407281af107e02d248ac6710e9e1a7c26786c081a30e3c237807d07a60f6c4e18d250e9e0344631891505f611242678758922b01a40d580e10e9e069c13e90cb129624544a69172922b311c034894b008231e40d781a7122a32540ae8a19129b023c362494b899e025248ac069122a06bc63c8041256124560d38a2c81a301f41c7846f1386349466b83e50352069c1ed81ab01a2309c0358c8904fa311c0728915057e34b414e894d1462252c0d78029008231e248ac671122932263a783e507b60bdc94b82be984f01f41f083db06f203441c781a70356309c0728c47007e315613e80c6984f0e3c03e846f138634943388cd707ca0f6c52481fd148a0afc48ac4cf12290e3e03e83e507b6309c034806d05720e3c67b8c6319ae03b41488a44871f309c03e83e107b631540368379001e0f4c222838f0b4630ba1c7ca4b071e2922636cd251a3a125c68c4c6b8cfa0a040fa4c5580d6309e01a803f0b452e5e34f890294c306a40d589f113e600a24eaccbb0426338a4e1c9c3045a088465249c3995a085c66b45a38a0a44d203ec07d032e06440738994897312dc8a24471813a03944ea446f8086001a1a4d17314350d163a786c484f31d3c33882788633069c49d8a1a80fb026403e8041008a13344ca418d835206ac1a4407d81ce178c2f88099099a2982003c27723a1000e03e8007184e12dc6ae84cf1b061a2c2668d71092606a400188a922ae46943d68c9f1b3e1ee40358d2906d6062c0a7400380fa0c646a18003197e19bc01e84b8800f000c65f807d000e35c42658d9c800f06346ae805b00fe0c646a18003197e00f403e84930b4e134c1a28c9f02da001c0458215044e339c684920101d231aa1a2c07d00fe063418c85a709a6000c65f82150456339c8f08d288413149c066418d800632fc03e84b51b39001e0018cbf00fa0c646a1866f007a124c0c640038632350c03e8493000e003c0158049008601340018c27191208246ae84b3096a35c46c18179114e0d14459883d0446022c67380551b420abc6354209800e010c61383191a8601f402d82091ae2132c6c1868b08de11c441b446f80fa08246b884cb1b060d140038043184e016c0268c890056124c0458d15046e056c0af8d2919b6327a1a2c0070086309c00780490006315407189c318d508260038043184e016c0268c8900923154015807d092605e410480ef01150826003800f0092000c03e804308f20c642d384d30eb619dc613883722ae47e49058d9e800f08241ad807d000e360c26583191329082603e80071b06133c61384b51aba016c18c8d430066132c6b886770926069c0d58d9923ca22a44599157107a47e46cf869b041232240bc808b0d7e1d6c29a80c9185d082603e84cb1ae236646d187b71a51001e03e8007184e13346b8846f00fa001c61384cd1ae211341a240078d5a001c6ae845b21e2) (ReplayFast.packedGroup 6 0x172c2b4432386460faa5cbc7910cb92dc629f856295ab091c1b14ad3882203141444acf90fa4dd209cc04902712536206894c94cb1b6c8588a618db64352517c2870516090c17c4a2b881a41fa512c42316e127ce210930693e31b7499849d588464c5a420c2d11081273e29e9372939b0e7c99e46e58dca273a3e4c41325dd1b2e3e486ca908f108442344bb80de12ea4cac40925c9263625191e4929b184495a494b8c124c4a49fc58f224d23be03288ee922b0fd48534765a0421e9c3d787ad20150a0633e828086570cac3b2490d88124362481c61726f91326264927891f301ec8a248f380a246a245ed30f04c122e688a8507050522b68ba937b0195215e09481bc90a7103c092877f067d211e30f92588fe71044988434fa1161fcc3f785d9069e0f2a41fc40d037120ee16991589073204c877483785760af404f92dc904f15c4756428180920a040fc4359a3b211a21abc35907860d5a3b2c0fb0ec9208e30684d901ad03ae0d481ab01d51de63ee876d8c722062372c49f094a34da31ec6f10191142600f916a895f130449f448183922a82075c1db009200a205cc4ad127d02de256808b8a024452015c003005602dc05c8c6101d61d1c01a807b016e02e40758747006a3184039808a81d703ac2848d0481d708d4645408b817217d42f5808b0a4902e605b807d1072303c61187471399022e36680b707c217c463086a5095e44bc2408235044e35646338c9b1976114c02d80eb0cfa1d1c01a8c4f003e003c016809d22ca07dc0fa833106660944642876d02be03dc91a828f01b2211c8e2883f104a22e441d80b90c7a47fc04584e51a7e124c88a4481816e12bc6818c9319fe3414411822f0d1632a4240867d0e8e22f401a8c2f188a20f4007802d011622b40af8c76895f12bc11b823519ed12be5d98d04816f4a5c05b8747006a01f441c84af0ef201cc03d898c895f12bc33880b70e8e33ec90544af895e1b9434f80b70ce21d1c01a800f03ee01f441c87790666368c2f885e30acd1de63bc8b9b19a51de610d821f19ed1b961f085f1016e1d1c01a800f105219c40fb801f03b61afc372865d0ef21db23a3c04918d502de03e80b50d3e02dc20b8c36816f01f405a80b70d3e333c20bc67123d102de34f8671044e02da05ad38f19a64e2c654402b800602d401542f38886206a05ac0b5172e1d1c42b8b970e8e01f43a782790d8a0f6c2f5841705e61c1c40184430a5a207a3a3c67104ee1d3c481864d0dfe168e29386c4882f1d3c94442f3a52e2e5c05a8671010233ac4798d751b56087c13b8d2d27121ea46d340b58e9e19c42aa807d01021d3c33880b505e6300c5ff8c1f02c6302c2f583db07c217c4905859f070630cc1a8857503362b3a179c07d016a300c6058081183e1d3c33883e50bd60f6c1f085f1000e09e4905859f070630cc1a8857517c60bcc53092971856200c5f2870b1782037c15f42f393e227cc03e874f0ce2482c61980810356003c8b6833521fa0eda05ac07d016a0bcc13c8007809a001a179c0810e9e19c40d485eb0be2482c0c482f3144a003c0a890650b350e3e03c859a816b1d3c05a82f389821b1205ac081132900ae00180b50cfa09dc01593890102001c028817b809a15a205ac02b00fa11c405a8c2305e601f4040817b183e0e3c03d8c4b18350e3e03e8081183e05ec60185eb0be247ac619859f0aea2942179c07d05e627445fd42f380fa020460f82f323d61eb461942f3801e23e40728bf6816b0204015807d08e205ec2d180b505e6003c0398747071e038c47c8c4e871f0204015807d08e205ec2d180b51ada0bcc03d8d590ae6127465d803102da015c91042f3810200ac03e847102f6168c05a8cbb006235b40b680570bd617c48f58d8f0b3e0bcc1c788370116124c24e91451ab10e3e2ba816d00ae455c422885323f23564658921b051e0abc1a38747121a04f2179c081005601f4238817b0b4602d40d388270e8e038c627827d0a0a03320bdc1a90bd617c403b910706ce48cc2cd8158816b02041178cb700fa11c401580b502f631cc0bc84a70bd617c409882f3001e012c8f591f7187e167c64c838f196612b48a2438f882e209c62e42f380ae02041178cb700fa11c401580b502f631cc0bc802f08b2129c0ee85f5035217ac2f185f1035643c40148cb500e61a2c3a391a5117a20f404580e311f230fa0bdccb70ac21ecc66340b5845e32dc253847115aa01ec8f587ad199500ae03e802b02f602d44a5417b98260e3c611402b80fa11bc04081e30cfa001c13b804d0092003c015805103e647dc18787551e620bcc9c68c1317fe2fdc6118c1f02f64b0c45342f380fa11bc48a894d00aa27546b68d25189e34fc2518183013a038c04582f3106e3564422923d1961275602a8d0d046e31e46238d191a4205e445380e322c511be2378c2318160884609494d9a5a08dc6c3491598ce08dc631427984f2301c605821318251d4e3a9928291f3069c0d58c5491e733ac10a8cc290af333c10a8cf288e323e42388c228e8f319c1178c5c8b47326c1178c8e89731ae4083446f897223ca13cc2790456087c652427999ae085465640818eaa01f41e98081099612cc237885704f2003c03980770b46001c48a80b512962534117898d191e0ac4985874702ca0be48398a1a929b24540d38c9b189e)) (q (ReplayFast.packedGroup 6 0x109421382c1069f2d6c59e870b0f8e1b7411f834f11f61cca619c41118652eee2088bbaa73f1ad453248578c2210440608856a51f4a3c91f8920a73b460435d91b511e642ac8f6535ba6b611229cdd01d0d763d9a9ccd1810d761f8a90ac6dd24294e5e14e8f96a72b0fbc18f49158dba24529c9c0c3036d4e461fa87daa47f0fec09dd08b0276176491f538f8c22035a3b3c6a70ecd487e1ee8822a42b1dc43eb4ad38de22b4a622c4cd243d2fd638582d5120324046524bf189be1bfa5dec62724292eee08f8c328b9f173c5f88bbd0dbe2fd22e7c5cf0db631122e7c5cf17754e3620983eaa717008c00e80e0a71310b4315876b0e32200a9bec38b06a9488e20f92228ed718ac32e8b970e3a200a2a2c76b0a8a0c329b9c4130df248f485e533d8dde48f43f1431b820a0c6a99dc30b06f50c7617f831ca66310ac8695317896e024a989c02100260322988c02101910a6630790ea827f2064943413b85fe0a62002c13f000a04ea983c7cb0c1e14f42e0851d0b394c061fd8a60a56b0f1c17e92b4a5f300fc06452ef8db6369a8c2c13323094b96184837c85331f1c3c48298a5bb1acc3de52cd8dae1dbc3f447638ec61e7a964c6d7269932d62168cb49e631a7432e4bc9a11627525e1cf31178610845e45247808e491a961c5410a7e0c3295ac37b053f07ec14f518588421e3c8c28846a563090c86092a1850a012494ac67703ed4a466d286bb19a14a3e85c8b4ea507248485c42a58e16407a150c2a5078a0a82866d0b9219a4aaa940c677050d49e641890baa3ab052431391d482c70bfc4998935110e2244417831f06aa058c3df52658c861e0a92ed3612616200a084c051021149663398782a4ab004c00d8090a47b0a2414289498092252291bc4b70b39312e22f84590ac52fce3bf8c4a97cf0124023833a97c32fcc5f08be697e71e243c68bf2a46b202487b5225884e0bbc41c52218f124ab290ac525090e14ea907c3f104cd312e2078c4b0fd147fe19f804d067947f600c800f019547c601f926aa3db183428585ed0ad547ae8b5804306752fbe278918f266d173e3708bee8afb173c2be4beb849202fc92e425584aa1f5a5d9cbb3175e0b845f551e582662e1a87cc5bf0a7a11b487c41ef83de0d028e9c6a90f4502a612480a8a373077c0ee82baa353137c06b51a387fe0b8436e8931231b46b43eb51798c52200a8b6cfcb1e8e097c740516b8676435c0fa49078cfa1bf2440c881120d1c6e38d871f0cb94596306846d0ac5458e32686fca28b1e247454bff8f9e2ffa637c60d18dd449e2708c0a9c17382c48151038f1a495287dc53d0ad6159c2df8506a1e315142fb50d9a19a338a127d0d7049e0cea86ad337235a435286bc33b0d020cfa625c33d0cfa312a86ac0b10dc20992854c603015e369a853c7cb104541f633e90d6869f108c441834e8533107c845888d05320f2a639c42918e5419611f8260a07710a44069348a043204c224500b8d661cda798c41f08462f9a780c22d1f1d3ab62118b929d1b38046f6822d1c0917762ee85649c3b17bc2f0856498e720346394d0d8d323432705c33526d136ae22f84590ad5369e16a84230e164b326d0d191001e45c26cfc2e305ce2faa6c7cd8f1e9e4c0470a4d8f9b1e088c1178f349b3b185c86e827d0fd136660a292f8994b107c6524d979c3a3e5c10a8f589b1f37bc10b8dfe95a30e541d38ad09b171a943914d878c5620043ff8719172d360e409809a819f204c0674cd78d36335c3cf4bc7859a0b9c5e34d75846208d410d8f9c97c31e1c5f04d718e4244cc3548c0e9abb0c0c1bc4d4382c6377269bc63d050534a6048891f008206d2692cd21182a08cc6124cff881633fa690cc1119f208dc6834d1d89b2149268cc06b029d34568ad86bf1a1b1a6c4014d09a29246441444d0383fa0e547c44cb7996e382a67fc1ed0ce60cf267dcd351b2a08b46684c9f993e3a323fec6bf22b61a6c3fe4cf780d24b2404a4cf3899e1b12673c6b30e6909fe8e0827e95d31c1c5744ce388464aaa66bc6470d7d0c9e19383ea99a73e9c705822b1e8905ae8078f2902d63932667c06b02a9332e4488356998f10a42244cbf80e2452265dc61f13a932de6fe82171ca932d63cc8802996717643f84ca98c1e1fa2652c78926750a6614c87ee993f038c7174c9b89be1c6436a485387560c0c4294c998ede1ef2647c60f081e323a64ac7bd0f0a44ca649c7dd068131ce3898c728ddb1bb489d4c8f8efe1fa2087c06900e2066a086c24907d5000608780010219322e2ef85ed0a1532263e8824707d50d3e1a7829e98f301a404a4c7787263f4a619c0c5186531ce315880098e3068402fc05f033931b62e0853d237108ee04386b904750a661e3829906a531ae06f923698cf06a418290a898c7078c19d4c5f824a0cea093c0770415045e08b81270051317620d8b3c98af04941a04c2b87be0f441f28c2a98ab0f7c1e8833c98970cf419f804d03e9311636e8bb6987f137c36a4c3b860a00a2619c61503792e6e0928b9a972f1e5c5cb4c0f8576303c15e4c0ba0fe302c8ba4c2ba1864a841f54c27809220a260dc0492345304e03991ea981f01cc8ef4c0b808e032a603d17520fe011c8c64c03885e43ea5ffc30707d52f9632386430f452f8e036820697830f1c14f4bb385d20b745dd4b9b88da) (q (ReplayFast.packedGroup 6 0x190c8ef47798826367206ec7510ef102a606e80a8a3730f9401586d707a60a2241bd1b9106d22f61fb88bc9ef310847bc4f8da76e3e329efc97f038625ba90fc3db243d0c160898304a75f1d749d752a3a5460cea9eec557067d4f6e30e8a58a7b301dc8cb53afa79a4ebc31693d9075e4f6a9ecd3af0c5a4f649edc81d26d64d229ecc8b5210e1d5c0928bf51ae94f5e313859ca277179489d53d580f212429e9c019001e031a9e8c6ab0cb94f3e0258476a79b25349de46d5a20e166a126c24d0da94f2e70f84971c414f26800849920094f1e8118e3b9c6638ec72253b5a76a15aa9e2c40f0fd10086010801301954f0e0ed93c29bff185c3f44d2584463352690cd251a4122d620188b49a4b349411882351a4d35d66ba8dfea047408c8168499207d4f0e0ef8284a513408c7198e3b892e38ea811c49f094a408a8aad28905c645529e0c6d7005548fe91f8a42a77f19cc33b833ca77b18b449d8a1b2777070c51653b98f122c123bbc40f0eee1fa27c6cf4d1f1a08547094d759aea4ee410e82331c014ee66ba8e05043238929dbd3b71c0608446f953b7844e086c79e43058a820c129dad11506814ece0578adea76325349a447038c96195c38148ab8cfa416a182c30511554ebe4a6880d2691455652182d725110386008800f01c1154e2a991548903120455781c315cd12060e78480a75b0f5c1e68342a4ab0e8c92a533b885a1e4499d53ab80de4ea60218094a7474e8c9d3c0b1015a2baa9d2cb9710054e8e52780b314590cb60218c7886470cb419152858f9a0c0c9424e8da7464e9c9d28217045e3a329d3d3a3046e088474653a59be2088c79b53a3a7464e94109822b1d194e967ce82151c494e8e7ae8f3f043e37d29d0d3a12746085c1178e02a74737cc1118f3ca7433dc472282151f594e6e1ef83d1068537fe9cd8f891f1e08dc6ff539ba73638541108e0ca737088c10f8fc8a727044c0908c6aa6934e0452581c914594bee87491e2a5d314f406b850d0b39425658e90949877430c61d83eaa12b42545cc82d914d94b2635c87c2a51f4b24171928ea59329141658a4aa51f0b3459a4b1da51e2c741688a42a51f0b1416e8a44a5132c8c16c8a4aa4ab0e545aa523fa66e295a8f2c41f25d1464e316917d1436073c525513b8bda1492893c5b70f81425616682c314bd229620e88a525552f265e4909e8afb15f446a4d9f8bc64b240154bc9979221da64fc6df01660992398c2a114a50a968ad869923250a86152894d05410a96150873108220a9464f4731854a0a8484a841522fa2d3c59581e5054a0bec6cf82a11eb21cc40f88baf0b9d42561529094993f06e48be42a585422534152436fa36a42ac0da435f86de0ab2152c2a50542327c9a583b6854b0a9415084070852112c152862b0f9a0a842038429034e1ffc87b82f706be327a84ad17d03720a82574cae916b53fde35981069d8b1a043c14e0b87ea29924e7c611139d331e892837486bf0d7c0dd4c9f854a0a842038cc695d3479455b487b8182046c0da437186d60ed207fc37101fd21ce64f8ec485430f0443d82a508521014224928708960e141608b3d12762e3c35a907326922d6c5a782ff083e07f457482a111260d4c3c2878d0ffe18a45c342a190e6221411c80e905412ba657482a4999f49546674bc78042006c0704bc38c56145489f487b87822f0c1528409085221ec22540ff81fe0c325e1cbc307810c363b4830c978724ec152842926922d3c5c893a11655240643c826090f743dc17b42a597260a944808415037221ec8be4901878221ee1528409171e21ec8398901250e2f0c9438bc7081241cc59e8b5b0e161e246528935126e22444428bc183fa0e545e092e897eb081c5f1807703312406152840910f641cc5c78b5b165624045fa842726924e645a781e50f121ad47bf8f8725123e0a5fac409165624048398b5b17ea2cf25d9c1a315dd240636b86df22762dfa43dcb8f054a102443d928712764ce43e486d708962cf42128bf516b521ee5c7887b05c22caa43dc2a5171e24041c2893b12064ce49b490dd1c161dbc36b810501562cac5a781e510f52406204809b08920b042128427167a24ec5ad870b26721b5c480487b87ee21ea583c3fb14c90d3e91f92fa854b2e441528b07069e44041e04b07854a2e3c1a783c117662c1c20e8b2b0dba3fdc59592b9122a2d3a5d7c61502364e4a583cbb3175e1b745838ff78e020bec7fb4b0797662ebc36e83c125722f4c17d81e50e610f065b481c515dd0d3e8be82a597220a941a79287171e2c1c5e1912721062cf45bf870b05aa180436d8da7215e1ccc07283c12129449e1c2893b167a2d6c1d78b4f251e2bba583c3ad07522cf449d8bc70e16420c5bf90af07f62d3a4d3d28d0f810a961a78b8f080a11242129287167a2d6c1ca81fd054a0e269858fa6869f2e3c893834f075e2e449d18b2a869f2e445959127171e4e941c4834f084e4d245a7434f81360b041ff834e87134e945c786dd01360b0418782f7084e112420381e52736269c1c48b06a74b449c2129349169e4e864e68b8ea52346b41325127971e24ec2038b2b17224e841c293a516b6449c49d894d169d449e5958b910dba24ec18781e525222adc17f81a7230a2e1c30880d71046449a9d2c3a9274727345a753a187fe24ec20384490136) (ReplayFast.packedGroup 6 0x4a5405b806d0926016404c81f7026e35020fbc497092a341c6b781970431016600480050212010c94a81f70cfa07c405b806900da17cc2f082750a160adc24b8d8518d231442758058856f124c6a08cdd282e476c1108d1a800b124c0028098826f337410e8cfc800b02dc03485e9003e00243e885f30f9e076c00281371ab619dc347865c826f02dc004806d19be088468f8197026d001605b806d000a126c24b82b7070a08841ea83e319c233740c993dc856f0f541f18137032e064c9ee8d1a826f00242f085ef283a11346a34005816e0f7403485e900d601b4029800909260f9c2f087cb0f9a0adc3208ce5193a1a8c14782bf0e92001469391db06620ebc515881b0c76506a002c69702b60d2c100886b237a001409b8d6f0326321a351cc9d19ca0f742f487d10f9a0f8c2f786a30e921c8c17c86a1075e0e0c6c885a51a4e15e41a68b588d4717a42f985248c8302dc0348009092617cc2f4867721450ade05b80690bd201b400485f3056e1904347c6990a4919061ee83e70572341c10c83af251d086667282191a4d0ade1ee83e7016e01a403682b9003e1f443e781db0cba19dc0f68d072192425205bc04309260252004c49300124eac32040518436341a004c051001600246a085e908b6076c2f087d10be60fa434187671b224f446728109016e35bc15b87a91b190ade199821f1a4d02de028800b0012350434184930a42503435180b70e860f9c1ea828903b617a422d85e10fa217cc1f4876702120f8c2ac8557067e17a43e582b71b29014600484a708b61f442f983e90bd217843e581db0d1e1c1c41587430d061d9c42587af0f4e50b47628d791b660adc028484b8bd2116c0ed85e10fa217cc1f486830ece04243a183d50f960f8c6bd855900a2155c19f8db5056f18e43ae82b690571f3c3e68d3d0e1a50dc6a7470d8f5e1e9c68d8ec51a951a3e23c8d770a2a116c3e885f307d217a42f081db1a921a0c3b385571b5a1e9c6d4464180161ae4612458b8f4e30c2004c1db0f9e1f4422d858b0cba1a8c34385e90bc217cc1f4876727a20024252866508a2124c9d58c0d186a30b428b8bfd053a19040eb9429120e30a4364870d11ee23a43b08c3104423b1460a4641843a30422c5c00909421294249813d8d0219f433284510a2e04f4029807900f601bc6028c0d184230a46188bfd0d1a145461686c9053a162ca1d8c348b17075c3b083510c8221bc100413d8c86124434093ab184230c42c580db8f4e30d202cc0e5149d0026005849300124eac612400b83b619dc61e4009894611442498d6f288a3b146c6866d00b2002464e943b1b22486c672835107ce0f7428a85171b120afc634829d16650026a1d83dd07c60d1c1c188f90a2e14542b78c6901d236240ed93d10cfa3614364943b1b221a3c6348cb1051e32747628d8d0ec2002406d882a801331a4658828f193a015c1f180090016036442591bd027a056c0af8c8706624ff202cd43b1b223b146c687610cda114403c910f0b1a48cc92b86870a2e33946c48c6903ae016414e9447068e0804433886911d247143648d850e8e3144071924aa88f063c0a954458926349c4e2910f0d56510a4e2cd2707ba0f8c4e29443843e33924e2d21b138a23e23a2c7451ad1510669887b31a454f463e887cf08b64f42a1fc4450f4950f63e787cd0d521e72a1dc7cf0f9a50daa1cc49724e150de353858b0f39478e33291e2a86b1ecc6ab54339ac650c63d38d64a3c712948f147118f4e36b2028c05107ce0f543884ec58f9e1f2c762542f8f9e1f2c6b287a71ac63b161998ec48e233e0438882889e631e1c6da4c3d8fa21f3c22d8f30920f1d54483402f88b61d9a016c02d005e30f2a16c7a7281e155c698542b8f961f343b6940e920f1f443e589069aef355c69e8d770d465032a14c7d10f961c943938c29120f09dc48354278a2a30b2a12c49f094a34e2a11cd6f093e3082a10cd53093230e2a0fd41f1842355c24c8d3ca83f507c60c849d1a71507e24a84a318395076691849b1a3d506e9a483c114a5506669a87af1b695026a0594091a45505ea0b8497093634f2a0bcd57094234e2a0ac7b91aad504e68f806719b1504625b8106a81f1ebc3d68d22a81b1f443e781db08b21a0c32e540b8f721eb469954098f5e35eaa03cd5b1a82126461246638cca198c6a5538788124e1a9d4c06d2751501633f90909527501454e86e11525501636f86dd1529500e20381b4a80323e428680d6a7ff1014178844aa74b10ac9d253fda43632c4855842b09ea0eec1be48f589b223d2002c573000911ae337846a92930ccc4a4521980d6010490c5169a2d24ff47214cd399a6087c1098dfca7fb40ac2519044a2d345a47268499206145a624a849d1c71309e1098f96916309d461343658d2e45a201cc4eb007222c41b253fb8d22239a242d15709094fe671181691bc14fde01e81e8a7eb13ac12f8ba4a7e7101c0dd53f1838e2bc29f7c62125d54fb69e9926e90cb31e4292446b90ca11aa7ded01d1f06084c7de53eb88121f8a9c3c8150fc9424630385bd212148c69c386fb0fa248c29f4c409102a112a970c30307564b829f3c2df08694f9620488130dd94f8e2ff8a2ca7c30e1c21a46e7873622921b1c6e706c54ede379877b0fd144a63e3823f113227526cec073225107ce0f881f3001e)))) (q (q (ReplayFast.packedGroup 6 0x4a084039846607d401c8235183100e611980b70cc2000401c82b1046a2fe44a48c310f4e30d410e90e7181904f661084b302790ac616086ad1a4108ce0048233043a08d468f8cdf08ce307205bc009016e357c4838d010562356c1ac8c1d0466087468f8cdf08cf490c226943286b30ac46ad8907046a3402158c9071a0219f4421874d19e6307410d8cdf0a4e44c205bc1db001602dc6c2867d120e4f446838ce5043605de0fa8c24816f05dc48380b7120e198c6d240b79ae61ecc05b8d9a83eb12dc9d5417787ce0f7406e800102ee335411194111a9105de000821d046a5044606416187ce0f7406ed10b196101463d98050801300242d380b70012169c04bc5e10bde158a028c7b91a61002602880dd0012025c3da8d22812f002406e8051012e014431c83d507ba1f2c3e688190f4a1d7422240978f6a34d2004c58b0c8236446b78d4101ba014400087cf07ba1f341f180090c861e743cf856f0b1e32741bc8097112e309204bcdad012e36243a482b0812f00cc032866d00021a441ac40098b1619046c880511ade350406e87d10be61f3c2f081db02c201340fa81770d5219742848097041630946d68907027247dc1768d850a1631446c4800909d628320bbcd2719ca087c4348c2482c31dbc6bb40dd80a2162c320800107ba1f341f184671a8235bc6938d8d1b220d6c643803b01ba361433484691152455c0b08ce5043e0d94612856f0cbd058634087cf00021f440ed86a9287a058432e85c10b7e05dc4ba46638eba1db206ec7cd01ba3652233c7cd08ce199433086631a7a351406e8d5288cf28ac028846706b61a2c028858b0002131c6998d1b18f600ec23488a922ae1c3449f943d192e15bc03284828e1b1a2c23c800107ba1f341f1941319b2120c111856f182a197e3d08c2d06f1131e00082370442058444b8c0c82c30d6c34080010fa21f3c0ed8331186a300449f86a9287a301432e85bf0b8205844ba44679a6208dc1108c311a9e33ba028c58b0c82131c76280511b1a36bc3ad8cef044625746184051898e162c32080511b220cc461a8db50eda1d7411a8d128663000444b4051898e1904000865f0eb61c346728467190e0654198882d0eba0144612446788ce3502386c75b0e1a33d43ae8cd5046a2574606475b8f9e1f3435483690f3d1c36000870d0eba088c10e889718211c3676285e10bde0cc42b5465f898e190400087cf0f9a1db4198865f0d161d6c3ce879f0ade163c1b4870d19ba31d4648927100ca47623adc4c70eda1aa467a84c7000219043b683310cbe1c362638ec50eda019c0009239116e43a46a3465f9a82321c233d2711152455c23386a920be3392233c7cf0f9a1e743cf856f06d20d9467243318c8200043e787cd0d260cc40ca90ab0cbe190c33e83b70f3a0da42b7882d10de35046128d8519ca00cc1b2821b116e341c874827508ce13ac62844c78b1611e400087cf0bd21f342f78d3d1af63b146bc84c719061a4c321879d22ee1e7a263c4790f9e17bc3e685e921b6131c670458b8c8211e467c80050b1635bc3ad84d28b17001467c86411d8a1334386858b18491c364288cf90e1a3b143208f8110d61a4c32f8001212a327472c88eea12b1a4c3218331215606548978ce507760bc40284f8199f23b146bbc5e10bde15aa435c2350f4e21ac3ae8d0e99f3190467c940f1add33e667c8d7710a1396697d88b69aef19046d6875d1aed36b600088971a4135de3208d9499f3214432087af10d61d7467c8d21043a13349d48cd88e1b19043868d409a9f13349d44cfd8f4e1db467e475b889a1d6a158c7d10f9a0ac46c54d499852241c6084c2d808613348e7486f9872088c67a486b8f0a212c762941890a321bc616886b10a1351e6d98d5328723232349c04d0d2533f67628d78985b1e9c515c0b71af12596294881890df19046b7876d1b2921ae762878528565062428c64110a1025e2668193012d002636b85f30bc21f2c3948d0704ea314428580ef001121a62668193013121463b6884b9b2a1e9c6d9476d8f961f343b6475b8f4e35e2320c005099617bc2f08563016f0d6c70e400992ca1b6c4ad4005820e00062498009000a00043209115283e1d6c05b942090871f443e5874d0df51d6e00284930c8244540048001283e1a8e05b8d688c83000424986410d8a247401646418002001400483d507ba507c05d86410d46112c05bc639016d1a8e3e587cd1ad21a3e3ab881a8c8300040028009283e190429b8eda8c83001400080b72841036e34c8e58817717cc2f089071162142a05bc7cb0f9a1d5c40c402d8be6178401687430e9a142a016c3e707aa1bc43ad8288800302dc00280090926501c6128d5b0e86042488a849d04a20c3c27294231f0215646288c87005a03bc0d78171017600044288842816f001400483d50f9a0adc08480b701b6127c2538d570aae17046b192e10f4250c206dc2b707aa1f3460e849b1842155c2e08c3125c21e8406d40b78012001415b8493222a02dc3208c1d0936308431c8c388c83127c2538d570c7235a215bd425183a125c60c40b7816e0866841813683ef1f2c3e68818816f02dc09bc93b277a294a05bc3d50bc241fc095836e80b3464c8be8a52800b00242498043016e001494a810900b2356ca0b809900da337c0cb82211a3d016600281090086) (ReplayFast.packedGroup 6 0x25bc0e689448fb7071c4a247b591aa16dc96947af875211223b3c60d024a15aa3a4c617082a4ce437687488ec3104c37787e28eb7104c96a47498dde22b2351c6a3279238923a2c8130dde4d32388c4150f0506f620a81bc8e1b0ea495446ab8c2215aa351d3cb093e12947fe4699872a07f47d246899eaa3d0c10d8df88cdb0fd485b446b8c1e15920cac303075210941bc4027804e42cc625819508b2354422d8d67034e007c00b846b0b8e041c24c8093186d065601390b308b2117c2b584591aa2116c6b38193186e172c8a5402787c60f540008c4b004e19b46d5800119a2116c6b4845903260654a108d35062a041c2e286a28cdb0d0c0ca833c804f312c22c8d5300023344336845b1ad20f543e683e30ca2009c00f865908be15ac34c833d02561a2424985bf255e1e744548db522ae23bc651884b02aa0d9c2688cf5042a30e2344c7cd0ca219643448a070d5616f43ce8f3114011aae4ba89890386280a34cc6990d4616fc34489e08d471f344f786510cb21e7479889e88d33000466884591aa619b422d8d690f9a1944013801f0cb20c5469a8699092616fc957879d115236d48ab88ef194605541b3905f19e91a663e586890ee22812344c45b1ad2116400f80170126508222ec45d08be36c46d985f68d0f44dc317468383962682333c66701de03d474146679c2e03cc6e1466181ca03a46e1465f9b9a03bc733464185d6437a1b0c52d06c1177611482111f590cc61988fdc8b2f18842ce436186c2041a2c5c3af11691486213915c8a03182c31d44c78af239b2235d3df13690d8600b801f092602541b04467880a4c6a1b0c45908b60d841f484930ca2192435e845908b60d841f4875722d10fa6811849d094e128c812436186c211ac3ab83e908cd11ae22c845b22d10fa622d845907d211a624a849b1c6900f601e846a88cf116c22c8e3a86c31924328849306c2116422d92890d7a39121b0c6490ca2124c22d8467092a0d82233c45908b6124c32886491c6238cc24d86bd1c690fa67188369894238f21b0c4a10d7a38f21acc60509da34421a6c40308950cc67f385791e150ac626782b284630d8492041778c86193437f40db80da165a05dc53d0bba4baa05bce451be608a4709405180a2025e07a80ed1b91014675a80e91c2500e61ff86dd0bfa1f6a016d2630ac9002e04d844508122062004c6b50d722fb2002c609270d000600481090d061d0c1f383d500020ccc002809700a2445404585210512002c01c802d0d8901460048001000a04241998050812f0024084800106660014294911500a31304261940d00a21ec43dc8d91184a1aa4a2140519a4e3054a0586a90446336201ccd350f723652002c0050a520142002c009000a1d0c01c80518002001400481090666348c88a84c30982308411b8d6e80730f9c1ea85030a020a246c0800b8f961f343ae88188003002400280010d061a4c2f085ef0acd000600280090002130400594411a4d002e00480010982001401c8005001500e63da80511af1002e01c8d8c8003002408483d507c60cfc09280050d061d0c1f39115011614841448001012e002ca048099046e0024a0686a904423032005c7cb0f9a34d43ae89648003002408483d507c60cfc092808b01320014a0686870002002c34c869b0d3e02dc60a8d1f1a56348c6978d3319b2114c36491f903ae22dc69886670ec223a205bc3e307ba1a6c34f837b016e17a42f7859b181a30d460e8c21069a15c45ef40b78d3e1a6c10f8ce10f6233c204bcd8d1a4e00e63db8d6e8067476c61c4005801212fc0024009801200e4019809702ee356a04bc6770016307426780db05623582019c039016e002400080331a72356c22886690cee025c6d18ec51902358c93888a9017635a409ec7570d7d02ee34386990d361a7c6b08d6519be1b243b081d711cd025e0048d1f0d46355c04b869b0f62359204bc0091a3e02dc0ed87cf0fa219dc32e80091a7208c410f8d0119be02ec900813918ca313427580e312b500ce01c800b1a82025c1988d27043e3394355813d001632c41578c6900aa076c9e886811b1a349c019800103062634459883d244d0cc604b800b00723654179c7cb0f9a08ce3ae82f2827b35bc259910f1389025e01c800b1a0e086c0b08ce4807300e404b8009027a08cc60e8d1f0662505209ec13d046708cca13413d9d8a002460e8d63066250d204bc039001204f46b083691d8a0d6404b43698012119a1acc7450eda35a209ec039027a3b1428a8da906b2088c6764359a4360da4388413d8072145411b8d2e80731ab401c8359027a348401c813d08d20d6405b84c707d243a42c5864109660012320c2371a36348c69888a706b631ea2c5c0b7007211a409e8359098e0fa4874858b0f6a346c4c68d228b1700e409e87b50cc634d21f4c6890e4e1b2447b8223046e0fa466c44c7982a1ed43d787b91862131c610413d88d20d6409e43e9a40632c209ec13d18220584692413d9d8a116c3e885f307d217a42f081db0c82197c3d9858b0ece50ec3ad8ce1044604f4415465f986236bc111875b19dd190676286ad10961eb43ae8cfc8b1735ec3318db488d30d640048c1d08ce088c66f875b285d119e11b8d1e86b3002411982b1099a355c1ac87b91a3d0d66004844d0f66358a158c0430e0e17cc2f488648467)) (q (ReplayFast.packedGroup 6 0xc524bac62124991e8e3d192850f39005e00b901a92df005c9d24777802e1dda42ac017272520de00b8c3a822f005c08b476b802e1daa3f9c01727111c6e00b871a8fcf005c6c3476d802e31aa3acc01718551a5600b8b968d1f005c41b4663802e1fca32ec01721f917ce00b90fe8ad7005c982444f802e45ba1eec017228d0df600b87e6862b005c22742f3802e1972014c0170051039e22993fa81bb206415040338066039c331803301ce18e406e83d507ba50fa119d2a506fa081a073c0e701ba00041198cb9045a348a119c23301ce037417987cf0bd21f342f790db28110bce07380dd00020bcc3dc8cae85e708cc07380dd05e61ee41178c1485e723e490d809902922be4935423381ce037400082f3046632ba179c001045a0884653405f80be0262119c22d042e3362112c22504662e9436d8ba884671b8436e8bd8844b2f6c5d586df17b9039e07380330eb2039c01980dd07ba0f5422287cb0f9a1a3a106c67102c31d2c37e40e781ba039c0008cbd1a4e089468340e7800232f406e8d2701ce08ac61240e7813200cc06e800107aa0f8c3ae816100de1db410680e70676048404a420d80de000465e8d2706264d5464340e787aa17842f79357030e41fc07341618eba1db40008cbd1a4e0f542f083e30bde05840c3833b190e41fc18980e78aca321c0008cbd07ce0f5402280e70d2a36142818c51051606bc12f8af682c335bc6ad8001197a349c1ea85e907ba0f8c2f78c9d0b3a06740838573008212549358d4106f233942b0834b067a363418a8bcc81bb00cc3e587cd041a03740b082331ab60bcc612856b00d202640cb8d6f020e12544278d408ad7341c2b58d5b05e630942f485ef0be6062c0cb8c9d189235ba2f9c2f3013230922b5c0ed18d1058601987cb0f9a08cc06e820d000232f4683816106a10bce3e587cd05e608cc68342f38002089c65e40dd81ba0d9406e85f3000208a42b540dd80660bcc4b78cd501ba30442f9c5f30316336c42a45f392ea02640cb85f3020d25d6036884e81bb0f9c1ee8107093e037468044a7894e041a4b7c21712dd0bce17980328be717cca0b496f80021f2c3e6823319550d461148350927b265c16189928d2b17842f792628be717a42f792430b3e23e22b5c23518110d9610e80010452329a1a8c21119c90d160008cd519560854608420d8066036e3ab86c4806700cc06d820d1c3900ce0198d950002334449e8c39044e0d42106c0331b2a00046688345041a1a7c67a821106a347bc68b4345802e15ac6b480331b2a0d1433a92751b6a1a5406d8c8d000233443e887cf0bd217bc6c0859b0ae217cc1b289fd117619748de869f19ea08540338c39008a21546518351243917ce6c080331b2a15ac6b4800119a212742f98c3919ea08441588d16890b1214430436586ca120c67a806523c2328a019c0331b0225bc4ba4973893e041a49ed1db068900ce1a2800119a208bc019456b868a000466885e90bde25cc2b58d950452085c1178d1719ea30e447c92330b3e065c49e456b81b617842f7869d238e15ac2f085ef041a159a4bac7ad1b6925ce4b78d9528761a9c2f085ef23ea471c2b1496f868a0004668896f1872490c10b8cf492df00041178cd0868b34d40008cd1068a08ac61c43459a6a00046688345044a345a2f9c01703ba1f443e7849b092a36546a9869f0cea19721a2cd35000233441f385f307aa17841f180db19f6084c646833b19ea0c4c8f8806d068a316c4278da50516142c9fa8d52928b190c3ce40db8002334406d8d350456084c61c8cf5008249aa06dc00119a2036c68b8945187208bc1598d94928b064404c40db8002334411382111872036c67a493d800233448f780991b2a08bc61c48e98a7a16f42b1485181d60a123fcc42922f11c463fc879c8d070f7c1e8833a84cb079413246599dbe374c0ae8de084a7005c33e825281d7005c07580348c93004c8df445f83420d740cd445d95be070c553401788be117400b8649136a21440e8893c8c9323a4341445d88ba117e4a686830c9219640dc871108bd117600b8683130e214422e4683928a005c4b7868312e525be0e5896e92cb0ba439b495d8c4a1fea4adc42d1001255e16a842325b51f8e21287e292ab0ea488d49498c3a275249fcebd272e3fe2483c42705d6434a47bc1890ad1229e343931c907b202489f47e38752096a372ccb7042a08bc7dc40178dca005c3f147dba40e1f6c112822904223e723edc8a704263c02372c0170fb626d2328d35b0135116e211912888b323542d592d286c3109c1778444856f101c7da42b58dbe2892013c2b50461005e1b08639002d007e1f3883c802f0d8431a853111d223dc1b08651003e005c31880270b8e136c04982b7131225d40df8956856f116c22c82b721661b946c948f7880e41fc1b0855b0c62009a22ec8e91369009e013845c91df089c10882291c0923a62e4836091673cdc7a3821b1be1229e7c482171f91225e1d690ca8e1b100c38646ab9eb23dfc10e8f4488bf116422f811f0d5521be16c81e51ce5125e71c84971c8521ae40490ee892f125c72a48659206156c9b4482d8dca20b2428c1c703922552425c2cf2175210e17087328fb74d2c3ed47e38fc626d241ec001050920b64e18c7c856f0adca03452185d614823edc7db12fd20ae1fa8a608fc7) (q (ReplayFast.packedGroup 6 0x1f3421483ea93df1f2c9c649eb885e0faa355c1dd0d5627ac7cb82171fe127ae10882291f71089e0ee81db116608441138e0093b32be40b049b18cae194c391864b03ba196c0ed879f0d7e26c43c48f871f82085c83849b193b21c2c835496b928203464b580d113a50e1e1c382ff272925ee209828a92d703444bd89b1081207340dc896a93c7109c1758af892f703444b8c9b1038e25ea4b4c5ed0a36166a408c1dd03b639cc73d82131d010a4e17182d91395034614980d108624672068d08101a10a4e068841503720a4c40a919c8527204414948ad866a0ed2408c0d1082a182401187c90a5222b2149c0d112061824149843796c6497a149c0d1082a10dc4088293082a06e44b886530cb621943fa894b13ea1e744fd85b30f0e3f9a149c2930d8344048ce4437a1ba034606888151401034631186090c76172429686530a62192c35e852913c61f2c32b81df03c225a4204890d13d61bfc4db8107250e1acc9c580d107d610dc36049eb83be076c204828302c1278e00a80230a520322408c81113dd27769b486091206156c31d49d3933a25040e889b09393062c0cb859e938f271c4cb4365a786105c1b249c7880a077448382eb084e4f0c57c929706c9266e1d7893c927f25ec0e28940927b07840ed8c5e8e0716cc3c687be82bf3934794815f1dfd1a264038902868b3ba4734825f1dd506f630b81bc85270a4c4e9894705be2582149c95313ee0b844e5416182c210a44df865b02c210a421286530f3e0a4c213893d0f1207747ca81fd132d0a4e1498160852b07740ed8f59184e3f4a149c42513350836383893f052a0a4c75941618d121f2c4dd868902c2192c32d87cb0f060d141ea844b0f9a1c0c40c820d0ee200cc0ed8751138e272466049c78ee200cc4e389c98dc214d44f149c783ba342c1088ce8841b1f2c32b81db1992343c12c8d9b041a08a46c647038d120f54225834502c2192c34487cb0cae205c37e89c70a521c0a4e3c64b0cb61f2c3c18d9b1a1627ac1708af6868b076c0b0864b0cb61a243e58783138e332468781dd042233ba0b0c68907aa11144ee83af07521a240b087cd137d058632d87cd0ca61e7c32586bf03ba076c1a2816119ea084466841618f96195c32581dd03be076c39f8161057627246628ca7199a0a4c3c489d8939307741088cf119d21e2412c89c8868b07745cb834493bb1a241b2c1dd03b60d446838cab042e33521a8c1dd03b60d941a88cbc8d131a240ef81e10812283a344c64b0cb61a244ee8a150806101c53487831412005400e8093098613342b44b97802a00740484a698d12277450a840708062824325865b032e1e0c2b48689003a213a50ac1df03c2283e5cb83ea941300540128191025d27760ee81db0fb6026c3ab81db03ba1f6c4c5c6530c961afa381c703142a1b7c50747038dc21b7450446898e06262c4ee84030d1207740ed89c71b2e09646fe821b1e892776225898b83be07844c583eb03b6077405a498b887e194c32581dd03b604f43ed4983843a37d2344c64b0cb61e0c0ee81db0d1229a47c982151c351c0e01590c30e06100c4c1843f131526469498f3c8d5707740ed86aa9317251c4a7864b0cb6076c3c181e515ee3e124c1c94f073e260a12bcf5f1f96095c74449838136195c32581dd03b61f6c0b08f5f1f3e08447e549819c1a08547c447038056430c20380150046031c0ee81db13021c0c3338e831ea23e440728eb91306085c7f54983802a133c63c47038cae192c38149818056430c20184071306005401180c70cae192c4c087038dfa14ac381498181da03cc733851903ba03cc73f81df05763a9414989dd038e26024c1c0150046031c325865b0f06260c4c8898b01e63a9c29889ea9323195c32585310df9262e4c1864b0cb61e0c00a8023018e3a0c7f989eb138e02c405685371315260e325865b0f06005401180c70cae1c9437e8ba51d063fcc4e380ad13061dc44c84ba58cae192c39286fd0cb61e0c07982e1138e3a9a5cbc015003a008c0d380c700692be60ef81e1080a4f0c9e083ea93d727ac3b88a1495ef258c3b8894e94d3089c1088e0894c705cc6e84a2b945605d40bf81811ba528ae5158e2302e63752515c17d02e23bb2512ca25145605940b88ee0945728946ea815d1bc528960ba817f02d23742506c17d02ca3c4a503c405002a077c0ed802305e234dc9e14a05925224b443e8835241e0f1421a4a038822032a4b4ca0312d225c2501c1cb037e26124b4c1c512d12806500899c8df7195c325908308221bec9e149d385ba0ba44e94a01838a25ea4fec9bb0cc31b744c9465f8cc2197a4f7c01500464c6437680ca8d83194c3258015003a025436081dd03b63a324ebc0150046031c95b80ca938f271c3b889d68617069c212840721850af617f937c84a710ac12182bd034e10441f583090616094c05e80c1005127a638a880291af1dfc46b49e19526298c53486db14d5271690d8906938711a4718473b80020f9c00f82830e761a3a4dac019001e03221b1c24b06c51b9e1f786e689eb1c8427a4315862a1ffa094c4150c2e04a49c149a1890e4f5a129c2430572430412982829313189440784290ffd261e3908c0292ff189430487ff062a200238ec60b25fd1c6638e871905e50236047808d00511b3604f8047002d0c5635090eb0d9a) (ReplayFast.packedGroup 6 0x8ae79e822b1f3506ee00e812f017a06ea29cc41122e912f61eb90c488733c4478c85711e250c5633c86cf0045005600a8314881b005437643dd802a1b32046c01501190e6600a8718841b00541064253802a094a00bc015002d0df600a896e86cb005461e42f3802a1dda16bc01510a9045e00a8116805f00540174295802a1daa149c0150fe5089e00a871a83c300543ac41df802a1db20eec0150d29076e00a8a7282c3005432e413d802a17ca08ec0150ad5034600a8662805300541ee4025802a0df2011c01505e500760148015802a00741b28738803b195c0ee81db0fb6194c325813d0049005608e82d70cae07740ed84390fb6005400e865b00460344330925902c2089c7a38f8921da472c04a84d1097a3f0c2498fc70d2e21244549157234a3c1c0c3856882c30e8c08e402382c20474011840b0a71008e011811d05ae195c0ee81db08721f6c32d894f24b20e6457b8fce80470584012811d05ae10e432b801503b6008c3f08415081e104c4a780c7128e0e648b64161823a06e449f411d8cae07740ed84390fb6196c0ef816112a603444fc811d082210344e582930d5504760ef8439002a078414a811d0cae07740ed84390fb6077c0b0895301a227e414a89cb0526196c355c9df24b207944c98f54852b195c0ee81db08721f6c36093c282c3195c0ee81db08721f6c0128161080a1bec3a593c283bf195c0ee81db08721f6c329864b0d56077c14a895283bf10e4355865703ba076c3ed86530c96077c14aca070d7d077e21c86ab03be102c49e41df81a227e421c86ab04a2077c32b81dd03b61f6c32d89df24b2264c1cf82951ec51b0601286530c9647a2355c657002a008c0b089cb018e254c4c282d9015a204229cc981127d10e61b286ab0a710d9601286570ca605842028365087114e629c899c8873009432b843913b114e6012865703ba076c29c8d8f0eae262a29cc96b032210c4012801d0a72208449f921324de14cc3604539832210c401285391016274a29cc431004a007440e893f0c1606dc29c926e85af0b5c0ef40258cae1b0c0b0825103be0092361c0250d57077c16b899c897b195c0ee81db1e963e2c1098fc4852b195c0ee8f9304263f3a012c1dd0cae076c6cb82950d563e5c7ac86530c96007401286c323ce124c26884bd1fb63fa47f1884900ce1a5c4549157234a120c8ee8f0f0ade3fec0c592048547108c15149938ee2277a08ec11d22d525c66fb89711f6608547274971845e085c703432183ca0c824b3cf611c5208547d049638fca184c37f494199a63e9c7b382151c5d1c8e1cf91b28dcb1b9465b8f4504463dfa330c6610e45195e32b872305de265c4b589bb0cae1c8c17889931282195c9ae852b13511c8e39189d292bf102c94247238e7225045008529023e1b063058015004641fc50192128cc3100c4cd4657936e195c4b589ba8caf195c4a08a010cae198436089408dfb249c4968889106a4cb2330c2fb0caf25ac32586570cc2101437e8441087a07740ed89fd1f791986330896312ce430c4fa8997137e257c39149678056069c4a086db135214a44b8466192d6195c32582eb0dfa259c330800292cf25ac325865705d61bf44b181dd2186257c330896692bf110c4af4963884e10a4212843b136226fa4afc6530c96077467a895f042e1afc6ca47238cae194c0ee81db0fd61c8c3858963218634b467582131985258e4b18d2f042633b24b3c9671a56084c6744981881a04744eb92ce91670e6c336459f8a7a16f42cf422783ba076c4598227130105ee3a1817a88eb157c23a818c8dab486c36a48b78c261fa21b9c787255616cc4d3436d86e60db41f5405d80ba0274933406380c622da57cc6550dfd2b56270855e95a7188c47a4a698a7e23d2517c6e117dd28569b486890ab6252a507c1a70c5214f427d89ce922717f43b8891311a928261d0877122be24524fdc4151bfd27de1d687a093d311dc27fc4ff09ee45824b4c1050365089e16082268bcf179c4b446fb92d61bea46bc5c111ad11a624e846893c7010495949758b7a25d24edc42f13d12556212895491d3181c47449c78c264eda337c66f27ed0f9e1ec83e6803f0f5400f497f8dd62b524b3c0011981258e0008cc492c30004655495f800233420b1c38d02c5107e20f8bc087870f0c95a49598c4e4c1a4a8c42f1ae124561fb9214907b0b7c48a476b885a1daa3f3c39722050c8e000832287834e041e04759885a1f9a1f3c3e70eb11c5e21288388ddb18a418ac40908520c5231ec53d0b7e268218ac809062a20f21adc415217a1be40628c3306b628ba1e6c8050dd90d462a085648617090c5694291861205048cc420d900e25fa0efc96b041a264c0ee81df05820a441a883cd080a104438b830a86a3005401282c10c7a265c1a892868c7b18f439cd19d128118f6160910103be076c1418015004618f49e14351884e1cec4f14291841a264c16086fb138e0a42185c93f13b508364c9820d05960b344a94291927e2672106c2c103b6077c20293c305060a4437786f105821b5c01589f5051e077400a802301920c2c166896312ce25644a8860106a24e2c10687390d550d4640b895f263a24cc491894d11aa253a185c2c106161094225874b06a10a4614882cf12c10a4616a89b6841b0b041068edd05223efa4fac1df03c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14f4308918b10ae49cc29c81bb0156270455e87cd08ce18a48c485f709aa25da4e0c5fb11aa24ac464892121161874211864b0c5e1fc455685a7091a1e140a685a0937f4d2c4dc49bb8b8a26ea4dec39f0d6a457a4ddc01d011a4dc24dcc4110372464a4dbc075003926ce408899e935b1b044cc8815132720445288993170d20464cc934b1021254e60580a107d60cac7fa89fb0c8e2be2408c81114a2254c2988b8690231b044cc8a51135a20444a982a0935b20544a98b86933329444cc86c114a22d9c0e589ac9363080c86349ada1022ad24d5c0c10039266e4178c9492fb1ad497a92cd0f79253e05886df04cd1f3e37a86e900451b063e78a51129e25f43e78a511356266c21386c105ce2e224cdc7cf133629424ccc99916cd26ae4be85310f9e29445b382e91711267e4c98a5093370b3459d4993838e2bb24c5c24313150dd61ba876923a525ae66589348f9f2e2c4be899f0f9e06b44cd842713260bbc40b93ff0a6e25aa4d4c64724a5267603581589327264c3e78b89080226724cdc99313361f3c4cf897d135626a45c449ab8ba21c1c2008b7d215e2e224d4c401171a2cec98f8b7c8f9f2bb43e7934b133d26963598a64933f2d9c4be85290a622e241fa899da73e2df24cdc53112f926660e28aec932f0e4c41d49938a5225f64be8b8716ce0744528487b882221ea4bec97d170d236646c8931a35a24c24beca51038e25f4576496b94a203344b58e84932320349b7458b85d6162a4c5c72112a2241a4c2d3b9162909ce136827307d519de33b8b8c92fb4d2c3e7496b92d602c40578afc92d72ed40568b0c8f9f2e2c55a8a51039625aa1acc7cf223d01761ac805c91cf0d64473482586b220924b5cab512d625f24c0c5b90d661f024beca5112f306fc57649778db613ca4b7c23f058e099a4b5c96b16ce14c44b5852912d614b44b5907901562e245be86230db618044b7925f008e101c0d3803312ee25342a58b4d09aa450446a497796e62e2435985b914a202145be894d23162d340ef83fb14ca03b404c8dc892df294422a907901562e345c48b7d16761804977430b85da0c2a4b6c3a112251e8e5ff87a292d72e1c5288953839a2ad24a7c2d9165119de3c48b588ce70b3416c8b9c807b3e7468686bf0ce219cc33a86771f3e3e8c7cc8f370db61dc401e48b38ee222ca4a3c70b2595115640784550e39250e3f193d912a924fe9b483dd21b921ae214886a8e8b185c3a241f18c2e1be485e84d9018a30cc2b0850a82f707c48c0817a927b04ac92f45e78bce035a2bdc76f25c10d662bd8359038e250a482c40910121f9239cc5c10c1a1ce2355c62b0d55233685a8386918b123406148bf8d36226e42486be90ab051c86e80c3817e030c00e48498ce619c44fd47f3891a4f5a3bbc0ab0edb184429c42a3847e0a8a37dc6110a7a1bea3b5c0ab27e51c4e0de861721f627ea37dc5bf0acd005630b80148d571ffc4018713104115ee2bd897c802b18ac00a457b8af64d2c1ac894303a2267a2bdc96d06b207344a144ed8f0e1fca255c60f0029114e09e91a686b326cc2768359133d114640390f686b30d6422889c1004a26f44be8c730a521aaa228c35908a2203c4e044518c164b64432860b24e615642ad894d034e1144229863108aa27b450b87711a9640a422bc50d0a951156318860b24e6069c3e685d10a1e152a1acc3590a5a11443b5845508ae27fc9a5894d12f21bec4f383a10af6284c3b8845108a6022435c84ab0eda1f0a2bdd079102a243443285072061115e3b584550eee14b49a5894d1092041c2d7845708a61e1c2bd88cb12da266448783a12685212683c852d08a226f440a890d10ca141c254903090232194376445588aa25f23f9c3a10f7d1dde1ac861f13591bb6311875888ab115429489aa88ab068c1ac8603135a14b422a85af134912a62d7810688ab1f1c22b845308aa187c3c388cc86b316f4310852d08a2114c29483590c1618ec3b58759102e041c3768a1114161acc4a6934b13ca25dc1d087710b721f0c254876d91362462376d0790156205c20389bd13721154228860109de231445f852d020e114c35986ed09511dae276899e86b313b44cf86210a521d6429889b906b226f23acc609102a18ea276c52909da26aa3a5c80726cd167e310859e8e73136406b853d035606a439c8147091a4baa39cc161003a11cc2b2471b806617da38cc47711d113b6276853113711bee2d785b912f11b3e296810689db114422a86cf09da26f2367c94305d21b3c4be852d134a105422884530d661bb4254889b0d66241448c900b0dae27ec3b783a30f851bb62dc81b912d91b3e0e289428d9b181c96c420d885e08321acc45108aa26ac1ac897c89db0fd430084ec8d571aac4d544ed8db613b453046c385a24562355c6ab13711b0640b93fe8d57114422a83588d2f171c31d469582564242331c0bf018601bc00e46618db634421acc6db06b11776407863a894b10b4106449f8806459a24cc5dd13210d8e1b190390932412a1b1c4a5093e40aa094c4d9082a271c09481a70c1e1f2c2fb8a69044e0d8c2a0802303be2fac68e848f003919761c98397071a2b2232dc6090fd1018e033849500c6477232bc60f0819194e1f893e68c9717f495f931c8be715d42b88f108ad715ac71182151eb515ae109821f1be5) (ReplayFast.packedGroup 6 0x18f408346878c3a1a1c3f64a118dbe2c6a507c0ff23e5103630b840c93eb02c49d941c383862bc2352c5b50b6e2ac2093c6a5024d07be3c0812d03dd262e0e18af28e271b6c36f8ac2891b1b6c36f8b2e80531f2c4f984e10c1e069c3e8848b091a00a438949778c2e27d24a7c04f13152156170894e8f3f18044bb44e38f9a283a0fcc1f909c50cde208879e864f0cdc19341438286215224fc425093d1c463508710941701a448f4a0785d622d2502c62725d1280e1f88a048e070e5c38146ef88261bbc3f44a01929a2aaa4ffc41b083a2d0a4fec6db27211c4e09e871293f3185c20a89f5a1ba302c453c0a313ad210630e88a689c7138c5e282e11731138e16a82c717610936271824c83f30ba442082dd174101360fc804d009206f23dac03f0f6927ce0d3938e93b700ac4ed91b893db291c9af8a5693d71d9482a47af884a1eba4f3c63d0a751f463e891a89173445445c828493cb212435e45438a861682244c4890d7d111e21283ad088d1e6e212835884a70bac290820304a50816102879a93bf00ac61789db8dae35524ecc1610341275e3e5860f01ad11ae29e846a8ce319c4940448989121a6c2d049d38c5232d2363c6470d8d1e7e8c5873a8f371e6c1bf45438a861e7a049c53d0dc61ce4049498ba4a215843f4473980d601bc975456b8c4e1ce20a7d1c1136a053a144d2a10511053e988814e8457262c2b5822a938b190c94f45458be215124e0c523138926fe0d4910c850f44ac14349838106260a4dcc5fd0bf62b5a4c1cd8f11de260c6f649ab8a1e17da4c5c56b1c0517be0358d288a8b17bc2a283ea801b0004202826d0019235e30788d68b0f14f42cd807922590bce30982f28acf011492844df8c1e137c270802902c2159a28dc51b0b0d25f63fb8524924b0fd41f98a3e90d706a487847f98f9a090c4f547e3882241fa0a6c14d0fc5197617482d1167d053632e87f8829705340a5801c8ff30e941cd8ac68fc7197456683a117951f3e2db8a1a8efb1f3c4e746fb8efa467c37d47cfa61a31b23c9c53d27ad1bae37b86eb004514263cd87930a110c9e0008326892f403c78d816d1c5d0d8e1b184968f6b01040de47958f9e27ea3b0d13b27ad0d6e185835a8baf051c2eb473b817a26aa38ac30913dd195e0379316883f0bc46c143898f12107a199c39523c90cbe316832f283604dc1c48333085f0bac44b898a866710bc316832f28360e2431483330956295a199c42f148a18b4197941b071204dc516833314aa1c541d78a47059e195a38ac42f148a18b4197941b071218a42148137145a0ccc52a840504a2111416086b50cae291c3f18a49072a07f401e930b26c21fe232bd0b9124e24a441788310e750e26217862d065e506c09b8a2d066629549ed8a590712295c32b90cb0b16225c1c28a4714921ad4210931d0f120bfc4f989350ede22441a9853d0b82183c0fd85670a42048c08a81de8caf10bc52c862d065e506c09b8a2d066629545228949126e20c4385884b14890e2652c862d283604dc516833314aa10143e9865710320bac8398a4514921c54385839503fa0ebc1c4901e8667101423382f114b2195c1998a568caf3ed4524931d1266248c38a8539a1360ebc864876f25c510be0e3862d065e506c20281370a72109c17592872196162c44b838515c62b942178af105ce1ad432b8af310d62bd498e8789126a24dc41788310c1e25f232bc2430c5a1f4c2fe877125e6206436b86290f2a48f47f6442f865e071c3168137283614e444b8ae50b162b8c217922515ea192c5794539838e0cbc316941b026e1d8457985390cae2bd229cc1c715c214e44e38af08ec3071c1978ae10c5a506c09b853915e20b54128876115c60ebc3da84290c52249457589b90fc71e640a487e293732bc435a8ae115ca07f41ca803d268e4c2c87a8d1c924b1ad42fe82d509ca1b6c979876f0b82049484c8c570ad2130c88a47b595e2270457a47618bfa235449089271252422c417883112922bd439dc771073e1ad485d87bd0e0e1e143fc4539838e1014178853915e60cce41c86ef10261d841ec828501360ccc91e4539838e119c57a840505e23ed42fe81c715ca4c7449c88c90c3a18bc2da892489e72dec0ef8520865f1cec8809083149e14e48c990cb084e090c20881a70f6a0cbc279894d148d1ed639d91012106293c2fd8539232610bc3a2894d27b61ed4523473b8a7244048c990cb070a4a1c2138243210610440d381cd15661cec4638abb065f1f2c9b4937b13de03ec19781bb16f6037c29048c78bf6069c31687d310321f341f582fd0c2225349398aab020a2de239dd083039a2acc2fd90cb070a4a1c1758427048610440d38745157618444a6918b10ae49cc555873b020a1dc41f582fd25ed1e5695887779a1a105a38aca470c962922217c2ed048618a4217871513b632d43ca8c0e8baf050c00e4539929a14e44df8a451372291c4e99083149e17ec2eb92f127b6296452a8a1b129216dc34345d7a106293c279c5fb14ae29543da88d50db6175c49488c70eee13ca4e9c5391372119c9ed8745137e291c8418a4f0bf61ed652b87b51435272e0a18111033914e64a681cd137218b44df8aa90a722aec3a292f123122af44e3c2d513831c2c4a49279126d14e684181cd156617ec5558411034e18b446a8929118e)) (q (ReplayFast.packedGroup 6 0x682123c2471935096e11e829f249d049e216911b04b6049c401434f873620ea089c11302420072120c48b0b82493208ec4d70e121b6412086ca804b2adc012811c862b0e341a740258a622acc55c8025062a2aec36d8a1b15424c9c3304315804a2aec36d894d14362aac993930082ef1c2c1c44025956620140bb8815250e009455e84db121a1b5c43f8a1a82ef20140028775121a20540bb80cd0d4a0c5462c8623000a1f2c2a9875889b7460c5144371a0f2205430484090f96302c05187ce864b07ac00e411d823a14c455b41d58dc24cdc5678928823b2adc1928aaf15661cf450d82e9023a2aec1fa86ce823b1cf408e8abd0c46286c17483490c16104483f885d034e1f2c2968107129e253419b8aab07de0e6c45289990b7a1fd40498a050052161c0ea83710d45047650d82e9069214b408386b3023a382c55d411d8c16104483f811d100e1a2455688ad0f9231da0eac6231092136c86881d50916166c2d0893f227513be26a84ee864b2adc192873d156613cc55f8a2305c20ffc367ca650d661b3a279c60113fa24a441887d30e264bd450d432595662adc1928abb09e61cf68cd8a2889e72abc279873d083a0d2486e860b082a302c05187cb154e1b7c2968107201623ec84592ab13e62662279c349082a2aa41068abc864b2acc55d832515722abc5538a1b07e21e62192c349142a2af207dd0cb0486109c4f790dd26f64da407d832509e61cea1c4c937110a24d4448838891031a6c917479981621b7c3cc8bc884cb0b8497a888104c921fe55090a91551201640a862313b91f3e92f81a70c46152c28047a392ae1e662e68da68e7b0b7c1748a1c8d7b104c3f48c8f2479136e20986bd09b61bd432d4715848610ac38a472ba78e0fa44e146a58d4a02c40578aa28d4b28640598a1c8bcf1f344e987990bcd19e639d885c827b215c09e9303003916b69c288e289031b7401c91ad0e550f0e3c283c28723183c5f94015802a29a21abc13316a9094e161906483f30e441ab41e183f21cf200ac1cf002906f61d492a6802b073400a4021929a2d1a00ac7a3002a12044a687a3002a120435290dd015610345b385ad16462d1c0108b6b0dbe2304445887f037900862409369081a2d9c2d68021100a240c99c867903c2094c1da855b201d1a9620687a3002a1204010894d16ce2d1c5b685ad0c5a25b43c2878d0d5610b45aa40158f9e00849dd8015081a0084528861b0b5a31cc35285ad0c3617ec31788eb11c22e544188ad68d4b17ec5978b1f0d4a2cb2255c62b09551e8e52587a30f9f25349dd47a38042119c20693bb25e2294430d85ad0bf6285c5238a570d4b4b4c980426d84da1a0a19cc3a114e9094e1d08b4684931a843d1423184922cea010c1cf039a292c46493bd039a1f3c20688110b5a094c20688110042437430b84071816028405587cb0b5a069c52a8a430dbe230449c891910fe211c524849f0d4a291a010d0dd004247f49b4840d1022069c40989030ab60ce440985ad02a208c479487ed82662922129c7cb081a20443a2937b26d2101c30e85fb14aa18bc46d908b108e25245248a45084a090c12989bf03bd1f3e2068811039a16b430e8a570fda17ec0e685ad0c3a18bc46d908b108e292446e892311b6422c4f68ce3140e29121e3d2c111c106f61fb82db073a0794395826301560f1c0de472b85b60992352c3f70f0e4aac47283a1224e0f143958266890f211c24344a18f1a2d82243cce31665103618c8a6886430e841fb83208633464c3e783190c5a121c566832f14362a9c250840d1575128655c86df05c202c421381c700720ffc84e8a65154224ac11e840721ee23043dc88c6890f0c643e78abd0c3a0cbc50d8aa7038e2a840d384070d4a2ae424389771575121e3e7832f154e1b7c50d82e10c3a071c55080b10bf623ac01c83ff145e427453285a71242423c1e284a121161c1c3f88ab10f0a121c8dd913b0bbe301a352c6a5244a2aea352c8eb0a5e1a92206c40d026d1f3e197831913f218a40e69193277a290c4c8840d15261f3c539923e96872cb43708b9493f30cbc0e68a43277a069c9ed87cf11d627e452b4b3b8856459a18dca2d0166290a0dec31b03792ca6101813c96372bc4586c6db15e52bf61fa83f315e52be61ce91b295ef143c4eb4ad78dbe268a566c6291321281e1d48a0686330c645344ac38ee24c823b5d15f11a90c668c98319277a1034197874f15862a9c55d823f07fe1b846398a17059200e4494887d0ed6099a561c1cd14861f3c52b83ff0dc231cc5618a549593402c0834ac7859e4c8a561c76b118221fc84f4a7392561dac4604319863229a652781cd1565284e9af877125ae249a18cc74f14262af430e8a1306320cbc55382b5142f18b48c48a549427284c464c1cd14b123062fd88c911824cfa509c61d039a0c641978a55056a290a18cc3190e9f2aa40e68a448633464c50988130c5a285c9de83190e92229c86e4231a77a43744098749014200649bd933908121f2c2128839089202443a782310dc9285e8c98a13102607349de832f14b21f3c48193690ede0ce450b8a49072e488498e4a1790264ef499c90dd0e92028400c93691206069c20487cb084a20e42248d290ab61d3c11893a09427284c1978abb154e4d7450d4a13839a0cbc3e793db14ae1fb64758a428c7b) (q (ReplayFast.packedGroup 6 0x204c9f29399019a4e8c0f28e7888d71dc446a86b9073e457a086c96b021a00e4214934b13b209a40f289cd0d6a274c204860f101224149638f7f0ef61ff2086c039269627644b5826903ca0b6c4e6839f0d6a274c204860f258e268c362846b1182122c21d810d05ed11ae01c896b269627644e689d3081209a430792c713461b142e581e5075a26fc235853d098215942b181890ef61222235c99f13ee16ac3c68f72821b172c30792c70f960e7c0f289a7195a122c2d5899f0562130429e846b033e158c09181490bae0cac08649bf9492071c57249b38b8206824d1c6b51345269e0f2839f1eb5268e0f293591efd25ae13480392696211a495c1df097923361cf92c8918b0bbc15b48c183ca0e7c7b348bd918a4392423ca47038e2b8a402d0ab235e0682111c9bf034100e6111803916451aae1cf81e505b222f201cc22300724d245b2896b16da1aac08f91a7015628bc23089cf10091aae01c822316ca25ac5b6933712561b843559348908342045b644738a7a00a49eb4223908211cc13481d1148e0e6c4b58a57247e1b843b88927111245540f282228d574de446044dd919a0f32239c039108d10b63c2842d0d550f3620c93e084d718a41e687cd034e170463689cf18de11cc8cf84dd04d508ee16c839f04750f3620a83cc807300e44208b2288d3186c22c40398a5600e44b58b6d0bfa09a45a39349034e220c5b3846908b100e60e88a5504d2291c9a4896b14ae00e4494887d26ee02ac4f8496ba1024d224b4c5c1217d232e2e5819e822b050408a472b828e1fca2fcc5ff0bf62baa26fc53d0b82137c4eb4341a1b24d7a179c7870f1a2c22134d3cd04d217e485085fb0bfe17f49a48aeb15e60ebc179877f10a60494395905b068112863c384a0908f2d940e88a4e9083074452147c58242023c0d04269929a09a49a441c98f8a29040e48a8c8f8b071c0e88b0a8e9f25ac42346519f1a110c1154269a79a25344ab884104d240ec4ec86dd007224a4418903b13462762134c8410fa60ebc201862d0f8a1944134830320e64ebc09291ea84d30c3c134856f0e9e1e844b481c714921e344654969861e09a42b787a10e9e2bd4572878711970494465495795be071c52146518c5a21043e983af080620643284841929a274c06789d9108216ac46b899e90830ebc4ca88530d6a210452c8a490f124c741ca89a69083071c572884115e91f161d7840306c21f1432843c78dbe0f1c317494995be4d2c591493988322d7a3aec7550eba4ce2424c9f5274e2c9a419c04b26191f1640e864510310fa690d83e923bd1ebe1818d990462044a395c8d7024a323c3bf8199068208bc8e84231835608c2322c40306c1167620685ab129111a630d899887d31aa42d042f38c8619141794369a78e1cac1f4846906d1150e1818403055a065226dc5430b390c662fe86b50b56186c3c68395264a1f02123c247158d0ad620187ae84d326cc9d8891912720ad4272831920760ebc2fd840312320cbc06789dd13a627b43e2842312ae068c0e38401148648fc11f80b3125620cc4b48268856b139418c83af065e27744ec82b5132a274c4ab8661038e24a4521887d09b50ad64ec8849038e4f6c52182b514b109a699b83ff0dc209a24f6caf5038e29624eec4e526960c624abca2d15be4d74579484995be2bd45788423109100f635a803c92734ec44ab8939149e071c9a58aea927314ac1d784030c5a24e446b8819243e11224ecd3f114a9274e52b89c3838e2bca4dfc3dd033d262e4c58aba9323253409b41c383862ae24abc957277925de55381cd148524c611f82c9126200e24b6cabb039a295a4abc8e7081909a64908929079621f417e8c6304d1253e2fe85ff15e5252600a8ab492731f342b549198e9e2cc2484c8c112711d3e3a78909269623aa484c74f166a072441f8ae091d72b840e38a44848f1b5c0eec3030c56049c3c287bb0ede0cf412381ed03b9239e0d38882846708cc0ca48e3a5a6198246ec5ab1081236e327926491972fd434c48c98fb2470c38148c7872a4c52456c55111e904b609692a68d4707f4351484985922122445c78d1509220e411887f8a4e00ca41dc78710751a1e2d587870d0d212630e870b0dbe4b4241dc70b0d0d20162d589988f9f17044ec457d8ee21efc48789111196248c2be425585fe0fdc44f8255110e0c72111c3f7261e088a12ac7c5113a227c1e5892304a9098e0a092e4844746341314215842a37e47bd82231e851f267c184431ebd1e661e7927a845f004c0078158842f389c0b88ef0842b085410b822f1c1108567db82151ca11cf639e8799045a084c7d947999eee08847a0473da0223d7c10b8f9e8e271c4c39e8221046e381a39ecfb3043e393a389d0111c4e088c7cf4709809e11da379ce4720a6088c7d746d980f20542367cb2b03ca2d3a365c6f50ef627ea19ac19f066a066a0bbcca5059e05da35ec60f0d791a96121923c84d7175c135446591ce24243b941158612045423246a39f2e4d847fd46898d6a0e7c24545878b0e05f40b38de88b0f38a40b28f168aab0ea418193bf0d7e155434d895487230c0c1c845539092456a279c1630fe1136e1fe934489af16cc1c4448b9f92424c7a343c38f8e422c44183cb07861fba179c6f305e5013620a86171fde01321c4c787255a338a14fc1990b1e) (ReplayFast.packedGroup 6 0x8fc42a81cd8a522e0a0e4c13f2102071c9bb8a9d07de0d3c44f887901564404535909f0a522a4a0e3c0151721070e16886e6827f4d2c4204039802a1cc2011c01505422a1a00ac023002a073c0e88a1a8047005401c84310c5a4404a0d4015804607b400a4023807204fc0e690cb070a162c00a81c7065e29440e4802314b2291c3c383c6827f073401c8405027e0bc47da8015038e0cbc52881c9035a008c52c88eb090e0d044998847124614e209fc03903921f4c00a81ad004618b4a0d81c3027e23aa0e1c015035a276400a8023038e070c52c41c9802a07240f6c1ad2779072600a8039039207b40e38039065e29442ff81ad004618b448c941b13a6211c52c83af083e276438586868393005401c81c903db073444b81c700720cbc52885ff0046296446e8a48839b00540d69348839300540e48039035a274c47584810046071c52c81ad13b2070e38581c2839300540e38a8b007200540e38a6d039a06b401181c9065e29442d5860f0dde1dbc1cf8388839b008c00a81ad0392071c544870b002a071c01181ad0392070e01c832f14a217fc343401584da4ef4136831106b6070c00a81cd210609a452381c3002a18549398105210625dc9af8771124e222419041c38386420c1348aab038618549398105210607b21e3c5ab122507b650981ec8387070c500435b84da464a0e1c02303861ff43e9845d0d8109b6188835b04da00e401183c70b16225c4238af50c962b921e3c039080a1f4c19786c10bfa008c57a83c705e210321e3c8eb078e2bac0118af50fa600e419786c10bfa276441d85a911e10f1e01c84050fa60cbc36085fd00462bd41e3840d9f6a237457243c788461f4c19786c10c360b04178894713b10d6e136934886230d6c18883c708b2274c1ad8311078e116489e83c700721034240c81307bd116624081cd21ba02ac136845927ca489440981c32672204436b859d14d22aa44848ce2878f0c441e389c3090309b40e68aba878f0c441ad840d078e44f401c832f13b22bb44e388eb112e090c2c582eb15ca4dcc2fc88dc878f1034188835b2696073424081ed04d22aac1e3804d142e168c4d143c78902073430e81c31022285c53483c703d912060d380fb065e204484181cd142e29a4554870b0bf61a1a206c45926910c461ad840d062228fc1ad840d062212049f28813002a286401c83df87be0ebc20f448186b6103451b83118622120454583118f8e4da422c874527ca489440982690072013400a81c31206287c5108a1d10221dbc2ad927d08460fdc11f83891eea35f46718311113111a6276890f1222422c443932b0fe110361ad840d08d24ef49f18039065e2944255889711ba28d2255ca31147a1c2c01c832f14a24f8c343446986b628dc206c40d08d212069a5896c88d32a2c206c45908d229440d3840c88d34d2c234908304d2285c86e80ab0f0e1ad45238a1b14860e843a7912707ee0b6c1b98911078a2402234c01514351166136919286b7008c57a835b08b20734011934b157911660118b6e86b7008c52c40c5818a0d6c37c8640885f0e8426b440d9106070a1bec9f310210a662098298864b102c1d582310b6a0c0c9538d9906490dd60ef8319a2661c8438f426da20200e2123c2dd05d22cb20e1c40d065e00e2011c0232326070c88080232691070e01c91930047070c011832f05d610148998721024e241c4ed83750ff1070e0e18247039a09a45234247807209a455541c3804648d463981c302b600540e68a17277a439452b9083015612044bb41ed80722a9a0e1c023038607b4217803883db103455d854d08d21b020e1c02318e6049c01c8a17157627344bb412784860bac20287cd0c5613d4899872101be241c4bf895106fa331c37b8850804712ac093802302b64f340e68a46824f008c0e181cd18e6049c00a85b707424d7c3b88927105e1f0c35985271499070e52b81cd0045049e0ad8a168047070c19786c10c36008c9e68abb0bfa11645554023a69623ac4e985fd03860cbc360861b080a31cc316856b0046071c22c85ab06321ad4423862f15ca0ebc47088df106220bc1234023880a18b4639856b004616ac18c8a35075a41cc7da862b0e2a211c09387910fee04940eec30321ae4a9c136829504ee30fa011c62d18e615ac30d84050b560c6435a86fd1492293c1d690730c561d844238303024e1e5c3c887f70dd625fc0ee8023122207b4491926106791d8630d845d8bfa11620e1c03918e6070c554803915762a9c55c8a1b12624d7405590e514d1070e01c826918e62aac22e898b139a070a38fc3750979136e31387610e3e136a1efd3ff05e20f641ef47fd8c36187456c47af8f96183c502478f815a21ba179c2f313091d3e0f28a42836f46d485581b68e2b1dc44de935e8dfb17fc47146fb8ede315a1fac3f521491ae63c7874e8477079411d45b587561eba2aac4030aa90dd6a1e83748ad727645c743cd87de0f32139c00104e50d3e1f7834e8ac706a438a454d9372009200ac15b002912c602284b10a9a01bc0ed867f11ea11da25fc6110df50f7e209933c86eb0f7c1ba448b87de1bf2086c4bf13d100e608680392696255a244c87f0ad511ae2188948878f17ec2d583c6821b0434297803926964ca42da826900724d2c4238489129e11ac4e94489821a00e49a582690812)))) (q (q (ReplayFast.packedGroup 6 0x5f40b98dd8850b1e7c8c79300824f0a1417583210616173c09380dc8617162c10c428584860bac20286f106164f9414281c703c6175c0e8858b026d175e0db84010ee242e44938889265e117444b81368b9f42f437c84050d49040e081941a8b77253408f421b9b1e23bc79f821b1be916de1b4810686c70d8c083440f8a1a17da012c40f06061f7440f83a923fd005600a802481bb005406e4009802a00222d7c01515d10a8600a82a08b5b00545d945ab802a173a2d4c01515a1167600a8eac8a9b005455b4539802a2b0227ac015173d138e00a8ac489bb005454c44bf802a2c62255c0151521122e00a85ba890f00545dc41d3802a074a23ac015135d117600a8b5a88b300545c7442d802a2e9a20fc01514f5106e00a8aca882f005456d440d802a2b721e8c01514cd0f1e00a8bb68747005457f4389802a2c3a1bac01516050d0600a8a3a8623005451342dd802a2a6a168c015162d0b3e00a8bbe8597005454742c58c72134a141ca5915ea07145b7426b813e4be2132c9b524dd097630590a1023d006600c84e108e9096616782cb1511095e037849084ab00545c9423ba2020f02112c2c104ae096412e8e74836f0054577411f820614c400d88110206047c0db90810b861884305863b1036182c2e1853d26ee1b8c271877c83c307844f58765202a1ec483641e18ede1eac3b290570f6e405a0dcc6df16c906de2968102823f006c4088225003620442e2811f0342066c0a483b28207006c4089081036e078411d818b032e06443088c6d0a7a06e49bb89cf0dc60f3c33f919f08ee040c33185a08477078400d8811044b047c63693770b82273c4198baf033649a405f85d683c3420400d88110b8a047c29e84bf237506de00d8811044a06dc308811f0a7a4ddc2e086e30efa272c0ce8147018506de00d88110b8a440440281b703c207347b341e1a102006c40887a51042207431482250476184429e85c103c108ee00d8811034e171404789cb137631b49bb89cf01461572112c01b1022047c4d941ed914e1d220f0c6e304d61df20e6c0150d9d06de00a83a3073e2f4a0abc411089e1cec141413f87de1372068c0150589006e4a6934b03da14a40f68531003603448809081027e06dc0ab8b5316a22d2c12389a5169106de1128a7f14f229f452e8a7710560b7c846900a827f055c53a8bd717a22f545d18bcf05c22692068c52d03d9006e9a581ed0a62006c0f6910126ee02ac068813f07361dc40db8247039a106411d866d0c0214a459341cd87362d741a08b20836f29245218a55083220f209fc0d1220206b44a489cd16d503460f69081003621042e489392202047c1cd8a5716be091c17f878d079a2274446835502620ecc0ce401b83da006c305908103c1006e0f6813f0ade034400d81cd0b9244049bb871d01560bec0db839b04aa2cb416e8b8084ab0e6c1fd82e906824e7c59341cd803603440f6813f0ade07342e491010e3a2ec417d81b705b2079486a8be8839b04fc87b801b01a207b41fd813f0ade172488082fb036e27345d682e7273d06de0dc83d126ee04542158baf06221a3c3c8923a803703440f69081027e15bc00d937701562e545978265091a0732068c1ed2102034412a81b714aa290c1cd8771122a0b7c36e8a0326ca122a0dbc1ed036e172438e41b783da42040688255153a29ac16f8625027e10ac30582fb036e41d40f286c51a1a105c2998a931ea109565458a89139a297a068c1ed027e15bc00dc1a70822034443d87f900360dd20f6c1d1269607b20e1c1f71032070c9b4423b87f610d433685d304a907b60e48771027e0b440f6832106160cbc00a823b0a6a2dd20f6c32103da0724880832f07360b741adc01516fd0b7616e86e10162280c99b432f802a2caa190c01514a50b460e480150fa62084398423b8b5e08ec46688751235008e4108022858b1d6c15041d58b5a0f3209fc13f05a24db4598934b05a24db409f81d5058a44042948b4b26ba2c7a162c2d126da420409f8b5283ab0b449b69081027e29fc53a910114ba075453c85370a6629f453b86dd0d664ddc16280ab26ea21e449741d585a24db409f8a7f220229749bc81d485a304fc4a681d1802a2d3a09dc38d0275070e86e84150c2e069c4a9413f8386074416889ff027e440458e86e7116618042948b848387005416881d1167a294c0e18b9285a30b4429882d126ee02ac0e8813f22020cbc19043418dba280c48a432f8cba0fec2968529065e2cfc59b89a516710cbe1cd83fb08361b0c459889f0c0221e45c089f1164d0c86168853103a2291420d813f14aa20f48808a4285a300540e88431027e0fec3e98c5d06422cf452982d10ee20e6c45991590ba618044508b7f105e420c29a8b2b16ea09542d78b5b085a1efa190c01508621f4c41082a114e22a64169883d1166299c3008bbb152109b63c3888a83a309b429881d086234ddc0dc811f022a030c0a2819b00da1e62136d34b03d909a600a8be083db00545b441d1a696074409f8bc5220227345cc41d1a696074409f8b6b22022c8c11f877126f2468a0f0c81b26a107460e8934b14d907469a5813f07f62a24880937703c2297c055823f235624520e7c015167904fe0e48531027d072600a9081172104fe09f9081168104fe0e4813f07de42040e38b95069e227c43c9101165e) (ReplayFast.packedGroup 6 0x23c054934b081a273420d40a9804a001c17782eb0582073414f80a9097d009604782ef0221001e00382ef129a15aa003c2ef054211040258007129a07dc0e383ff0dba04dc012845d01ba0e5437d86b50fae266c493408f85de001c175815b11da0cbc8c481c70dba253404740a985a227341ba408f865e056c49d82c103a207341ce90d50f920d6c28290e48103073c19080b5017e0204047804b05de0a8422087cb000e0e7c01281d0811f020405f804b05d60e7c1c8841a810302fc17782a10f961104025800705d6044404780150a7204dc040841b0b464d62040c2ef0aaa0202047c2ef05421f2c220804b000e0bac01281170186001c02587cb05de0a84220802505d61b14054808f039a37c40778e7481530bbc15086c5084e012c22087cb023602a40a1c01d011a0514465411b83520a441af8262822f0bbc150800700961f2c2208025022e0bac06182ef05d6168c06641178096001c17782eb003620440a482051136030a05fc2ef017e044620b934b0ad502fe2a686b505d60bbc02582a102e6202405f832f02221e8413490170d8a045c1048e8a822f02b405885270711044617582ef000e012c15081730d6a02fc1978111022e041c36280871eba38949f68e8701ca097c75f901105ae324a08bc3050b8a149c3e280cd015226ea088c6b5017e0cbc06186c5039a0a8408b80ad041239d2061c6b5039a3d7205fc2a11012109c9b4936b0386006c08d90dd022202fc4088143018626ec08386c5010e389425d819300d2136a0b9c39508b902d60e782ef0642012c00382eb016a461c0ad82a10b5206fc35a81170273056c4a6893a822f20240db81cd04aa11747ae8789117e3d9205ac321037e073c19080b505de012c00382eb02b6020c1d381b705424da49bd832f231207340e88df126b2278c2b692bd0aa622fc4d840b580960bac1c8408184624a9c18181a7022e150c156806b1d1900962da92a6800f0bbc1758427058200040038443087a218c15084dd004a00ac04086bb0cfa4744191800f05520aac1258963091902061e881e327d60b7405a8081027102d61e889cd083d009636b80b4800f0bbc17580070d76460401282a1088205cc654939d0b5505ce01282eb000e46bc84991b50d761c4c157865e804b0bac00391810d760bbc01280b587a2137405a86dd05ba102445b4025800e107c1759181235e42ac84986bb00021c4c0f982a7004a4074781831720ed009600182c1088205cc1b681990621001e0038025027325341a04025804a001c16e82ef09ba0bac1e881e30582020636e8d11125221f44188c9f09561cdc35b85270595001e0128007080600040f182ef05d60b0404088b1009204e43218681129a24ec2b580cd27a6031c14f8231074612fc8ef86dd0e262e6c9f6408185de009400382eb084e0b0404081b5034e500c8728327047a0cbc0e3909d06b506d63a181e3058224ec2b5829f074612fc36e90d50cbe0e2482d8c8b0d021d9a040c2ef08060bac3a1800103c6109c16082a901020c9c1f581b5065215ac14f83a3097e43548f68388853f131419786dd038d0096647800788060bac17784270dae1d1c8e88007089206d414f88090fbe009401583211156474433e8001127606640d0822f0b0a13645f8429f884e100c22480070e8e06d417591d1001e0044455867d0dae000417789a906c241f41f383211276066401585cf0c4e0a7c4018818898b0cbc0e380ad25223442246c42713520d841f382bf093e477a238d0b11a2111be2d984ec87cb195494e879a86c3190c8b142798cb23b7c531424f95f61b74589420f891a2c9c36e8b8281d72d0c5c040df9602284458840b593c2243425583d10dbe1372040c00905d60bbc05a8009055e0bac17780df07a60f84107800f01d611bc04086c4841f4af42fc40eb8ada47aa06fc2ef05d60abc00480b5034e17ec04c852d026d02d6221802b1b3e02d44f08529007102d60d385eb0bc60a8431d91ef23061ad46c940818a5a069c09b40098102037c004804b85de110c01c4035816a17fc00780ea801302041d685d707ca109c00482bb181e01cc90d84c50d3e00d40258471020d002606f8081075a0ebc2eb820f0a46041c12786c5001211c4682810922a5093e2eb8081084e0f4c22583ad041e148c08383af0e7e11c4127827881bf145c06f80810bae0f4c1b086c5020e11c40d485eb0bc606ac00e804b006a110c9a744718da6065c4164361902e4cd213cc471021220b2040c5d707a6109c28b83610892432c22289d1010218e436281070da61d0c13c824f80d2076a040c42707a611144e890cb06c2175c29d80df0102069c2f1802b0bf61b5c0ed93ed26fd020606f85f503520f4c2f183e103560b5c19d824f23d6445c0d080810a15175e1e984270bae11141d785d7035206ac04685fd003a01cc2ffc0b5252a318463f45fd80561b5c00780350a4e35522ebc2af05d60bbc2eb45f984f220a423745d7835206ac04681a70a5a17f415084430bf2175c29388488bfb0f4426e802b0dbe149c25545fb84f2424c23745d78bae310c10f8c468bf3069c60d82788baf069c1048bf68b9f2cec117883683db101c30b881303da43ac1db84250eaa20e20f6c813034e006c86e81ed10210c2e88083b72195085e35a915f0fa905ce0b984431dd605c470b4173842e)) (q (ReplayFast.packedGroup 6 0x2074050c0a10b9a17643ec825f12410cc619885730ae23c32096c12d1e4615e482b433f9e120cc42ba8fe08677090c202842707d50ce678f903f0aea4122199c56109a502160428106865314a41b8420f8a520052075c20f01d508e64a6823883c70ffc19f833b0ede078c3ec91ad04c10b469ae81c684730cbc08882d10782071c1ad935d04710c9e78a900902da3892192c3a506710c6e171831a8647069c089d1730226292a18dc2e7059a2f1218bc1a114560052188c1070b3643441b440fd81fa0404093c19b024d0c16182817f02d237a2182cf2502ca3922177c77516e1037692880dd08ed0b76304811085af01bc28681eb09210b1e1368a5085871f4c06740898112041a14bc41d052d04464c8832126d60b0c16881cf283626540888255058e109484381bd05ed0b1e04f82c70fa61174067870b194a24dc4188ce70286041c293835a85a30ebc1e042c3851e506c152c3af04710a6e2c085d50afd029e05389b6852f187c3c385b3164909e608f8058827b180410b40298d96215c30881a710220df429e80290fa2189c270814b0b4a142409e41ed929a07b413c832083db0cbc21281ed038e0b0c190823f213a14ac1ad41ed83da06f213cc32f080e073c00388c5244a07341b7854d038e0b6404190d51bde0d6c29a8098848b02ac87280b08473001c45a81ce841700f40e640c798ce0c92050c42109e501261d085b30f0e187c23440018002012413a80c70356028424f42078a7a48c20eec5c9002905de0ee906f02ee41ea0eec1dd0f4e1ecc83141dda0e21ea482c41778f5a41820a1c6df10850506424831b149d049e5128014824719640b382788243398472f85731cc5044e0e08a2c8153501423b40a58036506a04fc32f026e00f69a581b7269604440e885ad05ae10141fc803d08b20bc423388131f6a09540e3845d04be4a0a01ed34b064204440e883f90b5a0b5c17386b5007a073c0038243112e049c22e835b14ca071c40486bd04aa1b5c12f9108807b1ad408881d1073e0b5c01e845d084a027c383870b04aa20243158803038e1e14054409fa6960c8408881d1073e1c9435a828f007a11741d684051f6a109417383f90b5a0b5c04f811301d2212c47d88fd11fe248c43890b90472071c14d829710120f0c12a409f8d6a1c940e8839f178e038404f85192025027e90086c5252a050c052809f05164a5c158896682273afc76082a5242e20247618771038d00f614783210d6a0b9c0fe817704aa0b5c21483470e4a4d2c088840504a218ac92e803d08863e3c3bb86c51a1a345489182890ce219d412285270b9615a409180c882230b5c12883af0b1604440e7845d03fa048422c811304aa10a4315925d00790486190858b039e0b3408882d108b9044e2c581cf022205dc22e4111822205141d7819500da4bf2088c58b075e0b5c2028111040e3ed4119800705e205240a08459135a32ec12a85550416255499d87f703ba0484089844f0356257a103c58b08ba081c16e403d88522034404862b007a116216ec3210b16073c0fe83af05ae094416e90c905e2116417788090c5600f2177c58b039e05dc12a42dd859a10ec68141119266248c9a582d7080a0444177880905ba06da177c4051f6a0bc416b88531031082e35a820b06ee47dc32786430c9a0a5412a87870e1641a2119c303084a08ca16ec1c70af6426a088c58b075e0b5c10382dd08522034864800705de26b422c8207126a224422e86b503fa0e543c68f9d0d320ccc17e811085df10a4864800705ae203422c8809075e0944314845d03fa00f61ca803d038d0b76190858b040e0ebc12a81cf059a1174681817705e2116216bc32105421014178844708ce4cd412a81cf059a11743c486a284bf1e2421087c7071a0bfc845888d02760f2c3f78353039e001c11e9362837b102481041b5880606f2067c459019e0c840e381b5002a4f948be41b5838e0c8422c81b504be120422c8321038e06d411d825f85ae097c19782d705ba0bbc05980cd102610249cc82d9039a39ca177c81303da026a16ec75d05ae0334059825f0582204c204800727320cbc2d681cd188206dc11f83fd08ba0744130922310ed0b5e9b582d710260f7c91283af2076026c06680b3000e095422e81fd072a39f49b0914485af4dac1e041b5838e11649f281b508b20c840e393e507810b461d7864505e204945fa8d02846b3df411a8dfa819f0c84067917a816727d405983c6819f11640678813038d033e06781c6816302c41ad40cf88b20c84067815b05a2102499a93e5037e0cbc0db81d108ba0d6c0e7823f058e02c41fb933912064da417f838b0dae1dbc082933285a31d1409b42cb8c023b62154c1651bb10a9e323894484d3236c8e3426383ca0b6c3444225844a45b212fc11f078102ce12f84ab01660d0212fc0b1015a0e22125c1f70e3108c60b881651dc908266ee815d1bd508162de93d683ef23a4027909083e714b401941eb8c0e035a0e1c5bd12ea03fc97541b5a6d6047a0ccd11518ad064e3b88ff282e717cc803412d8ae215cc796411b96ce0dcc5b74117881607ac096411199fe482a06ec67f0cb5030e31285dc81030e8404040bf8c42170c3ac40b58fea1b02054c771239242e2047c4431c49020630f87870b6615f2012c6070d2d001e0e7832101020bac1978025000e) (q (ReplayFast.packedGroup 6 0x12a40c7801508da18340aa8f050ae612dc7a5415580d60dac0aa911906a101fe0778f4d0952133c03f80ef1e9a16cc00a8527095101fe1d18def01de3d3403f84a8874703bc7a6856f1e9e1eb43d987b91eae3d547a391111b1d08de8738d8e831f03bc7a68f4f0ade1ecc3dc8f551e8e44440258d8e80ff01fc073c4b51e9501fe03f80ef1e9a039c7a48237031e15cc78291070982363a0c7c05b02b603bc7a6818f0745106e0778f4d079623448ab83c30d161a447a792171ea508de0ad80ef046e3d3217ac0ef08f201fc23084d30d363d3490686bf1eaa263445788d30835039e077847900fe1184269815b1e9a0bd445488af22ae234c8fc8f570d36039c35f91231eaa106e1e587b70ade15cc7a38be5043f0dac78240e781de11e403f846109a63d348ab91f91eae1a6c02d87410e9a3d4c7a886910cd21b241e1856f0ae63c148838f3503ae087c0738f470ebe448217ac0ef08f201fc23084d31e9a26347aa815b082e03bc7a6920d046f3d5c2b891f9031f22ec46983ca81df3d6417a84cd1bde106c04180ef1e9e08dc7a38d8f09663d2c31c86b508b214d400a85c5031e26b478280e90af23ac46098f568837106c19042f581de12e47a740ef81de37bc26884170d8903be20d82f51e96132c8a58f49123a39cc0778320883718e47ac42f585ea105e3ab8f5884bb10c4575825d002a072c52743ff8d5e1e2c3e043f9873a0fd60448e4482e71ad423841578872055c80185792019055e2b98172825f010407c806b030e055c09742f1837a094e2988320837b14ac298800718e60bc41fa83f907fe16b44fa8137065e095411c823f0f8e07441fb825310ee488c22e8425075a06f416843ff8a620bc41fc88ed002a08e40e643f987f214c400343f98a620fd41788725065e07b49ae80ce87cf182c1f343f58a620d6a1f3c01b25ce204218ec6df15910b3e25c87c0818f10ac063419789a616da025c04b0a5a062e0cb818b009602a40c883af059e0c7405f8621075a0f9c4e486c7234242421f3c53d059d0c762e880c30a2a177c2cb42cf81520b3c362804b0316065c37686c1063a110c40789f7095212e40968fe511f24eac24c43d19fee295218ec1970d9a012a057cae7015e2d92046c1ab03520232124c24910010b3e298804a84b31b6c97a420b8c020fd2054c0a90a5a012a054c20b015201bc04a803f0096065c0c886070dc614f44cc9143097212a412c420b815201bc04a803f0416012c0cb86070dc614f44cc91430a2e12e451684a9059d02ee52781c516c902a618e820b0096062c0cb8191070a181c05480bb0aca15a44cc85e50bda1dbc31d80db097212a41328efd0f863a6c48781af211628b457383d125760a0a1e8c4a91296202c25c812d1dfa1f0c3fb89170a4a20c41358e9b035e2bc457382ff12c902a60258607063a062c0cb8191008a02a4264847718f200b42f285ed07a218ea1efc5751cd50f464cc84b9025a25f4153402d8c0e00b21d5cf711ede0df47b5431d8a52012a167ce9b01ca3b4a12ccefd035e3a6a11dcfd91fbe0df47f242299fae0e247ea420b84ba012a0fec31b04b229b2025c04b02070eb41d5810281670a9c93a404b864207f402580b304724ae41e041fd809608ea059c3b3009711741c2803d075e012c16c82e7059a10b422c80cf09ea0fec3b880b3124e2224417831d04521ef43c4878d059e2b3424340b3807a10b485c846a80970ebc01e820b26960f4402583df007a46bc739852b0165012e1d7803d235e082c9a583d108ba0644025800717c607f477383df1ce206bc0db43dfa7da14d4066420b875e082a1e8c3af007a46bc19084590542110c0e686b519e63d3a1e5c49309150f1e24984628787124c24143a3892611fa083c4a3020d021e0438106873b16e408343918b62041a1c5c49d020d0e2624d810686fb1254083433988fa041a18cc47b020d08ce1f08318825b04b419c4231875208ca104c2310411070e31081c2813f027c1e0437782b62be212cc2cd04b10c8e0ad832285df183c1774375899e036a16ec2dd27890dc602784770a9e00cc47a436d88460f0a07dc1a701f50da6405895c86c31924382435f8ad213240d04353a10600521a0c9ad13324d3436040b594961f4c392941b14b2107440d8529149e20ac490908b255602d217fc1c516362baa161c94d036d07ee841835a83930c84864893a8013074422e8255039200f419783f706be00220e4c81f103a1c94161400983a2248400483410ba616b446a81c88013248443b825503a2173430f88d51326033c392881f064200f4197800910aa12241ad4143a5ba041a004c1d104aa24842e688d5019e1c9440f803d065e071c20487cb0c3e264c22e878908420e3417f823d028608fc0fd81cf000e0d4c21388910a8a24d43f7870724da00241f587cb0c1e25644eb85c10a3a283a1a0c92108ba07441c682ff04aa10843c48f790fe224d4448835303f60d042a681430fa642e440e934b036d050e11e890f11f611740e8838d04aa1e2406781c70e4a1f2c40f8321081200f419782e1047e073c003842705720aec004870707d6050c67392c306b6041c96f876f0b9645921a0c45d04aa1e24210838d05fe1fc449a889106aa04c4487815b068216bc06789810c790d7e2108789211632cc12f434184aa1e243e9877107f6) (ReplayFast.packedGroup 6 0x486c36a859684bf393c829838b208d096e72d904f229640f2127c24f1c8e38dc4c78e4e849f093c81784a72065093e908810720a506e659181b916d509261228e3f1c8e0df471b4245848a40bc1c59026848b041c8a59040844b016481941e78d8e16542cc831083cb0e4c3c4908481bf037c56f86df049d074e0e9817102ba379a0e9c2a91dc506b612487fe834b45cc525419385e21b1209dc195245a2552077cff709521f0206ac39d059d0126040815d0091034e178871680b3263c1be9046809b0164088800703a211641978111009a079202cc0d322020162069d1010642425c99c89fb0486044400380ee81431e243b883fb014102c6197843108ea0b04178800702761164150823f015a1b5c36e86df087611042218193038e0d6c0888809116e074412a876f07ee1c2c05881ad034e4da408282250546275406a80d3126621e4443824504c20f240d281e7063e20941d0885f03a5091612a89d5126e2214385832f022207441fb859d0f9608fc147845b1ef20bf422e83eb07ca4a7412d864d214e1e72112d369034e22dc3e58619115902c6197870b0f8e0fdc11f85ad0a4e3fdc39a88fb244602c209dc2f10542110c21d832f015a001c22c82c1027616b4112413b865e08fc4a681d107ee099c43b887d125209140e3880904aa1c2c5e4813b0bb202c2122c94d03a224541974193815a001c0c98c53044a439486e82d106b5089617882a1088610ec0568007047e116416081b7026e088c1fe81c704ce0444404887704aa0024385836c83270bc415084430876001c11f845905821b7436f81c706b6044440490dd03a209542d683f70e16149c7fb873511f6097c058c36d08b90156187832f05c21c941508055087e0b5c0568e830dba1b7c0e3835b0c2643740db92c70f1d02b60568245036d015619782e100aa071c36e8193065e01540e386dd07ee1dbc3eb892910fa02c4055896f05b102c619782e100aa071c36e80b11d0602b4164405581620cbc1708409116e0b5c18784d921c215844798345044a0c4c02a40b1865e0b8439282a106b602c436f8e8305b21e8c9ae82551012071a16cc00705af0cbc18791b503c90b2687281b6851312a47fb8fe484ff0bc4945800684bb25340e4423b841e1532111c0ad044508a627b855e844708fc16488d8843f08ec11483b9131e3f720f2c2db03ca0152108cc45246d048609082110aea15e47664211904e3aaa090ced11daa15cc757410f9caa263c71c40f581ea3b2476683b91da503d607a8ec7131e3b3a07ac37d07123b2a052ce4d1caa0e247214097812e4d2c07980ed01ea047c29885290a5a1b1425c8dcb04ca399204bc097269603cc07a811f0582029408786230a6214a44ef821f0d8a12e4090827f1d36213c28b825c8243043c13591711b42088c0669313184a066c1178427075e10148a4833b13821514186859a812f4d2c07980f5023e025c0908211043e4d54298827f8d8a12e46e0421f8a5a047a108c0470a5245c2090c11f2696025c29680f301da03d408f82c126aa36dc09092490d8a036c1d785370e9a087c06641218972372a04bc211269603cc07680f5023e0294303812100de2fec6db809717fa26d429984f90a0a0d4425483408243029408f860701864d2c07980ed01ea0a243d0827f024201ac04b8dc70ae2373a090c121136a14dc29986c5097204b2144c14727dd09fe08f82c10d820d044d693e90136109c02586731b6e1be44da4211a69603cc07a811f014a01a4039807100ea067c13f80a71b760a246d182111b710a266de8dc107120ccc3d98dc484ff14a44da423984723a6c12ece9706fa3a4a11cc2391d220ee474a42398712263c747411f8472047a052c0a50b9208e601e82d9065d08de00d8810843f4ffc20283d90511063e31c8e5480b7016c5b5411f8782440408f8169a57208e2077c4130fba48f2052c5c90b8202944cc40e7817609745b240a781ea03cc6df407f8c0e14f497580a70bed019e40d8e431cba15c4726406585c60b9c16c8bb080b70714578405581de3d340298def00aa129c1c581071e9e3d2c7a4869d082e46da02ac05500a637bc0778f4d02fe019202ac0531bde015402d8eb10a2e3d2a032c0ef1e9a019c7ab80651e9e01fc0298def079623448ab91f901cd019e7ac806700ca3d3c2608f4b00a637bc7a4875705e9019e03284b51e9d019602980ef1e9a1ab43dc87ad1e8e3d5c11b80ef1e9a1ecc7aa8f5900fe106c7a5405381de3d340c784cf1e9e4a6c0c780ef1e9a012c0298533002a019c77489e300c9019e0c7804b00a614cc00a80ef02ea3d32029c18f0096014c00a84cf1e9e03bc7a680670f5a3d5c1b5806480cf012c029801501de3d3413f806582d23c12029c4e5031e133c7a784b71e961a2c16b88a922ae014c10f83c300ca019c78283671e69087e0778f4d0ae215cc10f8f5680a7063c25b8f4b01de3d34029856f0ae6333c78240538642063c29a82a1099e3d3c25b8f4b0d1626b41e180530ada43e216bc18f099e3d3c2618f490cca0f1a0c7c0ef1e9a063c7a5838905ad0d463108c6e82ab01140aa418f831e0b5e7a783751eb1063e037818f0922189c0778f4d12c2263c7a484b12531063e0778f4d0d3a1a9c7a787ad1ead055623b864305ad01fe2b780ef00fe3d347a787ad1eae1ee47a383a30b66))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc53281fa807306fc0db917b0052071c01c8055135a056c2d7845d0b661e341cb894d03a215f41fd87710b9a232202ac13902b645ec01c808f101204dc0d381c703a211643088b7709aa4fcc055828506b6420c27e8054811f056c09b8039103e00a440c404d829201349a5808f05e2059a030c63900c1059e10780290d820e4407d80990d8a12e40c78e44811f0524026934b041e0bc407d817d01321b1425c8de51caa059c047417d8292013492f92192696083c30580fb05e21b1431084b9031e18ec7228443030238920a4c52d009904be0c38210809b2534014804c822b05fc78540fb81f608dc041823a81f703ec9a585bf010a239c00a40fb81f600a408a90832696149c042840d0a72136487286150c4e1414281852b08b200cc36e886b117a091208ad34b0106005207dc0e12696083a070c52d010903460bf8a0c80e700a402682b700e6420c872850503da015422c4073802a07440e3835b0c022354494883104b2116429784b90329013613f803d04320452014c02900e60bc40268329007101ce9b48617080e00a43f287d3089610945b180390e4a033a026c0290c2e101c3f2843701a100a601481e9220203ea014c8151026116403987dd0222015440a881308b201cc3ee804d05aa1dbc014812f1012101c0a48d0900e201a412a817d26d2135c385855b04c60c12039c029178e038409788150222185c20387e9047a44040a4936921ba06ec140806900e6260c40a881308b200a420386170fd208f40f88111178e4da488080e10376094c4d68075127e04bc29d84cb095e0bbc3ca869b05ce0b92129c93f03e2279a11ec0290c2e101c86e8505180d04be014881521ba24fc003828f232201cc034844310261164404825501621c2c0a4877904ea161c90b8e8c80532054409811110121f2c0d3823d009a27ec3b781e90292074412a842f025e10ec9b490dd04de00a4195412f902a204c11e804d04a604440e8880908b207a40a489fb0ede0954217899303e21c2c1d082d504c63f345de85ed01d214ec9b48e19089a133409789a084c7264c0d38af684a7205440481111026116411e804d03d205244fd876f05aa069c0e882550e1610bc4c9825315ee3aea129c815101204444098459047a01340f4814903a227ec3b78255085e264c313870b0742185c3e581a7088614f44d58ec080ab07440588054847b4d2c36b88151026116440481e903e2095486e80fb06b602ac3d1909683d3437440a881308b204440e880b105ad052688080152202086208ac2f108b20b0435a835b03a22c1c0e340c78066031a051c3a701461fc2029c0530b86052408a853d23aa4fbc30387f30a1a00cc2c881ab003a058437189688207016c52a40bb81762baa032c06514860b6c52a405382760c8408f81e9036200f4081804b029248249d481cd00a507a609d803d04fd040e2e0810323f506d625381072071043e0878e4c8363421c09d41a381aa094c52a40d58802293c36d8a61125220c406a86b50e5d03560d1870b149e100453089291062249c4178a4f0db60c8429681b1148a292456484270f120b04864839501aa00520d8ca49148e3fdc3c48771071a1ef20d1c70b149e1004530892910621b6c3018321148a00042968a471fee2b241608195002a0eb444b8263148506561d082ce82770c841e0894d04f103c60898014814724d441780d4811b3f8c1dc8fda80c3059c71140378c0e171c2ac85470aae4ed2006c2f124550006201832107520c0c000852d05890006190852d06420ad440a908705e20c0c20180330326000438089e105fe000c09d82ad1961000619082b5210e064c019808d0ade0bd400082f114aa203c40a82c1060610941d48403061e09445038ff7001a028c17e83eb191209cc1388c5500b21dbc01b8d5d12aa48642c785b6806f08f452a91251b1603c47b59035204a3a4c765866b006e07a4348806081e303c47518e771d2e3994348866f00c3018424240f189d628e454b8a9514de068c84d81b10e160db449040a3996204ea006c32105ea421c15a800106060ea420192a704ee00340788002811b0c0c1d48403011a0b14051408d836a0ea41909087056a02342e38316811b0ea420192a70606010c8f5800d0352023492d92c50329028e8438321056a06d405183a908064a9c17a800105e2295440a830304620bfc13b800d1fee0164078cc851a7e313c27580f085ff0c3419041b586420ad440a908705e20c0c1d48403036a064c11882c505fe0c3638089e100b10bfe118819300660bc452a8303084a0ea42018ff705fa0fac1398c550ab616dc9aa921900da065217ecd591a7e0df48a58d6d10d2308a162d1152545016631c8058846323e409d41b58a5a0c82051c2f10aa9000640782f1060610941d48403136a03349898be7000200742278a07226a06d419e80a3093e15541188c890ac217842f4803313c60b1465889550b320a9c01742f5927a0c82172c331067d05f60be81671bbd07f60fe822585ca295202cc2f500b208941c4902685eb40bc82983b92081039e07382d985b22952171c51327a90b6652786db14ad039e17f80e700b61b6c5b642d18a2a4172167c39d0ee21daa164cc8f0efe4472154c1651e550a8e3c392ab251a1eea133c7dd2239097e12f8267071225cc72342679c7e129c82042618c42) (ReplayFast.packedGroup 6 0x846108837d131e3bea108cef707123bca0b0cfff07123ff200cc181030614f40a681690e5626840b08033003207a2107c01902c1081e0b48206841b14f40f942078292081a102d3a11b1e23bc10a87a90469080e0dd818302fa0ecc35381110ec50186117815901fa00b2003c061000d059e0b38006801b003400340e781ce001a0fdc261000d016602c8006806f00dc00341f787ce001a0aac155000d00b6016800683e749fc00341f18dda001a061c0c3000d07760ee800683db0da400341eb83ee001a0f4c24b000d078e0f5800683bf2b4c00341d18d2a001a05fc0bf000d00960128006839f115400341cd88a2001a0e4c501000d071e3ac80068387129400341bd8e96001a0ddc59f000d06de50a800683632624003418f92ea001a0c1c8e9000d06068488006800b0014003417fa6a6001a0bec7f5000d05e696c800682df252c003416da3ae001a0b5c533000d05a6310800682bf18c400341578b92001a0a6c5c3000d052e31180068293181c003413b9016001a09cc625000d04de4038006823f205c0034119902a001a088c80f000d03fe29b800681c318ec00340df8c72001a06ec637000d034e31a8006819f18cc00340c58c16001a060c609000d02c60588fd72422384a058c4a7131e383a056c529000d02860f98006811f037c0df89e080ff171c0034077837e0bca039c0070b8e00ca00bc01700c7001c208860b066e45d200bd083000e440403f8073002e080c0a683b100da01dc03d8063133210440d38015015a266405080c102ad018e00384110c1641fc003801700c601ec03b853d0409018e00381190cf1005e8808353000e440400b8073076a02c40478063018a1fd40a9406380c601d6298800680c7001c880801700e60ed40a680b1011e018c20881a7103618943fc80752586054c07f838f220903160b58497030605bc6f540c196ae1fe205ec15f017a350c6f540bd82f205b477240b1800e44048418015011e005c039814d076a027c4cc8153015b02b40708de103960d5a056c00702a626641da814d0c721fb478d40918a5a001a047c0072202023a03fc00708224c22031c0172202018c03f809f0122346407c9368813f16f4003409188e601fe00387b5220201cc1da814d0822083404c809100de171c050406380c6001c04f9101002e01cc1da814d018a1044106807f014326640a987a102ad01fe003931900fe335c4ba407f800e065c296807e813f001c29680072202005c03983b5029a031400a841126321f2c30581a700fe027c4f2862305c6028422b907e81430c9c1e880851c46263c70f409fa2020ed40a680150f96018c24780072202104430581a720fe01d4289919680ff001c208885701b9018e003863910c9005e0319369000e10ac121806300fe4c6400b8553127e0afa00bc07f13c6440403180730776158c2088857002e06ec3bc80790ab615840cb407f80c64dec0038063220201fc03983bb018a00541bb80170ef2156c03a808f8a5a026203fd36900c7001c208860b20fe001c03180c110b9018e841806280cf001c31085bd00fd018e0039101002a01cc1dd81a7048610ac20883590c1645d405e801705da09f413a808f0bde03e40a583dd13321b6415f80670a5a001c121842b057e01cc305803325b2018c3fb881a80cf001c2e3855b0ab21b14342822680c7001c121842b057e01cc880801506ee0eec0d3850f00ce18cc2af809f1be238047108e2d1c46018c70f409f82fe08aa033c00706ee3eec033817f201d023e003807306ee44041dd81a7048610ac20883590c160dfc1bc83090376023c25e809f013201bc0e1923b0e2246c204fc007097a1a8403a85bd04661e72047c0070822182c8ba827500e60ddc88083bb1416250431c807581a24fe200bc0070822182c8ba80bd034e090c215835922020aec15c80170a3e0dfc1bc83e3061206ec03a81c324761c442a5863a80e7001c2088243034e497c83c82eb084e4a1c05e80c106161e6c04793310a42005c28f807324760e0c18481de811f001c1859079017a2ca492f4073800e182c0d386210a7a07cc2fb405594ae29241658a46807f100c1a1403d884a42247da40398ee2457c8a64007800e0c82011d143001e49da003c13b000e008c0db81bf0476027c0568039039e0a9491281d1038e42e43b889271252222443e86aa8073008c0db809f027602b400381bd037e08ec08f823f0072044420181c9075e071c1eb8605024a078a01cc023013e04ec0038c730b3a06dc12a81bd037e08ec39281d10072034c7da83ad038e0f4c1ea809b219a4d744d6882306b500e6067845d0c0a0c52011c13b269608ec4a68007027606f420392290052074412a81c7014201cc22e40118022003c01f84528017129c7ef400989520a8a003c13b00464d2c0db813b004600f408f8007061e0a8422c8009075a109400588090071002e09d8023007a02c400540098542008c0db8007061e002409d82a11012001c011803d023e0c3c22c8039839a0a7a011c0390475001e02a808f0fa6008c0e88039026e04e42718007084e097209cc137007204e429c81d1011e116411182c2827300e409b8219002904de0e8808f08b200f40b481b7054a088c197408f83a204440e34055886204ea01cc459037e06dc8bd8029009a071c01c81b103a20fec17389cd0d6a)) (q (ReplayFast.packedGroup 6 0x1dc01b803f02222f0a01fc03f00fe01d41e8807302ae044c4a683bb0e46037c80c4073806e04e404f807f0d8a04ec3a081ed12b6220201fc1fd006e055c03f8099010a072c01f8113036e25345b683bb0e462d1c25c87711c4a09a4715403f806e055c03f8111007e1b14042808e807f31cc01bc03f02ae01cc11d807f010a00dc06f808100fe055c047c4b901323952039c1570226037c01f807300fe02140ab8099129a0eec3918e2e80e7027c4cc803702ae01fc2d384b900e608fc3914073957a187c3e0890f21164654557403f82ae08ec01b815700fe026404f808f007e044c4a683bb0e4638b40598e2500ea0f4201fc08f006e00fc52b80050ab60464006815700fe02640408e5d06c648b4104403f806e29640478081013e294430f815700fe026425c80a3074e1084524807302ba00fc2ad8e511c4a1dc41d48a468103055c03f8099013e1b14059811f1cb901ce528861f0146108452483a7097202040398a470326421a047c07f011101de06f836280e737947298e2506d61e8201fc15700fe026404f8dd70166376a01bc037013e29443c38a58806f055c04f8037102225e411d40378f0e055c04f8abd037e00dc4088b14806f01fc04f8157157a072c0df878d15ea2d845b78425009a101c0b3811f0895003606f8157013e08ec2ac807f0132057c039800d01fe13fc36281a9186e453c0a8808507a24542006c09f0aae00dc00286c10ab24d040ab823b0a8e01fc04c8149222a0324006808f0752100c01f939b069a0f84183811723de08cc0b6816100ee09b2047c07500fe055c01b809f0aae156476d8099222a0324065823b000a4d0400680990412445404c83670dc900360068449080a1c040478022819308ec21293ad0191032e11d809901930edc0a98122806f055c06480370776253407840c98ab2055c2819269022500de0af85590a8e055c03f80990292005401b81230e46032c8bf83230e3601d403f855902ae026400a8123013e192403f84e10a221b140ab80990ab2005406d80c910e60f42065c07302be15642a38157013e01fc0a483d30e36138432480cb01e1045e09c81ac81b73bbc0b8815d1c4a473478a40b180de146c92b4023804602c406d825f01be419c4b9904e81b7036c011824901be096a086ca5914ae068c51640db8296036c0ab80730ab2057c33a8003021a02b40ee811703a502c601180b103e6097a058c0df1cb5008e01181f308c2093c0da8003185202c40af80ad0a1a152c12540b181a602c20dac0d3000648446c281b5016301e40fe823302b602c20dad211055207f2011c0ad036a008c6c28d450cea0d92011c0030a1a08640f191150045086603a81b50d8a40ca011c8f9004625c20dac003043238dc61481b51cae094e0a5850d0ab906d60da87b31c8d077e0a5850d0abd06d60da858d03be1564125c1d303b9077e0da85831852000c0ef41b598521ab400181b511f244544b8421981120862119c14b0a1a1c6a10cc4a70d5a07f410c88f90de5086625381fd1ae6000c102c169029214f420741fd815a07720dac54703bd032e0a481a70fc6469c27d80ca82c305840c5c15b013105860b0839d00f6037c82880df12e639720b0c39d20ae037c8384127824e39041c48e52824f0e2c253904880fb2a940938b04801701f40b0838b0015058670883891c29043e08781b520b24844818412782662bb201ac3db219200d208bc09f0c9104060ab809881af04bc04c40b18202062a007c751001d01f67f28e1312e63f7203dce4b20ae25cc82140658952415a02acff7020500be0b08218801f00bc007870102320bea007c0df00fa003c3628197005e09dc28680dd0dae00cc015940101ae092a017c6c500fa037c00781970a1a045c06e80cf0dae00cc015808b00ca01543ee86e90dea00bc03d819f1aea144c47c407b8d8a065c47b86c5024e1a4c10288f900f6014c1f4405580aa037c362807d001e022c03281970a2e206c4c3831b03f9015608b80df0d8a01f4007808b00ca1b5c015819701ba00cc08c84051f6a271404b82e3149e049c0cf8105070a0ebc02a40658e020464032408b81623f647f281071c29003e08b807d01be1b5c019808b0cf608cc01582530e021bfc08c87e10da2003a129d113024e0c5c33d8253087e1f8420590ad10360ecc1b5829284a7141c8898127062e19ec36288b9050e090c3ee8d4d03d2092e4d684a9274108ce88983170dae00cc221875304e209ec015800fa4a2003c8898127062e08cc03083b311ae081a119c45f0e1d062e2898150822f12e403e86c501be0fe400a407d8ace037c125807d243202640c58c710ad21f74871853d0e02045c119424b80fa486406f8099031631c406e86e280fb02640c586c501ba037c067819d00824d5463c806f049601f41339230849744ec29e853f0aa248ec0f042458c3e32ec8ca8b34812705a40a48092847f2534089c113069108f63c38282846b16ec073423380d608bc04a422b8296052407040db8292036c070422785d20b4c522421184223bf20b0c16120120df4800416188f20ee40b042198432401205ac0b514ad06ae0d5828c84474d2c2dd42199ffa263c801412f843204ba0f9c0750d8904be0b4814d029214f439c86e303e604bc04a421982d2053439c884e840320944338200842b3be477a83b91df9) (q (ReplayFast.packedGroup 6 0xc0fb8999136a3a84071809d01b20174426813510d90016056809101b63cbc02f8f2902ae00540028f2112e602646f5400581a6055c6508ca3046601147548043248a195c79980110a9200d43c3800480bf036c7978ca11946263c1c484a71e3a3c840aa8dea808b37ac04884a71e520114056820903b90116259855924223c72021c1390f9a491405887fa8077055c0b7403594b206fc57a402f801a065c0178065133100be25480430076085411d8035046e011401a8197009600bc2198003046e006c0358a37035e49bc11c4045832e03b407980f5047202b413540438316065a01dc043032d00d60068197007600bc01a8043803a026201dc04b013100d60348999001a018403a838500be084401a903f205a0ce418c803b075601b44308845001a01a44cc903f0672065c030807505f20a3c02291f1055e08e407a809d00f2036201dd02d0076065c9d480431f5a0be417d832d012a075c147827501ea01ac11c809d1e4603dc1a5820080db0c4c337825105f5017e02f803580d200d202fc00d00da017c1168f6c80bf00341c281970086017a036c00d032e02641dc8385032e31c4021822d1ed101a6006819700cb000c04c4061843e037c7f8821f01be0232002c999000a1b0202cc77111aa470c237405586ae2d9a022c02f008a08b41108f3b07723ce2022c3ab04263eb47d5837d1f51010622180e0807b072c523402d82ca045200ec1870037024400d812f0702055c056801d00de450c11b8003005a266201ac4a9133100b6007800300ea040c02a84a9007a414c11e81370469006e0f981570006006c2d08999046e0114096401b82ae052c001801b25d6266200dc1570036012c0ce401b80ea02b400d801d001e00cc0018191008200b488a803500da26d43ed873d05f20bec073824312f500b6020819100ea055c056801b008a000c05d81030ade1e1400e800f00b2039c0b782830f8e187c17784a90f3a35ac81f8f23205a1aa42bb84e909ce00b42ed893304890116001807500a900d60a5820f08ed00b63d0842b23320a4403b892a803b055c115400382ae000a005c4a10ced000e0f88091001602b4001400b856600d2001c0bf046e000c00e8141006a002c1758cf6803b002c00185110a2e01a405f823704ca052c03080a1009608e402281db08ee157407440038006002c05f823704ca01d4360806100ca007403c838100de07d447c8257138a00d4005804b017e01d404a9355033a08bc212924f06f60afc1e7828b05ed0076032800b017e011423b8643054e095c89d802d030e032407281208007002c05f823704ca01d4032804b0a2a146400186c500f2011400e4003806a01840018441045501e607a80e50471000e03a803500f21c0435080bf00f6109c15587a10f3a0d64075800280f702fc03a858880f302fc03a82eb0b1101960308065017e002c528807514aa00d43d082c70562024401e4065817e08dc0bf806100c900d60058035017e012c04d8111023208dc032c0ad021900f67fb8064806b02b401a80bf0016012c04d89ad022208dc98980cd080a3ed43d08097133a0b948268fd0806b02fc005804b013626b408c80750122003c0858035095203ac74e4035817e08dc0a0401d88ee19fc0f0400b807a03fc0a5800b075a3ed40d0819f14b60f5402780f9028a2b5400e400b829601e40d88035012203fc06d80bf11f2032c0058097016501e605f87a100c30524061403581b603fc05f81b1006a0244005807b012e0b1a01ac03d01fe01840cd80a1006a077a030c08b031201e405680bf01220182045c0bf0342067c07c807902b100f607f80db017e065c0838111019e037405680910a1a00fc47c808b0e36067c07e922d00f200f40ac4107812203fc04d80db032e2f0c045c07501b603fc1d6808b012e0f4405f89f7058e40dc729810720ad03fe048814b038e02fc06d80ff11f2052407084430342067c07c922d00f24f540ac864f0c8625543c181e081ff052405680db032e052c05f80c301c2110c0d087090ac203a615381e081b701d406d40bf80ea02fc06dc0910d8902fe09780db022e01d405f8a5501b60ebc0898109075a053435a853d03f6086a05fc0bf01b60ebc08983ad012e047c09180ff1fda38548cf80e9031e145c75b41238ede122408f89df01b602840a6814903020624502411f81b6045e221817c8227036c1d683af029a065c10180db029a062410640ff812212e206dc14d033e051c0508169029214f40d587ce81530244056801380ea05240ab817901b6004c054800f0046323c41f80e6802701d40a4815702f2003c64780db1036049484c819d01fe004c371804303de035c29f8683073230fc08940ff82ae4264092819d00d601d40a48179001e323c06d881b019e00cc016853d0a7e150400e80ff0ad21e041cc824d02270a544ce40ff8be217b42ae819881b7055c09283af213206740358095075e100c09280130086035c953899c80931dc41fd8048819726640e386c08127027c04940c98192032c2638e94819715c41ef40c99cde3a7c2b98e9881671e84136807a8147021c047c4b91c8901ee093807a810308343c99219032d01de3d086a10f3a1da41bc4073837e460c5868aea807f00fc0398d6d020e34fa039c4a7242234ea01fcc23183e263c60b400d801a055c03f809900e6) (ReplayFast.packedGroup 6 0x2b45278a55003e2db436d839d0952288c4cc802b025e0204011403980ea007c5b68a55015a293c36d80391446055c0488ff7007e003c054802320a6433c025801d00c100fe03a86c520b100e60ad801f034a01d400f80ad0b7600540328a4f14aa2db436d894d14ea0c9401c80911fed00f601d8014803f00340a5814901c202b401f8015003e29442d98045026e017c0e08a570ee200f202fc075015a00fc00a83a514aa293c52b86db0279011603a805f0582007c52880ad007e0054218881b00f2290c022841319521dbc52c83a5052d01e6056803f002a0e941f888a514b1017e03a8a5501b6007c528808501220a22022c0ad0091007e056803f002a10c41918075008a007c056803f002a2954527807915061b6c048805e80f310c4022803f012201d4056801514aa3fdc1ce86c520b201e440d404580ea14f4056803f002a0e942188a550f9602447fb839d01321b1403f8d6d076a01f41b5804480bf01d452a8ff7073a1b1404e9058803f02b401f80150862017c4cc801f013e05f4048809d80ea02b452a8ff7073a003c3629052803f01d40568a4f14aa1b6c52b8075015a293c00f85cd14aa1b7c52186d708260a6465481370ede323c20c80ad007e005452c8a470f1246541f78162803f1b5c04e801f191e01d40a587eb0862017c4cc881b0292027c070401f80ea02b45278a550db6295c03a80ad003e02745278a550dbe290c36b841319521dbc01f8431015a029400b80f0814b01d43c480ad007e005420c8a55148e089c15e815d027d027603a80ad149e295436f8a430dae027414c813714b1027603a80ad05b1007e056803f002a223c448888d110e228448781c1003e1e1404e803d807a2534516409d80ea02b401f801514aa10c402f8999068e0e9418783cd076a1cb404e876f070e05d43e1409d80ea295404f8183031e12b404c401f80ea22344878891114202b401f8015074a295404e87bf0f821dbc39683cd003d0276056803f002a0196048839c803f01d40a580ad007e005452a88911142070444788c3149e1b7c52186db0dae10c402f899908320e94032843505820c8c00f809d029214f40c185f708c213ba032c3ed195224940e88a7e80bf01d420c80ad007e00541d28a550f1a04cc02f82d303aa02940328891111a228448784350e060fb43b780ab0161019603a841914aa017c16980a50f1a02b401f8015026607542d983a5149e1f9c0fc83bf03b20c040ff8997113a228408e882f0e0601943e040b180ea295402f82d325da224a052c075015a00fc00a83a514aa082c527405f80ea02b401f801502661e3420c83a514aa293c04281d5041601d404280ad007e00543c685b308320e9452a805f086a228441788c680bf01d40428a55015a00fc00a805f0f1a16cc20c83a5077e0fb41f883f30fce290c4478893112a22344618831119e216448787030f820ffc04e876f014a02ae36b8ca9124a253453f40a580ea295435881330b661e3414d80ad149e1ccc27880a5115222bc2c9890b0c7e1dca052d1e32872061204ec0ab0eda28b2042c07504490196358846480bf04cc20c83a5230a0dcc30f86b9077e0874042403f886216ec51680a500ca10c4058805f007e16ec0ab80bb148602741608075015a295405a80910182104c0bc800f2181027603a84310162017c05c80a50176290c1f98a55015a293c21a88a5113e228c4508999124620c4417882b14ae02442098ff700a602745248ca90f12326205dc07514aa02b452782df0ca6228c41880910639029605480a4817310c405880b38b760a0a032c075086202c42dd8a5505062914113809100ea295438584311fee1cd447d908b257632944cc8053149100fe03a8157086202c42dd828300be02b44da80cd14aa02d404880c108263fdc0bc800f19521dbc004899900ea055c3bd93cf00ca02cc00e86c5007e137a059c14b048201d436286a700ef01dc01740b180ea02a452380a502ae29540568a4f02de295c4158771124e24b44178835069e291489980910f0a050a052c39b148d006e098801a813b01d452a86d70e6d026603a8ff7073a1b148044097953e025600681c6811b3fdc25487ba81170b1c002407380e60052042c42103c9011602281ba8033122400c4081813e081a03fc149059101f604f87ae80f7000c4a140798292179a03bc09f0101006e00d833480df055c395406d801a05ea035c04b123d01a600d819a80cb027c106406182ae0d7a02fca4b083a296202ec1490186010c1d48a2b054e421c048819306e201a202bc04500ea05a436381e7045211da024c091001d00a60ab815300fe0042002c0050086000c02b81330fda2d840df8ae500522d7c4a680491689015e4088a51037e01f2002c00302a61e840488043073a3c9c06f8004809f1c3454040458292144c0c74031813e056c042839d1fee024c3628e44804f009c6ce401184560404006800503e6043c022804f1c9a4164008905912e641146bf803304a605da008ce4d12e641146bf80330a2e1a9c05682051dae005488a88f9092214547ba8fb120ba00c4346829d0021013e0f9804f014a129c1c5904a809f013c0878033015a081488a88f90dc9013e61b84a71b2501160f9810f017a013c1ce810f00ea393482c8973010a411452a80b900461c9c1684043800608ea008c1d700ae)))) (q (q (ReplayFast.packedGroup 5 0x9c027800d0076001c011802b006e005c0254027805200444d685b3001600840ad8027248e00e4043800701a2110c0164007801600846f18e130886001a01cc0df0021009e01080110222001421289ad0b66002c0d38097080e01341b78445001a3e3405b8c21004e0142014c011135a16cc005802102b60d848cb804d00e200340284011812200a40ad803902fa0d8400840398042073c02e842502fa0012014c055012200e42ac81f3004201dc118802880ab024404f803981120e74726800b8122062a002c00b0009008601d803915ce0114010807500aa2dbc0b580011fee25345a383a10236108c03c8b3480ab01d40b5805480eb00e45b280910072011401d8ae700023fdc4a68999168e0e8402a8b6f02361e1c1e283bd084603bc59a8911002e21e403e8b2280ab00e4010803b15ce25345a383a1008a3fdc000841502b6070c0f983b500aa054c78a4021804205ac010803916da011401d8ae7073a3fdc4a69083168e2824591402180722db4022803b15ce2d9430080911fee0654010402581060094591406780e2019a007c14902f2003c0f9905280bb0134879403182960172000c00100ea00c2020c14b0081020603a808080e701d40398000813b02bc00040998146000204bc0fb000101360268000812b01d4073409380ea06e2045c2590001021e053800080b7000403a805a810b021c000408380ea091c000407f93be000203ec855000101e60a5812880c32594000405f8cce0002028c0510001016603a91830001013e0418000809701d459f404580ea2daa01fc14b0bed00ee0df80008073072c000403780ea2bc201ac1c5000100ae1668000804b0b84000402385ce000200fc2e90001000e16a80018122052c00f8095004a294400f80230fd602b401580030002022a001c075015a007c00180150046293c52a8a5701aa180402c8a328057295c056801f0046009417a8a5100060054527860100b2291a012c09f00ea02b400f8003002a29541ce8ff703e6024c1fa401f803e292a011c075015a293c0158023004a046454f860114aa1b6c0018015006a2a043b883a100ca085a01ac02b004602b417a8003006a0052012c14b0056008c04b8075029600ac52a80ad149e00dc542803914821984493882f0046000c0a48015072e0384012817d0b4e3fdc16387c0807300ac0568a4f0c02008c9a082f5020a2b0c540403780ea052c0158a55015a293c01b8a410cc224a4418802500ea00ac52a80ad149e180436d8023000600547fb8ac9032a0b040274037829600dc0e4402b8046052400680c28047007c54680230076008c05681b701e1008e01c809100ea) (ReplayFast.packedGroup 4 0x140038999006a02b400a82230506016c00f86e701522b8a003c0910002001400380ad002a088c02d801f0506107401a8aeb02ae014c25c8ae50726002c4878911122e246c4468923106220d44158061079a10d457986d715c60efc16e801b06a9001e0568091000d002e029815701421ef43b7853d03d200640c081eb00de063400e8056800f00040028aaf00a601147fb925503e6021400980d707663892002c0430003003404f80070002002c010815b000a054c0888208801b00340a48010801b00840009341000e056c0058a25015a053c0a981f100fe008400093410016056c039808100bd001e005800d000e05ac1ce808903e6023a003c00b0002001c010800d145628941ae814901420044202842500fe0fac65f806500a1001e01080010016001c1d482b501be28aa003c149000e0034008c001001600840208a2a800f001c036809100160004010800d144a0d9c0a48179073a1942003c0010016008451580df0135000600b800700420044088800b01220e740448001000a01ec8438231032600bc2ac8c1f0061005e09580078042001c00b80c5034e4fcc023853d012200cc01f9139012200cc1ce8021002e4fcc023804d080e069c003800b013e462c031806700a1005e00380910003056c0008058800f00444d685b30052)) (q (ReplayFast.packedGroup 3 0x139401e4007800a001c00482230122002c3c487871332014c5aa803515c9002e00280b30013000411d4007815a0014003899900162dbc0048091000200140228025155e088c254800d0dae0254394841311ca32a449a876f105e0232006c001000a2abc25c8157001d0026000800500162abc1118ae7008a002404a817316d90026000800500162abc111809d02ae2dbc0038999018205e40248091095212e400480cd01263a72004c001000a26642548aaf04462b9c5b28603013a055c022841319521dbc004808d077a108c2108911166a2d5442d80c703662d1c082806903e605141cf80991d3601ac804400b8002) (q (ReplayFast.packedGroup 2 0x88c003800315ce07345b68661125220c40454003800200140048aaf04462b9c0228b35000602b45b2800b16da10049cf400b800200140048aaf02ae05bc003400980020024111823a801300d401b800915e6007c57e939f006a002a004c009006a0004003800b044606f400a400b815a2baa004c001000e) (ReplayFast.packedGroup 0 0x568001000a00240228b65155e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32968 : (runProg 6 (evenMask 217) (s32968,get4 s32968 0) p32968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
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
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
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
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h72 h79 h80 h84 h103 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32968 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3261,Z7691,(R u1 Z5 1)⟩,⟨Z962,Z4568,Z962,Z962⟩,⟨(R u29 Z1510 29),Z5964,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2337 45),Z6807,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u20 Z151 20),Z3534,(R u20 Z151 20),(R u20 Z151 20)⟩,⟨Z1140,(R Z4837 u72 72),Z1140,Z1140⟩,⟨(R Z1788 u39 39),Z6200,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2557 113),Z6971,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3829,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1267 29),Z5098,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u104 Z1962 104),Z6460,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2784,Z7285,Z2784,Z2784⟩⟩,⟨⟨(R u16 Z584 16),Z4134,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1411,(R (R Z5281 u15 15) u79 79),Z1411,Z1411⟩,⟨Z2214,(R Z6652 u64 64),Z2214,Z2214⟩,⟨(R u106 Z2992 106),Z7559,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3316 u124 124),Z7730,(R u65 Z28 65)⟩,⟨(R u20 Z998 20),(R Z4738 u72 72),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u29 Z1566 29),Z6004,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2409 109),Z6830,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3616,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1171,(R (R Z4904 u15 15) u79 79),Z1171,Z1171⟩,⟨Z1832,(R Z6290 u64 64),Z1832,Z1832⟩,⟨(R u113 Z2612 113),(R Z7021 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z499,Z3873,Z499,Z499⟩,⟨Z1333,(R (R Z5210 u15 15) u79 79),Z1333,Z1333⟩,⟨(R u103 Z2021 103),Z6506,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2833 103),(R Z7369 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4212 u15 15) u79 79),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1429 60),Z5427,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2239,Z6683,Z2239,Z2239⟩,⟨(R Z3048 u124 124),Z7584,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,Z7777,(R u65 Z63 65)⟩,⟨(R u29 Z1057 29),(R Z4767 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1647,Z6047,Z1647,Z1647⟩,⟨(R u49 Z2505 49),Z6854,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z290,Z3658,Z290,Z290⟩,⟨Z1201,Z4961,Z1201,Z1201⟩,⟨(R u104 Z1856 104),Z6384,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2677 u84 84),Z7124,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z541,(R (R (R Z3982 u15 15) u72 72) u79 79),Z541,Z541⟩,⟨Z1357,(R (R Z5233 u15 15) u79 79),Z1357,Z1357⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6548,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u104 Z2872 104),Z7496,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4251 u15 15) u79 79),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1470 29),Z5526,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u106 Z2272 106),Z6725,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7632 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3488,(R Z7831 u64 64),(R u1 Z101 1)⟩,⟨Z1116,(R Z4803 u72 72),Z1116,Z1116⟩,⟨Z1712,Z6122,Z1712,Z1712⟩,⟨(R u49 Z2523 49),Z6892,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3761,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1217,(R (R Z5059 u15 15) u79 79),Z1217,Z1217⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6424,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2754,Z7181,Z2754,Z2754⟩⟩,⟨⟨Z568,(R Z4034 u72 72),Z568,Z568⟩,⟨Z1391,(R (R Z5257 u15 15) u79 79),Z1391,Z1391⟩,⟨(R u106 Z2182 106),Z6588,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u49 Z2895 49),Z7518,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4432,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1494 93),Z5693,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),Z6768,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3199,Z7658,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3294,Z7712,(R u1 Z13 1)⟩,⟨(R Z984 u84 84),Z4606,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u93 Z1530 93),Z5976,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),Z6815,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u20 Z161 20),Z3566,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1145,(R Z4855 u72 72),Z1145,Z1145⟩,⟨Z1799,Z6214,Z1799,Z1799⟩,⟨(R u49 Z2576 49),Z6987,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z480,Z3842,Z480,Z480⟩,⟨(R u93 Z1292 93),Z5137,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,Z6474,Z1969,Z1969⟩,⟨Z2791,Z7334,Z2791,Z2791⟩⟩,⟨⟨Z594,Z4152,Z594,Z594⟩,⟨(R u20 Z1415 20),(R (R Z5299 u15 15) u79 79),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2222,Z6660,Z2222,Z2222⟩,⟨(R u60 Z3006 60),Z7567,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3321,Z7738,(R u65 Z34 65)⟩,⟨(R u20 Z1002 20),(R Z4747 u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u93 Z1583 93),Z6012,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2420 109),Z6835,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z244,Z3632,Z244,Z244⟩,⟨Z1177,(R (R Z4923 u15 15) u79 79),Z1177,Z1177⟩,⟨(R Z1839 u40 40),Z6354,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2616 113),Z7029,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u106 Z503 106),Z3877,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1342,(R (R Z5216 u15 15) u79 79),Z1342,Z1342⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6514,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z2844,(R Z7382 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4218 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1440,Z5439,Z1440,Z1440⟩,⟨Z2247,Z6692,Z2247,Z2247⟩,⟨(R u60 Z3055 60),Z7591,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3385,Z7785,(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z4772 u15 15) u72 72) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1655 u80 80),Z6062,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2509 113),Z6865,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3677,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1205,Z4980,Z1205,Z1205⟩,⟨Z1860,Z6392,Z1860,Z1860⟩,⟨(R u49 Z2682 49),Z7130,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z548,(R Z3991 u72 72),Z548,Z548⟩,⟨Z1363,(R (R Z5237 u15 15) u79 79),Z1363,Z1363⟩,⟨(R u106 Z2165 106),Z6556,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u104 Z2876 104),Z7502,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u16 Z793 16),Z4322,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1478 29),Z5580,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u106 Z2281 106),Z6741,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7637,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3501,Z7838,(R u65 Z115 65)⟩,⟨Z1120,(R Z4809 u72 72),Z1120,Z1120⟩,⟨(R Z1736 u42 42),Z6148,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2528 49),Z6905,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3767,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1221,(R (R Z5063 u15 15) u79 79),Z1221,Z1221⟩,⟨Z1941,Z6432,Z1941,Z1941⟩,⟨Z2769,Z7203,Z2769,Z2769⟩⟩,⟨⟨(R u16 Z572 16),Z4050,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1395,(R (R Z5263 u15 15) u79 79),Z1395,Z1395⟩,⟨(R u106 Z2186 106),(R Z6600 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u113 Z2934 113),Z7524,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z908,Z4448,Z908,Z908⟩,⟨(R u93 Z1498 93),Z5721,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2320 109),Z6775,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3209,(R Z7672 u64 64),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3304,Z7718,(R u65 Z20 65)⟩,⟨(R u20 Z990 20),Z4615,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u93 Z1534 93),Z5984,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6820,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3575,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1154,(R Z4871 u72 72),Z1154,Z1154⟩,⟨Z1815,Z6244,Z1815,Z1815⟩,⟨(R u49 Z2587 49),Z6994,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z486,Z3859,Z486,Z486⟩,⟨Z1309,Z5161,Z1309,Z1309⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6486,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨Z2817,Z7344,Z2817,Z2817⟩⟩,⟨⟨Z605,Z4182,Z605,Z605⟩,⟨Z1419,(R (R Z5305 u15 15) u79 79),Z1419,Z1419⟩,⟨Z2229,Z6668,Z2229,Z2229⟩,⟨Z3038,Z7573,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3335,(R Z7753 u64 64),(R u1 Z38 1)⟩,⟨(R u20 Z1006 20),(R Z4754 u72 72),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1606,Z6020,Z1606,Z1606⟩,⟨(R u104 Z2466 104),Z6839,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z263,Z3639,Z263,Z263⟩,⟨Z1181,(R (R Z4927 u15 15) u79 79),Z1181,Z1181⟩,⟨Z1848,Z6362,Z1848,Z1848⟩,⟨(R u60 Z2639 60),Z7083,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,⟨Z1347,(R (R Z5222 u15 15) u79 79),Z1347,Z1347⟩,⟨(R u104 (R u103 Z2064 103) 104),Z6524,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R Z2862 u64 64),Z7390,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4234 u15 15) u79 79),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R Z1460 u84 84),Z5460,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2251,(R Z6706 u64 64),Z2251,Z2251⟩,⟨(R u60 Z3062 60),(R Z7617 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3417,(R Z7796 u64 64),(R u65 Z71 65)⟩,⟨Z1095,(R (R (R Z4778 u15 15) u72 72) u79 79),Z1095,Z1095⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6080,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z6871,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z300,Z3725,Z300,Z300⟩,⟨Z1209,Z4997,Z1209,Z1209⟩,⟨Z1864,(R Z6400 u64 64),Z1864,Z1864⟩,⟨(R u113 Z2714 113),Z7143,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4002 u72 72),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1380,(R (R Z5243 u15 15) u79 79),Z1380,Z1380⟩,⟨(R u106 Z2172 106),(R Z6566 u64 64),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u104 Z2880 104),Z7507,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u16 Z797 16),Z4336,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1486 93),Z5599,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),Z6748,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7641,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3510,(R Z7842 u64 64),(R u65 Z125 65)⟩,⟨Z1125,(R Z4821 u72 72),Z1125,Z1125⟩,⟨(R u106 Z1753 106),Z6170,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2549 113),Z6946,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z365,Z3810,Z365,Z365⟩,⟨Z1242,(R (R Z5069 u15 15) u79 79),Z1242,Z1242⟩,⟨(R Z1947 u40 40),Z6444,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2776,Z7243,Z2776,Z2776⟩⟩,⟨⟨(R u16 Z576 16),Z4078,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1402,(R (R Z5268 u15 15) u79 79),Z1402,Z1402⟩,⟨Z2197,Z6634,Z2197,Z2197⟩,⟨(R u60 Z2959 60),Z7546,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z930 u84 84),Z4490,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1502 29),Z5809,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2324 109),Z6795,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3234 u64 64),(R Z7677 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3311 u124 124),(R Z7722 u64 64),(R u65 Z24 65)⟩,⟨(R u20 Z994 20),(R Z4733 u72 72),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u29 Z1554 29),Z5992,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z6825,Z2382,Z2382⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3596,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1161,(R Z4894 u72 72),Z1161,Z1161⟩,⟨Z1822,Z6254,Z1822,Z1822⟩,⟨(R u113 Z2602 113),Z7007,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3863,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1327,Z5185,Z1327,Z1327⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6494,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u103 Z2827 103),Z7351,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4203 u15 15) u79 79),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u20 Z1424 20),Z5420,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2235,Z6678,Z2235,Z2235⟩,⟨Z3044,Z7578,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3352,(R Z7758 u64 64),(R u1 Z42 1)⟩,⟨(R u20 Z1014 20),(R Z4759 u72 72),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1639,(R Z6028 u64 64),Z1639,Z1639⟩,⟨(R u104 Z2478 104),(R Z6847 u64 64),(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z270,Z3645,Z270,Z270⟩,⟨Z1195,(R (R Z4933 u15 15) u79 79),Z1195,Z1195⟩,⟨Z1852,Z6376,Z1852,Z1852⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7113,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R Z534 u15 15),Z3885,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1353,(R (R Z5226 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u104 Z2073 104),Z6536,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2867,Z7491,Z2867,Z2867⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4239 u15 15) u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5494,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u60 Z2262 60),Z6717,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u60 Z3072 60),(R Z7622 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3437,(R Z7822 u64 64),(R u1 Z91 1)⟩,⟨Z1108,(R (R (R Z4783 u15 15) u72 72) u79 79),Z1108,Z1108⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6098 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),Z6876,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3756,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u20 Z1213 20),Z5046,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6408,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2737,Z7159,Z2737,Z2737⟩⟩,⟨⟨(R Z564 u79 79),(R Z4014 u72 72),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1385,(R (R Z5252 u15 15) u79 79),Z1385,Z1385⟩,⟨(R u106 Z2177 106),Z6578,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2884,(R Z7511 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4374,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1490 93),Z5621,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2305 45),Z6759,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3181 u64 64),Z7646,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3528,(R Z7848 u64 64),(R u65 Z129 65)⟩,⟨Z1135,(R Z4829 u72 72),Z1135,Z1135⟩,⟨Z1765,Z6190,Z1765,Z1765⟩,⟨(R u113 Z2553 113),(R Z6958 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3823,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5092,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u104 Z1954 104),Z6452,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2780,Z7258,Z2780,Z2780⟩⟩,⟨⟨Z580,Z4099,Z580,Z580⟩,⟨Z1407,(R (R Z5275 u15 15) u79 79),Z1407,Z1407⟩,⟨Z2209,Z6644,Z2209,Z2209⟩,⟨(R u106 Z2982 106),Z7553,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z934,Z4546,Z934,Z934⟩,⟨(R u29 Z1506 29),Z5956,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2329,Z6803,Z2329,Z2329⟩,⟨Z3254,(R Z7684 u64 64),Z3254,Z3254⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3263,Z7698,(R u1 Z8 1)⟩,⟨Z979,Z4572,Z979,Z979⟩,⟨(R u93 Z1527 93),Z5966,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),Z6811,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u20 Z158 20),Z3536,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1142,(R Z4847 u72 72),Z1142,Z1142⟩,⟨Z1789,Z6208,Z1789,Z1789⟩,⟨(R u113 Z2558 113),Z6977,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z455,Z3830,Z455,Z455⟩,⟨(R u93 Z1281 93),Z5122,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 Z1963 104),Z6466,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2785,(R Z7286 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z585,Z4138,Z585,Z585⟩,⟨Z1412,(R (R Z5283 u15 15) u79 79),Z1412,Z1412⟩,⟨Z2217,Z6654,Z2217,Z2217⟩,⟨(R Z2994 u124 124),(R Z7560 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3318,Z7734,(R u65 Z29 65)⟩,⟨(R u20 Z999 20),(R Z4740 u72 72),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u29 Z1568 29),Z6006,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6832,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3617,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1172,Z4906,Z1172,Z1172⟩,⟨Z1833,(R Z6292 u64 64),Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z7023,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u106 Z500 106),Z3874,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1335,(R (R Z5211 u15 15) u79 79),Z1335,Z1335⟩,⟨(R u103 Z2022 103),Z6508,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2835,Z7377,Z2835,Z2835⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4214 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5432,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2240,Z6684,Z2240,Z2240⟩,⟨(R Z3049 u124 124),Z7585,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3376,Z7780,(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4769 u15 15) u72 72) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1650,Z6050,Z1650,Z1650⟩,⟨(R u113 Z2506 113),(R Z6855 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z291,Z3672,Z291,Z291⟩,⟨(R u20 Z1202 20),Z4964,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u104 Z1857 104),Z6386,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7125,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z542,(R (R (R Z3983 u15 15) u72 72) u79 79),Z542,Z542⟩,⟨Z1358,(R (R Z5234 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u109 Z2121 109),Z6550,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2873,Z7498,Z2873,Z2873⟩⟩,⟨⟨(R u16 Z790 16),Z4314,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1473 29),Z5527,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2275,Z6726,Z2275,Z2275⟩,⟨(R (R u60 Z3078 60) u64 64),Z7633,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3491,(R Z7832 u64 64),(R u1 Z102 1)⟩,⟨Z1117,(R Z4804 u72 72),Z1117,Z1117⟩,⟨(R Z1733 u42 42),Z6126,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2524 49),Z6894,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z354,Z3762,Z354,Z354⟩,⟨(R u20 Z1218 20),(R (R Z5060 u15 15) u79 79),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z1917 109),Z6426,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2757,Z7183,Z2757,Z2757⟩⟩,⟨⟨Z569,(R Z4042 u72 72),Z569,Z569⟩,⟨Z1392,(R (R Z5258 u15 15) u79 79),Z1392,Z1392⟩,⟨(R u106 Z2183 106),Z6592,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u113 Z2921 113),Z7519,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z883,Z4434,Z883,Z883⟩,⟨(R u93 Z1495 93),Z5694,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),Z6772,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3206,(R Z7659 u64 64),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3298,Z7715,(R u1 Z15 1)⟩,⟨(R Z985 u84 84),Z4607,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u93 Z1531 93),Z5978,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),(R Z6817 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z163,Z3569,Z163,Z163⟩,⟨Z1146,(R Z4857 u72 72),Z1146,Z1146⟩,⟨(R u103 Z1808 103),Z6218,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2578 49),Z6990,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z481 u42 42),Z3847,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u93 Z1293 93),Z5147,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,Z6476,Z1975,Z1975⟩,⟨Z2796,Z7336,Z2796,Z2796⟩⟩,⟨⟨Z599,Z4154,Z599,Z599⟩,⟨Z1416,(R (R Z5301 u15 15) u79 79),Z1416,Z1416⟩,⟨Z2223,Z6662,Z2223,Z2223⟩,⟨(R u60 Z3007 60),Z7569,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨Z35,Z3323,(R Z7740 u64 64),Z35⟩,⟨(R u20 Z1003 20),(R Z4749 u72 72),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u93 Z1590 93),Z6014,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6836,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z247,Z3633,Z247,Z247⟩,⟨Z1178,(R (R Z4924 u15 15) u79 79),Z1178,Z1178⟩,⟨Z1842,Z6356,Z1842,Z1842⟩,⟨(R u113 Z2617 113),Z7059,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u106 Z504 106),Z3878,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1343,(R (R Z5217 u15 15) u79 79),Z1343,Z1343⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6516,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨Z2847,Z7383,Z2847,Z2847⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4219 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1442,Z5441,Z1442,Z1442⟩,⟨(R u60 Z2248 60),Z6694,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3056 60),Z7599,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3386,(R Z7786 u64 64),(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z4773 u15 15) u72 72) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1656 u80 80),Z6066,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2510 113),Z6867,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3716,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u20 Z1206 20),Z4986,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u104 Z1861 104),Z6394,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2705,Z7131,Z2705,Z2705⟩⟩,⟨⟨Z554,(R Z3994 u72 72),Z554,Z554⟩,⟨Z1368,(R (R Z5238 u15 15) u79 79),Z1368,Z1368⟩,⟨(R u106 Z2166 106),Z6560,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2877,Z7503,Z2877,Z2877⟩⟩,⟨⟨(R u16 Z794 16),Z4326,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1483 29),Z5587,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u106 Z2283 106),Z6742,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7638,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3503,(R Z7839 u64 64),(R u65 Z116 65)⟩,⟨Z1121,(R Z4811 u72 72),Z1121,Z1121⟩,⟨(R Z1737 u42 42),Z6150,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2529 49),Z6923,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z359,Z3769,Z359,Z359⟩,⟨Z1229,(R (R Z5064 u15 15) u79 79),Z1229,Z1229⟩,⟨Z1943,Z6434,Z1943,Z1943⟩,⟨Z2770,Z7233,Z2770,Z2770⟩⟩,⟨⟨Z573,(R (R Z4054 u15 15) u79 79),Z573,Z573⟩,⟨Z1396,(R (R Z5264 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u106 Z2187 106),Z6629,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u113 Z2939 113),Z7525,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z926,Z4454,Z926,Z926⟩,⟨(R u93 Z1499 93),Z5743,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2321 109),(R Z6778 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3211,Z7673,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3305,Z7719,(R u65 Z21 65)⟩,⟨(R u20 Z991 20),Z4687,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u93 Z1535 93),Z5986,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),Z6822,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3577,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1155,(R Z4872 u72 72),Z1155,Z1155⟩,⟨Z1818,Z6246,Z1818,Z1818⟩,⟨(R u49 Z2588 49),Z6995,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z488,Z3860,Z488,Z488⟩,⟨Z1321,Z5163,Z1321,Z1321⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6488,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u103 Z2821 103),Z7346,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z606,(R (R Z4194 u15 15) u79 79),Z606,Z606⟩,⟨(R u60 Z1420 60),(R (R Z5306 u15 15) u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2230,(R Z6670 u64 64),Z2230,Z2230⟩,⟨Z3041,Z7575,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3337,Z7754,(R u1 Z39 1)⟩,⟨(R u20 Z1007 20),(R Z4755 u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u16 Z1623 16),Z6022,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u104 Z2469 104),Z6841,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z267,Z3641,Z267,Z267⟩,⟨Z1182,(R (R Z4928 u15 15) u79 79),Z1182,Z1182⟩,⟨(R u104 Z1849 104),Z6366,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u60 Z2645 60),(R Z7106 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z522,Z3882,Z522,Z522⟩,⟨Z1348,(R (R Z5223 u15 15) u79 79),Z1348,Z1348⟩,⟨(R u104 Z2067 104),Z6528,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7397 u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z696,(R (R Z4235 u15 15) u79 79),Z696,Z696⟩,⟨(R (R Z1461 u84 84) u124 124),Z5464,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u60 Z2252 60),(R Z6708 u64 64),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3066 60),Z7618,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨Z88,Z3422,Z7818,Z88⟩,⟨Z1098,(R (R (R Z4779 u15 15) u72 72) u79 79),Z1098,Z1098⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6081,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z6872,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z303,Z3729,Z303,Z303⟩,⟨Z1210,Z5015,Z1210,Z1210⟩,⟨Z1868,Z6402,Z1868,Z1868⟩,⟨(R u113 Z2720 113),Z7152,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4006 u72 72),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1382,(R (R Z5245 u15 15) u79 79),Z1382,Z1382⟩,⟨(R u106 Z2174 106),(R Z6568 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2881,Z7508,Z2881,Z2881⟩⟩,⟨⟨(R u16 (R Z800 u15 15) 16),Z4354,(R u16 (R Z800 u15 15) 16),(R u16 (R Z800 u15 15) 16)⟩,⟨(R u93 Z1487 93),Z5603,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2301 45),Z6753,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3158,(R Z7642 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3512,Z7844,(R u65 Z126 65)⟩,⟨Z1132,(R Z4822 u72 72),Z1132,Z1132⟩,⟨(R u106 Z1756 106),Z6178,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2550 113),Z6947,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3816,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5071 u15 15) u79 79),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z1948 u40 40),(R Z6446 u64 64),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2777,Z7248,Z2777,Z2777⟩⟩,⟨⟨(R u16 Z577 16),Z4080,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1403,(R (R Z5271 u15 15) u79 79),Z1403,Z1403⟩,⟨Z2198,Z6636,Z2198,Z2198⟩,⟨(R Z2971 u42 42),Z7550,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R Z931 u84 84),Z4492,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1503 29),Z5856,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2325 109),Z6799,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3235 u64 64),Z7679,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3312 u124 124),Z7725,(R u65 Z25 65)⟩,⟨(R u20 Z995 20),(R (R (R Z4734 u15 15) u72 72) u79 79),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u29 Z1555 29),Z5994,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z6826,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3613,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1165,(R Z4896 u72 72),Z1165,Z1165⟩,⟨Z1826,Z6270,Z1826,Z1826⟩,⟨(R u113 Z2603 113),Z7016,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z496,Z3864,Z496,Z496⟩,⟨Z1328,Z5188,Z1328,Z1328⟩,⟨(R u103 Z2015 103),Z6496,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2829 103),(R Z7352 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4206 u15 15) u79 79),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1426 60),Z5422,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2236,Z6680,Z2236,Z2236⟩,⟨Z3045,Z7581,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3353,Z7761,(R u1 Z44 1)⟩,⟨(R u20 Z1015 20),(R Z4763 u72 72),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1641,Z6030,Z1641,Z1641⟩,⟨(R Z2484 u80 80),Z6849,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z273,Z3647,Z273,Z273⟩,⟨Z1196,(R (R Z4935 u15 15) u79 79),Z1196,Z1196⟩,⟨Z1853,Z6378,Z1853,Z1853⟩,⟨Z2666,Z7114,Z2666,Z2666⟩⟩,⟨⟨(R Z535 u15 15),Z3886,(R Z535 u15 15),(R Z535 u15 15)⟩,⟨Z1354,(R (R Z5229 u15 15) u79 79),Z1354,Z1354⟩,⟨(R u104 (R Z2082 u72 72) 104),Z6542,(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,⟨Z2868,Z7492,Z2868,Z2868⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4246 u15 15) u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5499,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R Z2264 u42 42),Z6718,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7625,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3452,Z7825,(R u1 Z92 1)⟩,⟨Z1109,(R Z4799 u72 72),Z1109,Z1109⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6100 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6877 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3758,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨(R u20 Z1214 20),Z5047,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z1905 109),Z6410,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2748,Z7165,Z2748,Z2748⟩⟩,⟨⟨Z565,(R Z4016 u72 72),Z565,Z565⟩,⟨Z1388,(R (R Z5253 u15 15) u79 79),Z1388,Z1388⟩,⟨(R u106 Z2178 106),Z6580,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u104 Z2885 104),Z7515,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4378,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1491 93),Z5623,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2312 45),Z6762,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3182 u64 64),(R Z7651 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3530,(R Z7852 u64 64),(R u65 Z130 65)⟩,⟨Z1136,(R Z4833 u72 72),Z1136,Z1136⟩,⟨Z1773,Z6192,Z1773,Z1773⟩,⟨(R u113 Z2554 113),Z6959,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3826,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5093,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1957,Z6454,Z1957,Z1957⟩,⟨Z2781,Z7259,Z2781,Z2781⟩⟩,⟨⟨Z581,(R (R Z4122 u15 15) u79 79),Z581,Z581⟩,⟨Z1408,(R (R Z5276 u15 15) u79 79),Z1408,Z1408⟩,⟨Z2210,Z6648,Z2210,Z2210⟩,⟨(R u106 Z2989 106),Z7554,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z936,Z4550,Z936,Z936⟩,⟨(R u29 Z1507 29),Z5958,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),Z6804,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3258,(R Z7687 u64 64),Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3292,Z7699,(R u1 Z9 1)⟩,⟨Z980,Z4584,Z980,Z980⟩,⟨(R u93 Z1528 93),Z5968,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2339 45),Z6812,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z159,Z3540,Z159,Z159⟩,⟨Z1143,(R Z4848 u72 72),Z1143,Z1143⟩,⟨(R Z1791 u39 39),Z6210,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2574,(R Z6981 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z459,Z3831,Z459,Z459⟩,⟨(R u93 Z1286 93),Z5132,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 Z1966 104),Z6470,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2786,Z7308,Z2786,Z2786⟩⟩,⟨⟨Z589,Z4146,Z589,Z589⟩,⟨Z1413,(R (R Z5284 u15 15) u79 79),Z1413,Z1413⟩,⟨Z2219,Z6656,Z2219,Z2219⟩,⟨Z2999,(R Z7565 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3319,Z7735,(R u65 Z31 65)⟩,⟨(R u20 Z1000 20),(R Z4745 u72 72),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u93 Z1580 93),Z6008,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2411 109),Z6833,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3619,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1173,Z4915,Z1173,Z1173⟩,⟨Z1834,Z6350,Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z7027,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u106 Z501 106),Z3875,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1336,(R (R Z5212 u15 15) u79 79),Z1336,Z1336⟩,⟨(R u103 Z2029 103),Z6510,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2840,Z7379,Z2840,Z2840⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4215 u15 15) u79 79),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u60 Z1432 60),Z5434,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2241,(R Z6688 u64 64),Z2241,Z2241⟩,⟨(R Z3050 u124 124),Z7586,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3382,(R Z7781 u64 64),(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z4770 u15 15) u72 72) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1653 u80 80),Z6054,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2507 113),Z6863,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z293,Z3674,Z293,Z293⟩,⟨Z1203,Z4974,Z1203,Z1203⟩,⟨Z1858,Z6388,Z1858,Z1858⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7127 u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z546,(R (R (R Z3984 u15 15) u72 72) u79 79),Z546,Z546⟩,⟨Z1359,(R (R Z5235 u15 15) u79 79),Z1359,Z1359⟩,⟨(R u109 Z2122 109),Z6552,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u104 Z2874 104),(R Z7500 u64 64),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u16 Z791 16),Z4316,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1474 29),Z5538,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2277,Z6728,Z2277,Z2277⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7634,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,Z7835,(R u1 Z103 1)⟩,⟨Z1118,(R Z4807 u72 72),Z1118,Z1118⟩,⟨(R Z1734 u42 42),Z6136,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2525 49),Z6895,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3763,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u20 Z1219 20),(R (R Z5061 u15 15) u79 79),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1924,Z6428,Z1924,Z1924⟩,⟨Z2764,(R Z7187 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u16 Z570 16),(R Z4044 u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1393,(R (R Z5259 u15 15) u79 79),Z1393,Z1393⟩,⟨(R u106 Z2184 106),Z6596,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u113 Z2928 113),Z7520,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u20 Z894 20),Z4435,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1496 93),Z5697,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),Z6773,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3207,Z7667,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3299,Z7716,(R u1 Z18 1)⟩,⟨(R Z986 u84 84),Z4608,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1532 93),Z5980,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6818,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z176,Z3572,Z176,Z176⟩,⟨Z1147,(R Z4858 u72 72),Z1147,Z1147⟩,⟨(R u103 Z1809 103),(R Z6232 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2579 49),(R Z6991 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z482 u42 42),Z3854,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1304,Z5159,Z1304,Z1304⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6478,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R Z2810 u39 39),Z7341,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z600,Z4168,Z600,Z600⟩,⟨(R u60 Z1417 60),(R (R Z5302 u15 15) u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2224,Z6664,Z2224,Z2224⟩,⟨(R u60 Z3009 60),Z7571,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3327,Z7748,(R u1 Z36 1)⟩,⟨(R u20 Z1004 20),(R (R (R Z4751 u15 15) u72 72) u79 79),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u93 Z1592 93),Z6016,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2435,Z6837,Z2435,Z2435⟩⟩,⟨⟨Z261,Z3635,Z261,Z261⟩,⟨Z1179,(R (R Z4925 u15 15) u79 79),Z1179,Z1179⟩,⟨(R u104 Z1845 104),Z6358,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2628,Z7061,Z2628,Z2628⟩⟩,⟨⟨(R u106 Z505 106),Z3879,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1344,(R (R Z5218 u15 15) u79 79),Z1344,Z1344⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6518,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2853,Z7386,Z2853,Z2853⟩⟩,⟨⟨Z671,(R (R Z4231 u15 15) u79 79),Z671,Z671⟩,⟨Z1445,Z5455,Z1445,Z1445⟩,⟨Z2249,Z6696,Z2249,Z2249⟩,⟨(R u60 Z3060 60),Z7612,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3388,Z7789,(R u65 Z69 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z4774 u15 15) u72 72) u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1657 u80 80),Z6068,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2511 113),(R Z6868 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3719,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u20 Z1207 20),Z4991,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u104 Z1862 104),Z6396,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u113 Z2708 113),Z7138,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z558,(R Z3996 u72 72),Z558,Z558⟩,⟨Z1369,(R (R Z5241 u15 15) u79 79),Z1369,Z1369⟩,⟨(R u106 Z2170 106),Z6562,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u104 Z2878 104),Z7505,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u16 Z795 16),Z4333,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1484 93),Z5592,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2297 45),Z6743,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7639,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3505,Z7840,(R u65 Z117 65)⟩,⟨Z1122,(R Z4815 u72 72),Z1122,Z1122⟩,⟨(R u106 Z1749 106),Z6154,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2530 49),Z6925,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3774,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1231,(R (R Z5067 u15 15) u79 79),Z1231,Z1231⟩,⟨(R Z1945 u40 40),Z6436,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2774,Z7241,Z2774,Z2774⟩⟩,⟨⟨Z574,(R (R Z4055 u15 15) u79 79),Z574,Z574⟩,⟨Z1400,(R (R Z5266 u15 15) u79 79),Z1400,Z1400⟩,⟨(R u106 Z2188 106),Z6630,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2942,Z7532,Z2942,Z2942⟩⟩,⟨⟨Z927,Z4467,Z927,Z927⟩,⟨Z1500,Z5779,Z1500,Z1500⟩,⟨(R u109 Z2322 109),Z6793,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3232 u64 64),Z7675,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3306,Z7720,(R u65 Z22 65)⟩,⟨(R u20 Z992 20),Z4714,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u93 Z1536 93),Z5988,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2364 109),Z6823,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3578,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1158,(R Z4874 u72 72),Z1158,Z1158⟩,⟨Z1820,Z6250,Z1820,Z1820⟩,⟨(R u49 Z2589 49),Z7002,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u106 Z489 106),Z3861,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1322,Z5182,Z1322,Z1322⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z6490 u64 64),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2822,Z7347,Z2822,Z2822⟩⟩,⟨⟨Z607,(R (R Z4196 u15 15) u79 79),Z607,Z607⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z5308 u15 15) u79 79),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2231,(R Z6672 u64 64),Z2231,Z2231⟩,⟨Z3042,Z7576,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3339,Z7755,(R u1 Z40 1)⟩,⟨(R u20 Z1008 20),(R Z4756 u72 72),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1628 u64 64),Z6024,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u104 Z2472 104),Z6842,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨Z268,Z3642,Z268,Z268⟩,⟨Z1186,(R (R Z4931 u15 15) u79 79),Z1186,Z1186⟩,⟨(R u104 Z1850 104),Z6368,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7111,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z528,Z3883,Z528,Z528⟩,⟨Z1349,(R (R Z5224 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u104 Z2068 104),(R Z6532 u64 64),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R (R Z2865 u40 40) u64 64),Z7489,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4236 u15 15) u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1462 u124 124),Z5475,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2259 60),(R Z6712 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3067 60),Z7619,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3424,Z7820,(R u1 Z89 1)⟩,⟨Z1102,(R (R (R Z4780 u15 15) u72 72) u79 79),Z1102,Z1102⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6082,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6873 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z306,Z3735,Z306,Z306⟩,⟨Z1211,Z5023,Z1211,Z1211⟩,⟨Z1871,Z6404,Z1871,Z1871⟩,⟨Z2731,Z7156,Z2731,Z2731⟩⟩,⟨⟨Z562,(R Z4008 u72 72),Z562,Z562⟩,⟨Z1383,(R (R Z5247 u15 15) u79 79),Z1383,Z1383⟩,⟨(R u106 Z2175 106),Z6574,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u104 Z2882 104),Z7509,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4356,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1488 93),Z5604,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2302 45),Z6757,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3179 u64 64),Z7643,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3515,Z7846,(R u65 Z127 65)⟩,⟨Z1133,(R Z4827 u72 72),Z1133,Z1133⟩,⟨(R u106 Z1758 106),Z6184,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2551 113),Z6948,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3818,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1249 u84 84),(R (R Z5072 u15 15) u79 79),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z1950 u40 40),(R Z6448 u64 64),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2778,Z7250,Z2778,Z2778⟩⟩,⟨⟨(R u16 Z578 16),Z4084,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1404,(R (R Z5272 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2199,Z6638,Z2199,Z2199⟩,⟨(R u106 Z2978 106),(R Z7551 u64 64),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z932 u84 84),Z4530,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u29 Z1504 29),Z5864,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2326 109),Z6800,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3237,Z7680,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3313 u124 124),(R Z7726 u64 64),(R u65 Z26 65)⟩,⟨(R u20 Z996 20),(R Z4736 u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u29 Z1557 29),Z5996,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),(R Z6828 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3614,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1167,(R Z4899 u72 72),Z1167,Z1167⟩,⟨Z1827,Z6272,Z1827,Z1827⟩,⟨(R u113 Z2604 113),Z7017,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z497,Z3866,Z497,Z497⟩,⟨Z1329,(R (R Z5208 u15 15) u79 79),Z1329,Z1329⟩,⟨(R u103 Z2016 103),Z6498,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2830 103),(R Z7361 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4210 u15 15) u79 79),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u20 Z1427 20),Z5425,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2237,Z6681,Z2237,Z2237⟩,⟨(R Z3046 u124 124),Z7582,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3359,(R Z7762 u64 64),(R u1 Z45 1)⟩,⟨Z1042,(R Z4764 u72 72),Z1042,Z1042⟩,⟨Z1643,Z6036,Z1643,Z1643⟩,⟨(R u49 Z2498 49),Z6850,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z281,Z3651,Z281,Z281⟩,⟨Z1198,(R (R Z4936 u15 15) u79 79),Z1198,Z1198⟩,⟨Z1854,Z6380,Z1854,Z1854⟩,⟨(R Z2675 u124 124),(R Z7117 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z536,(R Z3980 u72 72),Z536,Z536⟩,⟨Z1355,(R (R Z5230 u15 15) u79 79),Z1355,Z1355⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6544,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u104 Z2869 104),Z7494,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z722,(R (R Z4247 u15 15) u79 79),Z722,Z722⟩,⟨(R u29 Z1468 29),Z5501,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2269 106),Z6722,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7626 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3456,(R Z7829 u64 64),(R u1 Z99 1)⟩,⟨Z1111,(R Z4800 u72 72),Z1111,Z1111⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6114,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6883 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3759,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1215,Z5049,Z1215,Z1215⟩,⟨(R u109 Z1906 109),Z6412,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2749,(R Z7169 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u16 Z566 16),(R Z4025 u72 72),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1389,(R (R Z5254 u15 15) u79 79),Z1389,Z1389⟩,⟨(R u106 Z2179 106),Z6582,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u104 Z2886 104),Z7516,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4402,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1492 93),Z5648,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2313 109),(R Z6763 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3195,Z7653,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z139,Z3531,Z139,Z139⟩,⟨Z1137,(R Z4834 u72 72),Z1137,Z1137⟩,⟨Z1774,Z6194,Z1774,Z1774⟩,⟨(R u113 Z2555 113),Z6960,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3827,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1254,Z5096,Z1254,Z1254⟩,⟨Z1960,Z6456,Z1960,Z1960⟩,⟨Z2782,Z7272,Z2782,Z2782⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4123 u15 15) u79 79),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1409,(R (R Z5279 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2212,(R Z6649 u64 64),Z2212,Z2212⟩,⟨Z2990,Z7555,Z2990,Z2990⟩⟩,⟨⟨(R u20 Z941 20),Z4566,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u29 Z1508 29),Z5960,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2332 45),(R Z6805 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3259,Z7688,Z3259,Z3259⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3293,Z7703,(R u1 Z12 1)⟩,⟨(R Z983 u84 84),Z4588,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u93 Z1529 93),Z5974,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6813,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨(R u20 Z160 20),Z3564,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1144,(R Z4854 u72 72),Z1144,Z1144⟩,⟨(R u103 Z1796 103),Z6212,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2575,Z6986,Z2575,Z2575⟩⟩,⟨⟨Z471,Z3832,Z471,Z471⟩,⟨(R u93 Z1287 93),Z5133,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,Z6472,Z1968,Z1968⟩,⟨Z2787,Z7332,Z2787,Z2787⟩⟩,⟨⟨Z593,Z4148,Z593,Z593⟩,⟨Z1414,(R (R Z5298 u15 15) u79 79),Z1414,Z1414⟩,⟨Z2220,Z6658,Z2220,Z2220⟩,⟨(R u60 Z3005 60),(R Z7566 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3320,Z7736,(R u65 Z32 65)⟩,⟨(R u20 Z1001 20),(R Z4746 u72 72),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u93 Z1581 93),Z6010,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6834,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3620,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1175,(R (R Z4922 u15 15) u79 79),Z1175,Z1175⟩,⟨Z1838,Z6352,Z1838,Z1838⟩,⟨(R u113 Z2615 113),Z7028,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z502,Z3876,Z502,Z502⟩,⟨Z1341,(R (R Z5213 u15 15) u79 79),Z1341,Z1341⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6512,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨Z2841,Z7381,Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4216 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5438,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨Z2242,Z6690,Z2242,Z2242⟩,⟨(R u60 Z3054 60),(R Z7587 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3384,Z7782,(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z4771 u15 15) u72 72) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1654,Z6058,Z1654,Z1654⟩,⟨(R u113 Z2508 113),Z6864,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3675,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1204,Z4979,Z1204,Z1204⟩,⟨Z1859,Z6390,Z1859,Z1859⟩,⟨(R (R Z2680 u84 84) u124 124),Z7128,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z547,(R Z3990 u72 72),Z547,Z547⟩,⟨Z1360,(R (R Z5236 u15 15) u79 79),Z1360,Z1360⟩,⟨(R u106 Z2164 106),Z6554,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2875,Z7501,Z2875,Z2875⟩⟩,⟨⟨(R u16 Z792 16),Z4318,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1477 29),Z5577,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u106 Z2279 106),Z6739,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7636,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3500,(R Z7836 u64 64),(R u1 Z104 1)⟩,⟨Z1119,(R Z4808 u72 72),Z1119,Z1119⟩,⟨Z1735,Z6146,Z1735,Z1735⟩,⟨(R u49 Z2527 49),Z6896,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z356,Z3765,Z356,Z356⟩,⟨(R u20 Z1220 20),(R (R Z5062 u15 15) u79 79),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z1930,Z6430,Z1930,Z1930⟩,⟨Z2768,Z7202,Z2768,Z2768⟩⟩,⟨⟨(R u16 Z571 16),(R Z4046 u72 72),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1394,(R (R Z5262 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u106 Z2185 106),(R Z6598 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u113 Z2933 113),(R Z7521 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z900,Z4447,Z900,Z900⟩,⟨(R u93 Z1497 93),Z5701,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),Z6774,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3208,Z7671,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3300,(R Z7717 u64 64),(R u65 Z19 65)⟩,⟨Z988,Z4614,Z988,Z988⟩,⟨(R u93 Z1533 93),Z5982,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6819,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z182,Z3574,Z182,Z182⟩,⟨Z1148,(R Z4863 u72 72),Z1148,Z1148⟩,⟨(R u103 Z1810 103),Z6238,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2586 49),Z6992,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z485 u42 42),Z3858,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1307,Z5160,Z1307,Z1307⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6484,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R Z2813 u39 39),(R Z7342 u64 64),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z601,Z4176,Z601,Z601⟩,⟨(R u20 Z1418 20),(R (R Z5303 u15 15) u79 79),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2225,Z6666,Z2225,Z2225⟩,⟨Z3018,Z7572,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3333,Z7749,(R u1 Z37 1)⟩,⟨(R u20 Z1005 20),(R Z4753 u72 72),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u93 Z1594 93),Z6018,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6838 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z262,Z3637,Z262,Z262⟩,⟨Z1180,(R (R Z4926 u15 15) u79 79),Z1180,Z1180⟩,⟨Z1847,Z6360,Z1847,Z1847⟩,⟨(R u60 Z2633 60),Z7066,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z506,Z3880,Z506,Z506⟩,⟨Z1345,(R (R Z5220 u15 15) u79 79),Z1345,Z1345⟩,⟨(R u104 (R u103 Z2062 103) 104),Z6520,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7387 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4233 u15 15) u79 79),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1451,Z5459,Z1451,Z1451⟩,⟨(R u60 Z2250 60),Z6704,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3061 60),Z7613,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3413,(R Z7790 u64 64),(R u65 Z70 65)⟩,⟨Z1091,(R (R (R Z4775 u15 15) u72 72) u79 79),Z1091,Z1091⟩,⟨(R Z1658 u80 80),Z6078,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2512 113),Z6869,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3722,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u20 Z1208 20),Z4996,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u104 Z1863 104),(R Z6398 u64 64),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2713 113),Z7139,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z559 u79 79),(R Z3998 u72 72),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1375,(R (R Z5242 u15 15) u79 79),Z1375,Z1375⟩,⟨(R u106 Z2171 106),Z6564,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2879,Z7506,Z2879,Z2879⟩⟩,⟨⟨(R u16 Z796 16),Z4334,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1485 93),Z5598,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),Z6746,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7640,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3506,(R Z7841 u64 64),(R u65 Z118 65)⟩,⟨Z1124,(R Z4817 u72 72),Z1124,Z1124⟩,⟨Z1751,Z6156,Z1751,Z1751⟩,⟨(R u49 Z2532 49),Z6930,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3801,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1236,(R (R Z5068 u15 15) u79 79),Z1236,Z1236⟩,⟨(R Z1946 u40 40),Z6440,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2775,Z7242,Z2775,Z2775⟩⟩,⟨⟨Z575,(R (R Z4056 u15 15) u79 79),Z575,Z575⟩,⟨Z1401,(R (R Z5267 u15 15) u79 79),Z1401,Z1401⟩,⟨Z2189,Z6632,Z2189,Z2189⟩,⟨Z2946,Z7533,Z2946,Z2946⟩⟩,⟨⟨Z929,Z4468,Z929,Z929⟩,⟨(R u29 Z1501 29),Z5807,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),Z6794,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3233 u64 64),Z7676,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3310,Z7721,(R u65 Z23 65)⟩,⟨(R u20 Z993 20),Z4731,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1553,Z5990,Z1553,Z1553⟩,⟨(R u109 Z2365 109),Z6824,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3589,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1160,(R Z4875 u72 72),Z1160,Z1160⟩,⟨Z1821,Z6252,Z1821,Z1821⟩,⟨(R u49 Z2591 49),Z7003,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z491,Z3862,Z491,Z491⟩,⟨Z1323,Z5183,Z1323,Z1323⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z6492 u64 64),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u103 Z2823 103),Z7349,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z611,(R (R Z4198 u15 15) u79 79),Z611,Z611⟩,⟨(R u60 Z1423 60),Z5418,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2232,Z6674,Z2232,Z2232⟩,⟨Z3043,(R Z7577 u64 64),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3351,Z7757,(R u1 Z41 1)⟩,⟨(R u20 Z1009 20),(R Z4757 u72 72),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1637,(R Z6026 u64 64),Z1637,Z1637⟩,⟨(R u104 Z2475 104),Z6843,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z269,Z3644,Z269,Z269⟩,⟨Z1193,(R (R Z4932 u15 15) u79 79),Z1193,Z1193⟩,⟨(R u104 Z1851 104),Z6374,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u20 Z2647 20),Z7112,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R Z533 u15 15),Z3884,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1350,(R (R Z5225 u15 15) u79 79),Z1350,Z1350⟩,⟨(R u104 Z2070 104),Z6534,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R Z2866 u40 40) u64 64),Z7490,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4238 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5476,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u60 Z2261 60),Z6713,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3068 60),Z7620,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3427,Z7821,(R u1 Z90 1)⟩,⟨Z1107,(R (R (R Z4782 u15 15) u72 72) u79 79),Z1107,Z1107⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6086,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),Z6875,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z321 u15 15),Z3737,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u20 Z1212 20),Z5027,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u45 Z1879 45),Z6406,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2734,(R Z7157 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R Z563 u79 79),(R Z4012 u72 72),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1384,(R (R Z5248 u15 15) u79 79),Z1384,Z1384⟩,⟨(R u106 Z2176 106),Z6576,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u104 Z2883 104),Z7510,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4362,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1489 93),Z5606,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2303 45),Z6758,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3180 u64 64),Z7645,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3527,(R Z7847 u64 64),(R u65 Z128 65)⟩,⟨Z1134,(R Z4828 u72 72),Z1134,Z1134⟩,⟨Z1761,Z6186,Z1761,Z1761⟩,⟨(R u113 Z2552 113),Z6953,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3820,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5089,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u104 Z1951 104),Z6450,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2779,Z7251,Z2779,Z2779⟩⟩,⟨⟨Z579,Z4087,Z579,Z579⟩,⟨Z1406,(R (R Z5273 u15 15) u79 79),Z1406,Z1406⟩,⟨Z2204,Z6640,Z2204,Z2204⟩,⟨Z2979,Z7552,Z2979,Z2979⟩⟩,⟨⟨(R Z933 u84 84),Z4538,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u29 Z1505 29),Z5954,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2328 109),Z6801,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3242,(R Z7681 u64 64),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3315 u124 124),(R Z7729 u64 64),(R u65 Z27 65)⟩,⟨(R u20 Z997 20),(R Z4737 u72 72),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u29 Z1564 29),Z6002,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),Z6829,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3615,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1170,(R Z4903 u72 72),Z1170,Z1170⟩,⟨Z1828,Z6274,Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z7020,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u106 Z498 106),Z3868,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1330,(R (R Z5209 u15 15) u79 79),Z1330,Z1330⟩,⟨(R u103 Z2019 103),Z6500,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2832 103),Z7364,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4211 u15 15) u79 79),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5426,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2238,Z6682,Z2238,Z2238⟩,⟨(R Z3047 u124 124),Z7583,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3373,Z7776,(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),(R Z4766 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1645,Z6046,Z1645,Z1645⟩,⟨(R u49 Z2499 49),Z6851,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z282,Z3654,Z282,Z282⟩,⟨Z1200,Z4955,Z1200,Z1200⟩,⟨(R u104 Z1855 104),Z6382,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7122,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z537 u15 15),(R (R (R Z3981 u15 15) u72 72) u79 79),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1356,(R (R Z5231 u15 15) u79 79),Z1356,Z1356⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6546,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2871,Z7495,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z788 16),(R (R Z4250 u15 15) u79 79),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u29 Z1469 29),Z5502,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u106 Z2270 106),Z6724,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7629 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3470,Z7830,(R u1 Z100 1)⟩,⟨Z1114,(R Z4802 u72 72),Z1114,Z1114⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6118,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,Z6885,Z2522,Z2522⟩⟩,⟨⟨(R u103 Z345 103),Z3760,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1216,(R (R Z5058 u15 15) u79 79),Z1216,Z1216⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6416,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2750,Z7177,Z2750,Z2750⟩⟩,⟨⟨Z567,(R Z4030 u72 72),Z567,Z567⟩,⟨Z1390,(R (R Z5256 u15 15) u79 79),Z1390,Z1390⟩,⟨(R u106 Z2180 106),Z6584,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2893,Z7517,Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4426,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1493 93),Z5666,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z6767,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3198,Z7654,Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z141,Z3533,Z141,Z141⟩,⟨Z1138,(R Z4836 u72 72),Z1138,Z1138⟩,⟨(R Z1787 u39 39),Z6198,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2556 113),Z6966,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3828,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1255 29),Z5097,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 Z1961 104),Z6458,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2783,(R Z7277 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4124 u15 15) u79 79),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1410,(R (R Z5280 u15 15) u79 79),Z1410,Z1410⟩,⟨Z2213,(R Z6650 u64 64),Z2213,Z2213⟩,⟨(R u106 Z2991 106),(R Z7556 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z954,Z4567,Z954,Z954⟩,⟨(R u29 Z1509 29),Z5962,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2333 45),Z6806,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3260,Z7690,Z3260,Z3260⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32968 ok32968)
