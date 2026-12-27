import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s15439 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 891820484265033796) (lf 548869) (lf 548869)) (lf 93091568025198314593337380) (lf 1657386792662171752) (lf 92365419511824)) (node (lf 11745222791) (lf 138551150149804) (lf 2015470) (lf 819749694476828716)) (node (lf 125906229469349) (lf 1098999269653364932) (lf 3375457) (lf 1135024762163740744)) (node (lf 59926403964965) (lf 8929278100447367282850) (lf 819754099167117364) (lf 140747420925972))) (node (node (lf 2483134469) (lf 65424633159703) (lf 68727329169461) (lf 954862082686615568)) (node (lf 10182981059645083369476) (lf 1728707) (lf 3178773) (lf 7822230230848925761582)) (node (lf 88859811120682653817520134) (lf 135254360244374) (lf 3449251) (lf 738665109437841416)) (node (lf 8707709976289488486540) (lf 15369543845) (lf 107214598307894) (lf 1044917583902081046))) (node (node (lf 2617319431) (lf 4362543159) (lf 16577880247) (lf 116554675683344)) (node (lf 12282159239) (lf 57730333745221) (lf 3506477) (lf 963865984212058158)) (node (lf 57728185999399) (lf 12765696389844770111562) (lf 10939269136) (lf 1098955282677432332)) (node (lf 97318524477583) (lf 1908841) (lf 138546787147840) (lf 1107982276497424422))) (node (node (lf 9597722763) (lf 1466539) (lf 2072701) (lf 92365419708456)) (node (lf 319523) (lf 5839167571) (lf 3440961) (lf 954863182198341686)) (node (lf 1044928033423917192) (lf 193520556818524) (lf 92369916395560) (lf 747675609374965774)) (node (lf 3691405331) (lf 16980484331) (lf 1135023665269669972) (lf 108863463030854)))) (node (node (node (node (lf 1106053) (lf 1062957271447437380) (lf 1106053) (lf 1106053)) (lf 846776247694688404) (lf 16443662547) (lf 963864884028997648)) (node (lf 1224988445433233416) (lf 1441187619047702584) (lf 3260675) (lf 963864884029161516)) (node (lf 125905692565637) (lf 9003002017000365523092) (lf 3490145) (lf 1135023662652194900)) (node (lf 11068532857727317475340) (lf 7315693637) (lf 963869287243235380) (lf 792724803948953622))) (node (node (lf 9463472261) (lf 93696104730989123407757334) (lf 139104664461493) (lf 100059853537296)) (node (lf 14295408773) (lf 14295801989) (lf 3391773) (lf 9297969756748374245422)) (node (lf 127005875314855) (lf 53332287348809) (lf 3219847) (lf 96766150508552)) (node (lf 25841409253391) (lf 7449927751) (lf 4832387136) (lf 96768029556772))) (node (node (lf 4765048839) (lf 3825639465) (lf 1112522164304265398) (lf 7516979216)) (node (lf 12282159239) (lf 12101532535098123534404) (lf 3391797) (lf 1135002771931267118)) (node (lf 57727112224777) (lf 6510321749) (lf 117658683621392) (lf 891789697939456012)) (node (lf 131403384938639) (lf 15638249700) (lf 117660831105096) (lf 882796792335859750))) (node (node (lf 1155085) (lf 4362575917) (lf 141304224719069) (lf 6641611587432091074604)) (node (lf 1368227) (lf 16309215443) (lf 3547567) (lf 100063075106870)) (node (lf 3154485291) (lf 1892581) (lf 954870334929666092) (lf 891809492772634638)) (node (lf 16308936883) (lf 15906676909) (lf 117655261069379) (lf 135251742343256)))) (node (node (node (node (lf 1204359) (lf 1044943972181147718) (lf 1204359) (lf 1204359)) (lf 9002857884217955877012) (lf 16309182643) (lf 95661806960656)) (node (lf 1543675923) (lf 175926223028280) (lf 3514795) (lf 94564443029548)) (node (lf 8412526037914533249156) (lf 103367511432038939215151174) (lf 3285391) (lf 96766956363796)) (node (lf 97318390292621) (lf 16443580645) (lf 98962489499700) (lf 96767090294806))) (node (node (lf 11074117765) (lf 135252212596902) (lf 1135041812513849524) (lf 116553870213136)) (node (lf 1252030384766599174) (lf 14430036103) (lf 3522845) (lf 95662343979054)) (node (lf 8486285992611741450374) (lf 6510288981) (lf 3441021) (lf 882780299661443080)) (node (lf 11142112669538808283150) (lf 16577798375) (lf 117653516083264) (lf 1044925280483213348))) (node (node (lf 13355901063) (lf 1007677) (lf 7986683961) (lf 774711499179786280)) (node (lf 1220745) (lf 1810573) (lf 3408183) (lf 98962489475124)) (node (lf 97318121824393) (lf 761941) (lf 7516741648) (lf 675618013189423118)) (node (lf 1071953480082833550) (lf 15638233256) (lf 963886879429279828) (lf 11811881016))) (node (node (lf 3020038157) (lf 499765) (lf 1153060609204256988) (lf 7895990184446622285868)) (node (lf 29140078370853) (lf 48933972254741) (lf 3424585) (lf 963886874261880896)) (node (lf 11745468587) (lf 1876131) (lf 107213927219244) (lf 140747018272782)) (node (lf 1482805) (lf 13503521126143666995246) (lf 138546787385379) (lf 140753059053672)))) (node (node (node (node (lf 1597579) (lf 1062977062656868440) (lf 1597579) (lf 1597579)) (lf 65424767508519) (lf 8389566549) (lf 95665028186128)) (node (lf 1220629) (lf 614467) (lf 3440913) (lf 94565516967980)) (node (lf 30239321546759) (lf 135804116066455) (lf 3482023) (lf 127555160989800)) (node (lf 130303739076749) (lf 15906676933) (lf 954863187500105782) (lf 882787996242837526))) (node (node (lf 7231862348606289805445) (lf 35737953558581) (lf 2023543) (lf 116553870278672)) (node (lf 14429642899) (lf 40136939708425) (lf 3244331) (lf 95665028333614)) (node (lf 31338833174565) (lf 778333) (lf 3383707) (lf 1044909887320686600)) (node (lf 11142328850567594819598) (lf 16040911015) (lf 13087014976) (lf 1044925280483475492))) (node (node (lf 40134926016521) (lf 417835) (lf 1693418338862825528) (lf 9297942731852075089960)) (node (lf 156136825651212) (lf 1958031) (lf 3473723) (lf 963869282746941492)) (node (lf 128104447385737) (lf 2072797) (lf 954870334661230632) (lf 792724803412082702)) (node (lf 11879694504) (lf 16040943787) (lf 116559172075604) (lf 134152230699064))) (node (node (lf 94567463469188) (lf 1024061) (lf 17249001711) (lf 810742495222071340)) (node (lf 99517413531813) (lf 102762974726246480931749908) (lf 3359063) (lf 1135024762163740736)) (node (lf 15772016811) (lf 1892515) (lf 963865983540813870) (lf 9002902898769591320590)) (node (lf 64324987412501) (lf 1958119) (lf 783718697226534928) (lf 107758045659192))))) (node (node (node (node (node (lf 548871) (lf 8560181070686570725444) (lf 548871) (lf 548871)) (lf 93091568025198314593337364) (lf 202317723713644) (lf 783720896249823248)) (node (lf 1171591) (lf 4362592311) (lf 2105596) (lf 819749695013699628)) (node (lf 125905424130181) (lf 990909030104334484) (lf 3408225) (lf 138546787385416)) (node (lf 59926403915789) (lf 1876069) (lf 98966985769012) (lf 882786896731209748))) (node (node (lf 2483200005) (lf 93696104730989123407855654) (lf 139104664576213) (lf 963869282075574288)) (node (lf 12147925139) (lf 1613893) (lf 3162391) (lf 7896017207143898185774)) (node (lf 100617059377319) (lf 53332287348821) (lf 3473785) (lf 8560027915313891016712)) (node (lf 8707709974640019669132) (lf 1892455) (lf 107214598438966) (lf 792724804888477732))) (node (node (lf 4764803079) (lf 3825655849) (lf 16577781975) (lf 117654187327504)) (node (lf 14429905047) (lf 48933166948361) (lf 3359023) (lf 963865985285799982)) (node (lf 57727112241161) (lf 1810643) (lf 4832387088) (lf 140746884055052)) (node (lf 131403519221903) (lf 7584161865) (lf 116553870278723) (lf 140749300875302))) (node (node (lf 11476770955) (lf 12617924778) (lf 14020088513050675216444) (lf 92365419773992)) (node (lf 352291) (lf 14430150867) (lf 3473729) (lf 100062001102902)) (node (lf 1044931881915957384) (lf 193520556818520) (lf 1134999476013858856) (lf 8560036925811680657422)) (node (lf 7717969971) (lf 15906726061) (lf 117658683703382) (lf 140750777352262)))) (node (node (node (node (lf 1204357) (lf 1071964470836396100) (lf 1204357) (lf 1204357)) (lf 1098981675319574692) (lf 16443662515) (lf 94564442800144)) (node (lf 149534722342924) (lf 1441187619047702584) (lf 3293443) (lf 94564442964012)) (node (lf 6641602578041397330052) (lf 1098999269653250196) (lf 3514795) (lf 1135024762163822678)) (node (lf 11068532865973856059404) (lf 7315693605) (lf 963869282075697204) (lf 7305658333195195957270))) (node (node (lf 11074084997) (lf 135801968418983) (lf 139104664330421) (lf 954863182198259728)) (node (lf 14295670933) (lf 15369543813) (lf 3440925) (lf 819750793988456494)) (node (lf 100617059360903) (lf 6510288983) (lf 3375485) (lf 1071953477465128968)) (node (lf 61026049810471) (lf 7986798631) (lf 116559171977280) (lf 96768029818916))) (node (node (lf 11208302727) (lf 4362543145) (lf 7986913337) (lf 138546787385360)) (node (lf 14429905047) (lf 1810629) (lf 3424565) (lf 819754094670823476)) (node (lf 57728185999369) (lf 8389402717) (lf 10939531280) (lf 1044912086343942156)) (node (lf 792729753094504590) (lf 128108541542568) (lf 6443040835) (lf 891803991590617126))) (node (node (lf 1140957195) (lf 532541) (lf 141304224719037) (lf 6715398563727063498796)) (node (lf 1400995) (lf 14430134419) (lf 3195205) (lf 1135007169977778230)) (node (lf 3154468875) (lf 1925349) (lf 963864884029186092) (lf 96766553423886)) (node (lf 12282388627) (lf 16980484269) (lf 1135024764781297750) (lf 17181311064)))) (node (node (node (node (lf 1335431) (lf 9003056051943247773766) (lf 1335431) (lf 1335431)) (lf 1098981675319459988) (lf 1108019665060905138) (lf 954858784151683088)) (node (lf 14161207443) (lf 175926223011896) (lf 3547567) (lf 7896161321232462676012)) (node (lf 8412526040113556504708) (lf 103366625961301253300994070) (lf 3342703) (lf 82471626932246)) (node (lf 95119232770189) (lf 15638241477) (lf 107214464090164) (lf 1107982275423682582))) (node (node (lf 11074183301) (lf 135252212596886) (lf 1103514964915290292) (lf 117653516058640)) (node (lf 1252047976952643590) (lf 1035945575395639430) (lf 3178789) (lf 954858784151830574)) (node (lf 8486322021408760414342) (lf 5973385289) (lf 3473789) (lf 8560172030501967134728)) (node (lf 11142328850567594852390) (lf 15638257863) (lf 6442975267) (lf 140748494667812))) (node (node (lf 13356032135) (lf 516147) (lf 7852597337) (lf 774711501327269928)) (node (lf 10067542152) (lf 15906414733) (lf 3424567) (lf 1135006070465888308)) (node (lf 128104984289447) (lf 1024093) (lf 774711505823563816) (lf 7305586271203111387150)) (node (lf 1071952929991475342) (lf 7449976939) (lf 963886874261880899) (lf 127555160834104))) (node (node (lf 3020005381) (lf 8389107765) (lf 1153060609204125884) (lf 783720899605282860)) (node (lf 88253503491431971867082756) (lf 64327403610133) (lf 3391829) (lf 116554675683392)) (node (lf 11611234443) (lf 1925351) (lf 94565516730412) (lf 882783598196326414)) (node (lf 31339638579237) (lf 1958123) (lf 138549404860512) (lf 140753327489132)))) (node (node (node (node (lf 1335443) (lf 1071984262045827160) (lf 1335443) (lf 1335443)) (lf 65424767508503) (lf 8389566517) (lf 1135002771930857488)) (node (lf 3556941843) (lf 680003) (lf 3457297) (lf 1135001672419639340)) (node (lf 30239724199943) (lf 135254360342726) (lf 3252619) (lf 135251742384246)) (node (lf 6936768500368374268044) (lf 15906676901) (lf 954863182198366262) (lf 891795195497594902))) (node (node (lf 1105927) (lf 31339772813353) (lf 7986896951) (lf 117653516124176)) (node (lf 1237127) (lf 57730333745223) (lf 3375405) (lf 1135002771931004974)) (node (lf 22542605918217) (lf 1007709) (lf 92369915805712) (lf 96766418944012)) (node (lf 97318524510375) (lf 16577781959) (lf 7516741696) (lf 96768163774502))) (node (node (lf 11342520455) (lf 11585104751533025017898) (lf 1693418338862694456) (lf 810740298346299432)) (node (lf 1237135) (lf 16040648847) (lf 3350935) (lf 963869283820683316)) (node (lf 128104984289417) (lf 6510338135) (lf 92365419511843) (lf 747675607227482126)) (node (lf 11879678120) (lf 130857723322538) (lf 116554675683395) (lf 135251742343224))) (node (node (lf 1171471) (lf 12685058221) (lf 17181884654) (lf 7822230229749414133804)) (node (lf 95119098552453) (lf 134704470319301) (lf 3211609) (lf 7516979264)) (node (lf 15771984011) (lf 1990891) (lf 95663954616366) (lf 9076689875064563744782)) (node (lf 31339638464533) (lf 16040911023) (lf 810740295393411088) (lf 1098986069003108408))))) (node (node (node (node (node (lf 548883) (lf 9002902928456405270596) (lf 548883) (lf 548883)) (lf 134702322573477) (lf 202317723713640) (lf 810742494416699408)) (node (lf 1433743) (lf 4362592303) (lf 3162371) (lf 819749696624312364)) (node (lf 99517413499013) (lf 1098999269653364884) (lf 3440993) (lf 963886874932985940)) (node (lf 11068316684945203691532) (lf 7047258181) (lf 954862087988478004) (lf 891794095985967124))) (node (node (lf 4630683653) (lf 93696104730989123407855638) (lf 139104664576181) (lf 98962489376784)) (node (lf 14295408787) (lf 97926681115941660810297348) (lf 3277079) (lf 810743596881182766)) (node (lf 127005338443943) (lf 48934106603593) (lf 3539321) (lf 747672308692598792)) (node (lf 8707709976289488437388) (lf 7047274567) (lf 1135007169977540662) (lf 747687701855387684))) (node (node (lf 4764852231) (lf 35737953542185) (lf 16577781943) (lf 117655261069328)) (node (lf 12282159251) (lf 57729259970569) (lf 3408175) (lf 9298122879135705120814)) (node (lf 31338833158153) (lf 1802450) (lf 116553869975568) (lf 7305793435686459179020)) (node (lf 96218744414351) (lf 7584161833) (lf 116561319460936) (lf 1044926379994841126))) (node (node (lf 11476787339) (lf 1548349) (lf 14020088513050138345532) (lf 954855486422417448)) (node (lf 417827) (lf 16309199059) (lf 3506497) (lf 100062001168438)) (node (lf 1044931881915941000) (lf 193520556802136) (lf 94568939257900) (lf 9076545759876487626766)) (node (lf 12282405043) (lf 16980484325) (lf 117654187327555) (lf 127555160834136)))) (node (node (node (node (lf 1335429) (lf 1107993268392230980) (lf 1335429) (lf 1335429)) (lf 1098981675319574676) (lf 16577880275) (lf 810743593928343568)) (node (lf 149534722342920) (lf 1441187619047702584) (lf 3449251) (lf 954857684640268332)) (node (lf 8412526040113757855906) (lf 1761367) (lf 3539297) (lf 138546787516512)) (node (lf 11068532865973856010252) (lf 6778560549) (lf 98962489376803) (lf 96767090032662))) (node (node (lf 13221568645) (lf 135801968320663) (lf 1135041812513980628) (lf 963870381587218448)) (node (lf 954862087049461892) (lf 1026937276495052932) (lf 3473693) (lf 7896026214343152943150)) (node (lf 6715398561535624495238) (lf 5973401673) (lf 3391869) (lf 1044909887320424456)) (node (lf 61026049810447) (lf 6912794663) (lf 116553870237760) (lf 1044931881579905060))) (node (node (lf 11208351879) (lf 516157) (lf 7986815065) (lf 6420241649148895789096)) (node (lf 1237141) (lf 1941701) (lf 3522869) (lf 954862082686713908)) (node (lf 97318121824421) (lf 794717) (lf 6442999824) (lf 6124994650483552600078)) (node (lf 1071953480082866342) (lf 128108541542568) (lf 13087014984) (lf 1044926379995103270))) (node (node (lf 3020005387) (lf 8389140541) (lf 141304224653501) (lf 783720897457799212)) (node (lf 1466531) (lf 8929188018558074372242) (lf 3162439) (lf 117653516124224)) (node (lf 7181033515) (lf 1990885) (lf 94568939520044) (lf 1107982274886811662)) (node (lf 16308953267) (lf 1957999) (lf 1135024762163740739) (lf 1071984266475061352)))) (node (node (node (node (lf 1597575) (lf 9003074066341757288518) (lf 1597575) (lf 1597575)) (lf 1499191) (lf 2007157) (lf 963865983540641808)) (node (lf 14161436819) (lf 565315) (lf 3375377) (lf 954857685445673004)) (node (lf 1368103) (lf 103367511432038939215151126) (lf 3408241) (lf 11812167736)) (node (lf 130304007577765) (lf 15638241445) (lf 1135006073083625524) (lf 140749300744214))) (node (node (lf 13221666949) (lf 135252212498582) (lf 9298262528114529304756) (lf 6442975248)) (node (lf 1237139) (lf 48933166964805) (lf 3162407) (lf 963865983540789294)) (node (lf 8486322024707295297670) (lf 6510288969) (lf 3506557) (lf 891787498916200456)) (node (lf 11142328842320922066958) (lf 15638257831) (lf 10939531328) (lf 882795692824231972))) (node (node (lf 1122313) (lf 516139) (lf 7047159865) (lf 6715398561528040243240)) (node (lf 156134677839884) (lf 129757137633420) (lf 3359035) (lf 98962489540660)) (node (lf 128104447402121) (lf 1810645) (lf 819747502097350696) (lf 675618015336906766)) (node (lf 97318524526761) (lf 7315742763) (lf 963886881576763476) (lf 129754184122424))) (node (node (lf 11610988683) (lf 499757) (lf 1153060608667254972) (lf 9297942734051098345516)) (node (lf 88255274378863047984037892) (lf 102762974726248130400632900) (lf 3424597) (lf 1135023662652096576)) (node (lf 15772000427) (lf 1990887) (lf 95662344003630) (lf 891790797451083790)) (node (lf 31339638579221) (lf 16040943791) (lf 138546787385411) (lf 140753864360052)))) (node (node (node (node (lf 7158066364012550996100) (lf 1108013059601662040) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 30239992635415) (lf 7852433461) (lf 819754091852234768)) (node (lf 3556941829) (lf 1614019) (lf 3490065) (lf 6715425586424339398702)) (node (lf 56628540203047) (lf 118211594469526) (lf 3408249) (lf 17180876856)) (node (lf 8707709976289488486564) (lf 16443547845) (lf 963870381587324982) (lf 8560181045397803286550))) (node (node (lf 1006706695) (lf 3825655861) (lf 7986667575) (lf 6443040784)) (node (lf 1499287) (lf 48933166964745) (lf 3391789) (lf 95663954657326)) (node (lf 57727112241189) (lf 778323) (lf 98966985670672) (lf 96766419206156)) (node (lf 97318524510351) (lf 16577781927) (lf 13087146048) (lf 96768164036646))) (node (node (lf 11342520453) (lf 1548467) (lf 1693418338057388088) (lf 819747497601056808)) (node (lf 1228942) (lf 15973531790) (lf 3375425) (lf 98963563479092)) (node (lf 792726454291169416) (lf 1585320401457348696) (lf 92369916264488) (lf 7231871352502177021966)) (node (lf 1466419) (lf 1941613) (lf 116561319559252) (lf 17181311032))) (node (node (lf 11745222795) (lf 16980091061) (lf 2097398) (lf 810742497369554988)) (node (lf 125905692598437) (lf 134705007206597) (lf 3391835) (lf 138546787385408)) (node (lf 8633859947400709554314) (lf 1990851) (lf 107214061436974) (lf 96766955814932)) (node (lf 64325255864341) (lf 1958063) (lf 92363272028176) (lf 108857557303352))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1044942872669519940) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 134702322573461) (lf 16577896691) (lf 954857684640038928)) (node (lf 9346855575561) (lf 4228309039) (lf 3227907) (lf 954857684640202796)) (node (lf 125906229502117) (lf 1098995421161226388) (lf 3473761) (lf 116555749523540)) (node (lf 11068532865973856059428) (lf 7047258149) (lf 954870335466537012) (lf 1098959680724205588))) (node (node (lf 4630814725) (lf 93696104703966975552176150) (lf 139104664461525) (lf 1135006070465789968)) (node (lf 12147925125) (lf 15369674949) (lf 3375389) (lf 810743597954924590)) (node (lf 100616656707719) (lf 5973401685) (lf 3187075) (lf 8560036922513145774088)) (node (lf 1433647) (lf 7047274535) (lf 10939334720) (lf 8560036937906308562980))) (node (node (lf 2617434119) (lf 4362543157) (lf 16577650871) (lf 1135024762163740688)) (node (lf 14429642899) (lf 57730333745161) (lf 3457327) (lf 95665028595758)) (node (lf 57728185999397) (lf 1810525) (lf 116561319460880) (lf 882782498684698636)) (node (lf 131403384971407) (lf 62129453998121) (lf 117653516124227) (lf 140748628885542))) (node (node (lf 93468018966667) (lf 4362575925) (lf 141304224719085) (lf 1134999473396383784)) (node (lf 1351843) (lf 14295916691) (lf 3522881) (lf 954863183003811894)) (node (lf 1400875) (lf 106994141370981130044981282) (lf 94562832375852) (lf 96766553161742)) (node (lf 12148170899) (lf 139104127590573) (lf 117660831187030) (lf 129754184122456)))) (node (node (node (node (lf 1597573) (lf 140750642413636) (lf 1597573) (lf 1597573)) (lf 1098977826827436180) (lf 16577880243) (lf 819750793317302288)) (node (lf 1204243) (lf 175926223028284) (lf 3482023) (lf 963864884029227052)) (node (lf 8412490009117514285188) (lf 65426780905495) (lf 3309923) (lf 96766419492876)) (node (lf 97318390292645) (lf 15906709733) (lf 98966986031156) (lf 891809493309505558))) (node (node (lf 10000375941) (lf 100617260679318) (lf 1135041812513980596) (lf 100062001020944)) (node (lf 1237015) (lf 12027736550504384708614) (lf 3490077) (lf 819750796135940142)) (node (lf 8486322024707362447522) (lf 53332287332425) (lf 3416479) (lf 7305793433487435923464)) (node (lf 61026049777679) (lf 16040927463) (lf 117658683621440) (lf 140749300858916))) (node (node (lf 11208417415) (lf 499755) (lf 7986815033) (lf 6641602578033813061672)) (node (lf 1237129) (lf 1941725) (lf 3359031) (lf 963869282075672628)) (node (lf 92919941079177) (lf 8389369941) (lf 13087014928) (lf 792716007318929422)) (node (lf 1071953480082866318) (lf 15638249640) (lf 138551552344136) (lf 107763951239224))) (node (node (lf 1140957189) (lf 4094074925) (lf 139104664527037) (lf 7822203208151649861676)) (node (lf 1351717) (lf 1744981) (lf 3260743) (lf 6443040832)) (node (lf 90068884478223274941366282) (lf 1876163) (lf 94564442988588) (lf 891790796243009550)) (node (lf 8929043885775664726162) (lf 62129856929839) (lf 7516979267) (lf 1108013063494090856)))) (node (node (node (node (lf 1335435) (lf 9003083073541012045894) (lf 1335435) (lf 1335435)) (lf 31339772698647) (lf 68727329415221) (lf 95663954444304)) (node (lf 945853788350218387) (lf 581699) (lf 3408145) (lf 963864884700430380)) (node (lf 30239724216359) (lf 118211661586583) (lf 3457393) (lf 11812167768)) (node (lf 103915728511117) (lf 16443613413) (lf 1135006070465912884) (lf 891795194289520662))) (node (node (lf 13221798021) (lf 1107986125593821334) (lf 1135041811574325428) (lf 138546787123216)) (node (lf 12282159251) (lf 57729259987013) (lf 3326247) (lf 95663954591790)) (node (lf 1384489) (lf 12691792317210438565960) (lf 3539325) (lf 8560181037701221892104)) (node (lf 11142328850567594852366) (lf 16577847527) (lf 6442999872) (lf 891802892078989348))) (node (node (lf 40133315338247) (lf 1007679) (lf 1693418338862825560) (lf 783718700582027304)) (node (lf 156136825651220) (lf 1630351) (lf 3391803) (lf 954862083492184116)) (node (lf 97318121808009) (lf 16980353237) (lf 92369916002344) (lf 8559964868217642598414)) (node (lf 11879694508) (lf 15906726059) (lf 116554675683363) (lf 130853695766584))) (node (node (lf 11610988677) (lf 8389107757) (lf 1139544861982818492) (lf 6715425585324827770924)) (node (lf 88255274414891845003001860) (lf 102762974726248130400632852) (lf 3539285) (lf 117654187327552)) (node (lf 11745452171) (lf 1892547) (lf 954858784151855150) (lf 8560181040999756775438)) (node (lf 29140480991253) (lf 16040943791) (lf 138551552344160) (lf 140753998577782)))) (node (node (node (lf 1089541) (lf 65424633258023) (lf 68727329300533) (lf 98960341893136)) (node (lf 5704687637) (lf 1630403) (lf 3522833) (lf 810743594733699118)) (node (lf 88859811084653856798556166) (lf 135254360342678) (lf 3424633) (lf 6125057697579801018376)) (node (lf 8707655931444491223180) (lf 16443547813) (lf 100062001127478) (lf 9076689879462610255894))) (node (node (lf 1543577607) (lf 35737953558569) (lf 16577880279) (lf 963886874261880848)) (node (lf 1761431) (lf 57729259986953) (lf 3457325) (lf 954858784957300782)) (node (lf 31338833174537) (lf 1007711) (lf 100066497314832) (lf 140749300662284)) (node (lf 131403519221931) (lf 15503777959) (lf 138549404860480) (lf 1044931881714122790))) (node (node (lf 92368171745412) (lf 1548459) (lf 1024123) (lf 954855485616947240)) (node (lf 303139) (lf 1728595) (lf 3408193) (lf 1135006070466150452)) (node (lf 1044931881915957412) (lf 1585320401457348696) (lf 92365419733032) (lf 7305658328797149446158)) (node (lf 3691421747) (lf 68727060930605) (lf 116561319690324) (lf 107763951403076))) (node (node (lf 1171595) (lf 16980091053) (lf 2097390) (lf 9297969755648862617644)) (node (lf 99517145063557) (lf 134704470204565) (lf 3318163) (lf 116554675683400)) (node (lf 1417261) (lf 1990819) (lf 95665028358190) (lf 140749300727828)) (node (lf 64324987297813) (lf 62129856946281) (lf 963862685005709328) (lf 127550328864824))))))
set_option maxRecDepth 524288 in
private def p15439 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x96a244c4d704b505be25c816e800f12240034487890e001a242c485000d122e2458006871701243ac411381ce044a010c38b004103de0a380f682fb03ac0be413181d204c2097c0e9025d04460738110821b039c086410f81ce043a096c0e9025907be07681ee85db0a8417644db84f220b2116c04f045901461dd805080a7014c27542a586b2213a0d2c0b50039067e0cf825f0349009601282a48633050418c422d81d208b443644b78a060e1629784f2854b0a541c282a4874f21241444093870e0d1404982ec82430384090431981c20e9c3b04135809e03a4116813485670ff42404051853e014418c82b2860b0d5418243f187e212dc26d851289ab14e426a825a837f06fc131430b84fa0822183c30706860c2a251c52709451d8610b8120875703841d5475185ce0d12115c22b04c504ce074813287570eac3a8475b82f2098a3acc0e1075a04820cbc30d089106460cb819104c51d5e171831e8a23101c1ce8380854b0bc415244a5853a20aa07bc0df01ed084e28884a4841f084c12e820e886f10dc36982770cf110de136826704d219fa085c0e70062042a218c43706da10c2299c533097f146425f47558836107437a41138742044a030c06100f103d6203842e8043037c010818301e9134e0748135877a04d2021c52109a5010602080428ea703ac0b9801c8ea30864090401380260e023a7c2f50a6213d629084f48807117c201474d870210341a24683875e0f2a28fc0070966149c242428b850a0a2a276c26b05191236246851e88eb149c276447381be03d21c3c409068903de0fd8387004603da22ac42b08e5114605f80dc87670ecc1af444f888e11f20ddc2850375112e213842307010efe1b083b3851e0c5e284850b09c90bf61ac847483830fcc23f415388e611d420383970701015e17582d70639010e3f287d308a21fba020c0410fa2113c3f4404188aa11343ed403f870e03d201ec057007e054c021803b00821e2c3c7803d0ea607041d9879d0f2e11543cd415380ae00fc020803d0e9a015c01f803d0076054c17e83b305ae1d4217ec15300ae00fc01e803b03821d5c09183cf0ea1054e02b803f008600f43a7405780ae0104021803d02a621e2165c2fb05fa0d120a9c057008600f406d8769059608b43b7877b089e112c3bb8779076a054c18b42cb80ae010c01e80db0ed203a416543b381d20ed40a98130862f0e441e5405780ae010401e803b05ae1d6c3b0845108aa1d943b18319053e0ecc159423183ca08c20ddc26d051d015e1df803b00ae13ac14f803b01860aca02bc0bd0eb20efc01d80e9026607540dd805700e21a0a0ddc215007e0104021803d007606ec18b87530f1e1e2c0e0879e862f085401f8041007a1d3401f8043007a00ec07483bf02660b5c3aa874e837706ec0208043007a0c5c43c42ad853a0ab23b5c29d01ce00dc00e475d85c60d1218bc1bb008600f406d876901d20854165c043007a00ec3b78775059621d409942cb808600f40a9887283770c5c0dd829f008200f401d82d70eba1d6c3b082cb05660eec3b6475f86aa0d1218bc3bf00760a7c05f82b285970c5c1658344837706ec10a803f0082010c01d875f0ed61e2c3cfc0e9026a0ef41da879f0f3a113c3cb476b842a06ec3af803f008200f401d84eb0e9b0b5c3a6475f8ed6036c0208043007a00ec3af87750ede03a409a8875876a21ce22a87768ed7010401e803b053e13ac16b88748377085401f8041008600f401d876b037621cc16b874d0eaf03a41df81330eab054c3a8c7570ea211543aa41bb8ed601a40208043007a06ec43b887981b61d7a43bc043007a00ec07481c10ede1dd422a8777076a054c09941bb819a0a8c020803d00aa00ec14f82d7037621d63ad876108aa1d8c1d982b306321db6228876483770a7c07481bb077e04cc159814d017200e4033801c8ed700fc021803d0e9e010c01e80850ed21d66020803d00760a7c16b87590ece1dac1df82b3063211443b648738ea607043c5474f8f1e0b5c3a74871826a0ee4437c3bd090121b61de813290d703a409a486982e207540e74867814a02a400e486582e2073a181c3550605218e1fe847e89d703a41df8134899b1c341f58698866f13ac19b44938926133227cc53909f121862548502897b14bc25e485f8a5a140a294c3e5070113ee1ac82d489d713ac29484fa90bb132c29084aa90b7106c139846290b3132c290853090af05c40e643d187620f221e7c3cf06d20f420cdc19b04c603bc0ee82008a2f12bc29a448f891e145a41ec27510792156296884d84e22132429c0eb01da098a428c1710341213e13f83eb08ed20b622f882c909b117c1a9841b08c5212e141882e9093137c254c52f0951127641a828a8923124424e484781f209ec0cd484589be132629784c890870a841a24841864e0b8417b483f85c20c5241ec35307be119241dc1e5107305c413d8262906f0d4c06b48358a5a137a419c1a1106303e40ec482f83be0892416c35308c520ae1ce82ac905312cc25ac5270969139e24984e6898f146426344c38a72130a413c2e30609209607f81608807100c23285150a5b14bc2964823850a2086135828f00e2139406c84af892212ba40fc07101b20a4e04584a90a5e125a148c0bd08910936149824d05210d961a6826b01ad0d8e1b2833906c5) (q (ReplayFast.packedGroup 6 0x20ae41581e504f6118444d80bd1252214c1318115077203741f6817311fe01ec04180f9041224b405180a70afa0072419c3dd106520ae47c807b01ba0334469827b04da0a3c26f84a90a5a21b44158261041923e647c851307da234c13689310d8e1af414784e30936123c046840500aa01641e089150cad24c647c83ed11a609b44988099120620da498c8d304da0a3c26e84df098612a429681b702ce20aa47cc461114520ae13d826d10da083c07c81d9105623e2497c1d9120a1f72496c285037220fc0dd492b84f6098c10481050ea523b60f28481113602f42228441022a03a406e88ff00f623b4339835309e523b613682850376137426f8353098612a429688b30362035c231846504be026420a83dd07b6083c08088ec925309ec0f28481017a214c222844101ba23fc07c816f0412028c05380ab09e20dbc2164927917e1a12492c0b51079248e0ee81e7044a02bc490c0dd09e3020c278490b8972130c08b823f1215247e0ee84d4835709640d58222923b1a2c27486fa9237079c41c4919882a02641a982791222035a479c08111e5245e08280a7041d245607c816092271d9c43b87ba91ff226c05e88ff0261244628b84da921f12fc256490d80f60372482c24b1209242e3d18259036124263eb87bb03561352476c8ed070205a42be487b850a06ec0b4887b09b9241e216820c920b090432e490390920a3a480c0bd115123de33988f70d0913c603f801c826b04d427888ff809a0372289c51309e223f602780dc91f713a433941b38d321b1c1428169037620fc0d948f99192068247bc117047e1eea419c833041d23d6130825f041523ce03e801c91e307a420948ef85060a3a476c56d0ae20e02475c46511d3231429b4869890205c404288a910d208b40e948e781760372472c3f507f6210c471c27b1072214c0f4838091c3033406e48df882a0842465c4451195237624884e491b7073446b81ce91b305dc0e948d3850a234a46bc04d02652356424824c91a70a0c357436d83d2098a1b4c36d06d21122468c8b5042104b6025812c919f09640d9417d80ca05f2466c3fb0701232e2208380919301a442d48c787ea0f6a462c4e7051d230e0ba83da9183079444d48bf86a6220a45ec1e5117702f411948b987da06ca274c4e906a6145c44148b786a6119245ac261034522560778188907f130c26e47ef86b620fa0b7c27b0fdd038e071816e90af075442b485b84f2225228dc34f10b500de01b851a822700dc089485787f6049442b42ff85fe0b52459c27906a612a429680d70f5a136a458c27d015610ac10648af824608ba456c269051122ae1a888829153021406e48a783d220e2452c48310c5228e241847e91430d6c44fc34d06bd20c60f2827b107620c4104489d854a0fac27d819f073a00dc156842b022120fe191883e913702f4117489984c2097407c819c8f1709ec3c5820a912f09b43bc489586a60362449c0d9096214dc232489187d60bf2114c04b02a2017a113c22904a6089a3f9c3550eb90e36013838d08e5004e00a8012833300c40cc439b888e08da0ccc39b0332043a0cac1950fe5223e1a9827908c90fc61f8811e911b0a7c16e445586ae09f422a488b85420a7c18e4043851a010c2704889884a10a41c0437586ea0da42194887869a220a430c34d110621841af4885869a220c4308360893f0d8c045818d893e14320c4c18d049e0622441c27500e20362440c123046921d622388748a2b1454202487f8782115a43ec52d0eed21ee26181b090f30ef4097409785d6025a43bc04d025921d606182328fb31f5423387d88fe70e6c08747ad81321eb2206c40d05d904363d787f307360432439c117036114ce1ef827709d201c4299818c884310843c7487185c20c9c18a448b887a0892095c12b045d0d9e245836690db105426d485b84e61084231485981f2079c104422b82ce08aa1ccc3990559124e101849309ed213e093822e8f1f09cc3c7846290970ee4097483d85ce025a416c4b109ed1496273852490570d4c1ee8464904f03e43f7881f88ce06723f7c0f904151fa6171831c8f5b105410647a3822e088a3cfc05b02c91e7619583628f2f01a41ee81a08f1f2164101478b84c206723bdc069033d1de61a7841908c51dde20c84da8eeb077c26a4765876a04ba289c04d0a25131e0db84c704b513f602684fc87430e843b2476f881607ba3b6c131107604ca1ecc3d902f91da61bd836b08651d9601b82ac8ec7064c13142ff806a0bfa3b0c39107911d66055820c8a7307941194121808e085c090452f873e0442293c0ab104d02e605c80968a4304cc09881111076043a28dc3a1021d146626882248a2707241dc886a89fb072427e4511897e096a1a0c35f0682140a287c1e50411142e1de81308a1312a41b24319808e0c6227fc4ff0f510bfe17f84a489ff1eb40a087a289fb0ee409840939086024a279c275103d13c6074887081bf0a74288403f81be00fa079c0df01e513ae11c884a823f038408f44e988be20f226cc45f10b5118e22f8462855f0a5c157446588be1192012c2c1004912c627484b0893f13a424f44d78a161422245c4ff0915126e28c849a899f148427844cb8a42132a1a0c52f068112262978488897314e4267416f8a3605ba242c52709090d9e2878366868313f41a0425b89b2) (ReplayFast.packedGroup 6 0xf2c34183b108f516861f684548a530f0c202451585da0d12234c46903b1144e06780dd09e2079c13144698a26007c2dc81351062079409380a308d1144e4608483003e16d42dc847d08fe14a428980f900aa05841e0801f090611fc1f686fb08c609e441985148a530edc07c827b04c205d447a8209080e0e041c880d102c1144e241847f08fa0edc13d826303d21124231845100f609e44198497011911a613d82631256029c3a94463803e1bf21d1c0c9109d0d1e37483c30dc9087641b84db0132237a0f1c9350dd507361368462838b111c24041b386b205320ccc27b116a08220cac05501a5023e04782d482f309a4477415387f60fd4471414d87420b52031c17907b5007e00f81e500c6229413e80bd1136098c0e280dc80c7007c031814d003e018c0a9827d1121054e072814d83ca22c413e80bd1136098c06e811502ce01ec135814d051e0a1435f867306a213ca0a6c26b09ba137c26184a9097a0d6428982850361039613e81e5017a226c429826304660ef40ba88ff02de11a4421888880c7007c0f281b30d9209ac142893b051e09ec26e82630986059c49c403d9086054a00fc063032a218c241801f04fa00f4458826b10a6098c0b380e509be0a3c14185a10d0a087403884ad097e061407782090146029c47988e081cb12a41a3403d920a0d6401e83e107ca0392087c0ff041d03960f381e904c203b4421838107f6049424085f107620174412403d86b2079c0f4826101da09f423b88c708560acc42183451112110c176403787ba119c0c380ef0415007e12684df09521374241827d10a609ac1ac85f7029a1c5400f80371162098c104821d02ce05dc07f8283034a13540e2893e806f210c13e885304c207a40de819907c214a200fc8430e2a093426f84a904d617dc26e827d10a607344588263041a082410e816702f210542148037021e0a0c44487d90f9e007c018802b09aa0e8c1fd829507121cec39480e503c2078c3eb806b007a0f4c1b341cd84fa09840f481bd11b60fd41c0888907ca11da0dec3fb10de07320a6c483049a137c254826b0bee09f40ed81bd029a119c106414d849a137c254826b0bee0d6413e8853037a119c1f083e5029a083a2fbc099015617da0a6c1e703d2098407f814d0be3210c1c088f307f6074a0dec35904d609f44298477085606641318177037a17c410480990bef035c06a835100e21a522f8c0ff034b239c06e88430349066613e847704c2079c10288c704fa214c421888907f6049424081d3076223cc02e8160832b09ec0318195112206cc03181950dd609043ee88a711f10656241817104f606540cc89050e3a209a0ccc26b090605c413d81b3049a137c41c8853095206642fb85f10e3b0fac44c45f784f6214c48d842b01560d5c48b820f108623cc08388e510c90656135848302e209ec0d981d5120a093426f84a91072214c0cc85f1085602ac1ab8917041e065423b45f184d6093426f84a909c212340b8827b054a0fac20a8205118e068c03480d906a219942ee83c5111211641fd8455887212020ccc27b02fe1334152842b040a1c1c49981a2811f01a406c4063811e06cc0eb806311a60664135890308aa1f741a3c241043b1a1445586e6833321b437540638906234c135828f09be12a425e806306b2144a031c19911a609ac14784e1091a138c24784df09521374241806304821a14455888302d21b9c19d821c80c7120c0eb8715068e04d40318685115605a410e86e68a2709f433980711156035435f8099085611dc10783dd1129018e13e8062843b17c426a4135826a144c24040638f76018c0af815d07820344067820f0f1a1054110845880c71eec38a80ff043a1cec03c806100c61d9c13181a9123d08763dd871500e217dc3e981590e52021c3b3840501b60fb43c6821d121117de1e18690868f1b1c34c8169115613542f887068333234c135828f09be12a426e848304fa075c482871501e61eec2fb88f700e222ac44180d50e76026438e842b041e06641a384768e3b1afc08b86e68bef195c32981691156135433285f183ba22c2079c84b026a1202047c92f01f204dc3b2827b0366224413d885308fe11f421c851304d6234c37585f10bea17dc3648241051613743ee87c70972023c3a1807712460642047c11b09721ecc38e817f03e201ac03780f30966121404781e109aa08940d480910ee21e0405384f0925f1d9449743ef82da0fbc0db476589061d9407c827b10a60d641f588431282098c0d181e700ea01dc00e84f111cd250613082090146029c44ec4f111c11d9613588d3051e137c2548483120a076413582a50856227403480d906a21afc37387070cca045c1e287bb0eca1f4a44ec1d9113924fe06d87bb043a1e3249ec123113524ee364869b050a05a414784dd098624e605e889b01ba045403d81b0926f029c10449358cce045c364493380d20d4406c41b383661184452493186860b52496c0ef041d24a606780dc924f02fc454489380d2224a48ac3fd10d123e6241847f08fa0fec0e18451089120ce29684a904f60d4c459883710b6136c2328261013201a420a883291db05d413148dd91ba0232415c0bb034906ce41588f903ca226c05e88ed022a03741f6807b036624b447d48f984da234c14784df105612a449381d708c2120c436c2410fb9))) (q (ReplayFast.packedGroup 6 0x13520fac1fb03ea14440c242058efa1c44096c26f025906e613a84a9097a122406a81b583ee0612097c1b50d361bf413a80130dbe04ac1408483048e11f4126843909ba137c25c84a911060cec0dc86eb025e077c14184eb0e7e1354057816701ba098c030840f0e5506e623f80bd0fba06e406e41fd82d20a140d88489022a077444d41f3848e1a2a0f1c27903f9071e0f588ae8373070c0eb41b58eca0d4c102824709b220d4126891c82db0b9c17281ee825f06fc0eb4065838e0192096c4a7095a135425f825903e6061208cc07700ea007443381eb016e20f2085c73f02161eba088c0ef0401038e0dc82550369021e25885371099013e009812d0502013c48a81d8809f021c096825f04ca013c32e86610506004c32d82390cce117c0ef855f0ab6195c14484dd09be1354254852d02d605b441b809b013a04d426d87bb082e107c08e4087825a021c00989150501010e02184ea810f04b41328013035a021c36f86c90dd6078c37e8287025d021e0968013050209940ec808681c31adc46987810511021e1a9817f002606b404380e10dc6234c14484df095214b442d878b08ca01a437383dd06f604440cf40e1810e0d4c22f8013035a077c09a87bb01c2046408b857b0d6e234c14484dd09be1354254852d106e216c232809b013a01ac1ea80e2810f004c04386ca884320dc3d981ff09b504b6009812d0cb6199c32e827303be117c1a9866104720a0c1b9842109ba137c33284d5095214b40b388bf10b6119432980690ee11e2e1388351013e035a3b8c3dd0ee11e0642a84de834b01a403b8075011601ec0d2442186a6027c210412d856604b2102c68b08360812096c013035a04b436f86c90dd6078c37e828704d604be14684dd03b20a1c38a891300f604ba096c1d908be004c0d6812d0d961abc371827306a6234c146882309ba137c34284a90a5a20dc42d84db08ca07e60fc806907ba13540b381a0825b004c0d6845f010e09cc0ef81350f76045c36386b706a623ec469828d09ba137c26a84a90a5a059c42d879708c9021e00981ad0da21a94469826d051a045c26f89130f7612a403d812d010e216a3b8c37b0346044615482a702211db632d823d0cb906fe0df847f08fa070c20780dd016a07ba3b2c0130cfa13a436e41fd895214b441b81fd09b51cae00581ee875f0a244228200848b09b411dc3af051106b60d686cb048a1b8a0d6c23b047e1b42097c1170476077c3b387bb025e06b426a4729848a1f72393c85d040514be0d0819d00ee14ba180c2a1053a0c02392c269030d1c7639d8087810e1d9a009c2b300251c4e10680330415006600c800f00f1144e15684fa87b303fc49b43b984fa10ac1ab847686f70d5416a42dd86ee0edc46c801c837f06fc23f42b3810a22a41fe82b300a3014416e437385060a2217ec37b06e611220e5c7d50f52060c39d40c987ee2332062c0c9018a0072027c085115204cc02781ca839f079449e4133839e072c1dc813280cb01941ec403d86b20bf41f0803c89770bac1a243b580f6036c0d8821f04421c4c244436784d20a3a17fc115045d096e08a88b8837b08241cf820c831707941314013802609f417f8513076a09d40388169097606f40ee835908ee0f740c584c1097e12bc441833b0e3a0a1412d410f86b211da00fc0a7021d004e00f8012823b047408d83668e3f1cec3dd806103521d9a25dc275094e12ec06a871f030906f613a820b041a03bc04c81bd01a91c7e04c892c80270bfc00986fd0d6e1a2c13b88bf00e205a425684bf030a03bc10780a7014616d42dc889c8e3b07740f284d5050e1b8a17fc2ff076a007c21586f306b20d44279807b01ba11440494513803e1ada1dac013003e1a2a1d7c83509b50bfe20a8013003e1bf4102868a840f079443a4205922222fa0eac11502b906f64878184828f051c3df413182fa098a095c0710d3503ce392871f028e1c9a072c3af0e39004e09882a501e603e4098827b07d6004c0b881d50339004e09883eb06b209ec44880f301ca004c095820703220bfa095c13104f62244079801f0b72039409a83eb0b6a03e4104826102a604ac0b0805d0a25054e1f9872a825712041d883db111103ce079801f02620a9409885b90852054c43440f383b203cc41d81bc8183030409541bd803e16d42dc80f3123605c4102891711e606f40e54205803e1b8c33080f3048605c4098827b107208140ce84670fb900f623e847f076e00f2079c01f0cc21adc07988c10bee1b8a043c0870e5105961ff87d2802703e413d8899033a1e2c1048175084a10a4068815d02ca0ed4009886a8e8711fc23e83f311951cae1fc8888825f04bc425812d076a1cac3eb814b0fd9121e13c883681c7038c24341d387fa074a098c48310c604c20dec171037a20ec3b688d711f911a616d832088c70794117421d84f20872098c4690e8603cc098812904f60794476816f01f2007c2da85b908c602f40b28765046504c6234874301e603e4231878081e703cc3b881e502620ef445d4743803e1d0c46086e28e8711a43e380f902ba118e07c846304f603443a182088f8f007c35b8469003e17dc330478182ca0ed44358771809a23f23b2c40707220e023a1c35304f2098444c884707ba224a38ec3b109011a0e110878c8bef045c12187ba8be308b427e80dc88f7) (q (ReplayFast.packedGroup 6 0x6e407086f3011e01ec06e80cf016a057438e876f0ec5038613880e0811f004c35b8359054a1b8c14386d103be16d42dc808f09020fb40b6826311da059c22584c701ca1c6438d844d0e2d05963dd87670fb6036c341408f854a108c009889103721bec20a85b50b7211e4047844901ca049e3ec81650fad047600980e303721bf41a9845f0d6e1b8c14380130da2077c138841b09b214ac298853509aa132c25781671192066a071c0e30b6a16e400986d10d6e0a9420a80bd02321bcc3c5809f06a2129c25584c309ea080442084470ded046615283eb1122109c2af812681c7120c37e85b50b72004c368847d0882106c3fa8387086210bc08c80fd07221e7a070c1f50f15023e15283eb08f2110c461844a8073038401780130072023c36586d104d61a94142885307d60a941ac8415051e06e426e84df09c2130c254848d05fe1b5c1ba835101b201a407186d908a201ec08e816702ea06dc1f6848101be0b5208ec2630346102c25f40e3887a0c9c22d408f80261b4413586a5050a164c429828f09ba137c26184a911220fac1528359017a124410086d70abe0d441ce808e807300bc0708039034a234c1388013054a105414781b909ba137c27084c3097212a4264848d0f1612b435f87070dce077c101809b013a089406e807b07de176c2eb841509da10e421d83b50902059c0b583ed04c6038c205811d070610ca276c45907861bfa112c0af017e089421e8704895b00e401780e1034a004c17fc359054a0fac0b6819106b20d1417d84fa834b0694123824d09be12a43c584910d7d080606e807b0a2d069614280bd01ba01ec13882a5082a0a3c24884dd09be138426184a9091a1e2c12385170872111c22d8705065a1bfa0c2c25903ba0bfc0d8403981c200bc00985b90a3e06143c586f3054a00e406e807b01c200bc0c282a50b721e2c37988530026147c1ab816d11da112c27680e1005e0614009851f03720a943c586f3034a026400985b9007206e420a86fb0b66148c24d80d300aa02320d2c4150dc6077c37d82710406132428e85b28073214c05d80b50ede098c0c88173031e1d4c433805d055200e20c2c51f0d6e1b8c0ef82870026129c25c81b9030a038401786b70df6147c371827103be004c0dc84ab091a132c256849b094e130c143885307d60a941ac8415040203bc2d9848107da06dc0b381a5034516ce21c845907861bba28fc02f0d6e214c07084910de6147c3c5455f88f2230c465451f817a037403d82a5082a129c25584c309ea07cc379809f06a2210437b84470a2f120428b823481c3004c38780e10dbe1b7436a848304f2004c36886cb0d4a0a1c14784e3091e1c7a070c70f002609c407086c90dfa1bac143828f09ba137c26184b909521e2c384848306aa0a1c23f847d07da10e427580af01ba01ec28f81b681c31c3c24180e08a3f059c2af40e184e200bc0bf801308fa10e40dc80e1010e216c41b806b00de026c393828704461e04147422383be09c42d985b70836213429585310972132c2468223044a080422c80470a3e00fa393c7810d5e06ec371471f88fe1c461f685288e1f120c339c0bd0ca707ec23f4305885e0c121c3c3870fe915c61ee819e8adb0a1c3ba455f84c605b60b683448ab70e0446584ec870f10c41aa8345070e0bec217839705a9145e08a83ed01c51446223875689db0fe424044d188220bac0f744c584720dca0dcc4c503721b42262c247047a1b8a260c85b0dbd049e11a8233024e098408c81a0897f03f4219449190a607ca245c3570eb90ebe0ef8239075d105e3c585170a350a4e41f80e2840b09fc44841fb85b203720fac09f0e4d07ce1ac834510860a941f582e705f613ec03b8075018a2482017c2b3005d0756123828c830b01ec06e8451015e122c37b40898116022424b412f817a2432096c47f038600c605e80dc805f00bc009867d03e604bc017867303ae1a2c14280130cfa09c42b6857109da137426f84a90f160d6434a803100d204b4342813503be0612088c4150221061638a87bb121213540d482d90ecd04b61a282e7017a037449082a909f60f841f282d911961202018c02f0ce61a2c14284ed09ba004c33e827109be12a4271849b03ae194c06c833b025a1a140ef84d5026a1cec38f805d00620572096c0bd083d022625484bd01aa07ec0c2402f83ae004c017865b00261a94368807104ea022409681b984821b2a096c28504ea02f406e807b040a220c19d828f09ba137c26181fc811305a4142873b115a137426f84c3097a07540c280dd01de02f4067813502b900be0eb80890d6e091c038873b025a00bc469412d80e2091c13a828f09ba137c25c84a9025a035412c80990e7606e406e8451015e02f4360848b0d5d06e606d80610052034a096c071095206e419d8882811305a4038827503ae04b414282870dc607d405e80dd00f6081406a809903f606142608491032a0222102c071052507d639d802f817a03740308029005e034a096c16900e209d420b81f5095a12a425f84df030a0a3c0fd8661040a04b447041f580e209d444180d5067607d2096c169094e04b426181d50e1d105e0b482750e2a1cec0dc84c509a2137c147866103aa037422880af017a1bdc20b843d0dc5075603d8061036200c401481d4883f24340454417851220bc37143d58e2a) (ReplayFast.packedGroup 6 0x202c1ff822d0fbe055c3fc81d70b7a09042d1889b04ba098416881a2834f017c15b829d034e0b6440541a7834e07e414e805f056e20241d281a1002a04dc1ff83d3045a1f2402483f0845b0a740a8c1510fbd07e61678842834b033c0d040f781a21e0a02fc1a1002a0a7c02f87cb02a21f8202fc29f00be1edc00a81a10ffa1f840ad8811019e03443cd8785063220a407b405f853e00540d081570fc10056007801500be068614e829f034a07e40d041d1821a14d20d0c1a1057a0b1c1618802834b074414e829f034a1ce40fcc36f06ee0f220e8c36f06ee0a7c0e882b505820f2439b41c7838e179c19285dc83a30a741b783770e620a7c39782bb07921cca02cc22d00b2093c2ee4059845a09d428184a910b601a4296888f07ba121c14e837b0a8e22fc2b48507091e126c2a3888f07ba136c20a809903a20d4c2ef80590ab207e426c858680b30f1c02c8405011a0fb403d888c84eb074419a8362845b0744116832f04cb0d8c43e8502845b105c116424f853a0a84181891906aa0c02116c54f0026164a0e8c5cd06a60a7c116836306c207441ad85c50b9202fc3f4422d84f20a7428184a90a5a121c26d8099082a0c1c3bc85c483a30bbc0e880bf111508ae1c783d081ff10ac07f422584ee0f7c1a5846481eb0e5c23380f484470eec06f421f80261802101c203056e0aec3a342038e8a0b043a44035850a0a3c12781b6805b00d401680d284030c8c45041f984f603e446840ff83ca1d62043c0ff08fe11f41f283e107f2021a0fac3e107b507ce08e879c83cf0f94213847683c30d6c195835e80c70fdc03141c184d6070206cc27501b107460e385c9064617120e3c329065e17520e0c3a701b102e605180b882f705ec1ed4145869a05120dfc26b035b0a3c28484de829304741b1404d809a05220d4c34d09e506860d08807057220420d2c1a10e620adc39a41a1857e0b1440040b985d602e20a5c28506cd052643b850b0a71051613583b2828709f444484768283079c0f48514827f0cd438040b983ce02e209dc22d03a103ce09d8141027e04f40a480f2828304ec0a5814101e504fe39081430f4904ee09f813b02720514079413b8f8a04ec396413f8f621e9c09f8722833f036c069419b814e028c278418584c2097c108417584d603620b6c32b06621bc20b5c34b0399059619883350c7104b613688e9039904ae44b826d0939049e3de82170f21047628684e7049904661068407037a241a086c4d706c5042e46e824c80230d6c18840098022002405640ff86ae0704238844b07f211fa070c279095214b442d88b700d215c204ec41d01c1013e0d6876c80830a0c020402f805e04dc027847d08fe17c43e187dd026e04e40a087af0fe20e5423d408790861d32027c02f026e021c0ec812d005e04dc009804f04fe06fa047c3c902bd021e0178013010e06b409b81db0fb9021e23e844508fe00bc09b8087007a097405e88ff1136072406e403d90a600f2043c0ff03b6004c01780870e1a1a6c04786de810f004c01780ff03b6021c34587290cf9021e009802f01fe076c3b2809d0fba021c37d40ff826e00ba07ec0ff00ba057207dc40f03dd03c608b8243119e1e8a071c0b7038d02760788532811f03c4086810b07be04aa043c2470db901be133820280d709b4232403982d209bc244402f80722454017404384fe098a01cc0390cc2195c14280130cb609c42ae802f051e137426f84a90a5a1e2c33280430cce09fc1f582a503b214bc0b381f30cc2196c123865d03be0f52021c84d0cb500ee42a84df048e093201cc03b005e00e413f8482807700e423f83ed04ca004c01d86a50da21b74142828f0daa138c2478528807719cc01c802f08fa10e423f827f04ca00ec469828f09ba137c25c852d109a1bac27580af03f5010611c8042807700e4017847d087209fc132817f00261adc37e867306a61b8c0ef82870372106c043878f01b2026c04e806b044500e6047826b007200bc00980e30d4a0a1407d81350d9600ec44882a5082a1b740dc828f09ba138424687bb0e2a01041e084590872087c0b281a909a901060938479008100ee00980fb0d961a9414285910b1a09ac36f845f051e137426f84a90a5a130441b84db116e01a4035806f01320f740d0819f02ce09840b984d503c2106436b80a106f62494250876b0076121207dc0130d4a0a142c9885304d603ec44883eb051e137426f84c3095202f408c82010dae157c1a880fd0ef6036207dc2850026164c429826b0dbe047414784dd09be130c254852d098222dc03483dd0342067c0b980fd01f6157c0628200823b004c36a844f0db20cb43f540e3811e09ac01c802f023a04d446980e30d5e08e41b9816d02ea1b22071c0e3011e0474469813504d600e4017801302d606e40bac2a5082a05d4072876082eb057c0ba80ef075d05d61a387d282d709ac469828f09be04d40b5817482db117c0b6417589ba1c543dd816d0dd6077c48484d508f206a40b2416d89be14b425484dd10b620dc26d81f9116d05ae11c81e30dd50476429808f007200bc071811d0afa120c123824d09be02f425481190f161afa08ec26b050a0a3c26e84c3017a0374100807b08f206141238715121208ac26a40e3811e00e412387dc811f004c3688271007200bc07181350dc6077c08e82a5082a)))) (q (q (ReplayFast.packedGroup 6 0x9c26f84a90f16164413e8273082a0f8423b427386a20a5414d84df070a0bd419985ca83f315340098591056615ec2db828506a606ec0fc841709be0f742ed84a904bf0d54114875f02ea0b9c03482d5049f0a9c154800d02b203a40288480847f0a5414d809f05f108ee241802e80b70174071805b0039005e4228016844f0a7406e422585620c72111c3c30b95086612082470b3e081c2c842038482091c2d282070b2d078e12082470b3a03fc2c541d3890611f20d7c3630a06143429684e7044a06ec2b589150af1066e1b184cf0a0906361a5824f09b105660ac875e82b71054152415985ce03820abc75101c1055608b822682a710ac1524021883a00820a8c295053610641a7874f112d037e06f80dc828f004c31a401583ca00520a1c28710e504f60c686d4801b00340d74139801a080a09bc00d0445003e006800e824f00340a14121801a056a062c00d018903de006815881db00340ab4079801a01e2064c00d019103ae006815281d300340aa40e7801a0542070c00d028d037e006813c819f003409c40cb801a049a056c00d0241023e00680de8097003407b4049801a033a00ec01d001b039c02580e9001a01241bc813706e20f2a006c00d0096023a006c557001a158c07480ed019602b4141889b0aa9032e006856304be154a006c00d0a7502b6136804b01ce0a3c07084de8097012c04280e901d6074a025c04b015a120c0cd40ad83ae214c025827b04ee120c23f847d0196078c056821908a202fc16d87e884330de41bf844883c7039c2df841703c616ac28187f306c6169c19485ae8097012c006885304fe15040eb824d09ca135c2a5834d03c2249c2a4404b801a150400680e901da012c10c80cd045e090429f404b8a82091c29e402b809600ac1cf852084530b943af406f84ce01ba0f3c287121507360618510834f03b40d340ff84fa03fa0d5c35903cd057e1f188c281e30a1c0784079877a0b72037c283075d01061338040807f0a1c0d5401b807e0d7a00bc23903be01ba006c00d04fe214a006c00d002e01e41bc837101d2039c1ac815f068a08a4498885308de006c0eb81cc8037006c1bf88a9124e033418382ec84530d641a2815f06e2003416682ad05f611c20e6c08f079a01240e6415f82be15942da8371001a214c23685130fe60acc03885a70b5e075c194873c82bf214c13e846d04ee09cc0af81cb8566075a0afc37906e2039c04783cb0396057a10cc0ed01ce0c2a0e6c2190e7d032e065858282d708fc14640cb8b1e0d34056826b04ee1604141802709be13940d6852d09ae02640f081cd05c60dc41bf8304815b09ac11480ad0b1e16541a6816b0a6a14dc26b84e703c223bc2c480cb0b0102b600d800d015a08ec13a85f2847708a41b8837f086a0a7c123834d04d61784426823b0a6a0a0c26b859903c2032c2e8429f813e0cc43c3429d88d2120213bc0e901da226a13ac4170bb109ce12382410b01097e2b084e90a75093e42f81e0819703a407680cb0735060e1988182839b178c2c485eb0696106c0e6422d88b614941264221869604b2047c37906e203a4073808e834b0a34292845c834308b40d281a10f19069611081a50f7508b63ed81a50f25057e07480e702bd08a61148595083a1782114c41b0832161210dc2390499078e29684a904e6078c210421980e2154a10bc25f07b508562158526831b004c31e415f82be01242a9408d831a0232063c2eb018e0c7a101c443087e033a0fcc26d11d5071e19182e106ba12dc17b40198032035a010c351013e00820d7c3f907e6033a0d3c3b1081e033a0d2c21b042e1f020d0c79304321e220cdc02f0a95065e46a888283070d241af408783161122007c00f010d050e007814282b7003c0cd40c5801e03120acc00f1055055e007855a8193003c0644153801e054a0aac00f124105460078742828f003c278413d801e23ca09cc00f1195049e00788668243003c444411f801e1d4a07bc00f0895033e0078380803b003c00e405f84c2097c104405984960932024c4ff009204e40a340498f7604f43e94045850a0a3a007c045001e01642e7404586b2210a01fc3170519009e120824c80470d5418440218f16006641682f6802b09f4106400f801e00540e381a1053a0a840688302802b0a7c15081a50639003e00a81a1001e05540ad805f026e1f443de8019096612d41c580cf024d006614e80150342003c0ad87df02b21eac0fc87e7026e0e34010817f00321cf2007c05f002a068414e800f056e008c08f87b48047008c0fc829d00be003c15b8809053e0a840c181970405008e02f829d0092003c15b8773008a0e940d08015026e04843da8023007e12cc23a82af00be0a7415b80150342009c406830f019e1e62011c29d004603da090c05f056e068400a829d023f055c3ef4027826e0a7401381510f91009e25984b5008a0e9414e811f035e202c23c880e801f0a740fc805f002a04dc0d0800f100e20641c487e502ae08a43ff87b90f9a009c1d681a708e612cc25a8121019e1e820d3c2a103061d2c0cbc2d1068901260d3804905b2206a024c1a703f220640d0805f002a04dc1bb800f06fa0ea43f2815704521ffc3dc87cd0092210c168874b004212cc25a847507160eac1578215032e20720d3c1a1053a07e402f8015056e20240d382d91086) (q (ReplayFast.packedGroup 6 0xcc40e8404382e2010a002c7f30009019e3c5861e800b02fc002831d0686114408f80bf000a0c7417483210886019a002c00508a2023e16d847e80cf06bc03b845112620b640af82ab0091001605f848307d60a941ac87690976001404780e8800b0ac400282d700cd001603b82d5026e0012047c2a50ed20dd41f5807709f60aac047843308120c6a033c06700ea00720dac4fd036906ee3aa86d308321b320dac1e5046d06be1f483e30091019e033801c811b02341b1411f89760382033c11f00cd0526120814882b3017c40f820e809b079441c8031017a013444d4087810e1bdc00180130db2001c0ac869700e2091c12684df032e0cec13384a901aa06b415986c0835b12f4133828502d206d401c41598dee004c36c8247049a137c254878b0e0a04fe04f812f8ebe01dc03a82e701ee03a2043c2b3010d04b604580f71219021e096812f00060d3409f86710352021c410413f869a09ac1428823051e139426b8363066a1a3a097c12d0006001c04f806900ea01dc07b80dd00f6022c24b84a9069a05d2043c12f010d04b6001812d0d12221c254850306c60cd4376412d8006001c04f806900ea01dc07b80dd00f605640b6849e8003084c00040e780ee027a003c2b3000e1c2c00386f90d8a0a14135828f09ca135c09f8362800f0acc07383530006004c36c80070d820a140dd812d082e137c20a87050952121c04c81a4810f0a1404340e7800e000c07381ad050a1b0c2748670835b0d2c1368221051e105427284d7104206b404c836305e6069434940e7800e120c07381af039e0a140de847e839f00ec35141bd84da0fb4110828f09c6139424784d7080a114c1b141af80761b6a073c27b08fa11fc1db801104c206bc14282830d5a039c0188121037906be13d826d04421eb40d641a5860e061e3af82e70452093a0abc0cd01d105461f4842c827310341a240078dee120c23e847f000e04361db8229089202f40fd40078de205b413240018002001a076c3c308b9021e14186ac80230db404340038c66004419c826b01da000c30489150c2a0a1414784df014312a40ba8069013f0d6415283eb068a102449882cb073a0ab400582ec800718cc008864301da09ac19f833d06720d6415983450c2a0284142816909ba137c0df84d5095212f41c2809903ba05d4034809f0006188c3c581f703be18fc0c3862d05ce0f7405e8931055203a2001c27d0006043c1dc8931082a18fc151816505e9000e13e83dd08ce000a04fc359007a003c13e863f013e188a076c6470c660acc30a86450376138c247848308fe1c4431d40118022190a050c26911de028431640b18ef2217c0c140a186ce0934142824b048e18542ff81cf0c450046319826b069a0acc30a8285077d000e10880ef0e49000600080ed066a0cac2e387f301da000419883350b85000610b80ed00060d6c0508001035e17a2000c0ed0002074c0508151088e0d8c28684e7004e0042050c26b01da000c1ad800103a617b422385a511de006e08684e4800700040e9843901da0d3414d829705320d041af845f04ae094428085c1003613e410181388003085c00080ed069a000c15982a50afe15cc411855080231fcc2cd400382ae085c0008002800b06942404003854a0acc076834d0ace15d4411854280031054076834d05360a540fc835f0a060e1417a82990682094425480d70a1a139c28084f904ae00140018001052e004401381d50142128425180b10626078a008c41501da0d3414d829503f20d7c281838505ea140427c82970b5a109c211800d0902122c21c80110b6107e60fc82178b76055c2d441f981da0d6c0fc81e384d603b40f185d3124e0d8c2bb850d050a23120f1c415084e108c00684810872122c0f1822c83f303b420a834d052a0a6c17a83850a060d8c07641a585b603720cdc44703a5055e0768295052e0f0c0cd82c8827300442f640ed81da176c09c85e505360c9c2a6801300421642076c1f90bea03b420a85b702ae09ac0d2859f017a03742a6807b120215ec142828d09c60a9424d856f00e2022a0d2c1390bca086409c85e503f217d42db828302ae09ac21e81a5044617ba0abc2470482085c2c840ed8bde03b40ab8590842f03fc2cf415780261532076c5b7048e09ac09c85e501da0ff42bd828b09c212340ab859f087a08f20abc1f90bea08fc1ab8295052e00c416d815705522012076c1f90bea08fc114835701da16dc1238295054e1fea076c1f90bea09d407683e1042e11da13ac139052a0a5c240844907760ec4402881710260ffc1668814847f08fc159857a847f07e42fa85b70856164412384270846003413581390bca0a2c270848d090210e411ec45b04330cb42e54139827212040fc85f50432105411f8427085208f211fc219001a10540fc85f50846109411ec5db0b220d4411f84f709621e2a10cc3ed0b6e09ac10c813904ea0a7c00682e9053a104c2c881ed0b3e08f42ed827706e50a7e13a81f90bea0f94087429d85d223c213bc4e3091e07e42fa85ef06ae11dc1ee8223080109d609c82750bb602fc3ab427583f217d413e859104ba08f443a859e847b0d4413881df083a08f404f8493047d09ce0ef823d013904e60fc85f506b207e42fa85b70fe6176c223859f088609cc09c802709be12a43c5859107ca049a139c1f90bea) (ReplayFast.packedGroup 6 0x114435a400b8016001c30f803f000a002c00381d506b60d341b085070936011c073809f00d201d40964047869a0d84281852d0da6074c24184db08fe04340dd403f8016001c30f800b000e19e41a684f3110a01ec1ad84510d9d00f620881ee805701a41ee803c802b218433f400b8016001c00a8153002a02ac01b8047005500de13d80368057120c23f81d306d208a40064015808e021c195802b002a0124026803e80932284043403f808e021c0158629087a04d400a863105c20cac1ad85010a0a13e4246808d062a0484057808f03b201aa015c047010e0cac024804d008e021c195834d03c214040248505091a13e425c81350056048403d832b007d00ae19580dd1252023405780b50dc210f403280f902ae00ac0b0404984f6120c0e9847f07f2004413080490062048408c404980921faa026c1290099023e07c814f02ae03a420a805d10fe2092046c27b01ba02bc05a80cd0fde10e424080eb02ae083408381e9001900fe06d8195011900ae20a887e802b0d6c31b81cf0c61002e003800b008e075c043832b0416023a005c007008e075c0b6800b03ca00c405e88bd0242226c222808f04fa005401582088017011c1a6816d03ae021c09a8091007e18a421e863104fa0d34043835b06be140428184f9070a0d64005887102820f84057826302fa037201fc35b10c20d7c34086870a0210f427c8871015e037403d808d007e127c02a865100d2058c0ae81a1045606ca048c16d011f120c3f5404788a202fc02381510fd2120c0474047800a075c103813508a201ec05f80b9061a0d3409080e101fa011c051809109e6081c3148165022d024634080910d0d028e2fe81a90ca102461988116808f074c241843908fe080c3bf879505b6011c04880b30fc6084c1d684ef055d01ae31485f70bf9019637081550cbd00fe25c84c3048603c401f814280bf0c8c430400b86b20d1416f827d021e1054212809305ea0bb406e82a30016018427d4037820a143a003c065000e017c33481d5065600dc002811e80bf0194003860d069a2084141869d006201ec279403780ca001c354834b04da00dc33481d506b6078405885030d4212a4296806b07ba097a01ec18706f500de03280070d52183427486a6800f019402f8007069a00dc0ea81e10a1a139c01380590c1e04a42fc40378c0609ac1a6827d06b200f4051808706b60cac0f081450a06095409b84a9097a07940d680ff02ea00dc10480690299028e1038165026e006a003c06500be186c0518005000e0cac45085030a1a05bc27380270c1d028e02f80650c3609b4301861b0696120c30c847f07be0fb4201405f80ca028c02f411f869a228405085028147028c13e811f0292021c0f9824b0482193433581e5031603fc01883d902fa01841b583d70a2505260a882070cde0524335411f83ae047a0a4c3310291047e1a688871042065c25482830496140c0f08087017202fc103815880bf019408f81d5065609ec241847f07f2074c00280111142140c28684a909ce0d9402c809904c209ec459805f01f2196208fc48303ae11fc0e981910cea047c33787f3021906461a68821110e065c14184a90496140c0f08087017202fc0cd815981d204d407e865480cb06440ac8065050a0d34135828f09ca135c0f0808709161884198836283230564142821d050a0d341358823008a0844272835b09ae021c1b187f3066219ea032c21902b210dc02284e509ae120c23f836305020cac04380bf0336114403282db03320c720acc159042a0a140c8801a822f045c3de401b84d6006c14741918656021c0b2c15102c9056610b8215014700140514157922e055c10740a384fa0d641f582a5040a027c1dc8425068a050417682630322028c0c98158842f0d341428215042e088419a833110461a32110c26b0036011210bc151042e021a105c42b041508760ea821786b6085a10cc1d506b60a1410bc32b02890856142826b051e139426b82150f3a001a10ac0bf0906194a108c34d04d60efa105c0ab034900e60ef82870072146201bc27d006d02960f580a51079080e3e188790fed06b6066820280330d440f2850f0416026420a801881db0cb407640d98952036406a833b035900ae01580d284070d6405580a30a72110428a41e7848e079a0fec3e107ca033a088c4c90912059c13f811083f7028c053801c83f30b84193802083cf092c32d416b83ce1374142816a8003000405941f7819e12020dac27f07ce0e4423b419d8836091c122406b869601aa0c7c48104b608da0b7c1e5020a09ec0b740df82ee0072062c0c501bd04a613f812882230674088847682530794476812882e709ec0c5404984f611f423f82fd06d20edc0248011080e063c47a412983ca04a20b7c52d09520872082c0f904f6062c0b981e511da041c08280cf018a12040da80dc825305bc0568445025208c20f1c26904ce1812091c12302c105561218154838f0d6c0e3414f84f62162015c14f00550756002808683a309a40fe41c78692071a007c357001d073e13c80b0837b07142238468835f034c11280ca80a7014c2698320833313441314183817e037a0a8c357042904de14182850c1d00163f9800481070cf40c14005800a114403f808304f602e4090801d020a01dc48b8209033207a41f58150824f0d64093411f8eee))) (q (q (ReplayFast.packedGroup 6 0x4c058891500e6114406d8001005e120c24580e504e61e2c04e80f5094e09640ee8253088e130c0c7400b82020acc039817f03ae004c0588001001a03d413980e50fe6021c21e800b01ba02bc38a80388017040400980b102d201c4137807b00160cec2b684950115003608084e9018a00c4005835101ca122c043807b000201c406082d90116120424c84390099002e03d84f30201001e1cc84a5021d000e082818502e50006001826b023a02f4018807b000222f4240823507da04540e4813105260112000c11d006201ec05e800304d61114003800b03fa003403e808100c6033c093800101c624f402d801d04ba040c08783910245003600182470496003408f809a801b047400180bd006201ec1358007001607f42238087048e003402380b302620d44142828f1042137c05080b6801b0d640f28013025209f407583d9064e0b84030814d0031002e08e803f0106228c02380eb112e0fb412581e50a5614dc04788af0986139c01a810c800f047405e8003000e00fc04180470496079423180ab011e22bc08a8037021a21ec0544007823a111405e800301fe011c000802f08f2002c067804b03560a9412e88af045e04c408a8285008a137426181b102d2091c05b4003823a24040068007023a00342228073002a02c40248031000603240fc80e500f609c4080802b0016012c15280a500e205a4044400b801602f40fe81f502f609841d1801d019601d2003c479000d003608e8015016200c400180c903f2039405e8481046609740f6802b0356003208ec11d002a04741208013022d04c6123801e825b0b8c0d740018002079a092c0010279047e000821e805f0004017404f8002013a08ec0010371046e00088d2823300042664117800218ba086c0010c2d041e00086488203000431a40fd80021c1207dc0010d5d03e600086ca81ef000437240f580021b8a078c0010dfd03ae000864081cf000437340e580021bca06fc0010d7d033600087088193000437b40c580021bf2060c0010ddd02ee00086fa816f000433e40b580021892059c0010dad02c600086d0815b000436f40a98002182a053c0010d090296000868a8147000434c409f80021a5204dc0010cb50256000865c81270004330409180021992047c0010c010236000866281070004325407980021b1a039c0010d6d01b6000870680d70004374406780021c0a032c0010c79017e00086bc80b30004348405180021b72026c48d01d900963e887d30f9e0b0400087d10fa61f3c3be802505e20cda024c00103ce1b441248660808f000431282470c69010600086ef048e1b52007c0010c4a003c325403f800208ea015c483000d004e0008012802b00040a3400f8a361902003c001005e18d2000c007122a0002003c007002a003c0008005800a04fa00ac02b0656228400a802b001e07c43ce8503095200fc000850709360a941ac830d013e024c034841e807f019c318400f801e0004002818d010d003e000800f069a00140438247023a0782007c34d000a021c19581e10a0213e41ad800f06aa074c1a2843905be120c18a80af0ca500f60f580c480570754000402984ce0dca010c27f0921007e00386a48037025401e4017802e1312007c01f0de9002e05b80a48007030c0de400180021fcc00082290006074c241847f07f20a4432940038002002c0078355068a0b9c0c3801b0902000c06e80e901520c1c07a84fb0052067a001c01b0902003c1aa834505ce0acc05e80bb00a2000c03f846b0196069200dc3f907e60b6402580dd019a0692008c9310605000e17e80fb0261000600180010c620044228868700f606a2008c003000218c4043868706b60cac43040018566000c0108001005619bc1428011003500ae003834d048e065a000c45100f60c34003834d0c0e15143098247050a052c0b481c1037e1374039806d0136130c0db81b107da12040e284390c56010408d800080430acc043835b000e0054195889e8007000c003801f8f1612a4281833101060082001c92700050056123811c8007000c043835b0402140c254878b003d000e001800b010e0d6c19182010a06143425484e70f1609ac43080070162009c02c80150cee193c1ac80bd0055000e00580030402140c25480670006080428184a9007e1e2c003403f8006080428684e70a0612a41ad800b03c61e2c30281790c3a02f4058862706b201642fd802b81c604e4440401f8016021c30f805f0cf1002e0f8800b000d0046198802a8017002c04289288017229413e806b0016023406e80b501760334023801109020fec1fa80ad0092083c0f4806480230374066827d06d20bf40268011003e00fc0564011817602d407b807902ee0042026c27d01ca069c024404781ba09f40ed804d085210940648046811b01f404081fb033d01ae0f280bd018203740cf807d03f5002e05f800b00d501d602e80d280d702e40c1406582020322026c133009a0984389404d81be04ca024c75b015a0832023c13b090100fe092882480570cd4346400b814e034a003c00b000e1a7c01f86bb04f218441a680470cda07541ad81e10162140c35984a90a5a216c015888e808f13a435c403f869a1ae401f866d000a0754152815302da078420a86b30a0a071c2468099006e1aac21e845707861ac201fc611069a2214279835b00f6) (ReplayFast.packedGroup 5 0x5400b845c803b0054202401b83f20392008c011002e03f2008c3330021005e1968010802b0f0c008c0c100ca00440928267002e0a3c26f80250566017a008c01100ce016409282670036005402f804509be12a43c5800501e10056092826700ca004c020800d0512137c27084a9091a0fac152878b00c61054078804b10ae0fec04684550029006e008806700b20a0c14280f700be007401840118022005e141828501ee240402f4011833a0492004c013000700244808101021a0a1400880a9001209ac000828909be12a40018017004203aa00bc26b06a21e2c06b80b5013200da001c0010202020c0ce8245090e02d420a8099000500460bf80090202000412684dd09be00c4261807b010a04340eb871503a100260068101022e009c270848d0002002421e80ed00c90036083803f005201ac00980bb00a2099c139806d06b2006c01180a3054a105400b8099001a01a400882fb0689003605d802900d6004c028802301460a9420a806f01de099c13f801b04e601b40068167025e068a011c02d02fe072a00dc02900d600bc009805104e601b405d8001049a137c25e84a904ce11841ee846708da0464038800d01aa06240b3809903fe1d0416982630036008a016c02900d602ec083802f007e0004230801300a2099c10d84df095212f401683dd023201c43ec80d503fe0622016c107007e004c05d800100a200a4035828306b209cc036821b09be12a426e826703be1c543ea84d50222028c038818101aa01bc3d48099082a044c1834029820e00fc0148051120201e408380bb04ce011426f8025014612a43c5802100d9009613380248053004c083402580e2036200ec07d02e2010c13f83eb007a01dc0d188510212070c0af81f6803302ec0058915014900561e2824908b10036141821b0472077c0e084dd06761352004c087000f249c05f80dd037a089c006807b0872001c00980b90242043408b80e901a609ac02e816b023d001e00380bf01ba06f400689270236006403f8135044e110c00e805d025a067c019800902ba00fc1e481d7002a06d200ec0bf004a037200ac359007d001e05f80dd124e001c186801d01a20054012c05701d1007600083cf03b2009200ac927017e03740de807f026a0004096819f002a00cc1e780f28033045c05a819d04e6020c24580ea801f03d413980e4800f114405f802d124e01fc07080b9018e001c09682ad07420e4c2238008800f02fc01680e1017201ec000805501a2025c12e800d0fe6093426f852d000e042c007400981a60024029816101e6013c00ac093012a026c048878b109200a2006c101001a029400580ba801b)) (q (ReplayFast.packedGroup 3 0x3e200ac001049a137c00c84a90f160acc0038011002a039c012813f014d00660068001049a001c04384e1091a005e21e8016802b03ec008c019000200440e68087001a005412684e309c2123c24684050b42005a008c90100060004004801904d6006c21c8447010e00740fc80df050a00ec14480cd09be009404f82a5082a0044116401d84d6007c059828502560c9c14480ad09be1384254848d1156116c0ad80b68037000400c8481001a0fb412684e3091e007200cc0090162000400d80c90186111c0e680e50f160274253825903ba094c261818f003201ca00dc02b001a0024058801b0042002e00580a4802f) (ReplayFast.packedGroup 1 0x1800100220034005802f09060014000800f0002004c0584001805e120c0088009001a000412684e1091a001c0438015002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15439 : (runProg 6 (evenMask 217) (s15439,get4 s15439 0) p15439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h76 h80 h92 h96 h102 h103 h104 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u100 := (R u104 (R u103 (R u102 Z2057 102) 103) 104)
  have u112 := (R u104 (R u103 (R u102 Z2058 102) 103) 104)
  have u120 := (R u104 (R u103 (R u102 Z2059 102) 103) 104)
  have u72 := (R u104 (R u103 (R u102 Z2060 102) 103) 104)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u79 := (R (R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96) u112 112)
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u15 := (R u79 Z724 79)
  have good : Claims4 f s15439 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z7734 u108 108),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1329,(R (R Z2862 u24 24) u64 64),(R (R Z4794 u72 72) u112 112)⟩,⟨(R u79 Z343 79),(R (R Z1552 u78 78) u96 96),(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127),(R Z5443 u96 96)⟩,⟨Z924,(R Z2183 u108 108),Z3758,(R Z5777 u100 100)⟩,⟨Z1102,(R u113 Z2521 113),Z4422,(R (R Z7247 u64 64) u92 92)⟩⟩,⟨⟨(R u1 Z41 1),Z1380,Z2965,(R Z4831 u72 72)⟩,⟨(R Z483 u12 12),(R u113 (R u65 Z1705 65) 113),Z3412,Z5514⟩,⟨Z960,(R (R Z2240 u108 108) u111 111),Z3861,(R Z6795 u92 92)⟩,⟨Z1145,(R u113 Z2558 113),(R Z4496 u112 112),(R Z7377 u108 108)⟩⟩,⟨⟨(R u1 Z91 1),(R u60 Z1420 60),(R u127 Z3038 127),(R (R Z4884 u72 72) u112 112)⟩,⟨(R u76 Z546 76),Z1832,Z3533,(R Z5572 u112 112)⟩,⟨Z998,(R u45 (R Z2312 u13 13) 45),(R (R Z4006 u72 72) u96 96),(R Z6989 u92 92)⟩,⟨Z1180,Z2628,(R Z4547 u96 96),(R Z7576 u24 24)⟩⟩,⟨⟨(R u65 Z221 65),(R u93 Z1493 93),Z3158,(R (R Z5368 u96 96) u112 112)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u45 Z2084 45),Z3616,(R Z5656 u96 96)⟩,⟨(R Z1039 u92 92),(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z4298 u120 120),(R Z7100 u108 108)⟩,⟨(R u29 Z1266 29),(R u102 Z2768 102),Z4666,(R (R Z7653 u24 24) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7749 u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1354 u92 92),(R u113 Z2927 113),(R Z4807 u72 72)⟩,⟨(R (R Z374 u16 16) u24 24),(R (R Z1627 u16 16) u24 24),Z3323,(R Z5458 u96 96)⟩,⟨Z928,Z2187,Z3762,(R Z5845 u112 112)⟩,⟨(R Z1118 u24 24),(R u49 Z2528 49),Z4446,(R Z7320 u24 24)⟩⟩,⟨⟨(R u65 Z62 65),Z1385,Z2990,(R (R Z4838 u72 72) u96 96)⟩,⟨(R u76 Z500 76),(R u102 Z1756 102),Z3452,Z5519⟩,⟨Z971,Z2247,Z3868,(R (R Z6818 u24 24) u92 92)⟩,⟨Z1160,(R u49 Z2587 49),(R (R Z4515 u96 96) u100 100),(R (R Z7501 u24 24) u92 92)⟩⟩,⟨⟨(R u1 Z104 1),(R u60 Z1428 60),(R Z3049 u124 124),(R (R (R Z4894 u72 72) u112 112) u120 120)⟩,⟨(R u79 Z555 79),(R Z1839 u40 40),Z3564,(R Z5579 u112 112)⟩,⟨Z1005,(R u45 Z2330 45),(R Z4026 u72 72),(R Z7002 u108 108)⟩,⟨Z1193,(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z4568 u100 100),(R Z7590 u108 108)⟩⟩,⟨⟨Z247,(R u29 Z1502 29),Z3196,Z5418⟩,⟨(R u113 (R u65 Z872 65) 113),(R u109 Z2121 109),Z3620,(R (R Z5698 u112 112) u120 120)⟩,⟨(R u29 Z1044 29),(R u113 Z2506 113),Z4344,(R Z7109 u24 24)⟩,⟨(R u93 Z1287 93),(R u102 Z2779 102),(R Z4679 u120 120),(R (R Z7671 u24 24) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7776 u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1358,(R u113 Z2939 113),(R (R Z4815 u72 72) u96 96)⟩,⟨(R u1 Z408 1),(R (R (R Z1631 u16 16) u24 24) u64 64),Z3337,(R (R Z5468 u100 100) u112 112)⟩,⟨Z933,Z2210,Z3823,(R Z6187 u24 24)⟩,⟨Z1124,(R u113 Z2550 113),(R Z4451 u112 112),(R (R Z7336 u24 24) u108 108)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1408 u92 92) u95 95),(R Z2995 u124 124),(R (R Z4852 u72 72) u96 96)⟩,⟨(R (R Z533 u12 12) u15 15),(R u103 Z1809 103),Z3458,(R (R Z5532 u96 96) u100 100)⟩,⟨Z985,(R u60 Z2254 60),Z3876,(R Z6841 u108 108)⟩,⟨(R Z1169 u24 24),(R u113 Z2603 113),(R Z4531 u96 96),(R Z7516 u92 92)⟩⟩,⟨⟨(R u65 Z129 65),(R u29 Z1472 29),(R u60 Z3062 60),(R Z5316 u96 96)⟩,⟨(R u80 (R u76 Z602 76) 80),(R u104 (R u102 Z1965 102) 104),Z3574,(R (R Z5603 u96 96) u112 112)⟩,⟨Z1021,(R u45 (R u14 Z2336 14) 45),(R (R Z4035 u72 72) u120 120),(R Z7057 u92 92)⟩,⟨(R Z1199 u95 95),(R (R (R Z2680 u100 100) u120 120) u124 124),Z4650,(R (R (R Z7636 u24 24) u92 92) u108 108)⟩⟩,⟨⟨(R u14 Z261 14),(R u29 (R u14 Z1506 14) 29),(R Z3205 u125 125),Z5425⟩,⟨Z894,Z2151,Z3654,(R Z5732 u96 96)⟩,⟨(R u93 Z1070 93),(R u113 Z2510 113),(R Z4352 u112 112),(R (R Z7127 u64 64) u92 92)⟩,⟨Z1307,(R Z2810 u39 39),(R Z4701 u112 112),(R (R Z7677 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7818 u108 108),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1369,(R u60 Z2958 60),(R (R Z4822 u72 72) u120 120)⟩,⟨Z459,(R u49 (R u1 Z1678 1) 49),Z3394,(R (R Z5499 u112 112) u120 120)⟩,⟨Z944,Z2235,Z3830,(R Z6471 u24 24)⟩,⟨Z1140,(R u113 Z2554 113),Z4486,(R Z7355 u108 108)⟩⟩,⟨⟨Z87,Z1414,Z2999,(R (R Z4861 u72 72) u100 100)⟩,⟨(R u76 Z542 76),Z1822,Z3521,(R (R Z5538 u96 96) u120 120)⟩,⟨Z991,(R u45 Z2297 45),Z3881,(R Z6863 u108 108)⟩,⟨(R Z1173 u24 24),(R u113 Z2614 113),(R (R Z4536 u96 96) u112 112),(R Z7546 u108 108)⟩⟩,⟨⟨Z160,(R u29 Z1477 29),(R (R u60 Z3074 60) u64 64),Z5338⟩,⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R u104 (R u103 Z2013 103) 104),Z3594,(R Z5638 u112 112)⟩,⟨Z1031,(R u109 (R u102 Z2363 102) 109),Z4288,(R Z7095 u24 24)⟩,⟨(R (R (R Z1252 u72 72) u96 96) u120 120),(R u113 Z2720 113),(R Z4654 u112 112),(R (R Z7640 u24 24) u92 92)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R u29 (R u14 Z1510 14) 29),(R u127 Z3242 127),(R Z5432 u96 96)⟩,⟨Z920,Z2161,Z3716,(R Z5741 u96 96)⟩,⟨(R u93 Z1083 93),(R u113 Z2514 113),Z4399,Z7142⟩,⟨Z1317,(R u127 (R u103 Z2830 103) 127),(R Z4785 u72 72),(R (R Z7690 u92 92) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z7735,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1330,(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z4799 u72 72)⟩,⟨(R u103 (R u79 Z344 79) 103),(R u29 Z1554 29),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R Z5444 u100 100)⟩,⟨Z925,(R Z2184 u108 108),Z3759,(R (R Z5781 u100 100) u112 112)⟩,⟨Z1114,Z2522,(R Z4426 u96 96),(R Z7250 u108 108)⟩⟩,⟨⟨(R u1 Z43 1),Z1382,Z2978,(R Z4832 u72 72)⟩,⟨(R u76 Z488 76),Z1712,Z3422,Z5515⟩,⟨Z967,Z2243,Z3862,Z6800⟩,⟨Z1146,Z2575,(R Z4500 u120 120),(R Z7489 u24 24)⟩⟩,⟨⟨(R u1 Z92 1),(R u60 Z1422 60),(R u127 Z3042 127),(R (R Z4889 u72 72) u112 112)⟩,⟨(R u76 Z548 76),Z1833,Z3536,(R Z5573 u120 120)⟩,⟨Z999,(R u109 Z2314 109),(R (R Z4011 u72 72) u100 100),(R (R Z6991 u64 64) u92 92)⟩,⟨Z1184,(R u60 Z2645 60),(R Z4563 u100 100),(R (R Z7577 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R Z3181 u64 64),(R (R Z5377 u100 100) u112 112)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u109 Z2110 109),Z3617,(R (R Z5658 u96 96) u112 112)⟩,⟨(R Z1040 u92 92),(R (R (R Z2460 u16 16) u40 40) u64 64),Z4306,Z7101⟩,⟨(R u29 Z1267 29),(R u102 Z2770 102),(R Z4674 u112 112),(R (R Z7659 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7750 u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1355 u92 92),(R u113 Z2928 113),(R (R Z4808 u72 72) u112 112)⟩,⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R (R Z1628 u24 24) u64 64),Z3325,(R (R Z5459 u96 96) u112 112)⟩,⟨Z930,(R Z2188 u108 108),Z3763,(R Z5855 u112 112)⟩,⟨(R Z1119 u24 24),(R u49 Z2529 49),Z4447,Z7323⟩⟩,⟨⟨(R u65 Z64 65),Z1401,Z2991,(R Z4842 u72 72)⟩,⟨(R u76 Z501 76),(R u102 Z1757 102),Z3454,(R Z5521 u96 96)⟩,⟨Z979,(R u60 Z2248 60),Z3873,(R Z6825 u24 24)⟩,⟨Z1161,(R u49 Z2590 49),(R Z4526 u96 96),(R (R Z7505 u24 24) u108 108)⟩⟩,⟨⟨(R u65 Z117 65),(R u60 Z1431 60),(R u60 Z3056 60),(R (R Z4896 u72 72) u112 112)⟩,⟨(R u79 Z557 79),(R u104 (R u102 Z1961 102) 104),Z3566,(R Z5593 u112 112)⟩,⟨Z1009,(R u45 Z2332 45),(R (R Z4030 u72 72) u112 112),(R Z7016 u108 108)⟩,⟨(R Z1195 u95 95),(R (R Z2676 u120 120) u124 124),(R (R Z4571 u100 100) u112 112),(R Z7598 u108 108)⟩⟩,⟨⟨(R u14 Z249 14),(R u29 (R u14 Z1503 14) 29),Z3197,Z5419⟩,⟨(R u113 (R u65 Z875 65) 113),(R u109 Z2122 109),Z3633,(R Z5700 u112 112)⟩,⟨(R u29 Z1056 29),(R u113 Z2507 113),Z4347,(R (R Z7111 u24 24) u108 108)⟩,⟨(R u93 Z1292 93),(R u102 Z2780 102),Z4686,(R (R (R Z7672 u24 24) u64 64) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7784,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1359 u92 92),(R Z2942 u125 125),(R Z4819 u72 72)⟩,⟨(R u65 Z447 65),(R (R (R Z1632 u16 16) u24 24) u64 64),Z3339,Z5488⟩,⟨Z934,Z2211,Z3825,(R Z6251 u92 92)⟩,⟨Z1127,(R u113 Z2551 113),(R Z4452 u112 112),(R Z7341 u24 24)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1409 u92 92) u95 95),(R Z2996 u124 124),(R (R Z4853 u72 72) u96 96)⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1815 u100 100),Z3488,(R Z5535 u96 96)⟩,⟨Z986,(R u60 Z2256 60),Z3877,Z6842⟩,⟨(R Z1170 u24 24),(R u113 Z2604 113),(R (R Z4533 u96 96) u112 112),(R (R Z7521 u64 64) u92 92)⟩⟩,⟨⟨(R u65 Z130 65),(R u29 Z1473 29),(R u60 Z3066 60),(R Z5322 u112 112)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u102 Z1969 102),Z3575,(R Z5606 u96 96)⟩,⟨Z1022,(R u45 (R u14 Z2339 14) 45),Z4254,Z7059⟩,⟨(R Z1200 u95 95),(R u49 Z2682 49),Z4651,(R (R Z7637 u24 24) u92 92)⟩⟩,⟨⟨(R u14 Z264 14),(R u29 Z1507 29),(R Z3207 u125 125),(R Z5426 u112 112)⟩,⟨Z904,Z2152,Z3708,(R (R Z5733 u96 96) u112 112)⟩,⟨(R u93 Z1076 93),(R u113 Z2511 113),(R Z4355 u120 120),(R Z7130 u108 108)⟩,⟨Z1309,(R u127 (R u103 Z2827 103) 127),(R Z4702 u112 112),(R (R Z7681 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7819 u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1370,(R u60 Z2959 60),(R Z4824 u72 72)⟩,⟨(R u14 Z465 14),(R u49 (R u1 Z1679 1) 49),Z3395,(R Z5501 u112 112)⟩,⟨Z953,(R (R Z2236 u108 108) u111 111),Z3854,(R Z6487 u24 24)⟩,⟨Z1142,(R u113 Z2555 113),Z4487,(R Z7363 u108 108)⟩⟩,⟨⟨Z88,Z1415,(R u60 Z3003 60),(R (R Z4862 u72 72) u100 100)⟩,⟨(R u79 (R u76 Z543 76) 79),Z1826,Z3527,(R Z5540 u96 96)⟩,⟨Z992,(R u45 Z2300 45),(R Z3986 u72 72),(R (R Z6971 u24 24) u92 92)⟩,⟨Z1175,(R u113 Z2615 113),(R (R Z4539 u96 96) u120 120),(R (R Z7567 u24 24) u92 92)⟩⟩,⟨⟨(R u76 Z175 76),(R u29 (R Z1483 u13 13) 29),(R (R u60 Z3075 60) u64 64),(R Z5347 u112 112)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u103 Z2022 103),Z3613,(R Z5639 u120 120)⟩,⟨Z1034,(R u45 Z2383 45),(R Z4293 u112 112),(R Z7096 u92 92)⟩,⟨(R (R (R Z1253 u72 72) u96 96) u120 120),(R (R Z2731 u101 101) u125 125),(R Z4655 u112 112),(R (R Z7641 u24 24) u92 92)⟩⟩,⟨⟨Z300,(R u93 Z1531 93),(R u127 (R (R Z3259 u95 95) u125 125) 127),Z5436⟩,⟨Z921,Z2170,Z3726,(R (R (R Z5743 u96 96) u112 112) u120 120)⟩,⟨(R u93 Z1088 93),(R u113 Z2515 113),(R Z4403 u112 112),Z7143⟩,⟨Z1321,(R u127 Z2831 127),(R Z4786 u72 72),(R Z7694 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z7738,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1342,(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z4800 u72 72)⟩,⟨(R u103 (R u79 Z346 79) 103),(R u29 Z1555 29),Z3317,(R Z5449 u112 112)⟩,⟨Z926,(R Z2185 u108 108),Z3760,(R Z5838 u112 112)⟩,⟨(R Z1116 u24 24),(R u49 Z2525 49),Z4442,(R Z7258 u108 108)⟩⟩,⟨⟨(R u1 Z44 1),Z1383,Z2979,(R (R Z4833 u72 72) u112 112)⟩,⟨(R u76 Z489 76),Z1736,Z3427,(R Z5516 u112 112)⟩,⟨Z969,Z2244,Z3864,(R Z6807 u92 92)⟩,⟨Z1147,(R u49 Z2578 49),Z4507,(R Z7490 u92 92)⟩⟩,⟨⟨(R u1 Z101 1),Z1424,(R u127 Z3043 127),(R (R Z4890 u72 72) u120 120)⟩,⟨(R u79 Z550 79),Z1834,Z3538,Z5575⟩,⟨Z1003,(R (R (R u109 (R (R Z2328 u77 77) u101 101) 109) u111 111) u125 125),(R Z4021 u72 72),Z6992⟩,⟨Z1186,(R u60 Z2646 60),(R Z4564 u100 100),(R Z7582 u92 92)⟩⟩,⟨⟨(R u65 Z232 65),Z1500,(R Z3182 u64 64),(R Z5398 u112 112)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u109 Z2115 109),Z3618,(R (R Z5667 u100 100) u112 112)⟩,⟨(R Z1041 u92 92),(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z4326 u96 96),Z7105⟩,⟨(R u93 Z1281 93),(R u102 Z2777 102),(R Z4675 u112 112),(R (R Z7667 u24 24) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7752 u108 108),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1356 u92 92),(R u113 Z2933 113),(R Z4813 u72 72)⟩,⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z1629 u16 16) u64 64),Z3333,(R Z5466 u100 100)⟩,⟨Z931,Z2189,Z3764,(R (R Z5864 u112 112) u120 120)⟩,⟨(R Z1121 u24 24),(R u49 Z2532 49),(R Z4449 u112 112),(R (R Z7332 u24 24) u92 92)⟩⟩,⟨⟨(R u65 Z65 65),Z1406,(R Z2993 u124 124),(R Z4843 u72 72)⟩,⟨(R Z510 u78 78),(R Z1762 u100 100),Z3455,Z5526⟩,⟨Z983,(R u60 Z2250 60),Z3874,(R Z6833 u92 92)⟩,⟨Z1164,(R u49 Z2591 49),(R Z4527 u96 96),(R Z7506 u24 24)⟩⟩,⟨⟨(R u65 Z126 65),(R u29 Z1468 29),(R u60 Z3060 60),Z5313⟩,⟨(R u80 (R u76 Z592 76) 80),(R u104 (R u102 Z1962 102) 104),Z3570,(R Z5601 u96 96)⟩,⟨Z1016,(R u45 (R u14 Z2333 14) 45),(R (R Z4031 u72 72) u112 112),Z7055⟩,⟨(R Z1196 u95 95),(R (R Z2677 u100 100) u120 120),(R (R Z4572 u100 100) u112 112),(R Z7612 u108 108)⟩⟩,⟨⟨(R u14 Z255 14),(R u29 Z1504 29),Z3199,(R Z5420 u96 96)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2133,Z3642,(R (R Z5711 u96 96) u100 100)⟩,⟨(R u29 Z1057 29),(R u113 Z2508 113),(R Z4350 u112 112),(R Z7116 u24 24)⟩,⟨(R u93 Z1293 93),Z2787,Z4687,(R Z7674 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7788,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1360,Z2946,(R Z4820 u72 72)⟩,⟨(R u65 Z452 65),(R u49 (R u1 Z1669 1) 49),Z3392,(R Z5489 u112 112)⟩,⟨Z936,Z2212,Z3827,(R (R Z6451 u24 24) u92 92)⟩,⟨Z1134,(R u113 Z2552 113),Z4462,(R (R Z7342 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1411 u92 92) u95 95),Z2997,(R (R (R Z4854 u72 72) u96 96) u112 112)⟩,⟨(R u79 (R u76 Z539 76) 79),Z1820,Z3498,(R Z5536 u96 96)⟩,⟨Z988,(R u60 Z2259 60),Z3878,(R Z6849 u108 108)⟩,⟨(R Z1171 u24 24),(R u113 Z2605 113),(R (R Z4534 u96 96) u112 112),(R Z7524 u108 108)⟩⟩,⟨⟨Z141,(R u29 Z1474 29),(R u60 Z3072 60),Z5328⟩,⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R u102 (R Z1975 u101 101) 102),Z3589,(R (R Z5612 u100 100) u112 112)⟩,⟨Z1025,(R u109 (R u102 Z2360 102) 109),Z4266,(R Z7061 u108 108)⟩,⟨Z1228,(R u49 Z2688 49),Z4652,(R (R Z7638 u24 24) u92 92)⟩⟩,⟨⟨(R u102 Z283 102),(R u29 (R u14 Z1508 14) 29),(R Z3208 u125 125),Z5429⟩,⟨Z906,Z2157,Z3710,(R Z5736 u96 96)⟩,⟨(R u93 Z1077 93),(R u113 Z2512 113),(R Z4383 u100 100),(R Z7138 u108 108)⟩,⟨Z1310,(R u127 Z2828 127),(R Z4703 u112 112),(R (R Z7686 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z7821 u108 108),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1374,(R u60 Z2962 60),(R Z4826 u72 72)⟩,⟨(R u14 Z476 14),(R u113 (R u65 Z1695 65) 113),Z3397,Z5509⟩,⟨Z954,(R (R Z2237 u108 108) u111 111),Z3859,(R (R Z6531 u64 64) u92 92)⟩,⟨Z1143,(R u113 Z2556 113),Z4491,Z7364⟩⟩,⟨⟨(R u1 Z89 1),(R u60 Z1417 60),(R u60 Z3009 60),(R (R (R Z4863 u72 72) u100 100) u112 112)⟩,⟨(R u79 (R u76 Z544 76) 79),Z1827,Z3528,(R (R Z5546 u100 100) u112 112)⟩,⟨Z993,(R u45 Z2302 45),(R Z3998 u72 72),(R (R Z6975 u24 24) u108 108)⟩,⟨Z1177,(R u113 Z2616 113),(R (R Z4540 u96 96) u120 120),(R (R Z7571 u24 24) u108 108)⟩⟩,⟨⟨(R u76 Z181 76),(R u93 Z1485 93),(R (R u60 Z3077 60) u64 64),(R Z5358 u112 112)⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R (R u103 (R Z2029 u101 101) 103) u111 111),Z3614,(R (R Z5643 u112 112) u120 120)⟩,⟨(R Z1036 u92 92),(R (R Z2457 u16 16) u40 40),(R Z4294 u112 112),Z7097⟩,⟨Z1254,Z2734,(R Z4656 u112 112),(R (R (R Z7642 u24 24) u64 64) u92 92)⟩⟩,⟨⟨(R u79 Z340 79),(R u93 Z1533 93),(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127),(R Z5438 u112 112)⟩,⟨Z922,Z2179,Z3735,(R (R Z5745 u96 96) u112 112)⟩,⟨Z1091,(R u113 Z2518 113),(R Z4404 u112 112),(R (R Z7227 u24 24) u92 92)⟩,⟨Z1323,(R u127 (R u103 Z2833 103) 127),(R (R Z4788 u72 72) u96 96),(R (R Z7698 u92 92) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7748 u108 108),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1343,(R u113 Z2921 113),(R Z4806 u72 72)⟩,⟨Z354,(R u29 Z1564 29),Z3321,(R Z5457 u96 96)⟩,⟨Z927,(R Z2186 u108 108),Z3761,(R (R Z5843 u112 112) u120 120)⟩,⟨(R Z1117 u24 24),(R u49 Z2526 49),Z4444,(R Z7275 u108 108)⟩⟩,⟨⟨(R u1 Z45 1),Z1384,Z2989,(R Z4836 u72 72)⟩,⟨(R u76 Z499 76),(R u102 Z1755 102),Z3451,(R Z5517 u120 120)⟩,⟨Z970,(R u60 Z2245 60),Z3866,Z6812⟩,⟨Z1148,(R u49 Z2579 49),(R (R Z4514 u96 96) u100 100),Z7495⟩⟩,⟨⟨(R u1 Z102 1),(R u60 Z1426 60),(R u127 Z3044 127),(R Z4892 u72 72)⟩,⟨(R u79 Z551 79),Z1838,Z3540,(R (R Z5577 u112 112) u120 120)⟩,⟨Z1004,Z2329,(R Z4024 u72 72),(R Z6994 u108 108)⟩,⟨Z1190,Z2647,(R Z4567 u100 100),(R (R Z7587 u64 64) u92 92)⟩⟩,⟨⟨(R (R Z244 u77 77) u101 101),(R u29 Z1501 29),Z3195,(R Z5410 u112 112)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u109 Z2116 109),Z3619,(R Z5688 u112 112)⟩,⟨Z1042,(R u49 Z2505 49),(R Z4331 u100 100),(R (R Z7107 u24 24) u92 92)⟩,⟨(R u93 Z1286 93),Z2778,(R Z4676 u112 112),(R (R Z7668 u24 24) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7753 u64 64) u108 108),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1357 u92 92),(R u113 Z2934 113),(R Z4814 u72 72)⟩,⟨Z406,(R (R (R Z1630 u16 16) u24 24) u64 64),Z3335,(R Z5467 u100 100)⟩,⟨Z932,Z2209,Z3773,(R Z6055 u24 24)⟩,⟨Z1122,(R u113 Z2549 113),(R Z4450 u112 112),(R Z7334 u24 24)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1407 u92 92) u95 95),(R Z2994 u124 124),(R (R Z4844 u72 72) u112 112)⟩,⟨Z512,(R Z1791 u39 39),Z3456,(R Z5527 u112 112)⟩,⟨Z984,Z2253,Z3875,Z6839⟩,⟨Z1167,(R u113 Z2602 113),(R Z4530 u96 96),(R (R Z7511 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z128 65),(R u29 Z1470 29),(R u60 Z3061 60),Z5314⟩,⟨(R u80 (R u76 Z596 76) 80),(R u104 (R u102 Z1964 102) 104),Z3572,(R Z5602 u96 96)⟩,⟨Z1018,(R u45 Z2335 45),(R (R Z4032 u72 72) u112 112),(R Z7056 u24 24)⟩,⟨(R Z1198 u95 95),(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z4584 u100 100),(R (R Z7633 u24 24) u92 92)⟩⟩,⟨⟨(R u14 Z258 14),(R u29 Z1505 29),Z3202,Z5424⟩,⟨Z883,Z2136,Z3647,(R (R (R Z5712 u96 96) u100 100) u112 112)⟩,⟨Z1065,(R u113 Z2509 113),(R Z4351 u112 112),(R Z7119 u92 92)⟩,⟨Z1304,Z2791,(R (R Z4695 u112 112) u120 120),(R Z7676 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7791,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1368,Z2953,(R (R Z4821 u72 72) u112 112)⟩,⟨(R Z455 u77 77),(R u49 (R u1 Z1675 1) 49),Z3393,(R Z5494 u112 112)⟩,⟨Z941,Z2230,Z3829,(R (R Z6467 u24 24) u108 108)⟩,⟨Z1135,(R u113 Z2553 113),Z4463,(R Z7344 u92 92)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1412 u95 95),(R Z2998 u124 124),(R (R Z4857 u72 72) u96 96)⟩,⟨(R u76 Z541 76),Z1821,Z3506,(R (R Z5537 u96 96) u112 112)⟩,⟨Z989,(R Z2264 u12 12),Z3879,Z6850⟩,⟨(R Z1172 u24 24),(R u113 Z2612 113),(R (R Z4535 u96 96) u112 112),(R Z7532 u108 108)⟩⟩,⟨⟨Z148,(R u29 Z1476 29),(R (R u60 Z3073 60) u64 64),(R Z5335 u112 112)⟩,⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R u104 (R u103 Z2010 103) 104),Z3591,(R Z5633 u112 112)⟩,⟨Z1027,(R u109 Z2361 109),(R Z4270 u96 96),Z7062⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),(R u113 Z2714 113),(R Z4653 u112 112),(R (R Z7639 u24 24) u92 92)⟩⟩,⟨⟨(R u102 Z292 102),(R u29 Z1509 29),(R Z3209 u125 125),Z5431⟩,⟨Z907,Z2159,Z3715,(R (R Z5738 u96 96) u112 112)⟩,⟨(R u93 Z1082 93),(R u113 Z2513 113),Z4395,Z7139⟩,⟨Z1315,(R u103 Z2829 103),(R Z4704 u112 112),(R (R Z7687 u24 24) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z1375,Z2964,(R (R Z4827 u72 72) u96 96)⟩,⟨(R u14 Z478 14),(R u113 (R u65 Z1701 65) 113),Z3399,(R Z5510 u96 96)⟩,⟨Z959,(R (R Z2238 u108 108) u111 111),Z3860,Z6793⟩,⟨Z1144,(R u113 Z2557 113),(R Z4495 u112 112),Z7368⟩⟩,⟨⟨(R u1 Z90 1),Z1418,(R u127 Z3037 127),(R Z4883 u72 72)⟩,⟨(R u79 (R u76 Z545 76) 79),Z1828,Z3531,(R Z5567 u112 112)⟩,⟨Z997,(R u45 Z2304 45),(R Z4002 u72 72),(R (R Z6981 u24 24) u64 64)⟩,⟨Z1178,(R u113 Z2617 113),(R Z4546 u96 96),(R Z7572 u24 24)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R u93 Z1486 93),(R u45 (R u29 Z3115 29) 45),(R Z5366 u96 96)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2083,Z3615,(R Z5645 u112 112)⟩,⟨(R Z1037 u92 92),(R (R Z2458 u16 16) u64 64),(R Z4295 u112 112),Z7098⟩,⟨(R u29 Z1255 29),Z2749,(R Z4660 u120 120),(R (R Z7645 u24 24) u108 108)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R u93 Z1535 93),(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127),Z5441⟩,⟨Z923,Z2182,Z3756,(R (R Z5769 u100 100) u112 112)⟩,⟨Z1095,(R u113 Z2519 113),(R Z4407 u120 120),(R (R Z7237 u24 24) u64 64)⟩,⟨Z1327,Z2841,(R Z4793 u72 72),(R (R Z7712 u92 92) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15439 ok15439)
