import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s32885 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408169) (lf 118759604551736) (lf 57349)) (node (lf 127005875314855) (lf 1144021519950659638) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736550504451858498) (lf 7379562415175108132908) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547845) (lf 8707502788712033533960) (lf 16443547845) (lf 16443547845))) (node (node (lf 110510650499207) (lf 3440993) (lf 140749837041720) (lf 110510650499207)) (node (lf 96218744414351) (lf 6641530507245635469328) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162573) (lf 9298077846437966217268) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 1044909887320621064) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1187857) (lf 878307490117713936) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 9298023783451228373008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832672917) (lf 9298167931624653324364) (lf 14832672917) (lf 14832672917)) (node (lf 2007157) (lf 1107963581578215438) (lf 2007157) (lf 2007157))) (node (node (lf 237595) (lf 1144006675268616232) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 7896107269240841109532) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 1130537658029604902) (lf 6510321693) (lf 6510321693)) (node (lf 114852565098911132447113276) (lf 7305793441184017317910) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597587) (lf 3473719) (lf 127556637229126) (lf 1597587)) (node (lf 57728185999369) (lf 1144019869408149568) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166964805) (lf 9371954890327439704108) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 8559964864919107715080) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3375473) (lf 1062957271447371844) (lf 11476787339)) (node (lf 16308920467) (lf 7895963147455695224848) (lf 16308920467) (lf 16308920467)) (node (lf 990904631520952460) (lf 7896107283534492270646) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298226494919463764140) (lf 78074720927756) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731932296) (lf 1143993478645571600) (lf 9731932296) (lf 9731932296)) (node (lf 466999) (lf 8855446040869469945872) (lf 466999) (lf 466999)) (node (lf 103367511432038939215052822) (lf 1130504670667014152) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800679) (lf 108861583835156) (lf 8523800679) (lf 8523800679))) (node (node (lf 1228942) (lf 1080958476085649452) (lf 1228942) (lf 1228942)) (node (lf 8523358271) (lf 9371954881531346681884) (lf 8523358271) (lf 8523358271)) (node (lf 8523604055) (lf 1130511270958104632) (lf 8523604055) (lf 8523604055)) (node (lf 141304358887615) (lf 7969741127546529169444) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11074117765) (lf 3227973) (lf 17181638744) (lf 11074117765)) (node (lf 1044936279962468488) (lf 1008918473160097827) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933703852041) (lf 8265006131814288850990) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789404841) (lf 8707610875103090622472) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 95117487743109) (lf 3219847) (lf 1107994367903793222) (lf 95117487743109)) (node (lf 103916265447589) (lf 6641611572038928285712) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192781) (lf 7896107289032050409536) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943791) (lf 134149814779916) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147925125) (lf 900827138327379996) (lf 12147925125) (lf 12147925125)) (node (lf 101717040857256) (lf 7379472334386467536924) (lf 101717040857256) (lf 101717040857256)) (node (lf 6510288983) (lf 1130537656284774412) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280365750) (lf 7305793440084505690132) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 417827) (lf 1144009971319988270) (lf 417827) (lf 417827)) (node (lf 141300197744825) (lf 8265006128515753967656) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990885) (lf 1130533261996294212) (lf 1990885) (lf 1990885)) (node (lf 141303419248833) (lf 17181212708) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 9597689991) (lf 3178833) (lf 7969876246530466807864) (lf 9597689991)) (node (lf 130303739125925) (lf 1080987066810892384) (lf 130303739125925) (lf 130303739125925)) (node (lf 972888033719779464) (lf 7379517383576880857140) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943819) (lf 8707691939896383438856) (lf 16040943819) (lf 16040943819))) (node (node (lf 1215980696489771014) (lf 734172510832263184) (lf 1099008059235991632) (lf 1215980696489771014)) (node (lf 65424633258023) (lf 8855247882485865283600) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728659) (lf 9371954901322555981888) (lf 1728659) (lf 1728659)) (node (lf 141303419363565) (lf 7969732108252646506510) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 188425) (lf 1144021518205829148) (lf 188425) (lf 188425)) (node (lf 2056381) (lf 8855247889082935050268) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 1130504671606538262) (lf 761931) (lf 761931)) (node (lf 1693418338862825528) (lf 1153055654958497812) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 125906229502117) (lf 1135006073083625524) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 7527055302971760164908) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1130538760896692312) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 134151559610406) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3506477) (lf 134152767569976) (lf 1138821)) (node (lf 8486322021408760414342) (lf 918839882200670272) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736550504384708614) (lf 9371810775139363586092) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449944167) (lf 7231790284410349322248) (lf 7449944167) (lf 7449944167))) (node (node (lf 110512261111941) (lf 3162467) (lf 1153051259327840312) (lf 110512261111941)) (node (lf 1071961176664260774) (lf 7526974222785304559632) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827885064449117683724) (lf 8855446060660679245876) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057823917) (lf 1107960283043332104) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44531361898505) (lf 918841536031588368) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651826838) (lf 8855337954478412857360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269854691476) (lf 8855446079352376918102) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 13724936101522781798452) (lf 9003056021156922195982) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1946329101) (lf 819749701120606252) (lf 1946329101) (lf 1946329101)) (node (lf 12953559213) (lf 9371846795140289593372) (lf 12953559213) (lf 12953559213)) (node (lf 1843421) (lf 12349038648) (lf 1843421) (lf 1843421)) (node (lf 9445872513900345131228) (lf 8707745990788493377558) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 17181491270) (lf 2483101701)) (node (lf 128104447402149) (lf 918844288233209928) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874311) (lf 7379508373079091216430) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 6125057697579801018376) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957921293) (lf 3506545) (lf 140750642348100) (lf 24740957921293)) (node (lf 31339638464533) (lf 9371702673355143708688) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040681671) (lf 8855355989767643299894) (lf 16040681671) (lf 16040681671)) (node (lf 62129856897071) (lf 7231799293808627335180) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12013723795) (lf 878296495806578716) (lf 12013723795) (lf 12013723795)) (node (lf 3825639465) (lf 9372026932528314974224) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415303) (lf 1130522262853320712) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798647) (lf 134150351650836) (lf 7986798647) (lf 7986798647))) (node (node (lf 237585) (lf 1144008871808360492) (lf 237585) (lf 237585)) (node (lf 12953575607) (lf 6715425583125804515368) (lf 12953575607) (lf 12953575607)) (node (lf 12986944728738600517712) (lf 1130531062167699512) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1153061709118619838) (lf 9076545771971115532324) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 135255500439656) (lf 13221798021)) (node (lf 7181033515) (lf 1080976068271767619) (lf 7181033515) (lf 7181033515)) (node (lf 99135754491495030974873608) (lf 8265042160611307880494) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 128108474212521) (lf 9127460872) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112711552868493) (lf 3441021) (lf 1153040265150922822) (lf 112711552868493)) (node (lf 134702859460757) (lf 7527055287578597376016) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750363153) (lf 9371846814931498893376) (lf 53331750363153) (lf 53331750363153)) (node (lf 9372026984762366017710) (lf 828739302619283468) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12282159251) (lf 963856087936163868) (lf 12282159251) (lf 12282159251)) (node (lf 499763) (lf 8855211860285916020764) (lf 499763) (lf 499763)) (node (lf 729175) (lf 1130493676355878932) (lf 729175) (lf 729175)) (node (lf 9372058511608756486326) (lf 891794095449096212) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1466531) (lf 864790088998453300) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 7527172394363048755240) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 1130522267014070342) (lf 1990887) (lf 1990887)) (node (lf 9482770506746634698944) (lf 8781478931584518651940) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 10134610055) (lf 3359063) (lf 1153029269094957112) (lf 10134610055)) (node (lf 130304812884109) (lf 1135030264486920288) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044953874296242312) (lf 7527136372163099492404) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68727060930667) (lf 882780299124572168) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731956875) (lf 774708755769425936) (lf 8707908156658962727000) (lf 9731956875)) (node (lf 93696104730989123407855654) (lf 7379517363785671557136) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564352197) (lf 8855355999663247949896) (lf 14564352197) (lf 14564352197)) (node (lf 132507124990184) (lf 9530114062) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5972877321) (lf 819747502097350696) (lf 5972877321) (lf 5972877321)) (node (lf 1466539) (lf 7527091322972686172188) (lf 1466539) (lf 1466539)) (node (lf 778267) (lf 1130538756467507222) (lf 778267) (lf 778267)) (node (lf 1024123) (lf 7969732112650693017622) (lf 1024123) (lf 1024123))) (node (node (lf 8412490009117514285188) (lf 864791188510081078) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940559313576148996) (lf 7084360466799689891884) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693637) (lf 1130538761970434152) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 8707691956389057855526) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3440943) (lf 13153992772) (lf 1138823)) (node (lf 22542605918217) (lf 1008911880586788928) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 9371846803936382615596) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986864231) (lf 8559955857719852957704) (lf 7986864231) (lf 7986864231))) (node (node (lf 7379454313395251101828) (lf 3211625) (lf 891820483728162884) (lf 7379454313395251101828)) (node (lf 1466419) (lf 9297861653864642740240) (lf 1466419) (lf 1466419)) (node (lf 130305886871749) (lf 9372026952319524274228) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 8707908112678497615880) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5435957261) (lf 1008913528579162128) (lf 5435957261) (lf 5435957261)) (node (lf 31339772813353) (lf 8265060158517142978576) (lf 31339772813353) (lf 31339772813353)) (node (lf 1761367) (lf 9298240000213807661152) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 1153003977911222292) (lf 16980549861) (lf 16980549861))) (node (node (lf 121508719730829) (lf 900814488306475052) (lf 121508719730829) (lf 121508719730829)) (node (lf 12685058205) (lf 9298077833243826683932) (lf 12685058205) (lf 12685058205)) (node (lf 1810637) (lf 2056272) (lf 1810637) (lf 1810637)) (node (lf 9335178535360133824700) (lf 8560181045397803286550) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 15972810832) (lf 2483200005)) (node (lf 101716168319113) (lf 1008916274136809539) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259986953) (lf 7084369475098456277038) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 8560027915313891016712) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 8707908145663846449220) (lf 81000833945388945089052676)) (node (lf 93089501971846011145191444) (lf 7084324422609508073488) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15973564614) (lf 8855401025763917086774) (lf 15973564614) (lf 15973564614)) (node (lf 16175194347) (lf 6789149493632830849036) (lf 16175194347) (lf 16175194347))) (node (node (lf 3557007381) (lf 810737553593761820) (lf 3557007381) (lf 3557007381)) (node (lf 532537) (lf 7527028272577902870556) (lf 532537) (lf 532537)) (node (lf 118211661586583) (lf 1130537656016338952) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310421719) (lf 828743700665794580) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 6509797393) (lf 864786796906020910) (lf 6509797393) (lf 6509797393)) (node (lf 12819292335) (lf 8264952085320225423400) (lf 12819292335) (lf 12819292335)) (node (lf 140752589652184) (lf 1130538758749208632) (lf 140752589652184) (lf 140752589652184)) (node (lf 141304359002337) (lf 108862657576996) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2617319431) (lf 3424585) (lf 135255768875116) (lf 2617319431)) (node (lf 11745452171) (lf 1135019269370642508) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 8265060175009817395246) (lf 128107668906183) (lf 128107668906183)) (node (lf 1049465172316979368) (lf 134149546344456) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552966797) (lf 3359103) (lf 1062968266563715152) (lf 112711552966797)) (node (lf 9002857885867424759956) (lf 9297942718657935556624) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12396644407632368042000) (lf 9298077853035035983936) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129856913489) (lf 1062926485121794060) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14429642887) (lf 1008913529384468508) (lf 14429642887) (lf 14429642887)) (node (lf 516139) (lf 7379481341585722294300) (lf 516139) (lf 516139)) (node (lf 729161) (lf 1130512368053829652) (lf 729161) (lf 729161)) (node (lf 7986815065) (lf 1044916484390387732) (lf 7986815065) (lf 7986815065))) (node (node (lf 88255274414891845003001860) (lf 918841538447507508) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 8265060171711282511912) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 138003205521488) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 8560262117887677497380) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 9076689898154307928120) (lf 13355901063)) (node (lf 1062952877763674252) (lf 1135039058432458864) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772262603) (lf 9298023803242437673012) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930605) (lf 9076680864566774104072) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1187983) (lf 783705504496336912) (lf 9003074085033454960744) (lf 1187983)) (node (lf 101717107957927) (lf 8855256889685120040976) (lf 101717107957927) (lf 101717107957927)) (node (lf 14161584277) (lf 9298167929425630068808) (lf 14161584277) (lf 14161584277)) (node (lf 7986913395) (lf 135249460641806) (lf 7986913395) (lf 7986913395))) (node (node (lf 729109) (lf 918826688060915747) (lf 729109) (lf 729109)) (node (lf 1548349) (lf 9371765730346996776988) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 16845684774) (lf 2056413) (lf 2056413)) (node (lf 2089211) (lf 101165136543766) (lf 2089211) (lf 2089211))) (node (node (lf 30239724216359) (lf 963877534855512118) (lf 30239724216359) (lf 30239724216359)) (node (lf 15369576645) (lf 8855247897879028072492) (lf 15369576645) (lf 15369576645)) (node (lf 6778560549) (lf 140754334613612) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 1062940778772955174) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204363) (lf 3424565) (lf 135253084520516) (lf 1204363)) (node (lf 57727112241161) (lf 1080969471201927232) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503777927) (lf 9371864818334892130348) (lf 15503777927) (lf 15503777927)) (node (lf 7986798631) (lf 6124994647185017716744) (lf 7986798631) (lf 7986798631))) (node (node (lf 1006739467) (lf 3359083) (lf 9002902928456405270596) (lf 1006739467)) (node (lf 12148170899) (lf 6715371526736136437776) (lf 12148170899) (lf 12148170899)) (node (lf 121509793800333) (lf 8265006136212335362102) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167116) (lf 9003074032256896827400) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 79724123619464) (lf 1134996725959720976) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543159) (lf 8265105194513416765456) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151174) (lf 1130484879457419272) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513980596) (lf 8707601874500905631764) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 120958896808076) (lf 1008900885470511148) (lf 120958896808076) (lf 120958896808076)) (node (lf 16980091037) (lf 9298122869240100470812) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 16846274670) (lf 14832738461) (lf 14832738461)) (node (lf 14093884496544902398014) (lf 1107967979624726550) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 127557845188696) (lf 10000343173)) (node (lf 828755251310133384) (lf 1144024267454660680) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745221) (lf 9371765740242601426990) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161833) (lf 7305658325498614562824) (lf 7584161833) (lf 7584161833))) (node (node (lf 95118293049483) (lf 3449251) (lf 1044943972181082182) (lf 95118293049483)) (node (lf 101716973740197) (lf 8264916043329066860560) (lf 101716973740197) (lf 101716973740197)) (node (lf 130855441318030) (lf 9371954895824997842998) (lf 130855441318030) (lf 130855441318030)) (node (lf 17114734831) (lf 118756651761676) (lf 17114734831) (lf 17114734831))) (node (node (lf 12147925139) (lf 864776894858919964) (lf 12147925139) (lf 12147925139)) (node (lf 106115288719529) (lf 6420241642551826022428) (lf 106115288719529) (lf 106115288719529)) (node (lf 972895731106496662) (lf 1130494775330652172) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 140204310323383) (lf 8781478922788425629716) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 794689) (lf 918841538044854318) (lf 794689) (lf 794689)) (node (lf 17114325167) (lf 8264961092519480180776) (lf 17114325167) (lf 17114325167)) (node (lf 876647) (lf 972885277557686299) (lf 876647) (lf 876647)) (node (lf 141304358772929) (lf 129753378816036) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4764852231) (lf 3391821) (lf 17181868148) (lf 4764852231)) (node (lf 59926403964941) (lf 1080981565829988419) (lf 59926403964941) (lf 59926403964941)) (node (lf 119310502109321) (lf 8855446057362144362542) (lf 119310502109321) (lf 119310502109321)) (node (lf 109412288176133265261412394) (lf 7305739390291907379208) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 7527046286980976582794) (lf 3473791) (lf 1062977062656868432) (lf 7527046286980976582794)) (node (lf 1499191) (lf 7379508356586416799760) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 9298122889031309770816) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171728) (lf 6051207674188580175886) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 188437) (lf 1134992876326379548) (lf 188437) (lf 188437)) (node (lf 94905178124558540946620442) (lf 7084360458003596869660) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101272265) (lf 1130537656821645332) (lf 15101272265) (lf 15101272265)) (node (lf 7852597305) (lf 8707836061681529323540) (lf 7852597305) (lf 7852597305))) (node (node (lf 99517145063557) (lf 1008905279020490804) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 8265105207707556298792) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 138005219033168) (lf 1597603) (lf 1597603)) (node (lf 3547567) (lf 101166210285606) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4899086345) (lf 3440987) (lf 1062950674377605176) (lf 4899086345)) (node (lf 61026049777679) (lf 1144052852273938499) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 9298059832039456702516) (lf 15772246155) (lf 15772246155)) (node (lf 110016382146554406048989228) (lf 8707754990291166740488) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745222795) (lf 819744752043212816) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 7527136352371890192400) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443449541) (lf 9372081006510169096264) (lf 16443449541) (lf 16443449541)) (node (lf 16577880275) (lf 9002839848374808018958) (lf 16577880275) (lf 16577880275))) (node (node (lf 729097) (lf 1008898686447255592) (lf 729097) (lf 729097)) (node (lf 8389140541) (lf 8265006121918684200988) (lf 8389140541) (lf 8389140541)) (node (lf 137453719142602) (lf 1130522264866586662) (lf 137453719142602) (lf 137453719142602)) (node (lf 14020088513050675347548) (lf 828744800177422358) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88859811120682653817520134) (lf 1080963977066709046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758931077) (lf 7527091331768779194412) (lf 13758931077) (lf 13758931077)) (node (lf 15638241445) (lf 76974940848136) (lf 15638241445) (lf 15638241445)) (node (lf 3211559) (lf 1153055656166457382) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90117) (lf 3375405) (lf 127555697705016) (lf 90117)) (node (lf 6715398561535624495238) (lf 900825483422728227) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027664485213765386246) (lf 7527136367765052981292) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547813) (lf 9076437670186895654920) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261111943) (lf 3473761) (lf 8560262128882793775160) (lf 110512261111943)) (node (lf 131403384971407) (lf 6715317483540607893520) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551661581) (lf 9371864822732938641460) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 1062924286098538504) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1140973581) (lf 900799095143686160) (lf 1140973581) (lf 1140973581)) (node (lf 9076653869361651925158) (lf 9371810759746200797200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443285653) (lf 9371954907919625748556) (lf 16443285653) (lf 16443285653)) (node (lf 68727329415221) (lf 8560262105793049591822) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 221203) (lf 1144021519011135528) (lf 221203) (lf 221203)) (node (lf 8389107757) (lf 8265042150715703230492) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 1130538757541249062) (lf 8389369933) (lf 8389369933)) (node (lf 141304224719085) (lf 882787995705966614) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 129755660517446) (lf 7158066364012550996100)) (node (lf 10920940896786378440712) (lf 1144019866924638272) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729259987013) (lf 9372026947921477763116) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 8707538817509052563464) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3408241) (lf 1071964470836330564) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 8264898028930557345808) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1062970472097464460) (lf 8265042165009354391606) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007367613317292) (lf 81373255860236) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10134659219) (lf 1144021517400522768) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 9298167898639304491024) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038389123694614) (lf 1130511267736879112) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523800663) (lf 9932767252) (lf 8523800663) (lf 8523800663))) (node (node (lf 1556630) (lf 1135001675037114412) (lf 1556630) (lf 1556630)) (node (lf 4228309039) (lf 9372026939125384740892) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 1130512370469748792) (lf 1843297) (lf 1843297)) (node (lf 140204310388927) (lf 8560036937906308562980) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 129757942218856) (lf 13221601413)) (node (lf 1044936279962452104) (lf 1008918477656555596) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729796874249) (lf 9298023799943902789678) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 101164197019656) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112709673787525) (lf 3375485) (lf 140750776565830) (lf 112709673787525)) (node (lf 101716973625493) (lf 6715398548333900709904) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395921) (lf 8265042170506912530496) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718439) (lf 135249326424076) (lf 17114718439) (lf 17114718439))) (node (node (lf 810733704834072708) (lf 918820090991370268) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565532897448) (lf 7527046286976412385308) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510288983) (lf 1130538755796418572) (lf 6510288983) (lf 6510288983)) (node (lf 1144050111280234678) (lf 882786896194338836) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1351843) (lf 1144021519413788718) (lf 1351843) (lf 1351843)) (node (lf 141300197728441) (lf 8855301938875533361192) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876163) (lf 1130537660042870852) (lf 1876163) (lf 1876163)) (node (lf 1157564759124345056) (lf 7969822192339821985828) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 10134560903) (lf 3211601) (lf 8560172056890246201400) (lf 10134560903)) (node (lf 130303739125901) (lf 1080987068958376032) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044945627757707400) (lf 8264961099116549947444) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 9076626821371245559816) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961448974183116652550) (lf 702640711203520528) (lf 140753326932048) (lf 9961448974183116652550)) (node (lf 65425170161703) (lf 9297969740255699828752) (lf 65425170161703) (lf 65425170161703)) (node (lf 16309215443) (lf 9372026958916594040896) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363561) (lf 9002749776382260445198) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 466967) (lf 774711505823563816) (lf 466967) (lf 466967)) (node (lf 1564851) (lf 9297969746852769595420) (lf 1564851) (lf 1564851)) (node (lf 761883) (lf 1130511268676403222) (lf 761883) (lf 761883)) (node (lf 1693418338862694456) (lf 6125057705276382412822) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 125906229436549) (lf 1144013272338382900) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940561512800755778) (lf 8855220876281263800364) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047258181) (lf 1130533264412213352) (lf 7047258181) (lf 7047258181)) (node (lf 3244303) (lf 135251071254566) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204357) (lf 3522861) (lf 135252279214136) (lf 1204357)) (node (lf 8486322024707295297670) (lf 918841539252813888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430052551) (lf 7527172396562072010796) (lf 14430052551) (lf 14430052551)) (node (lf 7986815079) (lf 7305577260705321746440) (lf 7986815079) (lf 7986815079))) (node (node (lf 110512261177481) (lf 3195235) (lf 1153052358839484472) (lf 110512261177481)) (node (lf 1071952929991475342) (lf 7895909104260166680592) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114947084) (lf 9298167918430513791028) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091597) (lf 140746615816200) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5435957263) (lf 963849490866397200) (lf 5435957263) (lf 5435957263)) (node (lf 9076653868811560468630) (lf 9298059812248247402512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098997070428668052) (lf 9298167937122211463254) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16980549875) (lf 6789077440436839301140) (lf 16980549875) (lf 16980549875))) (node (node (lf 85837127663780156267462668) (lf 864785697394393132) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 7896125283639350624284) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 16845832248) (lf 15101305037) (lf 15101305037)) (node (lf 9445872513900345131196) (lf 9002893895968383074326) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630585349) (lf 3473723) (lf 14496235600) (lf 4630585349)) (node (lf 101716168335497) (lf 963880277192015939) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453641) (lf 8264952088618760306734) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 90169080578056) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143965709) (lf 3178869) (lf 8707836088069808390212) (lf 42333143965709)) (node (lf 64325255864357) (lf 6420241635954756255760) (lf 64325255864357) (lf 64325255864357)) (node (lf 13624729743) (lf 9298077847537477845046) (lf 13624729743) (lf 13624729743)) (node (lf 69826572574767) (lf 9076473701182937939980) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161207443) (lf 783715955829489692) (lf 14161207443) (lf 14161207443)) (node (lf 466997) (lf 9372080975723843518480) (lf 466997) (lf 466997)) (node (lf 119311441649815) (lf 1130531058946473992) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 135249863294996) (lf 7986667575) (lf 7986667575))) (node (node (lf 532509) (lf 1144021519279570988) (lf 532509) (lf 532509)) (node (lf 12953575599) (lf 7084360464600666636328) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474265) (lf 1130533261190987832) (lf 141302345474265) (lf 141302345474265)) (node (lf 1153061709118554302) (lf 1153012775078117412) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 17181769832) (lf 7231862348606289805445)) (node (lf 11745468587) (lf 1080976073842098252) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125765) (lf 9298059828740921819182) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789159081) (lf 118756383326216) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 95118293049477) (lf 3473789) (lf 9003056051943247773766) (lf 95118293049477)) (node (lf 134702322458773) (lf 7895990169053459496976) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843385361) (lf 7896125303430559924288) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974385) (lf 8707691942095406694412) (lf 1974385) (lf 1974385))) (node (node (lf 14429642899) (lf 1008892084880695324) (lf 14429642899) (lf 14429642899)) (node (lf 499755) (lf 9297933718055750565916) (lf 499755) (lf 499755)) (node (lf 6510288969) (lf 16845537300) (lf 6510288969) (lf 6510288969)) (node (lf 7986913385) (lf 8560181044298291658772) (lf 7986913385) (lf 7986913385))) (node (node (lf 1351717) (lf 900818886352986164) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 8265042157312772997160) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892547) (lf 1130531063107223622) (lf 1892547) (lf 1892547)) (node (lf 1157564758318907584) (lf 9002839860469435924516) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 891813886658396216) (lf 11208351879)) (node (lf 846771849111306380) (lf 1144037461594194016) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663051) (lf 7896071253637961613364) (lf 1663051) (lf 1663051)) (node (lf 62129722712141) (lf 7969876220142187741192) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9731956871) (lf 774698305241579536) (lf 1153055659521900632) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 7527091316375616405520) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443449555) (lf 9371864833728054919240) (lf 16443449555) (lf 16443449555)) (node (lf 140753663541484) (lf 118756785979406) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5973155863) (lf 864783498371137576) (lf 5973155863) (lf 5973155863)) (node (lf 2056371) (lf 7896026204447548293148) (lf 2056371) (lf 2056371)) (node (lf 104576584825608356753915930) (lf 16845668388) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040507) (lf 8560027923010472411158) (lf 1040507) (lf 1040507))) (node (node (lf 8412526037914533249156) (lf 900819985864613942) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940561512599404548) (lf 7379508371979579588652) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315693605) (lf 140754334580840) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 1153022670817132582) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 118760409858116) (lf 1204359)) (node (lf 57727112241189) (lf 1008911876090257472) (lf 57727112241189) (lf 57727112241189)) (node (lf 118210990497927) (lf 7896125292435443646508) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 8707529810309797806088) (lf 7449927751) (lf 7449927751))) (node (node (lf 900812293645844612) (lf 3228009) (lf 7969885260326791331908) (lf 900812293645844612)) (node (lf 3691421747) (lf 9371648630159615164432) (lf 3691421747) (lf 3691421747)) (node (lf 112713566560397) (lf 7379562420672666271798) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 9003056017858387312648) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5435957257) (lf 1080953530431176720) (lf 5435957257) (lf 5435957257)) (node (lf 3825655861) (lf 8855355968876922372112) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254343) (lf 9372026976508780085344) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461493) (lf 90169885884436) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 103364630315148) (lf 918828892922937388) (lf 103364630315148) (lf 103364630315148)) (node (lf 16980091061) (lf 9371864809538799108124) (lf 16980091061) (lf 16980091061)) (node (lf 2072797) (lf 16846094424) (lf 2072797) (lf 2072797)) (node (lf 2089087) (lf 972859988790345750) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 16375513168) (lf 4630683653)) (node (lf 128105521160357) (lf 1008916280780783688) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933703852101) (lf 7379517380278345973806) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 8707601867903835865096) (lf 1908841) (lf 1908841))) (node (node (lf 86321394720907) (lf 3375481) (lf 9003056050843736145988) (lf 86321394720907)) (node (lf 93091568025198314593337380) (lf 7379472327789397770256) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 13557612686) (lf 9371909859828724056118) (lf 13557612686) (lf 13557612686)) (node (lf 140203907735783) (lf 101164465455116) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3556941829) (lf 819744752848519196) (lf 3556941829) (lf 3556941829)) (node (lf 466985) (lf 7895963154052764991516) (lf 466985) (lf 466985)) (node (lf 135804116164759) (lf 1130538755527983112) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310421687) (lf 7969822183543728963604) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 6510092317) (lf 864786790463569966) (lf 6510092317) (lf 6510092317)) (node (lf 1564855) (lf 9371756729744811786280) (lf 1564855) (lf 1564855)) (node (lf 17181712604) (lf 140754334187576) (lf 17181712604) (lf 17181712604)) (node (lf 141304359002305) (lf 11006509092) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4764803079) (lf 3457353) (lf 17181802604) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 1144026463994478659) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502125705) (lf 8855355985369596788782) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080992019110232232) (lf 135249057988616) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 1098997064119550032) (lf 6346382602072256233604)) (node (lf 9002839869819446395028) (lf 9371729694952907980816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12396716465226405969936) (lf 9371864829330008408128) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129722695761) (lf 1098955282677628940) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14429905047) (lf 1080953531236483100) (lf 14429905047) (lf 14429905047)) (node (lf 516123) (lf 7895990175650529263644) (lf 516123) (lf 516123)) (node (lf 15101272279) (lf 1130522263658627092) (lf 15101272279) (lf 15101272279)) (node (lf 7986815033) (lf 1062930883168305172) (lf 7986815033) (lf 7986815033))) (node (node (lf 99517413531813) (lf 963869287243235380) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 8855355982071061905448) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 138004279394384) (lf 1925283) (lf 1925283)) (node (lf 3449251) (lf 9076770951952484466724) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13356032135) (lf 3539287) (lf 1153030368606601272) (lf 13356032135)) (node (lf 1062952877763625100) (lf 1135039055815114819) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13758980235) (lf 9371810779537410097204) (lf 13758980235) (lf 13758980235)) (node (lf 62129722466349) (lf 891787498379329544) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745239183) (lf 878297594512916496) (lf 1153056760107286632) (lf 11745239183)) (node (lf 101717107957911) (lf 9297978747454954586128) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832836805) (lf 9371954905720602493000) (lf 14832836805) (lf 14832836805)) (node (lf 16577896691) (lf 17181032462) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825377289) (lf 918826693899681832) (lf 3825377289) (lf 3825377289)) (node (lf 4362575925) (lf 7379562406379015110684) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 1130504672680280102) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 107762206408726) (lf 2056435) (lf 2056435))) (node (node (lf 30239724199943) (lf 1008906383028650038) (lf 30239724199943) (lf 30239724199943)) (node (lf 13490495621) (lf 9297969755648862617644) (lf 13490495621) (lf 13490495621)) (node (lf 15906709733) (lf 1130538762373087342) (lf 15906709733) (lf 15906709733)) (node (lf 3178789) (lf 1107976775717748774) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335435) (lf 3359031) (lf 17181474884) (lf 1335435)) (node (lf 31338833158153) (lf 1135012670153392192) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466154191170060422) (lf 8265105209906579554348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 6789077433839769534472) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 3457387) (lf 9076689904751377694788) (lf 9597722763)) (node (lf 16308936883) (lf 7084306408210998558736) (lf 16308936883) (lf 16308936883)) (node (lf 130305886822541) (lf 8855301946572114755638) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368016167084) (lf 1153051256106614792) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 79724123619464) (lf 1134986279256612880) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543159) (lf 8855401004873196158992) (lf 4362543159) (lf 4362543159)) (node (lf 103366625961301253300994070) (lf 1130493675550572552) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2023543) (lf 6789149498030877360148) (lf 2023543) (lf 2023543))) (node (node (lf 990895282651824268) (lf 1008900880973979692) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1564735) (lf 9371909845535072895004) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 16846323828) (lf 16980353181) (lf 16980353181)) (node (lf 14093884496544365527102) (lf 9076843001849941131286) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 130856380121176) (lf 11074084997)) (node (lf 1044936279962468516) (lf 1144024264971190339) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166948361) (lf 7379562416274619760686) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047028777) (lf 747672310303211528) (lf 7047028777) (lf 7047028777))) (node (node (lf 112710479093899) (lf 3506553) (lf 1062958370958999622) (lf 112710479093899)) (node (lf 101716973740181) (lf 8855211853688846254096) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395977) (lf 9298239977124063477814) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735727) (lf 127552744914956) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516339626117) (lf 878307490923020316) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115288703145) (lf 6641602571436743295004) (lf 106115288703145) (lf 106115288703145)) (node (lf 1108004270019068054) (lf 16845471756) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204310192311) (lf 9002839851673342902292) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6510092305) (lf 1008901984982138926) (lf 6510092305) (lf 6510092305)) (node (lf 2089151) (lf 9371765736944066543656) (lf 2089151) (lf 2089151)) (node (lf 106994141370981130044981282) (lf 972885279906660420) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224686305) (lf 130852890460196) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 2617434119) (lf 3457357) (lf 17181884534) (lf 2617434119)) (node (lf 59926403915789) (lf 1135024764781297750) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 9298167915131978907694) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 828737103596027912) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046286980775231620) (lf 3506559) (lf 1099005860212703312) (lf 7527046286980775231620)) (node (lf 31339772698647) (lf 7527082309176361648144) (lf 31339772698647) (lf 31339772698647)) (node (lf 7718232147) (lf 9371909865326282195008) (lf 7718232147) (lf 7718232147)) (node (lf 1657386792662138960) (lf 90169483231246) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1543675913) (lf 1135014318951071772) (lf 1543675913) (lf 1543675913)) (node (lf 1564861) (lf 7379508363183486566428) (lf 1564861) (lf 1564861)) (node (lf 123159866687688) (lf 1130538756333289492) (lf 123159866687688) (lf 123159866687688)) (node (lf 7852466233) (lf 8707908119275567382548) (lf 7852466233) (lf 7852466233))) (node (node (lf 125906229469349) (lf 1008913530995081268) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 9371909852132142661672) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 17181925456) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 11140726822) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4899282953) (lf 3318163) (lf 1071957873766563896) (lf 4899282953)) (node (lf 11142112669538808283150) (lf 6198808649475800924176) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1679437) (lf 9371846808334429126708) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 9002902895471056437256) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745222791) (lf 819734301515366416) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669463) (lf 7896071233846752313360) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564237461) (lf 8855401037858544992332) (lf 14564237461) (lf 14564237461)) (node (lf 16577880243) (lf 9076626824669780443150) (lf 16577880243) (lf 16577880243))) (node (node (lf 729145) (lf 1008913530189774888) (lf 729145) (lf 729145)) (node (lf 4094074925) (lf 8855301932278463594524) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 1130531060959739942) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347516) (lf 8560117995003019984918) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 100617059377319) (lf 1135007172595253302) (lf 100617059377319) (lf 100617059377319)) (node (lf 15369543813) (lf 8264961094718503436332) (lf 15369543813) (lf 15369543813)) (node (lf 16443613413) (lf 7305541231908302716936) (lf 16443613413) (lf 16443613413)) (node (lf 3260711) (lf 107764488110136) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 129754720993336) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 900825483422752832) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027736542807803314182) (lf 7896071249239915102252) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369543845) (lf 81372987424776) (lf 15369543845) (lf 15369543845))) (node (node (lf 92918464454789) (lf 3490145) (lf 1153040264211398712) (lf 92918464454789)) (node (lf 131403384938639) (lf 7084252365015470014480) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 8265105214304626065460) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091621) (lf 1071931485487497224) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44531361898509) (lf 900827137522073616) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925142) (lf 7527172381168909221904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269854691524) (lf 9372026965513663807564) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8389566565) (lf 9002983963562884136974) (lf 8389566565) (lf 8389566565))) (node (node (lf 221195) (lf 783720904101576748) (lf 221195) (lf 221195)) (node (lf 8389107741) (lf 8855337961075482624028) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 140754334040102) (lf 6241755165) (lf 6241755165)) (node (lf 141304224653533) (lf 7969876227838769135638) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 872488965) (lf 3522871) (lf 134153707094086) (lf 872488965)) (node (lf 101716168335525) (lf 1144021520621748288) (lf 101716168335525) (lf 101716168335525)) (node (lf 40136939708425) (lf 9372080991117006307372) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 9076473698983914684424) (lf 16577847527) (lf 16577847527))) (node (node (lf 909820592747806859) (lf 3457393) (lf 1098986069003206724) (lf 909820592747806859)) (node (lf 1482805) (lf 8855193839290336739344) (lf 1482805) (lf 1482805)) (node (lf 8707854107422429315212) (lf 9371846809433940754486) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 756694358065217564) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 9371954874934276915216) (lf 4362543157) (lf 4362543157)) (node (lf 119311441748167) (lf 1130512367248523272) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800631) (lf 118757188632596) (lf 8523800631) (lf 8523800631))) (node (node (lf 1556622) (lf 1135001672419401772) (lf 1556622) (lf 1556622)) (node (lf 8523341879) (lf 9372080982320913285148) (lf 8523341879) (lf 8523341879)) (node (lf 6510321745) (lf 138001057972280) (lf 6510321745) (lf 6510321745)) (node (lf 1153061709118619886) (lf 8707610890496253411364) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 130857453863016) (lf 11074183301)) (node (lf 1400875) (lf 1008918473160097859) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 9371810776238875213870) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789388489) (lf 107761266884616) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95118293082253) (lf 3391869) (lf 8560262136579375169606) (lf 95118293082253)) (node (lf 134702591025317) (lf 7084333429808762830864) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843418129) (lf 8855337980866691924032) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911023) (lf 17181016076) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 918841536836894748) (lf 1237015) (lf 1237015)) (node (lf 105565532881064) (lf 7895981168451274506268) (lf 105565532881064) (lf 105565532881064)) (node (lf 5973401673) (lf 16845488142) (lf 5973401673) (lf 5973401673)) (node (lf 1112522164304265398) (lf 8560172037099036901396) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1368227) (lf 819754099167117364) (lf 1368227) (lf 1368227)) (node (lf 106115624304824) (lf 9298023796645367906344) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876131) (lf 1130538759554515012) (lf 1876131) (lf 1876131)) (node (lf 1157564759124345024) (lf 8560118002699601379364) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 11208302727) (lf 3244369) (lf 8707746009480191049784) (lf 11208302727)) (node (lf 130304812884133) (lf 1135030262339436640) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262138234951729288) (lf 8855256909476329340980) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 1153022668803866632) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1215997189231337478) (lf 878287698908119056) (lf 1099009158747635792) (lf 1215997189231337478)) (node (lf 65424633159703) (lf 9371756716550672252944) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 9372081002112122585152) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 9076536752677232869390) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 729111) (lf 783718705078321192) (lf 729111) (lf 729111)) (node (lf 1564843) (lf 7084369465202851627036) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 137998776270870) (lf 778323) (lf 778323)) (node (lf 1693418338057388088) (lf 90170020102166) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 6641602578041397330052) (lf 1144013269854871604) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953832472922519257092) (lf 9297942734051098345516) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047258149) (lf 1130534363923857512) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 17181229094) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 17181376568) (lf 1335429)) (node (lf 1384489) (lf 963875884313002048) (lf 1384489) (lf 1384489)) (node (lf 15503794375) (lf 8265042159511796252716) (lf 15503794375) (lf 15503794375)) (node (lf 7047274567) (lf 666607517010395144) (lf 7047274567) (lf 7047274567))) (node (node (lf 756683911430455428) (lf 3309923) (lf 1153055657374416952) (lf 756683911430455428)) (node (lf 1071961176664260750) (lf 8264843985735028801552) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827939107644646129676) (lf 9371954894725486215220) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091565) (lf 8560262102494514708488) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1140957193) (lf 1008895936393117712) (lf 1140957193) (lf 1140957193)) (node (lf 1515577) (lf 9371846788543219826704) (lf 1515577) (lf 1515577)) (node (lf 1098999269451923604) (lf 9371954913417183887446) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 139104664576181) (lf 675621313334919188) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 103914386137229) (lf 864785690951942188) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980123837) (lf 8265060165114212745244) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 16845930564) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345000124) (lf 9076680872263355498518) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 15570108496) (lf 2483134469)) (node (lf 128105521160359) (lf 963880284506996808) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745223) (lf 8855247898978539700270) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 6789140484234552836104) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217707533) (lf 3195253) (lf 9002983993249698086980) (lf 42334217707533)) (node (lf 64325255864341) (lf 6641602564839673528336) (lf 64325255864341) (lf 64325255864341)) (node (lf 16040681615) (lf 9371864823832450269238) (lf 16040681615) (lf 16040681615)) (node (lf 69826438324271) (lf 90169349013516) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 945853788350218387) (lf 783712101566103580) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362543145) (lf 7084306414808068325404) (lf 4362543145) (lf 4362543145)) (node (lf 135804250415255) (lf 1130533257969762312) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975260727) (lf 17181081620) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 794653) (lf 810743601377476654) (lf 794653) (lf 794653)) (node (lf 1581247) (lf 7379508369780556333096) (lf 1581247) (lf 1581247)) (node (lf 140752589652184) (lf 1130537659237564472) (lf 140752589652184) (lf 140752589652184)) (node (lf 1148555360443678910) (lf 101166076067876) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 130857722298476) (lf 1006706695)) (node (lf 11611234443) (lf 1135019267223158860) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 9371846805035894243374) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 127552476479496) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112710479093893) (lf 3506557) (lf 9003074066341757288518) (lf 112710479093893)) (node (lf 6936804533563976614036) (lf 8264925050528321617936) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62128917192721) (lf 8265060184905422045248) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946281) (lf 1153022669072302092) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782145171) (lf 1008895937198424092) (lf 118209782145171) (lf 118209782145171)) (node (lf 499739) (lf 9371720694350722990108) (lf 499739) (lf 499739)) (node (lf 6510288969) (lf 1130504671472320532) (lf 6510288969) (lf 6510288969)) (node (lf 7986913369) (lf 8707754996888236507156) (lf 7986913369) (lf 7986913369))) (node (node (lf 29140078370853) (lf 918833290969448500) (lf 29140078370853) (lf 29140078370853)) (node (lf 140750441922744) (lf 8855337967672552390696) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892515) (lf 1130537660177088582) (lf 1892515) (lf 1892515)) (node (lf 1157563658807279808) (lf 9002893903664964468772) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 8560181064089500958776) (lf 13355835527)) (node (lf 1062952877763674276) (lf 1144037459110920259) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7181279307) (lf 8265006135112823734324) (lf 7181279307) (lf 7181279307)) (node (lf 68726792478797) (lf 8707745983091911983112) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731956871) (lf 878296495001272336) (lf 1153056759033544792) (lf 9731956871)) (node (lf 93696104703966975552176150) (lf 7896026197850478526480) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564352149) (lf 8265105225299742343240) (lf 14564352149) (lf 14564352149)) (node (lf 140753663541480) (lf 127552879132686) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 172041) (lf 900812295390167080) (lf 172041) (lf 172041)) (node (lf 2056363) (lf 8264961085922410414108) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 1130504672546062372) (lf 1810643) (lf 1810643)) (node (lf 1007723) (lf 9076536757075279380502) (lf 1007723) (lf 1007723))) (node (node (lf 8412526040113556504708) (lf 900827140072210486) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758963909) (lf 7527082324569524437036) (lf 13758963909) (lf 13758963909)) (node (lf 7852564549) (lf 1130534364192292972) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 882796791798988838) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 127556503011396) (lf 1335431)) (node (lf 31338833174537) (lf 1008913531800387648) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503909063) (lf 8265060173910305767468) (lf 15503909063) (lf 15503909063)) (node (lf 7449927719) (lf 9076464691784659927048) (lf 7449927719) (lf 7449927719))) (node (node (lf 900812294115631238) (lf 3309929) (lf 8560181070686570725444) (lf 900812294115631238)) (node (lf 7717969971) (lf 6346436645261274316816) (lf 7717969971) (lf 7717969971)) (node (lf 130305886871693) (lf 7527136373262611120182) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 9076842994153359736840) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 79724190736521) (lf 1080943082922860560) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655861) (lf 9298077826646756917264) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 9372081019704308629600) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549813) (lf 6789140490831622602772) (lf 16980549813) (lf 16980549813))) (node (node (lf 120956816359564) (lf 918828887084392492) (lf 120956816359564) (lf 120956816359564)) (node (lf 12684992669) (lf 8265105201110486532124) (lf 12684992669) (lf 12684992669)) (node (lf 1810589) (lf 16846225512) (lf 1810589) (lf 1810589)) (node (lf 14093884496544902529118) (lf 1044917583902015510) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 16509747280) (lf 4630814725)) (node (lf 128104447385737) (lf 1080973869248479299) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 7896026214343152943150) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161893) (lf 91268592222216) (lf 7584161893) (lf 7584161893))) (node (node (lf 95117487743115) (lf 3408249) (lf 9076843027138708570180) (lf 95117487743115)) (node (lf 93091568025198314593337364) (lf 7527046280379342618640) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15973564558) (lf 8855446061760190873654) (lf 15973564558) (lf 15973564558)) (node (lf 16175194343) (lf 108861046964236) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516339626131) (lf 819740898585133084) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719541) (lf 8264898035527627112476) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116066455) (lf 140754333794312) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805995245751) (lf 8560117993903508357140) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 532497) (lf 878307492130979886) (lf 532497) (lf 532497)) (node (lf 17114325175) (lf 7084369471799921393704) (lf 17114325175) (lf 17114325175)) (node (lf 17181712600) (lf 1130512371275055172) (lf 17181712600) (lf 17181712600)) (node (lf 141304358904033) (lf 118758262374436) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1543626759) (lf 3490121) (lf 135255903092846) (lf 1543626759)) (node (lf 1417261) (lf 1008923970718318659) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 8265105211006091182126) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992018976014504) (lf 17180983304) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7526974222789667537028) (lf 3408255) (lf 1108004263508508752) (lf 7526974222789667537028)) (node (lf 9002857884217955877012) (lf 6715425569931664982032) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396716473473078722576) (lf 8265105220901695832128) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13577312605488510992464) (lf 1153051256375050252) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118209782145159) (lf 1080949679992627228) (lf 118209782145159) (lf 118209782145159)) (node (lf 417835) (lf 8264925057125391384604) (lf 417835) (lf 417835)) (node (lf 14564384969) (lf 1130531059751780372) (lf 14564384969) (lf 14564384969)) (node (lf 7986683961) (lf 1071938082557263892) (lf 7986683961) (lf 7986683961))) (node (node (lf 95119098552453) (lf 963869282075697204) (lf 95119098552453) (lf 95119098552453)) (node (lf 614467) (lf 9298077839840896450600) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 138004547862608) (lf 1990851) (lf 1990851)) (node (lf 3482023) (lf 8707908128071660404772) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 3359067) (lf 972878680488017976) (lf 1122313)) (node (lf 1433647) (lf 1144046255204073539) (lf 1433647) (lf 1433647)) (node (lf 1925323) (lf 7527172400960118521908) (lf 1925323) (lf 1925323)) (node (lf 68726792233005) (lf 7969885227341442498568) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222795) (lf 810737552788455440) (lf 1153056760912593012) (lf 11745222795)) (node (lf 105015777091751) (lf 9371765723749927010320) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443482329) (lf 9298239987019668127816) (lf 16443482329) (lf 16443482329)) (node (lf 16443662547) (lf 7969822180245194080270) (lf 16443662547) (lf 16443662547))) (node (node (lf 5972860937) (lf 918841537642201128) (lf 5972860937) (lf 5972860937)) (node (lf 4362575917) (lf 7527136358968959959068) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 1130511269750145062) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 10066984982) (lf 2056427) (lf 2056427))) (node (node (lf 56628540203047) (lf 1008906378532118582) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907571875973) (lf 7084369473998944649260) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443580645) (lf 1130538762775740532) (lf 16443580645) (lf 16443580645)) (node (lf 3195173) (lf 8560262118987189125158) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597579) (lf 3408183) (lf 13288210502) (lf 1597579)) (node (lf 57728185999397) (lf 1135012667535679552) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 8855446056262632734764) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 7305586267904576503816) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 3244397) (lf 972885277557784644) (lf 11476770955)) (node (lf 12282388627) (lf 7379454313390888255504) (lf 12282388627) (lf 12282388627)) (node (lf 130306960629901) (lf 9298023804341949300790) (lf 130306960629901) (lf 130306960629901)) (node (lf 8855504637150434525356) (lf 1153055654153191432) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9731948684) (lf 1135014318145765392) (lf 9731948684) (lf 9731948684)) (node (lf 3825655849) (lf 9298122862643030704144) (lf 3825655849) (lf 3825655849)) (node (lf 103367511432038939215151126) (lf 1130494775062216712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800691) (lf 101165002326036) (lf 8523800691) (lf 8523800691))) (node (node (lf 12819030159) (lf 1008913530458210348) (lf 12819030159) (lf 12819030159)) (node (lf 4362592311) (lf 8855446047466539712540) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 16846340214) (lf 6510338135) (lf 6510338135)) (node (lf 115457101795695841518534718) (lf 91270471270436) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 134154915053656) (lf 13221568645)) (node (lf 1044928033423917192) (lf 1144024269602144328) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259970569) (lf 7527136368864564609070) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 7969741112153366380552) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112711552835723) (lf 3539321) (lf 1071965570347958342) (lf 112711552835723)) (node (lf 134702591025331) (lf 9297933711458680799248) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843418185) (lf 9372026953419035902006) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194287) (lf 129751768203276) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537312389) (lf 900809546141335580) (lf 10537312389) (lf 10537312389)) (node (lf 864792845495992488) (lf 6715389547731715719196) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1108003719927611542) (lf 1130504670935449612) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135805189939383) (lf 9076626827968315326484) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 303139) (lf 1135002771931029550) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 7379562412976084877352) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 1130522266879852612) (lf 1892581) (lf 1892581)) (node (lf 141304224686273) (lf 134151425392676) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4764917767) (lf 3490125) (lf 7305793459875714990136) (lf 4764917767)) (node (lf 11068532865973856059428) (lf 1135024762163740739) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107668906121) (lf 9371954891426951331886) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 7969822176946659196936) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046286980976582788) (lf 3539327) (lf 1108013059601662032) (lf 7527046286980976582788)) (node (lf 65424767508519) (lf 7896017190651223769104) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761491) (lf 8855446067257749012544) (lf 1761491) (lf 1761491)) (node (lf 1657386792527921232) (lf 6789140487533087719438) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 3825393685) (lf 1144003926019784732) (lf 3825393685) (lf 3825393685)) (node (lf 1548467) (lf 7527082315773431414812) (lf 1548467) (lf 1548467)) (node (lf 778333) (lf 1130494776001740822) (lf 778333) (lf 778333)) (node (lf 7047159865) (lf 9003074038853966594068) (lf 7047159865) (lf 7047159865))) (node (node (lf 125905424130181) (lf 1080962877555081268) (lf 125905424130181) (lf 125905424130181)) (node (lf 1663171) (lf 9371954888128416448552) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1130533263338471512) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 118758396592166) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760605864921497911300) (lf 3375457) (lf 1098979471933440056) (lf 79791760605864921497911300)) (node (lf 11142328850567594852390) (lf 6346382602065745772560) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928820162629) (lf 8265060178308352278580) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 9076689871766028861448) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171591) (lf 864780748316999696) (lf 1171591) (lf 1171591)) (node (lf 135801968418967) (lf 8265006115321614434320) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443449493) (lf 9371909871923351961676) (lf 16443449493) (lf 16443449493)) (node (lf 16309182643) (lf 1153022669206519822) (lf 16309182643) (lf 16309182643))) (node (node (lf 5973155849) (lf 1080956280485314600) (lf 5973155849) (lf 5973155849)) (node (lf 4094074909) (lf 9298023790048298139676) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 1130533259983028262) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675216444) (lf 9076626829067826954262) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 127005338443943) (lf 1135007169977540662) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412634141899923931268) (lf 8855256905078282829868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 630578719991365640) (lf 15906676933) (lf 15906676933)) (node (lf 3309863) (lf 108863999754296) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 1106053) (lf 3457325) (lf 130854232637496) (lf 1106053)) (node (lf 8486285992611741450374) (lf 918839888039215168) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 8265006130714777223212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 6789068426640514777096) (lf 1892455) (lf 1892455))) (node (node (lf 110510650499205) (lf 3514795) (lf 1153049060304551992) (lf 110510650499205)) (node (lf 855780147877691534) (lf 7379400270195359711248) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344237589254090412032012) (lf 8855401024664405458996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823949) (lf 1098953083654373384) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1140973577) (lf 918813493921603600) (lf 1140973577) (lf 1140973577)) (node (lf 9076626847213796245654) (lf 8265042144118633463824) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990910679371776148) (lf 9372081008709192351820) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8389566517) (lf 8707908115977032499214) (lf 8389566517) (lf 8389566517))) (node (node (lf 1286173) (lf 810742501865848876) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 9298059818845317169180) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 12348489755) (lf 8389369885) (lf 8389369885)) (node (lf 141304224653501) (lf 8560172038198548529174) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 135253218738246) (lf 1409359877)) (node (lf 92919941079177) (lf 918844280247222339) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933703852103) (lf 7084360467899201519662) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911047) (lf 1153003977105915912) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3482023) (lf 1107993268392165444) (lf 1155085)) (node (lf 64324987412517) (lf 9297915697060171284496) (lf 64324987412517) (lf 64324987412517)) (node (lf 1062970472097415308) (lf 8265060179407863906358) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856929839) (lf 1153002877862707212) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161191059) (lf 774708756574732316) (lf 14161191059) (lf 14161191059)) (node (lf 3825639465) (lf 9298239956233342550032) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748119) (lf 137997836746760) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 127553281785876) (lf 7986798679) (lf 7986798679))) (node (node (lf 12751913102) (lf 1144008874291871788) (lf 12751913102) (lf 12751913102)) (node (lf 8523341871) (lf 7084333443002902364200) (lf 8523341871) (lf 8523341871)) (node (lf 6510288977) (lf 1130522266074546232) (lf 6510288977) (lf 6510288977)) (node (lf 9445881521099734106302) (lf 9002758795676143108132) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 134155988795496) (lf 13221666949)) (node (lf 3154485291) (lf 1008918479804039244) (lf 3154485291) (lf 3154485291)) (node (lf 99135164195684672269221896) (lf 7896107279136445759534) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388457) (lf 108860778528776) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112710479126669) (lf 3416479) (lf 8707836089169320017990) (lf 112710479126669)) (node (lf 134702591025301) (lf 7379481334988652527632) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192777) (lf 9298059838636526469184) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718383) (lf 7231952416195958210572) (lf 17114718383) (lf 17114718383))) (node (node (lf 5838921751) (lf 963859940924637212) (lf 5838921751) (lf 5838921751)) (node (lf 516157) (lf 8264916049926136627228) (lf 516157) (lf 516157)) (node (lf 5973401673) (lf 1130485979774369812) (lf 5973401673) (lf 5973401673)) (node (lf 1144050110474928310) (lf 8707745989688981749780) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1400995) (lf 864790095440904244) (lf 1400995) (lf 1400995)) (node (lf 1153027620231151800) (lf 9371810772940340330536) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 138001997496390) (lf 1925351) (lf 1925351)) (node (lf 1157564759124213952) (lf 8707691955289546227748) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 13355786375) (lf 3342673) (lf 9002893914660080746552) (lf 13355786375)) (node (lf 130303739076749) (lf 1135030259721961539) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296258696) (lf 7379562419573154644020) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1941613) (lf 7305793433487435923464) (lf 1941613) (lf 1941613))) (node (node (lf 9731956875) (lf 756694357259911184) (lf 1108019656671526992) (lf 9731956875)) (node (lf 93694038668630720082395158) (lf 7084369458605781860368) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309182611) (lf 8265060189303468556360) (lf 16309182611) (lf 16309182611)) (node (lf 1153054011731837160) (lf 101164599672846) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3825393673) (lf 810740302842593320) (lf 3825393673) (lf 3825393673)) (node (lf 2056383) (lf 7379517370382741323804) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 1130537656955863062) (lf 778315) (lf 778315)) (node (lf 1693417238545760312) (lf 7231862349700968775702) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 8412526040113757855906) (lf 864791194952532022) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681079912863791333380) (lf 9371729710346070769708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 1130537662458789992) (lf 7852630117) (lf 7852630117)) (node (lf 3522841) (lf 8560118003799113007142) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 108864805060676) (lf 1597573)) (node (lf 31338833174565) (lf 963875879145463872) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512007) (lf 9298059827641410191404) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 7969660047360073564168) (lf 7047274535) (lf 7047274535))) (node (node (lf 900799099506311300) (lf 3178857) (lf 1153056756886061112) (lf 900799099506311300)) (node (lf 1071961176664227982) (lf 8855139796094808195088) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939109294114897932) (lf 9298239976024551850036) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057627309) (lf 8707836055084459556872) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361882121) (lf 1008885487811190800) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953558581) (lf 7896125277042280857616) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269854576788) (lf 9372026971011221946454) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16443662517) (lf 8707538824106122330132) (lf 16443662517) (lf 16443662517))) (node (node (lf 121508719730837) (lf 878307491996762156) (lf 121508719730837) (lf 121508719730837)) (node (lf 12685058221) (lf 8855355975473992138780) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 16845946950) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513899808129212) (lf 891795194960723990) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 15838576720) (lf 4630618117)) (node (lf 128104447402121) (lf 1008916278633300040) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964745) (lf 9371756733043346669614) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 7969732104954111623176) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217805837) (lf 3277173) (lf 9076770969544670511172) (lf 42334217805837)) (node (lf 64324987297813) (lf 6715389541134645952528) (lf 64324987297813) (lf 64324987297813)) (node (lf 16040648847) (lf 8265105215404137693238) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735787) (lf 91268860657676) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1220629) (lf 878297595318222876) (lf 1220629) (lf 1220629)) (node (lf 4362543145) (lf 7379454319987958022172) (lf 4362543145) (lf 4362543145)) (node (lf 135804116164807) (lf 1130534357481406472) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975031351) (lf 7231952420594004721684) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 4362313745) (lf 878301994572759086) (lf 4362313745) (lf 4362313745)) (node (lf 17114341567) (lf 7896017203845363302440) (lf 17114341567) (lf 17114341567)) (node (lf 15101296856) (lf 1107986671322202139) (lf 15101296856) (lf 15101296856)) (node (lf 141304359002353) (lf 107763145932836) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 134156257230956) (lf 1543577607)) (node (lf 15772000427) (lf 1135019264605519939) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 7896125293534955274286) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110461608) (lf 129751499767816) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 112711552835717) (lf 3539325) (lf 1044953867785797712) (lf 112711552835717)) (node (lf 9002857885867424759972) (lf 8855220860888101011472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396716473473078755400) (lf 8855355995265201438784) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946257) (lf 8560181039900245147660) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282159239) (lf 1008892084880957468) (lf 12282159239) (lf 12282159239)) (node (lf 516147) (lf 7084333436405832597532) (lf 516147) (lf 516147)) (node (lf 794713) (lf 1130511268542185492) (lf 794713) (lf 794713)) (node (lf 7986913337) (lf 972858889278717972) (lf 7986913337) (lf 7986913337))) (node (node (lf 88255274378863047984037892) (lf 918833285130903604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441906360) (lf 7896125290236420390952) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990891) (lf 1130538759688732742) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 9076680879959936892964) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3473751) (lf 9002902921859335503928) (lf 11208417415)) (node (lf 1062944631225090188) (lf 1144037463741677664) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679563) (lf 8855301945472603127860) (lf 1679563) (lf 1679563)) (node (lf 68727060930637) (lf 9002893888271801679880) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745239183) (lf 783715955024183312) (lf 8781713156148537688168) (lf 11745239183)) (node (lf 93696104730989123407757334) (lf 8264961079325340647440) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443400389) (lf 9371909869724328706120) (lf 16443400389) (lf 16443400389)) (node (lf 140753663525096) (lf 134149948997646) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 466965) (lf 900827139132686376) (lf 466965) (lf 466965)) (node (lf 1126004373065187498) (lf 8855256896282189807644) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810635) (lf 1130537657895387172) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 7305658333195195957270) (lf 2072827) (lf 2072827))) (node (node (lf 1368103) (lf 918834384642531382) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 8264952087519248678956) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 1130537662727225452) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 891803991053746214) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597575) (lf 3391797) (lf 129755526299716) (lf 1597575)) (node (lf 57728185999399) (lf 1080969474624847936) (lf 57728185999399) (lf 57728185999399)) (node (lf 14430036103) (lf 9298077842039919706156) (lf 14430036103) (lf 14430036103)) (node (lf 7986798663) (lf 1153002877594271752) (lf 7986798663) (lf 7986798663))) (node (node (lf 900812294115631236) (lf 3342697) (lf 8707755023276515573828) (lf 900812294115631236)) (node (lf 12282405043) (lf 6641584550441164013584) (lf 12282405043) (lf 12282405043)) (node (lf 130306960629957) (lf 7896071254737473241142) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127393965) (lf 8781713103371979554824) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 79724123619464) (lf 1080971122617221136) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953558569) (lf 9371864802941729341456) (lf 35737953558569) (lf 35737953558569)) (node (lf 65426780905495) (lf 9372081028500401651824) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547829) (lf 7969732111551181389844) (lf 16443547829) (lf 16443547829))) (node (node (lf 120958896808084) (lf 963864884029186092) (lf 120958896808084) (lf 120958896808084)) (node (lf 16980091053) (lf 8855401011470265925660) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 16846258284) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902529086) (lf 1062931982679932950) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 9463472261) (lf 3473729) (lf 2097232) (lf 9463472261)) (node (lf 128105521160329) (lf 1135017065582231619) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120437257) (lf 8264961095818015064110) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584161865) (lf 6789149491433807593480) (lf 7584161865) (lf 7584161865))) (node (node (lf 112709673787531) (lf 3424633) (lf 972886377069412422) (lf 112709673787531)) (node (lf 93091568025198314593222676) (lf 7895981161854204739600) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15973531790) (lf 9298167919530025418806) (lf 15973531790) (lf 15973531790)) (node (lf 132507192058031) (lf 9395896332) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10537312403) (lf 864780749122306076) (lf 10537312403) (lf 10537312403)) (node (lf 101717107974313) (lf 9371702679952213475356) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108004270019068102) (lf 1130484879725854732) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140204310323415) (lf 8707691946493453205524) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 794641) (lf 900827139535339566) (lf 794641) (lf 794641)) (node (lf 1564847) (lf 7896026211044618059816) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 138001863278660) (lf 843877) (lf 843877)) (node (lf 141304358904001) (lf 127554355527716) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2617368583) (lf 3375437) (lf 17181818990) (lf 2617368583)) (node (lf 59926403964965) (lf 1008923977362178134) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906181) (lf 9371909855430677545006) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 7231952413996934955016) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046280383705464964) (lf 3441023) (lf 140751984590928) (lf 7527046280383705464964)) (node (lf 9002857885867424645268) (lf 7084360451406527102992) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 101553901350691461164236816) (lf 8855401031261475225664) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1657386792662171752) (lf 1153056753933271052) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 963870385950048390) (lf 1134996726765027356) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 417819) (lf 9371729701549977747484) (lf 417819) (lf 417819)) (node (lf 123709622509769) (lf 1130533258775068692) (lf 123709622509769) (lf 123709622509769)) (node (lf 7852597337) (lf 1107966880113098772) (lf 7852597337) (lf 7852597337))) (node (node (lf 125905692598437) (lf 1008905283517022260) (lf 125905692598437) (lf 125905692598437)) (node (lf 680003) (lf 9371864816135868874792) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 138005084799056) (lf 1990819) (lf 1990819)) (node (lf 3514795) (lf 9076843009546522525732) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2751602697) (lf 3391835) (lf 1044936275599687736) (lf 2751602697)) (node (lf 61026049810471) (lf 1144052854756982908) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663115) (lf 8265042163909842763828) (lf 1663115) (lf 1663115)) (node (lf 110016824881924623630630988) (lf 8560181037701221892104) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1171595) (lf 878300893047848976) (lf 1171595) (lf 1171595)) (node (lf 101717107859607) (lf 7379562399781945344016) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832836757) (lf 9372026963314640552008) (lf 14832836757) (lf 14832836757)) (node (lf 16443662515) (lf 8560117990604973473806) (lf 16443662515) (lf 16443662515))) (node (node (lf 466953) (lf 963877533915988008) (lf 466953) (lf 466953)) (node (lf 4362575901) (lf 7896071240443822080028) (lf 4362575901) (lf 4362575901)) (node (lf 2056395) (lf 1130512369261789222) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 17181098006) (lf 2072701) (lf 2072701))) (node (node (lf 88859811084653856798556166) (lf 1008913531129298998) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369609413) (lf 7379517379178834346028) (lf 15369609413) (lf 15369609413)) (node (lf 15638241477) (lf 140754334695542) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 8707908129171172032550) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335443) (lf 3424567) (lf 118760544075846) (lf 1335443)) (node (lf 57727112224777) (lf 1135014321366990912) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 9298167914032467279916) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 675614716265152520) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 3285391) (lf 1044942872669454404) (lf 13624254603)) (node (lf 16308953267) (lf 7527028265980833103888) (lf 16308953267) (lf 16308953267)) (node (lf 1062970472097464516) (lf 9371810780636921724982) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368015970476) (lf 1153056753664835592) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9731948680) (lf 1144003925214478352) (lf 9731948680) (lf 9731948680)) (node (lf 3825655849) (lf 9371909838938003128336) (lf 3825655849) (lf 3825655849)) (node (lf 103367511405016791359471638) (lf 16845438984) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986896951) (lf 107762072190996) (lf 7986896951) (lf 7986896951))) (node (node (lf 12751913102) (lf 1080958479508570156) (lf 12751913102) (lf 12751913102)) (node (lf 4362592303) (lf 9298167905236374257692) (lf 4362592303) (lf 4362592303)) (node (lf 8523620447) (lf 2097403) (lf 8523620447) (lf 8523620447)) (node (lf 141304358953199) (lf 6789149506826970382372) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 135254426697816) (lf 10000375941)) (node (lf 8560118005452542083208) (lf 963882476215304259) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333810761) (lf 7896071250339426730030) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789404873) (lf 8560036922513145774088) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 86321394720901) (lf 3187075) (lf 1098987168514834502) (lf 86321394720901)) (node (lf 134702322573461) (lf 9371720687753653223440) (lf 134702322573461) (lf 134702322573461)) (node (lf 44535388905489) (lf 7527172407557188288576) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718443) (lf 130851279847436) (lf 17114718443) (lf 17114718443))) (node (node (lf 12147990677) (lf 900805692213452828) (lf 12147990677) (lf 12147990677)) (node (lf 105565532897460) (lf 7084324429206577840156) (lf 105565532897460) (lf 105565532897460)) (node (lf 1777753) (lf 1130531059214909452) (lf 1777753) (lf 1777753)) (node (lf 1144050111280365782) (lf 1153022669609173012) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 319523) (lf 1144009973803499566) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 7527136365566029725736) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 1130531062973005892) (lf 1925349) (lf 1925349)) (node (lf 141304224555201) (lf 135250937036836) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4765048839) (lf 3539277) (lf 882806687403638840) (lf 4765048839)) (node (lf 11068532865973856059404) (lf 1144031961552699459) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044953874296258756) (lf 7084369478396991160372) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906726059) (lf 8560117987306438590472) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 702640709056036880) (lf 1071986461069115472) (lf 1171471)) (node (lf 65424767508503) (lf 8264952072126085890064) (lf 65424767508503) (lf 65424767508503)) (node (lf 1990867) (lf 9298167925027583557696) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 7305649321597894688782) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5972877333) (lf 1144000075715338268) (lf 5972877333) (lf 5972877333)) (node (lf 1548459) (lf 8264952078723155656732) (lf 1548459) (lf 1548459)) (node (lf 761939) (lf 16845553686) (lf 761939) (lf 761939)) (node (lf 1693418338862825560) (lf 1153051256911921172) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 99517413499013) (lf 1080962874132160564) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 7379481350381815316524) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1130537661385048152) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 127554489745446) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92918464454791) (lf 3408225) (lf 1107986671322398776) (lf 92918464454791)) (node (lf 11142328850567594852366) (lf 6420169578360718196752) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388872717) (lf 8855355988668131672116) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 972852292208951304) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1433743) (lf 864770297789153296) (lf 1433743) (lf 1433743)) (node (lf 135801968320663) (lf 8855301925681393827856) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443482309) (lf 8855446073854818779212) (lf 16443482309) (lf 16443482309)) (node (lf 9224480056519836713138) (lf 1062927584633421838) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832359645192) (lf 1134999476013858856) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 8389107765) (lf 9371810766343270563868) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 1130534359494672422) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050138345532) (lf 1153022669743390742) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100616656707719) (lf 1144014369366499382) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 9297978762848117375020) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 8559919828922833928200) (lf 15906676901) (lf 15906676901)) (node (lf 3326247) (lf 12348686392) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p32885 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dbc2d79203227a176c26f8509239a1bfc1b48125057609ac01180b9028547363cf86fb239a1b228d6d1ab0c4a1e7c8ff51aba35646b2903c1c7049a008a8fac05323e9481687e8142a4071e841e087caa4030b740fc51ff8d9216bc3e5884787560f123e8c7d1108e10128f9c4df0dfd47a630d840587a610128e5c1a503420ecc0ab48af87a6017c203489f913e22ba823c29706dd1bf68f4849b0bfa0af437086fd0c3a478c32691e5041a113422d90471ca240cc7609025207a0434012861700a61d548e59009045a3f82823c20d0e9e1d34800901f20563ae4725822d0c2e014c088802523963f7237ed1e90dfa125c24882bd208e36543a691f3207147f60e286290bb5472e21591caa3f71dc42bc51f9845618a40328206a3d31b841ec85fd0d2e126c248849723d21bf4824861d0c9a479422d903f02f2394a37ec4970922126c34b85fd07b20af437091e90dfa125c24886970dc21b0c3e185af23e247ce2748578a397472c8f9807ca3ef475c43051f587a6101403e884723e722fc3ed51f19b3647be3a58d9ca3db1d2c6ec4d59888610a469242a99b5a0aa46ac46fd892e124424d86970bfa1b8437e91ef0ee21e848f68579227a0e243e684e90b5d47be3e286c90712463a8f6c3d90bb61dcc26f8578a3d70184259510fa0661d2c81a46fd892e124434b85fd07b21b840e1826504c2176c3b9910f0f421bf2887c7730d92443c37ec36f0dfa15e28f4c79f0c4a1f143648389049609ac0e191e78bb61dcc37c8578a3970f4c0df87f7108e07e43958406857b17ec37087830d320af424b91cb09f216ba8f2c4570c99472e3c186e10f861dc48e551e38c3a193a8f0c4f52309477e190833119250af62fd86e10f061a6415e91d0a3bb0e7c1df48b791921d8c3e9c7d3116d476e1bc877aa3b3164425043e787a20f9a200c3d30801475e45f88469e1706f40e7477b8ed21dea37ac063011d043608681131d6d12560b6816102ee3c2a15ec2bd0ee21bd42fd86e10f061a6424a849d23ab13ac2bc47798ed21de28e2c76906fe1dea15ec6f50dc217ec3c1869b0d321e0c37087c30b561f148c383890bf60324133849504c6355438c84eb0af20d9c15e83c49aab1dcc8e242bd857a43f4163836f0ab202543298d551b2235ac6c68d1f086a044c10f8a9c954b2c2431d8aa49aab34ac0b68d548deb1b842fd87830d321bd43e1858b238d474e15e836e8deb1e843b886e10bf61e0c34d869923a6125424e826304d216bc2bc836f0f9a1bd41e282bd0e31474e2fd86e10f061a648e8c5912309473e1e885e3086a0f9a8e6c24b06dd472e2488497239313bc2bc51c78b5e1f0a8e2c6f50af1470e38a878c81bb0eec3d540d981b2002406e51c18b220fb425051bf8ee21cec3d451bd8e221c2c2ed51bb8ed61c8c3ca478f870619d43bf448f8ee20ebc3dc87a90c4a0e342c6878f0cb60f3a244c4890ac2123a883c5830cde441a8dcc7710f7246de1d787aaa36b06a40da8b78a367165c3c743cf8ede1e343c786f30bf6176a1e6c1c30076180c162823103d5025e1e7835b0799025604b8007012946c600c809f02ae14cc2bc51afa20221f23f2c8b90fc946b681c90030eaa41228d5d1ab20021d4c81f51ab8eba1d4480551a987721eb28d3c1c505ee08b410451a58bca073a8d1c3b50f4d14ee26e853aa3430bfc8c5519f8bea193a8cec62b23371bcc17d8744a333164425151978246055a3d6c7710f5946561ec81c30092008a8c9c4dd0af146462c88578a31f092c135518d8c0a01241fe484390f6210a3fac8c10fe9462e3798744a31304941b751878b16461623784a0a3071dc410586290c5a1eb28c0c1c5041545fe2c787f0a2fb03fc146517b827a45e609b8022a2ef173c38c517581fe45ce125828ca2e31644283516f81fe06928b6c7710d8e1eaa8b5c1c50c5e082a8b4c38b0795459e26e850ca2cb0e341e5489d916222728b1c76f0f1d4586460883ea2bf18bc104486991a621a2402c8c7100921c64438870a2bb1f4c436482390e2221c411515b8b3245661c58198a2af165c25240d18b3203428a9c59b22a51e9e3b887a6a2ab20fc46088908ebf1d9c16e875ea2a70e640cc51518e0e0dfc3be514f8cb61a6a452c8a50db1453640c88b91191452e1258288a293187c32646558b7a1d02329c6530b7a19528a3c7d711994516312874091a31b6c452c8d111a622823eac7d5114944a61c09128a2874404461514187120f1289bc37d226d44fe0668198a27b071c0e4836e88e711cc2bc513b8ede0e5c34b8790a27318e436d51178ed2445a89bc7690b0e1c1c3be5119873a44623f5c8c70fd544d688f83bea2670de41ba8c0ea26304ac0d14817918e205a897c3dd07be15e2896d1050db944ae338825ea253161c338877ea24f0a5c891512586f20ddc5c3512384960e3c1b751218ed20c9438383bf0ef6447e8818832a23b06ac0da8a86a2370e7c1ce8c32a2330a4c17551178b0e1df288ac7f3222722fc3fb483991ba0efc3ecc7d9107122263e888890b7544463cd88d91027229c409510f87720eac3e2510d84fe2284406c8d31019442e0918022a213137428451078db21dfc882c8a32207231c462510191a6234287fc3c506ba0c0a87ec33b21f70e1c1e250f9871e09b2068c0d10fe30e540cc47d78fae1fc287bc4750961) (ReplayFast.packedGroup 6 0x193292dc2f90411495e1e89256a4b3124c2bc525780560fa292ac1bf0c3607e28d3c623234d494e426924903ed213e417884f23d149461e986170a26101a927c3bb03453c261d98f08a49b137429e524ba2c22122920d2410ffd492643d87fca48f173c36452458a4e15e2921d1d7111d4906417884f080948fe30b8517080d1f7643d87dca47b018c04943098c56019c20d4307860e0d8c184523b806e045490952398bea1942917c1bf245d47863c191e10d3148de0ab800b01e2023a91ac8b10fc548ce2ea85c9246314ac20d522f8c1e016c0fc42d783b20504169c2d706ba0b4a915c40b0a6d457e039915ea2db0ee48b652298ae20ed43d45227838601040f2521b88de12ca901c123028547362c486a38ab216ba34fc6a30b7e1a7a8d8c7bb0b653c0e3b48583015a1e3c33a8ebb84be3ae64658807914e201a405c83b10152316383877b118a232c46388a71146201c36c811104bd1bf6123827e831f3ae437e845908b6020c044808b1e063aec0c751ab8c0a07b20c8c2ff05f608ea0c7d1b524560d841ad83d9034606940c791ab0322026c01180d7092644c28d5d1b521e716540ca418f87b2048c0c780a30045063e1b0818f09e215e275dc35b07163aec0d280f701a60fb475f8ec49d770e2c1c3838d078646ac8888ebb21e646b604d80d29e0b1bcc38c4f039d721bf422c845b0112022c2da8f030f7e0f0c1c391ab1e0a444637986010e313c1675d8f0521e53c0e22c8f02a1a70d6c0d2507581ee008a784c2d5067d3c1604d921101ad082e1d983b704153ae622c87a31d713c0e9118f049deb0ec41804ebb9d76042c7818ef49e0b16248e64ef98b7a3bde2df86c89deb3bd477b87571df13c0e781875d0eb23c12781cf030eb63c22776c3ad03493ba613f876b22213afe0d481b7168e02b45c64897905e225a3e8c7d1111d3aee75d90db219e1d6c83b41cf837a00b412d81ce9d773aec869875920e93aee3ae875720f93ae622c845b1dda3ae475d859503313aee8da83ad079643f41e28339236a40b481592030ea2180481a86f30e32486c3c187bd2062489a75cc1111d763ae477491b5075a0f2c87e83c506721d5c3a88ec11d861804379871924361e0c75f8ebd0d9a3aec8da9227075a1ba437783c506721d5c3a88ec11d861bcc90d4ee982223ae475d92171dd143ce90181111d763ae4774c7571d813a8675091ad1dd13bb637e845b0106022404590f306ce0f641d691b524560ecc776809b01ae008c23784990af2049c0cb4eed87b216540cb92171dda068409191b1004543ce37e8089011643ca909c09b01ad48363b8876f0f8d43ce1f680d70e8f026c0d247438e8617243a35031a05e40c4366902c8dfb1164227845b07b2020c044808b0dfa43cc1c49213075a0f2c87e83c504620ce49199231245e4834136920722f248a2918c1a9036e48d41f69230a46b0f64135827306da481c32f85fd22f248d42489130a46b1b2c34c8b8d0f061314901523387120eb41e592330cce4834917826b048a092c91387bd0f6e06a40db8b5516da2d7c5d08b9f05260e8c392870706fe47143b588c51186231c46988d5104e1e642b48358a4670f64374826d240e45e49149227835206dc5ce5131a26215e2912c137241148361ec849b24621654913920d244948c645681a4a44f0f642ca8197244a13c409b85d70b9a1d04913522f832614040cc522d838a4866316820aa42711643d152118b1616ba8b9c3ab22e5480e819902d0eae40aa879c45921e61bf422791790b5d43ce0448083089e43cc37e91798ade12c2879d1b5072a48ac1ec91788dfb11641ec808301121bf42e990f30f4646d41ca859522f3066405c9179032d43ce37e865b0cc60e2490847a38b1216ba37ec459089e020c04486fd21e648742da91b52456480c1ca92170c4a0f640cc8197244a02e41d987a30046048c09392190a721d22879c4590dfa16d41ec80830112484c90e90f3236a0ecc912922b836e06d45085229a1ea065a879c4590b6a113c22d83d90106022490e91b5072a485c8799225003e44f42ba92278a6e055c0d15225872a066405c8197004643d609181a2a1e70eec0db81b519c2326439290f321da1d5c87a521d871248561d683caa4271bf4909920308b602240458389012e08c4136826b092e165427f80d501363bb2909d203232b0d7c1b283ca8dfb0f64041808901161bf48ca838924260d9490383c50462487490a52238b1e16ba416c359107620b2910c2eb243f235c40fc8b9103d48760d181232411486e312879f0e8148662738595026e142290bc5950a06065a90ac38907da45ba909d19507121bf4908c26d0462483e1d683c4a41316540cb51958dfa11640418089240647341ca8197033202e4904919504d948363b8913ca32b04dc8ca5209a39a0e540cb83d9026e481a8b7c26d04e6093406a4eef876e45ba776d10f02163bbc776874b1de1480e2ca8589236947fe1d586c8a39b16bc8dac1b7236946b60818eb6915b026c06a47859092230445646fd8dc217f422c844f08b60f64041808901160af437e86990f0a1e1c8d68231239a173431285af0f0e1e143b786e1240647fc903826309c24824905c4ad0af14826750910fa21e40b2750c10b02223a828ffc76f04d60dbc8ff80d50136027c25951ff8172065c0928022a39b)) (q (ReplayFast.packedGroup 6 0x3b6477087510eae3b948ce8ee29ec73d8c7d087510eae3ea48ce8fa690773ed430780570ea21d5c7e685e31f9e18f4448888f22c2444c41d81f91e26470c7b24fcf8da23eec7df8fbd26023f027e6cf671f9e46747e64fc3880a1b449214f17911e475c8f44f159f863c5c0bd8f149f8705bc0b88fc2a60704e409652d5805e4b52980c6f324314bfe0b18faca5fb00f497dc5f707f93db630f86509ed30e2c0cb45139ed2144c7b652f98766067a97bc09f01a94bd614c812ca5e71b8c32652f18c3e4a22933d2671f594bbe2cc8194a5db48e4286524ba496101a975c57309414ba64328840a5cf17f495a52e580ce44aa3ffc7ff03414a1e94383e6a5c7018c92f47ff80c61ffc005925ea5bf4ae49688506a5b74554433523790ce178c019889122c20fa23ffc06301261ffc91b82371f59470e16c91968fff48dc03192db247a023c92f810102464b7c08e87ff238608ac7d651c39f66156c2d18f9d1f6247a48e192dc8fff3ecc20d915125c2181c2ad8edb0b4608343ff48678bc618f23ffcfb71f3a3eec02b86d104f213540fb87ff10cd4b86313841aa5bf018c96f8fb31f6210a47db52df9f66106c2de8627096a11bc1fe8fb7086a3eba96ed1f709a94b6e031925f02463ed496cc1711e254b5e9249254a5ab11fc8e752d38bfa0ff2968c57309654b3e0598022a59b1f0404b52cb8246497a95fc58f03294aae23b84b2a5031b8c32952679f6e085c7ce5253a58616ba91fc629040d48de031925f024605bc78951e58ea63efa8e1cf131db63edc02c86d30c1a10147dc884924b246ee8b092bf1f5d46962c485b2a3070eec0d251518c5e106a89fc10b1db544ae310841aa25301a491b51078ed2441a88cc62525553c0e309925291a70e0c78142bd8cb60af2463c1c5230522fe1c1912a9173017c93348b187a648fa453c05f2501226e0de91a48f1f1da43c748998ede470a247c48f237122362d091ba910f17dc8f248858b3244fa3c0c7690f0107460de81d0831706040c543e387a20f8a1f2c3d107c90fae1e883ea90f70c3c88c440787a6101a0fbc1bf03ed1e5e3b587968f3b1dac3ce47998ed61e623cac76b0f2921de3b4912890eb1da48a8477d8ed21df2204c3d308111dfe3b4877e8f371dac3cd483b88724afa412c83b10491f9e41d87e690bb221c4424855910e2172417c88710a91f7e41787de909b21ec426482b914e20aa42dc8a710b5214e453885290a322e4428481991722062414c8c710511f3e46387ce90b3231c42c465991a619622b5c8d30ad5206e469881a90cb22c44324005917e001232cc8990cb120ae44d86588b7722342dd456b90ea15aa414c8770ad50d6641583588f9f20a41ac40058f9e0012964c5530f4548ce0389232a4ab017c92a430987b60c22105c1c5041546ae0e191aaa3f307148fc51f38ee647ca0e7c5eb039d47a602f91e8a3671dbc8d951b78ee246da37fc7730dfd094e0e382528f4b1dc43d247a98ee21ea23d5c7710f55081e0e28206840b071410241ed838607b20f5c1c303d5079e0e181e683d3070c0f44203838a080a332c7750cc91e363b7878c8f171dbc3c547898ede1e2220dc3db08350a8e0e482a283cb070c0f247918ede1e4288bc385222d0ff61ec83fca53718ac94d51a780de469a8dfc3b5237d03763b880dca2d701cc8b5518d87b2463289dc59722754b1e1b4836506050d061a0838706854b1601185cb040d478629a919c84e717ec8f0426f84de0d7c13952c38ade12d2960c6bd0dd14afe01992a2a57b114c1ed852906113c261b1835b1e114aee01e845ea57315bc25952598bfa4962893c3b1224d496e032822b24b51ffe41787fea56f1e7c3a15265842e4992178c2f106dd4ad623784a2a433189490c52b3807a116491e52b18cb643da920c60d2481490e921863ca55f15cc29e52ad88de12c292dc1c524b54a9e1e992a6a557491c39f526f837e09e40fb43e987a20fa20fcc1bf03f149960df860f24dd494e0df926504f2494a90cc79f0e7d0bfe03781c505fe4862954c60d0809457e0e2915e81f303e401152a78a2a101a952d273023d4a8e1e885e307d121e628c886d8ad621b445c8878a2bf0bdc8af52a1813e15e2917c06903491fde45f87f7245d496e316925a912f1f7c44b863ca3531b1c8d4529fa4c6142a918c07124614a762768578a5370f6c038853508354a662c885088fc722c43f180e4a52f11bc2bc52958072024a949c251050d4a460738022a51f1ed42d9482791a6209c1ac44a78b22129a946c4e102594976310925ca5170ebc3db83caa5131bcc39f52878b6e1012201c3d308054a1613a80e4a5070eb40cf528185b6495293fc039011d49f63a282d9109f017c42792548a1f07148af450b8a1615b4287526d80be49b2427c84f0ffd49ee1c4826aa4f316548ac52778bea1b8c8f15275806e024a92fc15711830ecc0d2483f907e230402f925ea4c3116c9305273895615e2938c2fb02ad49be16d81f8a4b30f640219258a4db49449248618a4d711bc25a4619837e186233cc6570cf149a62888742a46318841ed84512461499e1e982e5247e4954924d2491099496624d83fc8933126492c525d8bee4972932c6130809222e460888b0b7508260e28208a4c7188422692618bee194292fc84923d148060df80510c331864900525d889a) (ReplayFast.packedGroup 6 0x31c8ad539f848e097a9cec6750b061e029cdc39922c54e662c1878ea72f11bc24f5395877e4e4e1a782b4a7234894011537788ee4dda9c7c7330e7219fe344867f0bb54e361d0935b8b424d6a9c5c3a10f314e260798286a6831c1c9b3533fa6261472451d3410db2159c99f88a2a70f0ce41e253858c721b729c1c293062a4d529c0c1d305320b329bfc59f263d4d1e1cb9346a6f303049bc537d83a60b329bdc6ab0f354de605a8022a6ef03a4052537590364dce395887aa6e344d43be41ff83fe0c029b7c66f26db0efc88f877e9047208c1755311a62212129b5c6390ec94da63d885b0a6cf0a4c9aac37f26a94d1e2c69346a6cb18a41025359872a4d629b1d1010f354d8614e928ca6bf08447ef53478f764d1a9aec7bb0b694d6e3918798a6b3163c9855357918621d29aac2b5103223243be535389ba14e29a8c0c522a54d3e20a85daa69b07c4174534b8d564d029a4c4c5220d4d1e3469162a68b233442e85a8a6871a3c0648270a68322943cd533f90b2122a99ec7c10b654c6e1db931aa29b453415a533b91aa4ce68818874a66f0b541b4826ca66b0f141b2826ca667029c0c55331875e1ee41e5532f827e065a996c76326571f4c46b532987560f2a993c12f264b163c7b453238e5e1e62990c14705d54c7e1d287250f314c761498826a63703bc0d253198aa616c298bc62304094c563e988c8a62721c446d531190aa2332987c60303cd4c3646487d30ecd4c2e06281989edf09ac12786989c731414023c04725a538761d4833521f5079602281e49c3307ec143405b8b1e0662027c04f00b6017c02e8e1880b7013c71c805b1c39013e027805100a63dba972c45525c9442e034910a83ef186c0fb4edf80d63b7a1acc27f10260d623ffc06b0ffd4c26413880304bd4ba620e83e89ed7011497446f78be23daa151c6f705450826302804904114c1e0228603059607aa44bc60d086200a42f28896a60b094c1b74897912e01f2979c5250af13d9e13c8f669f8718247e1444d8bee1132974c2330bf24b7e16181eaa54f0aac95352db8bea193295bc5f107cd4a9e2f781d0a3eb184c012810f23e94a8e31084510ca1113622683fc840f18bc103529d80c20682948c037022a48f40d052878a22156a8aac3e722aa18f2942c061022a023a93ec60303d549b601d8092a4cb0eac87e5243822a068291fc41d011d3c5e78b863ca46b00dc04751f98c3a4bca893c03b04dd0826104820703d6449c0f451c38c0a07aa8ddc389078a46861b28270a33b18140f44fd78a5606827e9c06301193f3e01d81e49f9b019c22a80909f5705140d04fa9807a116c0484fa7822a02327b5c03507d13d9e307821903ed3c5640e82ea9dbf0a14314918090c3048c94847ff850a48fa3f1c3b303451d560a480228e4f4b6c96a451589ee4a72289c05d254d100e31691a08007000c76d429f87520f1a071c02f08fe134c431886122c2475c94340e18da23eea040c29f23e501562b984b480070204070925b1dbe01647d987ff083a000c22e91a700aa212c20284030e4e144c28a8fd280ab01941158623040e09d408587e280073ecc04080e124b608ac76f805900ca1ffc20e875508b23c5431491f9041209d417b8003080a100c30687271fad000e08580591092212c8b0923500aa038c7b58f6700064a8a3aacfb50eaa0202070c7ff01c211747da80e582f63eb2070cfb70ffe02040328edf01c23ecc20e80e500b21834202884b246a042c3169285040d03968f28fac81c33ecc76f805901021ffc20e820d045e03847da84591f6e3ebc7d6860d0ea61d642028fcf23ae3f32070c08101c203927b1d1f70809039611780e49e2b0ffc25b4f038b8e1a62072c22b02f63f1202ac05501c93b7e3ff8edf0ffe02047d884550eab3edc070c75d0ea23eb492d8fbe81033b6c7ce8fb301021d543ff841d01c2117422d91e9109648d40858fb51f5e169c76e847d1f72016407282791dca3eea070c7ff083a02047d9810b1f6e3c0c7da84591f5e178c8f4884b246a21248b0805901c13c0e7db87ff083a02047d991e91096219408583ff0a7e169c22f8edd09aa11ec36586d30da23ee47dd8fc10bfa196c34c87830eae3ef2040c1a10ffe020422e845508b6018c96592de81031ffc0408edf9f62114c7da4081834202047d88fb70ea21d5c7df919d1f7902067d9810b0eaa1ffc9338edf0102068429f92cb1e293b9630e85f30dbe193a76fcaa10a823b7a771c47d239d3b8697484d281c3038400183e89dbf14fc3d18aa29dbb47a48fb84d09db30ed41b7484f8b1a1e22179c2f302ad1fde02d92648eab1ffc20e820d0fee117422a8643046e213c7cf8fa10eb61d547d38fa91ec63eaa427c84f1dba3b8476f875b0eaa3b8c77286f324f9213e7da8fb11f5a49b43ad8ed88fef1fdc7db483b8b12141a3fbcedb1f661ffc41d87f71f3a1ffc1068055083a3ec445c8f03109e3efc7dd82d9256e3f027b1d301096d1fde20e8453089e3e747da820d0ea21d5c7e7860f1f5e3efc7de88670c56462c44782d90fed20ee76d8fb30ffe08ec41d8f651ec63e727e6c88f10cd3d8e20e8f63010608347e682d9232e3ec47da8f1323d211648dd88489f9b10744278fb09ec708343a887571db33efc02b8fb11f7a3f0478193011f7520ee041820d083a114c2278f631076))) (q (q (ReplayFast.packedGroup 6 0x45f635e917caa070ddc1ba8b46aa0307c47ec8725040a402aa7fc363053253f683a81a4a9f7164c3c853a78e4a4e9a174c2e90f2d53e63128748a97b52f429c54f78e361eb2331c663014153d689783cea9e7076416654e98b260e4ca7454a58e3652928d4c71b235153c635c87aaa9df1ebc8b654ed8d1646caa75c3930d16165ca74c7150f21539e0f88222a9cb102c25b54e38d7a03fc93554e18392530aa6fc48320bd0ee636383b8a9bb1dd4127836e90ab215424454db85c209f2a6cc671048e097283ac0fd20e914be935846f01fa14ba174c35504ee0ba207dd1030efd03e607d80f8a9af3b9c9ee8fd8915b077c45654d5a1ee028425b54d3826a04ec01154d18b22528a463c3ed094d01ae463806b0349533e0d1913102ad533614d86fea997298453185daa99319c460a54c78b06161c5c643b9877245d2a62c4750cc9530e14c8022a9831c0416a54958e725252a5fc591093d52f62b984b0a977065ca5d8198a9670e7ca5954bb807e035aa5cc199032e00fc90954b7a32e0b52a5ac34303a608f2a59c39d186d52c614d836ea95f17042de8744a95b0dbc89e824f0bb550ee1ee943aa93f0e3ca4f54ab8032055aa54c0612495529e1aa827ca94b051417554a387da127a050c0a104a552860ef826ea93f09b4a4ec2b906dd526e1dd87aca93304fc0cd5497858609baa4ac7330bb551fe2ca947ea927176c1f684df0a09524606f81a4a91f0ecc1b7548d97424cbe1c8932ea25b19bc262912d2791522e2b9849ea79319bc9e441db83b6090aa44c6b10d6a176aa43c391032d5166125826ca6970e9c9a540e3883e038a177c42305dd515e2149456a883183ca204fc388523f0a393c4350e4d4dee1d3937a8d6f11bc35b54498bde51629d4c05328913d9e19493a8912f087c44b476d80a23d9a179c12905e519663b6865890571db44155323874a4c8aa42c58b25694ade01a92b68f3f18943cf41f780be07da9e9c38d27a54c2e1ca930aa65f165499753698b1a4da2201c52d080522c602e88b0a2430de48904497a26a471215fc5ff092d0a8e15f82a2a33b01248ce53cb871a4f2aa00c59b28014bf622d92fca2a301cc8a851ab809246aaa41d18d24b209aaa40c199283e035aa3fc1970332026c8bd547d827a066a77ac1fb1de94c8e2d09322a8f70ed43d452e7876e03fc0d3452f896215e4315852f08351ade97384a083fb07f435b914aa8f31edc8db54778f9a45b297cc15325f116b62c585ac85c344043cd87970ad20b84413547586ca0d6c136547381e20462a38c7bd22c951be07881a49c330ec470c546d87424d2aa35c3bb0f5151a62af855d07421c8c99f8798a8cf1ae406e522d80d648b2a32c5990331518e34b91b2a4970eec0d344978082099c0f644918922125c2bc42ef8c1a00ac2f1854924960fa2176c2ef069e0bb2151c12505455186972845525fa517e2c8846f23255176031919699db15442a7854919d9516e2948742a8b30abc0e8545780be3f0aa2ad16128a1514e0648698a8a3178c1f3479f8cb61e7c37086c8a89f0104a2754398be650e2a27c5ff04ce07a2a26c71505a9512e55680af15b551262128404a88f00fc06d5445842201f2a21c6150da210d41098726a883177c10c863ca87f161c1c2877e840f01cc103543d900e20da8fac42b23e950ee1ed84b0a8731b9432754378c46193a8bbd1770d3550d62f9869d0b8e1932a19c5cf0d41225e0298896a863014c203542f8b8e1a82a16c2dd175150ae301850ca85300f401c8506a84f3b841f348438a520c121f5c84307d52266045823c8d0f164c1c98898841318bc03982088cfb19f434385daa84b207c41a46618cc215e2a11c1c7038a0a1aa10c5950146026c2bc83610331507e8a9803f27d150760a581510045506e26e85550a0d0806100823ca8330944146541787b20f7424f54158d0a19ec2ed470d8e1a1c4c2ed54138766054c0d154118b3a167c66d540f8766053c0cf51c98732166c3b7868b08de1e448e4849ea81b18fc208845ea8174abc25c5409875a0eec3e55407a13e3a0421290b8a723172c2e69390a80b107c21b8e58a80703b420b84b6a8030e643c6539b8b364e6a9ffc833077d4fa62cd93e8a7fb0dd49cf53fb9c663f5410c8fa4851f1b1c145c28f06ca0a2a9fcc0f30d7a0a323c7c57d268a1e3a9fbc68b093d4fd60fd8306a7df1ed435dc6bb27dd4fce38d8302a7e30c9418d8c60a7df0ee43d553ed818e454a9f5c58d0f6216ca9f4c399032d46c62c691b0a7531c1c1c186710ef623244658819100e4ea29f3c0a7025e4afa9f2c0c703294f2e2c693ca840b18b410253e38afe21d2469c24711a504b6272812ca7c3105c90d53df871a458a9eec06b04054f6e1238673015e097a9ecc58d0b654f5e28784b6a7ab4a6c8a88302a7a70ebc3d983c8a7a30dec0e68329056d4f3e23b80a4a79b17fc0f453cb8f7e458a923c5c9248d4f262c1877ea78f19cc67553c589fa16c29e1c58d0f7e16ca9e0c38707914efe39193bd916e445a9ddc76326561e629dcc7b90b654ede7e09053276b17fc0f353b383e209ea9cec58f0b65451e9ce914703154ec62c5928ea75f1f0498cc58926314eb646b88c9263e15743bf53ab871648229d4c1cd04ba0d5415953a78d561e5a9d2c38b07914e8e3de8096a743180c2ff8790a2b7) (ReplayFast.packedGroup 6 0x5776b0b962f2c6658dc04b830d2bba3bbcb1856378672025ab1ac1a9168d58ce0d48b9eac6306a45aa55dd86fe58c40d48b472bba56d2b18c1a916d958be0d49617173951f62ca8395019651f2aeed5f511854ede1d681a28f3b0e943ce4e37839a4edcaee86711c6d58b682c917720a54c3e98793b50f1556d633895b4ac5709e47f2562986e60ad2b13c67122411b5e30786150dad54161bc934885d344043b5950505d158961bc877e9e1717bc78556238086484aafac37f0ad34404afa8569263d5886847908d2bde1bccaea5587a29a561ab0fc59523255876adf9234a3cf18ac8f3561b88de3554a445619848e0dec3e7561787164852adac7070ef5561e1bf8780ab0b16f42ff9584a9930c4c15a48a599ba310435588a5274d097640287cf054e0972680cc0719be337467095871881307ea648d01183e19cc68854c9ab6a19bca6455b5ab6a3072b0ad13d0b322214237913129f9518e1cb9462ac270e5c1b755378c8e54dab08c6b92935583e2ff8698a673157499c560d86260baab05c5910af2124e249850ca63b0e8c98e56098e0253ea8a5c3970d2e573489d46ff8762452a273c4e70dfd581e1d2879d0e5e051c9105423876e03fca11560583aa08f28b9c0ff22e5580e2c99162ac031a943ca42b186260ac2af1c68d0f7a578a9c3c3a9270d1e762d0879cabeb0a4cafa55ff86fe4f22381c7031115455e0e181c5047502f63b7859708de15e4897913b0d2e138427780bd22ad57f601b80d4817b033c05e87552a7557ee2de86c8abf3051caf055f787120f2aafac76b0e4a0ba2af9c6670db132e61ce83a1197157c602080d2aaeb0eac9c346f9867211bc2bc80ff075607ec87f957505161be4362873eabdf1bcc3a05509876a5422af6c3a906720f1aaf5c6210bb557a62c983ceabcf0cc463655e5873e0e9c67055e38b264f7aab9d573186e0e9462e46638aba03ea141c2830cc543fe0fd83ad21fd57861d2872f24424c8aaefc7b70d7545de2fd9176abb717fcaed55dd9d8a489c7e055db807607aaaecc5f904dd057e14988d511ae205c40f87d3056a0bac0af8762abaf00e40a155d58b7a1c628e1c0492385574e2fa8718aba3002c009808cab9f161c9aa55cd84e209b493ec04124f9572e00d800d01a957261ef83d90a09571e020803f05995536686954d19713436392872b1a19571638d82eaaa4756fca9180d684bf0dd412f55c385a2011416755c1807208e2adfc011000e035aadec743211d12962c884a52b7715cc28655b7864256daadcc03d094d56de1988c989d3f1c8c74f55b58cea33faad9c55f0a3956c607f846f0d8e12d29ebd3d70515173e2e785c70e8956bea97935eab5b155426e917187da45c2412c825117956ae23a9192ab533ae43bd4eb3a00a3eb412d8eb28f3b1cbc3ce46c18d821b142ed55a789ba15542c883ed0a091d560a78754a9631dcca5855a58b22464aad1c46f238156862cb868b256953d62cd939b29ea196c06e559f8b2e46cc34094f4ab3b52a4047452fa9361dc4297559b88de1ae425a55998a923352990c72b2641565e26e850d0a12155492c5595a6261462ac9c4e50af153ce1c8813b29e553f689794fca69f12d425b8475269d56460a3933eab1f44bc2cc8a46ab1b0b3430182d0ab0f1aacac38ef920ad562e0388156ab1311dc06b556f88de12d4358956eab0f19c43559053229e415a0ffc3b303fd523e14b948eab0b08ec12180652301560e2c9868b0f2156062c280ab1145536e1d3880d29b50ba61d1910110360ba44135569875e55a2abfd2b5093e010c8d6551d852e547295bc47d256d55f61d386ab04fd55ee23794beaaf318dc36e55778e2e1c3ca44557582a6069a87dc3ad21f555ce1d183a7197155c61d787b7078d087610e8fde9c7f15dc051847526091b9e2fd85f50dcd38de60f80a9173d38a671b8e29043a38faab7c4b50d6a176c33e8601093d55b62ba85710a0d55a63db94f0aa631874a9848a3898a0e9c35588a2aac3166c9f482c70f214d7eab08fb726be3932ab0d5610432087c7ce5513aa2655a2a7ac76f28d6037431294f4aad70cc4ab4c3331781559e3928762a74f0e8c9d3556580ee551aab1ce551fca08447e05545871e0ae4aa255619c56084c71a555f871e077ca92555d8c521b22aadc7ab0f521afca4a55598f7a1a1aaabc0b90149555683a81a0aaa7103425b555184761b9404b54c58cfe53142ed554f8e5e051c712554d8e4632baaa5c4231ce5552614b8300a953018ca54554783e238d2aa2c26106dd48be91781a2aa870e3c09d80cb03255506046953d0072064aa9fc8c322024c8aa9ec037011954ee83a819eaa73347c6c582211b2954de32085daaa6b362c6b882151a3d54ce8f1864f2a63187c3d647a78c9e478c30f87a6aa5f187c3a054f78d4a53daa96c3a726b55436355866f098a441c36c834b11420694406950caa57018c0ab55298c4a491c3a05527903e0bb2a92c03704d5548e0058156aa430eb487e41ff829e07faa8fc5a126f545f6125917ca2470edc891517d876e45f2a8ec1530609546e0a281a2a9331654a4c540b80de502aa8cd2d10a71545e0a3872f05d954560a881a0aa270cb418c8bb880d70eec03555118532048c166550f86d20b52a86c0df04fd542e1bc877caa131cec3d655078d721eb2a82c5690f31)) (q (ReplayFast.packedGroup 6 0x52c43a0566581fa03dc83a94c309c2067414c56638d1a53a2b30c5a71c5e2a7ab2fc90909762412b2ec3df0baa172c3a08536acb7534c0cb5659838e09b2b2bc5ff0d41567e54484bb150d5446acf902e953f2a7ca888a9cacab166c8a9809b2901594e2fa85f9059d59462cf878eac9f40ac72590391fba044c22182191539593607f80fd034612c41798e3eac970cec3e34b6b8e4a2daab24c7d30ec9591e1c780fd075a481ca61532b835a2a4c9958a82ac8b0e4c3868790a2cb0d940d1410da2ca04340888df8ac87165c24f44e789ce176aa19c5c12865509e23e85e9284d59065548a9926574dfc9958766ac7f166424f563d8a0e142438b83fca6070b0c98156398386071411f4fa183863e82ae3d5c701b54cde46293368187030c011562d88de52fc93184b0a6074634b16429985324c0ab1ac5c50ba61a82a17c5bd285d580e31092630ca2171438b850b0282580ab19c70f0cfd13fe27f84ef24e558c601e83fcac5b0b14286559985865662b11c70f23e5580e09c802287e311a41f683f10d4147562b785730e2e17dc28244f589ea4752a56ce2f295a52daafac52d0ab506ce0d98a9b03622cb20d9c1bb036629eaa5bca9d03622cba164c56f0ae6141c282814102720b24a5b54df898632faa56ca9f1f3d5276a4d83bb2536068a99bc7b71feb4cbcaf44fe7871e52b27e8c35b0f593f16a6f90789f47024c01b811c9f43071411c4f9fa16e433c2188e7e9db30e3c99b4e3d86c60d6c16a4e3185320b52048c06700760242160c2c1293938b63b882971db138a67188e3d1c5a084c10f8e289c7b38c411082171c5138b671682191f3d38c67188e3d041e086c7144e3d9fce084472f4e319f8a3e8c10a8e30953f132425d8a9e9c5f3f447178213043e38f2717ce2f04323e827e8cfd11d1a08447fa55e98b4606e48da81ad1509579e304863cab9f0da41af82d4ab6756cc7ec8fdf044238d2ad9d5b31c9a085c72155b384320854801550fa2de09bc136803f2a1d567e75b8483202156668c682c50a15563e2bf857d19a15606b118506aae70e44a61d13d29860dbaab5c067023d40ee13c903aa8cb031ca32551189862f22196c32d06322a62a55c54f0ec915362a680790992111a9d2c32115cd4d3600894aaa61f074ca8851bf897a55e2360c4b50af2137c3604839874220e49ad47a787761e9a77bc3b328dd2316078918286234e9477b916d236e1afc36194f52c2e0c421a0d5b310e90c4613f8aa3159a2b7c1d787a90e3646dc3528a8d06822bbc1888293074607c49a6881d1042440c409827d048e2ae41c48911121a53cc89b8b2286830ebc3d4871b237e0d041c4827f15462b7c1948b19151a24444868549118a53cc591434184fe2c84551863915be2ae40e68f6716460e3498783411f6d3bdea7a8ef6a76b46749da9227094d53ce2c991bd0f193bde9d28eef04fe2c845928acd0d562a8c31c90572096478c30e8ef6a74b53d4a79827f274a2bbc56f83152c2e2b7c54691b70d7e1b0c9d28aef122224341d787a92ad62c8c1c695e8aad7161c149870702624d529d2d1bf16320ce456f83af0f521c6c2a493a506562a3446293d3164553ce04b830d067253d4a79550da6f6450c9e455058e0e573aa7fc595261553d61d6946ea9e709fc5928adf16422bbc1498725074a0eb40d18eef028a2b34175921f274d4d5e1499618a317489c0f2819285fb180c38c42a38de61c642de918a84ff0a8cb0b827f05fa0eec0d1946b26ae55ac17d900c85fb0bf49abc2a32c2e56dc8068a63a65e0cfa17ec2a32c2e09fc9e0946b0776068c17e814905f6460c06e86a50ee2298c8069357072253cca5bd13d20e94f061dd8771073244f4a7a4a63ab1e29a4531950514294d5e19595e6a6530beca0e94ff231652da151c2a3236945960868e48854709fc15183af2bed340601d808c918b1c1c9de48a5895e117a151c2a323691e9e3b8913d2b3d0d061d7838d0f4e17d42f9878a854709fc1d79165236a09fc1d7946b034658cc46282a3068258d413f83af2c622294b1e48c5ac6658d41a0867104fe0ebc9e096390e0e58b2452c0dd0d4a091c338838311890d060d48b9c85474ca404b82fb068109fe13f82a3036a3382151d61704fe06a45d0427f836a09fc680950d2736454c13180b90cce4fa4a00935719ba518c66684c5072e284450a876f2ae63264151836f076e2292ab9d41f07661d540d1550d9dde4d5c6808cdd04fe0e5ca318ccd16f23104ac086672c0509fe9ab8cdd1a02301cab983992a1a566464c827f1dde3102acccd012ae64fa4a0093572826566427e9040abcb07345e05573a6ae46d2a86c6670ce646cc66654a783e20c7ca53934c84ff091c35583a5274e236440987d504fe042c36c53579a0248561c69214a69357d49ab4e3790724c8a680ce371a0206d466f4d01ac7e543471b91b51a020344b208eef0cde160c26295e52ae61aac9a4550dac7e38dc8da8d0101a259041d98eef2a1a57960da8c40aa1b5794a865641836a3332680ceef1c6e06d4680563f9c6e06d466e511fa23e47729a4c8a326921b64081834b221938de90e8e36ac5f4cac3b255ddaa36578271bd62f2bba585c1d68e372c7b58e4b1dc387079538deb1d9635054a38dab1dc1a9166957761d695dd2782585cb1c53c186764f02b1cc1a916bd) (q (ReplayFast.packedGroup 6 0x1ecc3de939715262a3c1f684f9150e152c31b90cf28be4bc4545872321a912462c084ff057606e4542838d0b4a1dbc2af855d2366517c2488a8b0a821be454987b30f4d1be63b786670d162a3ca2f838d269629fc37c8a7b0c7240b237cca8b0e4655d45419591264512462c084ff057646cc0dc8a850b4a1dbc2bd945f1516150486b86f909d2124237cc58109fe0aec12a91b30d1615ec0dc8a85071a55fc8c2922b0df21934895861d25591be62bd858109fe0aec2d281b9150a46cc3458a8f1516150486b8667071a55fc2be855d083a21c422e84510f661e0c5498723269629fc37c90c1214e3a2487385ed07c600ac029883d108a475c3ef91e900fa3fcc10694368df316040dc8a85057621c43d9857b09fe0e34abf876f0e86187c37c864ea1af1a04345838d2afe238447290d70f661e0c549872321aa187ca49864ca3670aec2c081b9150a0e342d2876f09fe15ec9cb91b30f220fb427c87b30f7a517c5438a93151e2a2c2a587230c6e435497890ce91770c3c1df48718b0213fc2d282bb28c61a1c45d8a81065621c245dca8114fa29ec9da81cd1f6521c62d2908105760e342bd878d0e0216042af855d06722a0c2a790d70aaa2a2c39581470ec6147443888baab3f1b0c2585599864a20e2abfc6910e221e42a63c7230a410fc61f8843d0862403a717ce2f12dd43fe19c90fe85df014c17754498afe531a018c031289155de0148fb284e713e413942e1874a0b82430c06910c14f5603893d4aa1f170c32854e1874a30c2a6ec52b265153561d0839f073a30e281dd03b1fb953161c1877c81f70de407d54c38022001c06d52c5838a4b12a5bc1f11fc552b60d9949f81e2047a780c4fb297d380e089810b1c05041e74481071e0152667d08650a79b15dc25a532b8dc612da994c071083548ae008800701a53f5e31785da9c9b010c1fe4e3986622a6a1f8d015084a4082127c5db049e53120d9c1b3266e168c1f886e129d238e2344ce4d1c8a108c72343f183661a241f885a3096e3f5c2ad468983660fc434493370b4638e677687c68d1353a438a85930d161b8425a85731c72103a1f8c1b3266e168c1f8440f8ae615bc28443f19dda1f1ca7487150b261b8425a84b70ae6102c20783f10a12112c28643f18272472a167c3930f210b261b1835b059d078600c800b01ad06ce164838f0d120eb41e28689075a03f407b81b30dc20b241c793030d6a12b499b833503460fc42c894bf07ee505cb0d83f9291253840f0932923e50fc60d98689075a068c19a933705921b841c7932f01fa1ad425784ad0dc622b41b693cd07e20e3c981922b265655da9e6c46708c6155427994cea4575664915532b804259740ab53038386596294fc1b703722402456c38f04da22b4138522b871e543a8eac59b0f210b260d986e1266e0b2487d94e90b461f1a54fd5b3153d0b26344833b07820e1c0d986e1266e53a4997922b095e1b8c07e81a323aa0b22344c1b30dc2168c99b8688a45712b42c8957e85930364086854f035a567c16451d588ce118c2aa919d09f613e417982d4a3a74d7c1608d951a3e45be10c8d709fcf15dc2584e3f870e211a15dc57f0b022a420d9c2bb21f64cbc07f82bb266e168c3e3920d072653a438a85932cc619ec89786e50142523c0d98fa11c7d06ce9ee95b3036538fe16b96648e1f0e44a4c4689a9d21f1a14cc4e1053113fe2c0857d15110fc61f881e109cf06dc0d688e487e309bc8b7826d007e0db427a8ed883c307841f842c994fa2a24549965115210aee07f93370b4650ec15d838f2cc61f1c1e083350676068c9ee82c909ce1b9427f855b0a5614b425886310aee44f433f829b8536588a27fc689071e03f42aa874302ae465c179801f09fe0fc438744ff881a18c2273c2c90a7e168c99b82bb2cc61f1c19a833b0782068c1c7943b265e03dc18686e90c6658b491884e722f212c42ad85730aee052c981949f2c8e0da40a082d50e0206dc99542c98b464cdc15d96630f8e0f040d1833b066a0e3ca1d932f01ee0b24372868f1c7e13fc06a803f24b2098cab691d30a1513feacc80ff27ba0e3ca1d932f01fa03dc086826b06d20db40e38fe7283a050402582d509fe153ca564fe7861a055c8cb854f00160b5471792d30e025984a5b96411cfe10f484e4e3f8d120e3c07e8467081a102c1f88157232e0bcc00f870fac660b52164c38f287603f407b86e92c5a139cb019599096209bc8b7857700860b22273c38f0c7e19141f8826f22de09b401f836906da3b643878fe687e30e3c07b81c303be0ae4162941d20ea53743a184e6857750ec99780fd01ee03fc2d18ff5070e1ef41e083350676068c1f891d52456156c29594d5096243dc2bb846f1c7e1a84a6182c101b20aec2fe804aa457068c99780fd0aaa055cb26919705e6002c25591ad279a470416a871709ea1dd435051d587e23fd419d83c103460e1c99786e92c5a48c406c964d021a15540d68a7b150e567c03d8e4887e33fd419a80ff06764f741e087bd070e50ec07e80f723aa1b941f8854f2c9d0fc623483f107e61dd432f94c2a3ab3fd419a80ff06760f041c3932f01fa03dc18693370dd218ccb1680d9021a47542a7929f0e024caa8ead43b09ba48acb0184b10a6e47547b6522b8c7e48aa94fc1a301fa59348cb929ea4571374205922b29aa) (ReplayFast.packedGroup 6 0xb2c6bb86072b22089c0e181db05961dd42bb85710386100c3058d8f1b3a365c1ed85ff23cd076e0ed86d31b29076e2bb85710cce127c30387750ee60bf423e82ef03b6176c1ed846314510bf66d08dbf0eb2370a177c5770ae2199c24f85b70b7200ac23e83e71082227433b8d950c160bbc6e68dad1bea3f0c3ae85291bbd0bbe38385710ee215d46418c750e4214142aa8fc31bd21d646d842cb85de089c6a78d230c5a0b741148d2b0c1a0894690820d0ee61dbc3ac8d311a6a0bf41658d691a321b2c91b4d4f85ba0ffc3ba85770ee60f643028a2da3fa12c2316c2dd0452089c1778d2b07fe373a177c2ef08070b741148d9485df0b7417795910c5a100c3ac875d28891f463688d9888070b7417795910c5a089461a8db085df0b741128d8b0fa20b7451682ef0806377c0b38d670ea637d46a3c52d1f85100e16e8d4f0596100a3fed1610ff9100e177817302ce354c6a384030ea6356a6a7c7730ede0bf2516c7d11b8605f40b98d4f1b791f4616e82250fa21d646d047d1841a0b7411284310c1a014c3e88a2c9f871dcc3b88fc2945b183443387590d9628b27e1c62d0e7d0b7616e8d709b071dcc3b883c69b030f640e186050ae21dd42bb91e71b0635d43a58d8085bb089c16e8d1e9b9f356469343c78c5614a439f42dd878e373c16e843100a249023fec5e31f850b766e79113111e0f1c30782dd041a070c6ba87fd07b21814ac891ed240317846cd51eda3da110cb0d863ca3db1dd42bb85711b8e375c8f391ec8ffb0b746ba8dcf2226223c3fe87dd0ff245841e3820d286e4804221922b887a36da900cd8d0c1e18f4028802b28a201f42628d909f8710f492b4dcf841a0b741e3860f00a207e416c87730ee235d46cd874b0eae36746c9874128b6373c6c74d758ee61dbc6ba4d85ab2201446c78dcf1b0a366a6e7c5e10e9636743128d991f8636426c2c50309f2352c0ba8d929af31f6c8eb9269115d35d616282fc8c8710dc6e945179b9610ac6e943c785ba08cc6ca42dd85ba089c12042dd9aee362c1b0836706d60b74320861f0c860c0c28b8d69078e477a51ed3f119260c546334517838617e46b98d8f085635a46ed42dd838617e46b98d771b16145c11387750ee656442ed82dd1b1d280621b8dc685bb35d42128d791b3a0dac1b38303041a1dc416e8a010c9628f439289ec940335a46c242dd85ba28043918db29af335d4212820d0ee61dc439f87410a2214b416c8db302fa35e26d9d2d7115d35d610687730ee235d430d8db31b8a1cfc3a085110a5a0b64a499255249250c26d9cd750c3608341b3836b0e36480416e83030ffa21343b88a0100a61c8c203842b1b6d35de1138d1e9ae71dd43b983db2bd535863ba85770ae237146da8d5d87b6479a69bc025004e34da659c7591bad30d63a5964709f236b2516cd691b6522e624183e68e9314a43a4451786d60d9c1808227041a15d412093cd1172181c320861d0c4214f428b8d691bed145e027836706d60c046c58d8f06da0d9c1448771145a35746bf82df0a2e27c465986ab196128b630c87fd109a48ac6af49f1986a1c8c61c48b983860dac1b38301044e09042fc93cd0eea1dccac885db048215d41ed853d06d60d9c18088b9145a35cc4f88d331b9e10946e249f18ee227c416e82e51ac135ce68e8d77084a35d245cc3db06d60d9c180820d083a192c45c8d691b0a15d41ed853d0ee237dc16e89f194021c8c4f84d6986c20d9c3b78771078a1f1245ccd731ac2368c45c8db0945b15d41ed853d06d60d9c180877113da28b451e872f1b62360c16d8d68a927524c6948dc9084a36f2a49d4931a4610bc6da5493884210ec69253cd8ee61dc4a9747f78fee368a6a7c4fd1a9d227e44f8db10eb237d244fc75329251fee44f87fa8fef1d646e642318ea63682113d6330fee1074118822706ce0dac031965d25360c0cb26852b22524b849e6564d84621fdc20e965d253659346d3965d0fee1074118929b2aea5932b2ed64d2c9e1fdab2cd659085210d46da56599b8e108c6db56519bb2518e3a98da49b4f518c6d3564f9b1e10a46c8564d846a36523fbc2350fee3652b19c36703451fde106822704621fdcb1956478ea61d446d347f7a2261fdc6b8512988a614ac89456418ea636723fbcd8b0fee357c3b887531b3a1d746c992bd0a5a363c86b8742ac6708c411a883d1b2a362c3ac8d9b0eba364c27c8d8d0bc60fa427e80331a95588e6cc86d11b21586e3688d8f2c07189c6cc55918eea1dcc0e183d90c0a176a2f3c5e708fa0f8aabac75d0ea236c2a49c74b1b595116a2294638ea63782a22c4f90ea637d2a1bc5e30bc2370a3d3c38d0f4d4ed630086f8a5d74bac593867516254bae3398671162949f630e8629047948ae02e8517081146ce2c892eb0a1946462c585b2a2770d14182510988de4642873c2c524f9435e16c9254a1ab083c7f250cf85b2444c92a4ff380c2023a7f4c029288922be30d88ae9f8f41ac210905e9f4b0abc7984e619cba059470d4871839a0c9c7d648458ae615bc28247df870e0b241e34215842a38cc730820f1c8108563ef821b042a3e923efcfc704223fa224bc3730ce2125a3d3c7bf0f191be62c485532211169614995f889ff22dca854491871a1ef4a7642bb8b4a160415d876f09fe15ec0dc8a85092229f4a31913b0d2e))))) (q (q (q (ReplayFast.packedGroup 6 0xf6c0ed87750ee6070c6cc86270bb6180c0338d9b0eae364c433c45301251d661b384af03491cb633483db0eea1dcc0e18d2b1a5e189c2ed86031a621c9e3a587571a66360c69446699a3e038c3fe82dd0cd2180c36786a50cce15c42ba8d8d0dd211f467484530a0919a607186cf0d4a199c1ed87fd05ba1dd43b981c30bb63634374847d081a33a2321cdef0e96360c82845e98c863582071c02f1b8e08a46e980e3005e371c1148dd307b61dd42bb85710386180c8f38d752ca116e63ba876f2cad038e6eb874b0eae37646c18dd0805f36440ed8cb3005e17e48f186e31b3d016608a953c805f36340ed802f08fa11fc02c8de3289e34fa02cccb31b1a00bc23f80e2805f36543fe80590cf232cc6c683ff05ba076c2dc87ff005e4b5441e884123ae219408891e909a61b4c6be40599b2a32cc02c80e387fe15dc259802f83b61ffc69d8d71005e076c10c8d1f00c219a202cccb31b1a00bc07186ef0d96016416e81db0ee6365c6ca8d450bd222e43ff883d1ae2475c10c8217115e347c6c58511079a48648f840e399661b846cf405980b2041407146798eea1dbcb074669822a34022dcc57709650fa602c92a887cb190c6e241e98c3a3f9a017c02f1b19060e3718fe6805f1ff41e982dd03b61dd43b9876f0ee2070c017803307ca17a40f485f9030611f45e48bd512ea25c45eb83e70bb620f4303861d0c3e18fc5e986cf0cd237cc38e8888830707a42fc83e50bd200bc019812f05ba076c0c1956d07d235d441e8da523ae05cc693803b08ba48f47b68d65116237620c1c12f030507a6017812f0ae215d4a1583e50bd200bc01987fd07a60b740ed87750ee61dbc3b881c303d216e46e9847d17aa25d44b88bd707ce2f4c33485db107a1b3c30391131bca22248fe86251af637a439692548b7307a41f287fd03b6364423e86d317a507a601782dd0d9616e436583e50bd200bc01987fd07fe0b740ed87730386374c23e8bc912ea0f9c2318841007622740f482550cf252246f243e5805e1ff416e87750ede0f946ea85ff0d321b2c69a8dd30b73183491b43e5805e04bcab6802f025e1ff416e85710aea14343018d7507ca070c3b985770eea076c16e83ff0c0616e42aa855312de2f245e585db09822f3435a84b08b7335d430183ff03b61dd42bb877306ce1dc41b585b90e361c9c4bb8bdb0e4a2edc51683028e4f1c6c3ba877306ce1dc41b587230e56260c5dd83030bdb47f47f345b99b3a1dc49788d9487cb1dd43b787710c1a48dc36586d10d3237c46d58ded0f861d4c964930120a100be3fe82dd03b615c43b787710aea352c98385051b2216e4017847f179225d45eb83e50aaa156441e9161179e444c44887230eb2219c2f6860d0e4e1b2c3e18d9e90cf1dd43b9876f038617e42ed861f0c7e1a64828475985ba1d646a385ed8ee237a47e1874321ae35ea2dccd9103b6352c98385750ae214143fe82dd0ee61dbc3b88d510bda16e4333847d17922f5c1f185550ab245845e788910e461d646f58de90f86486437447598c1a1b4c43345b983b61d642dc8c348eb3076c9838d411aa21d64a278d191a791d666d587591bc535060ed8def289e35022f6c5e30bda379a6a8cd4703b6353e69d944f1b2d351e2fc82dd03b61dd43b9876f0ee2070c23e8bc912ea2f5c2aa85590bb62f3c30f863f0e461f0c6fb48b9805e22e269ac6e51bb534663ac8d3e99670ffc7f34185a62a445a0c1c5710aea1432002c183030a001261ac04525bd28063a68d9a9087475c9d4462d83b64c1cab6451786ce51ba16ec41d0c5a145c8c682dd108610ac2128db69087349c20f8d2285bb18b420e8517231a0b746928a011b69145e28b841d03b61ff48ce95910c3a194c347962c8ffb076c2bb85710942513c24f45178ffa18b416e85171a551ff616e862d0e411fde8da8749abd22bf40d58a8c8e43356469384311b8d18b61b3862d00c2018c0d346779b9636fc20f8dd28c5b10740ed926c85bb107416e862d0597076c16542dd85ba0f1e1148d9485bb0b742218445078e19dc3a9874b186a35d46eb467787b6070c2b887750aee18148f38dd8878f1dcc3b88dbd0c860f1c6e246438ea61d2c6d08d751b8518b60e182dd1a4618141ed85710eea15dc8f38d33045234ac693843f1a5213e4177c74b1a610b7616e8435087a10740ed82cb1a4d0b760ed82290c8634ac20e82cb80ce49b2114c1c30bf235ca113c7730ee218ac3a441dd8a1e210c8a841db844e0b7411481db0c5a18bcac881dd0596190c69542cb887a10d469341dd9a4636fc2218db683b7076c1658dc705ba08a411281db0386100c3018dd3196636920edc1c305ba076c3018403059635dc1128da302fa05cc6e484fd1aa1076e6bb82dd044a08a4113820d0386076c177862d0c5e100cac885dd03ae077433b8d950da618f444891610c1636840b38d628cef01cc10686770e42351c3fb8da91b42353436992368fef59046ca472180e619dc2bb86670ae2127c333836106ce15c43b783c50b5e065c90686ef183e527caf4467787b6048c011836701ee0692316cd7705960b7411281771b45182e0158ee285df0bbc2dcc5ff1b2d16de3fe889085df0bbc16582dd044a070c3fb84038eea1dcc1ed8fd685df0b2c16e82290eea1dcc0e18dcb1bc60f6c31785ff0bb5076e16e8229044a) (ReplayFast.packedGroup 6 0x6ac50a83871c3a4a2c4fb81570e8a553c537429f866a0a7a33cc3870cf11e9e2cc93e48ec30f641ef87538e2a1cb62c9850c8e4f1f2c13f46d586f24dc2344c5930a0d19fe3b7859b225d19e614b833505a119a62e885c3001e007436a86690cfe062434480db0d423b540d68a690cea2672334c6d50ba2170c33c895b0cd21a8449486751ebd19e634481ad0cf11b5652381ad128919a6344921d0cd22542344c1ad0356487450a467f92a206dc0dc88e529ea24ea33cc99d001e007452380db015e3a9a334c1b91275190e26689088c5b18e4a55460baa361472301d1af0b51177e2ef85951275177e3d181ad142916e61ee83d927ed11a68118fb104b63ad221cc38926690b162dc83db058a177c2108439086642e2162c5b9058a180c2198469046e0f641ed817b1f8d180e20e85cb0b8619441ed860307b20b1411b905d02f616e2301c3d90b72109c80845df87b60f642ef9095087e42422efc42d084e427a2dcc3d90b72177a2f6c237012d17a61b2946e8bbf0f6c80f45b9a056107c80944d387124a2a234c41d0b96543a162c2c508d1128e1ed83df0a6d11a61ed83d908d239ac73a841f1cfd11a61ed83d908d210ac21b909288d30f6c1ec909d084a42da1f8c3b703490f362c59416858b0b141ed83d907990f9621e954a879b0f3473384271cd10f3621984211ce50b1621d82c4878f0a5c1c7937c85fb1f5436a42f587b60f7407884b285e30eec3db963a85df0f6c1ec83df0a161c043b087670e36152429b8a5685bb1ae425842cb8ee244ba162c3db07b21104217909084530bd417842198b7a171c34e42178bca18f2104c3f10d1107a61c186710afe1dfa0edc38b28fd05d620f883f256d012632d95fb0d3100be2c687a6804f0824012cd91005e076c8ce8049004a009c22c918d0126025403080e381920472013c02f2b22009c31583e4812335c410b8d8a804f009c0489575004e369c048c025005e18140ed85710aea0f3410c4027804a00bc013845b1b29009e0178025004e076c024857723d6024a013c02f089e0b2a012c02502ea00946c781c3005e181420180e31b0200bcac886270fa2076c8e181e903861814201863305fa128c1ec85710eea15dc8f380e3058a024430382dd00a2009c03e87dd112a480431e41e983b600bc8e180e3058a00946928d3104521c9c69540e3804a038c0bac3c71b1d038e0128d8f005e18141ec87750aee15c40e191e72c82362a012c3ff0eea00bc1ec87730c0a17b468f84a3004a1b2c04882dd1b2e19e423d8d710d961dbc3b88d9f1dba168c3e14025812200bcac882dd03b6009407184a31b2e36546b8944f0c3a34ec6cc91f52a6a47a47b5884b1a9621940ba84d31b2611ec22b918c81c70ffc0f48d2a804b038c68f863307fe00bcac886310122076c8e182dd0ee2014c17e82ef08d2128c03e80251a9d128e04881db021e353a234c7db219e35e2177c09103b635f46bf944f23ea34e2071c0e31ae2076c01791c30c660bf41ff8d84804f18cc017860503b6009c177944f20a2355c3a98c351b550bbe017860503b6009469b8c3508d1038e01795910c4a076c8e18d330ea6348416282ee8123038c68f81db005e4674333836d06c209c4048802f03b601242bb867f096502460ed802f233a113c04880c923190f963128fe681c7199c1f280e288d334fc6a187531a790f96017959107ca08a431386e887cb00bcac881e9005e18141ec87730386522437440e381c601d4333802f2b220f941e384a303d2119c23444a38d9e365430e8d9887cb038c03a86670c661b4c1f28469805e181416e81db0aee15c42ba918d179a128ca9c90e7186a4a621f2c63301c601d40179591081a119a10ccc350a11038e0179591043218a4071844b08ae181c0ed91c305ba0f9436985df05fa18f444791d71b1e47a46b843e5805e038c22b8d9485fb01d41b6836723a654e210cc02f01c6112c7f340e380ea199c017959103b6470c30282dd06da15dc1b0836706d6070c8c68f0109f20b440718229078e100c31386e90da6474c5e640e39fce0d8401784f903b6470c1b585770cce463478082d1233a15c425180c900ea564416e836d06ce1874314811323a62a72017c669045236540e186690432100c30181db0a1e00bc11485b900ea038c3fe82dd05fa11f46cd83e52a720be48f743e597921d2c2348d831b390bf60e186690432100c301822905fa19a410c81db0a1e0be41f242199b1a038c01782dd0b7219a41148d950da6182c8b08891288235c2017cd970432038c0ed944f005e11fc69d402f838619a42ff8229005e17a46df42199b1a19a41148d950b7200ac03a86690452038c39684690ffa0b740ed87710bc6473c41e91612226224410c8bd70c8619e431686cb2bcd190e10c86690b72190c6be860f00a207e416c8725044e4142321c6690386100c30186428e5b1ff416e81db1792086633482290b72070c6ca8d97043217fc2018d708b7300bc2dc82291b1d16e62dc86688cff01847d34669805e363a2dcc6691b2a16e468f462d87b61dd43b981c30bfe580c2ed45b98e5a0f6c3fe8773038618b444e87570ea237bc6fa86790b7218ac33f489d87b61dd42bb8571038637746ef85ff0e96479c6f0472d8076076c1b38453247a068a334c6690e5a22743ac8de490cf019c433489d8076)) (q (ReplayFast.packedGroup 6 0x365c30a80510882195c2f589092536367448881bf0e9a1c946cd8a390bea35ca0dfc1bf03f227ac65287f90e3a222a488c7730ede0cdcae98a009213364c0b48d5e920b48c4b1948f791ee367a0bacd711b22365c0ba8d8c920300946b88d6b0422347a47bc1830eea15dc3b884b10c3a190a479c1830ca523b637291c691cb4a549764669a4c648e4282460380721bd22eac5bd0e7d049e093913106b6065a2e5c00f283e50722e1d24b0a6a12da2dcc4dd0aa61412297c6b90a5d139e1d787ac89470e140579146892b0da41af82cc81871dbc3b887c4816f003c05b80c287cb003c05f92ce87bb125470381591c350f6e195833117550f661da87aa879b167c9bd42f59de658ac82b42dd9de23f8c13c90548597031413542c58c064dfa140c7b3236d08a61958766843b0bcc1b741b1a4ce06c4107821c83d721d42a09344830b096c8174021850208a200ec42322a9003e007943a802f450c9cc400f802e0614010858f225e16cc00b81850042163c1b0819905ea00941b682c5001e0074370826d079a035a010c2c5002e061401081b38f824692010c02112760bd44bb402185ea00820d8cfd90426400a010c1b50356239200bc2f5253e0bd40d885b90b3e0b2c16282dd0d4a172c0108017001e175400e83ad0cd2245c0d184e711da035cafb89410dc606cc0f583390e82055c251853f0b5221f4880879b074e0e944d741eb85ea06c42d185c307b6008400b800f07b2007404692c503d60f741f284632826153c2ad8e2e8367005c00790fd011a06ca476d27909cf0bd427346698d7a0b122e8c3ad28e106c617a86a50b72167c0d882c50596242435e88f3074e1e6c46a91030afa17441ed800f07b206e448083ad034651c448e939911da0e24afb83c50dc6118c7e98875067623da0d8c2cb098606c40dd8a0a8363130c16585b9058a1af44dc86a50b3e0e9c3cd88d5220617441ed800f07b206c4177838b122229441d681a312820f2c37184631fa621d419d89d08363130c16581b112891746b2f84c3099228a22dcc2c505ba0bd40db892287cb0b141ed83d907ca1b8c85490c3084a3a2a14fc387053d0f7e0e68eac87bb005c2e5918107b6003c1ec808d07ca118c4b7890513da55944db42cb87ba0f64a5f82f5058a16e4333868f035a0b2c37096170ba20f7c48e81bb143d0f7e2bf83df0efd17461ec83dd058a16e4333868f035a0b2c2cc84a1014e1b84b0b82dd1186232c88088070ba226ac51293fd29c6270a2e8c2c50d4a167c3cd83a1074e1af44da43df86f20e0c4c742cb858a0b74352896112b624a42cf857f07061af43bf892f11860e9c9b142c58ba20b2c4ba82c50b120b2c3b883dd0b2a14541ef85910cd125d64ba85d1058a0b2c2d585930f9925d64ba85d129ea139c0c28589059525d64ba85d09307500427e93e892ef06a4480472d87124cc21efc3dd07b20f7c28a84f50e5917462e885cb0c85245e4bb876f122119fe012836d06c209b2162c5cb0ba20b14321ceef0d91177e34b9642858b0b2c2c882c50c860b2c1dd87a30b96170c1ed83d908c2117c32782370116245c33f89410bbe1f34198908092830e2c1e2491787761e8c0c28021001e17541ec95e927a643f40a195d30a150b163d18185058a0b2c2ca89410362231448246438f4606142e585c307b60f64230845f0c9e022c48b84c10c8525ee1bc93c892ef15ec89749179496130c17a891687cb0f6c1ec83e5280e108c2188e6887cb0f6c1ec909107ca42e24bac5950595254699b94f0922315fc2be8a508bb30ed40d1946b0a2f0bec04b42dd87b60f7416e42ef8f7a585a0c2c517142a0bbc4a885d914d20f741ec932f13b61c1c1bf8185119221d43bd85830cce58fc52341858bb229a428b8a1505de254499789db06fe0cac383859512ee572429f891112ea1edc537818510321f4c15a876305261c8c4fb941314ad25de2e185d5265e1c624bac517142a0bbc4a885950bb2244416587c28bb3145c50a82ef12a21764010800f0ede166c1d694fc9223145c50a82ef2c2e2542458d46526a222c228bc5170356254228bc9110b2a145c8974911836a244245cc59b07324e6ca768760913b050c286483f872e1a343c547d1839a3eb22dcc5970b711d8634694808e1f525c8dd42f1818e1c3a177d4f5107d06162e885cb0b860f6c0108017001e17541ec81850c6622744a8813113b622e44bd87610fa2024c17786392996117c2aa8a5705e23874537873f02ae05640c487231d551d8644e897512a10bbe44e8951107e1f4408a813113b6061431983db0042005c00783d90356285470e88b90126117c2aa81572505061609783d9113a25444bb850b0e0222e44bd83330262276c3b08a69030a0bba4bbc89d12a204c44ed800f002e1f4445c8093035628542e580210baa11742aa8a5702b238744fb874502ae1cac7cd47d18fa225ec45cc89d12a204c445c89da92eb06ac50a49718676025a45cc9510356548450a489d825e0f7c1ec85950a1a170c2ea932f113922c634e939a913b4fa438c483f835224423e8c3db07b21f44162846114651ff61cc819a8fa31f443fe8a3307b60f6410447fd87b60f6423147d1825e17541ec83df0fa2276c09889510b2a14349f495d28fa3170c10685cb0ca2193c0b687d1265e25423e8c5cb0042005c2ea855514ae) (ReplayFast.packedGroup 6 0x5740ad8e5a81ab08ec0d889628023004400380d492c3102c90d494192c232d44a081b91935263e07881a092ef0edc077819e92eb0eec8c1867708de44c24b7c3b7122125864a08c9b12c206d4578496d86e656624b0c961118a32f24b0d22312821e4c4b087a728ca0e641c88c9b18ca0c8c65d87c5067e1c1c27e908c92c3250464d879326b22ff4654896119761a7c33a932f18ca0cfc3e28323211125868a980b3283e250464d833126b22ff41ba89f901e2258441c8cb092c316dc0d0495b84621ea24a2c38b0b1e016c494819692830eb41c589f91277069491785da8e631cdc3988226925f54ac00586f492534edc4828eec89df165cabf876f2212137c23784b5243624a444f84ef0f2124a623784b52436227ca5f4923875a585248ec40b0a71245e3dc83af0f5124460d2800f03451afe2c687a904621eaa16fc707064a13fa132c6c30d7e089a130c26104ca0dba16dc2df05b63f8a484c429099e47dc9544905813600fc00748f7834a0d6c0cc48f38e2a565ca7448ed80c2045493f48af8b1a0e640cb805b283e06940d1809b001d08c631291630cb608c244fc65b0c4e089a083ce03020d225e1f780cd0941223e3a28e2d0e7d003e007910a90cf003cb2d424f801e093a430c00f2c89210e00795728fbb003ca7947db801e534a360c00f0d811d5600787548eb3003caaa4721801e55ba38ec00f269d1c3600794888e07003ca9d467d801e556a33bc00f20e903e600780f88cd3003ca4a45eb801e4e3a2edc00f28fd16de007941c891f003ca0a444f801e19f2201c00f0e190fa6007917a879f003c9bc436d801e2182180c00f240d0b3600791fc855b003c8de42a9801e123a118c00f079d089e00785da8047003c01141dd88524b741f441838f8609fa061c03d00ce113c20d945f07f9024642187da80cb1eec4c1935c8053367c01480c3055a01940ee80910c6600942bb836106ce1dc41b5836d044e4a6ca6e852b0606189c25a9129047e16dc27d82cd09f20aa45d4818317662ebc221872f1bb1089e1b6836706d60c04113840309f208c46ec84351b8908c6118843528c508c627c823088070db41b3836b0602089c44f436d804a0dac1b087210c6619dc27c83670ee208ec1e292b3241a0c0444f92c90e85077603280c30c6600a4012823b03b90a3688e8af703522dca0edc00f03b5077601480c300ca02444b68367245e068c1b08571078a2ef40d581b5165e2a740cb819902460f92032c2ad018600a46cf81dd051a100c14680651b3e00a406182ad03ba00943ba836d0aee0d842b887710cd25574370826d096617ac95a82171816365c6c884811a7519a60ee8fe68bd700dc942428d9b3e00a4061828d055901966cf802901860ab40ee80650e42367c01480c3055a01940ee8403818618cc0148025048654e46cf8d690d960d841b383c5177a0cc46b68da31a4206d444b40659b3e00a415680c3004a0d841b3836b00ca0a341e2931b24fe0b3404a81fb147a362a146d64f03bb17ac317915100e60dac1b394dd03ba14a4182916b0c661c0c0e284030cd217f4012836d0ae215d4121828d01e649fc2864703838a100c2fd85eb0cd31ba46b445eb86d6454429483670c5e5374182916b0d7a35a2156c0c30052362c3ae8d9284374444283420f841e086c5f6866f17e1086e33a867118fd083e6408bf30ce6323a0c1cd33004a346c690836706d63474181820f2859030e6ca80291b3e1dd43b9876f0186060cae98d690cd200946c58d6b055a347c6c8821b0bd519a60078fa12a6d17ae5d68437085636349318d8e8307003c01287750ee60d841b59653030635cc2ed86230bd608e432945eb8c8223ca0c1c5cd2931030e6ca8d9f00520d9c1b083c501861dbc3b887c703064b2497245e580c6048c9648156855b00946c58d6b0556366a154c025055235b46b782ad1a910aa615482ab055e353215ec5f3037d085e0128d6b1a76096c6cb417582ea363a0dfc6e50d3501460128d6a805300942f580290bca35aa014c6691b3e00a40df8217057a17ac8b78d710e0622543ee8051004a36446b581131fd11c0e30796230c7919a668f85eb1b3e06fc01482170aee12d403080f1004a023c6b88d911ad6366401e80371b1a510c69d45eb837e365215ec1bf1b2a06fc15e8d91087e364a2dbc5b7088610d469145b7a456349a15ecd910bd610d415e42179b2a364410b85eb087e10d46c982bd9b1a360c27c91f0842f36540128d6b1ae2084c3078d910ee61d646c785b724aa36cc8898511111e486410b8d9d0da61d2c6cb82bd1b3516de6ca8d910eb2363c0128d6b1ae21dcc3b882d9228a36743a8874b0e56364c6cd88af10920af427c91611b2e4adc6c6402980520d9c0d283671dbe0bdc0d14029837e00a4b118d94805306fc7f380251ad606f46cc8d950c12179433481c50ede100c38e820d0456085c68f88910fea16dc01481d11b1a18042fe8d9b1b2e1ba432b8cf5146a1c0a2dbc0251ad616dc10b471d86ce457c0d146698cd236546c884351b1919deb2c86768cd336546c885eb088610fc68f8d93007a08ac43345ebac9e36520dfc367037e469c0d141bf9b3e1dd41b683670ee223dc0df8621095e1b8c14386c8837f18842b88575120a19a448285710ede1dc44768237041a00943b88d931ae236446b58d991a3e))) (q (q (ReplayFast.packedGroup 6 0x127e2e285d70ede1c643b885cd0386275c52b8a6b1ade07344bc83390e8227cc3928df4845300740dfc0290ae21a8a0bac0d50b8a175c00e876f0e3227b46cd40d5a1fa00741b083c501aa17342e2864f003a08a400e85cd0b8a19443b785d3038a070c6b589011b3e498422a81bf02e908a619a822881ab142c00e849f01a9142e19d9156893f063c70e822992d2175c3b885cd0e8226043928df70f824cbc3c0418f838a070c6ca8d6b042635c206ac01d06c20f2c014876f0ee247343e1401d949617142eb801d031e0354114913d070e0e2c1e18719093e152c28586670dde3d844fc8131144a254a2a5c49f0cce152c33889dd0dde142e2e685c5046e1944930845d0a15152e8d2854a8453071c0e48229070e0dba114c0d5038e0724114836e893f003400f814284530f0c2e285d70e3227b482c40d5831e007433385cd0b8a003400d83c5071608a44d180d5113a267c33789930c9a127c327489d870e261c4d1838b124e227406ac1c50386035244ec1c5038e072404b92cd0f6e1b8c4cc9137134e0a24461859f130a44041d3937f0f324fcc4c44229878a0e2c1c381c50bae070c11481b12ba622749668925039a070c19488f5153a3f2a44ec1c3038a06c4106875f8b9a1714327454b913a255a114c18f003a0e1c1c5875f0ce208a44be92cd0f0108a633885d722ae574c11485cd0b8a00340e1801b13ba193410a808b01a508a62eb91572ba618cc32592cd143e24c44a6893d153a152c2bf94c511921f4c1144a1f91ea24965e489d691eb003400f8143035a295c19581311e751d7e4ab897f22ae1d7c966889d835a29923afc6670b9a1714006801b14e219cc526864d093f022c22d80d3094d0856760825b1f79063e0c7849f042917c60e281c31d5e37e41088eac893f0e2c1c3849f0be21d7a3c0cbcf12f11d7e2e285d70e3241622f8c1c50386558c4ed449f801a007c9028f2d02da395210ac3cb031f00740e381c906de003400d838b031e0404069810c831f0f0c1c583870cce07142eb81c3031e06c4ae981c3038a1e040d88fa10b9a1714006801b0ca2246409080db001a007c2c883ed093e15cc44e418f87863e841c5892512fe258c338897d259a06b44bc401da27a0e1c00e818f0ebe0f0c7d085f11f420cac2e985c5038a070c50f8967037e08523c0cfbd1fc20844728475f87160e1c2e985c5001a007c2eb81430ebe1c643c08931153a46443508f5d02da3a623c0c3870ebe0e2c04b8781067223d25d7c157276d23d62e285d70e32007c0068143002a4edc37c81568f030e1c2e285cd0f0223d43288ba98ab216d247ac1c503864d7a3c0c96712fe2ecc4b1475f803e0e2c0068387028607140e18bbd0ebe08f43c089d712f225340e68131175d1e060e281c3047a2f3c5d48bc88ebf025c186838b070e0dc42e281c50bae18cc38c88f506722f2c5e48bcd035a255c499857f0f02153c4648ff90fa61d7a5e5c9d714ae253453289f30262161c149958691eb175c2e283870e3223d25e4c1ad126123d61c58bbd070e2f2c5e78bc929ea23d25e4cbcd17912f3e0d689249793070c5e44bcd835a2a725e5c1c313ae295c4bc8bc9839a3ef25dec927035a26625d9c1310b0e1c1c251919112e52ebe0e18f1297530734307c1c31f81063e89e8387071600740c783c329ea1714006801f0bae238447a88e90c1e481438c891902623ca2307c8f50386239c0e68fc0831f025c2e985c5031e17c430791569387045477645f1812e17c42e985c5038a070c0d8860f837e40122f8c5c50bae259c4bf87190e0e40220c7c1c50386063c8ab81b10656259a0c7c0970ba617142eb81bf2ba617342e2800d003e070c0a1816f031e17c4498845d035a193496689d68be305ec7ac45ed9c8608447ec418f9e6e3d741558f18803b44f41c5800d003604040698ba9227a0e2c006801b0202034c2e985c5038a00540e1869b2c6a2ebc088810d1f663f6c00e90110bda40b410989c3031e023a2f6c5d30b8a00542f68fa8803b070c7d9802d001a0404b1a847b0ba6171434d86cb003a17c47e685ed837e17b22f8c1c31f6617c401681c51fb604040068015205a183c109923f22a900760e18fb30be207147ed847b0d96407430d92ad0dbe40b4109801c975f17342e28ea1021a2ebc95680c3095647625d7c6e11d892eb63e0919097533af4088902e953b1c1c4ab4a6f94ca19c44cc4a69838e07241c4836e93bb27743838a7094af275c3838a649233246438388f494a30eb45254a1f838a070cb1c8a1e94970e3489e4a47948e06e40d68936948f25340d58a1086a30d440b8817902f6381a1a8c3511cba05bc707435182ee05b4799425f9196233c40387d904be0d441df4a3d91fa28e60d588e094670e5406b4a2d836a06a449b4a298ba6171406883950d324c0a512c9570ce2249a50fce2912cd285650a8a1f1e9210dc7a04a1f884a10ac7a14a159c16382420f8e0c94170c4c18c89c694031dbc1cc913c93f3278433889dc93ef1f2c8b149ed930e1c1c4d149db92ce1c1c4bf49d189e249ca4e1c9630152249233dc2932c19199633d87ab06b60d948b1856f0cc926e633491a28e6f1cdc3d249b7815a02ac5a649b5964a1c9457749af80d201c495c49aba5d62ad455d866f157926764ce8e1f1ef205cc786499d933a38340b38f30933b) (ReplayFast.packedGroup 6 0x3bdc19f42e1913a0b8c0d5899f124e24c447385711256091c47788c512660c6c2e681c50bae25743a08725077e3f8c418910105c24dfc35288f5129923be77b88e791de28e2171c2e3003a247c4df839f11ce23be3b0889c91cf274c47388ef29de23e248fc2e3003a040446288e791ce0e844ab8571123d239e47e8a21074e15c44d842e38426239c4cf839b0b9a17140e2800d003e175c48990fd07121dc41e28339240a1c643a08d4b1b3601446b88d9d055e0b8c4e248e791ce267c51689dd13a626c41d388c51441239e4cf889c8427084c4b1876111ce25968d888b128dd258e4bc896b113a17142eb89630722259c38c89db064a0d148044963842625e44b5889d00b6029c4bf898112c60dd44be857128ca25944b9824717a525f64bc897d12d526064bc896b0426267c44e935912fb06d447349798426174c2e6801d07121cb44c083ad12260f2c3e0942312fa1b244b286ab1b31084e4bc8213148625ac0dd80f111cd290e4bc94f5036e239a109c2131dda25aa10fc1c7038649ec00e4213837225e2108d3fb04263fdc1088e908427087c1098e40933306e44cc4a079316286c33a8a06933329944cc867514852fce4fd8bd7869e4f9c12f4bd5848e55f2063c0c70b3229be07888f691eb03c447a4a6194de29825e9c6751d764e6247ac98f002a007c25b88f50a56497a5e7c395227928ce2c7800d0036065c51992be979b232446788190fb24e521a7c32506f244848e2834f22992f2e19286d48bdb07140e185ed1f592f260eb9458977b0fec422465b8dda196c3774bb38e464d6c2a4962e96df090401d823a953b0a740964a7788fa4adc3678ee094e316f41fe4a69a8be454226fc4df2211142e9f4850b09fa4da245bc57f0e0e22dc43a4a5b86561c1c98689fa94a30e648ea4a4d8016001c0ab4185830a3ada525c5a1298d28a64cf8a2884c3009413048978b32225a479c59311e5128e2c284a28bcf10cc2f345a586261692332c7af0cc928f601c8fd2915f280445745b98b1216e2512c94116dd09761bd825c82bf0c540af4a1fa45e533a50bc3a3294d28363b594da817b0ecc05e4a0ba69a548a170c76b05c1219e1c88866849f1c3412749fb86f656d24fcc5f32b0927b6190932093cf0094aa249e387065362160c025058119f61da867c93c31cc43d4495b871a0ebc4ad491d89ba155448e495b8f66256c14049a383460db48c146bf8f621afa4cfc9a3133d2776516857113a7227447e47fd8ffa274c47e49d78f8248724d1c3971345274e0db8a10939b473404749bf945a23f24cfc1c7039222c44cf49ad86b651ba4cfc76f2c250b2e1ca82ca93130ebc8ff49478ba617140e381c304d6514c981493186ea0ddc49348b191f20eec2b885d30b9a1b2447c893111621f2c2c68015003e1f2c2d783b3131e03c40ab852b096d22c61ad88b112624f64523460f838a183c7f282132095244e534801c916323e42e985c5116123e63b08931147a1d8450089130ba617342eb83b707660eec47788f90d92247c3558741131124f6ab0833e8ec324f450083b3128e24c44d68a11127a28044cf89c70ec223541db83bb136228841e68a17239226fa4cfd32f12791d8640b87610e02251c4d6893d140227344cf94092735267e4a38931135a284449e8a010cce267a4e6c93113ce0a4c49e93e9025e26fc068898b06f653224dfc93d0732166c080801b134652ea3b0c93d0732166c080801b0f2226fcac18760937f24f42cd83990f22199c4a38931135a2844500899f942e13341db83bb133d26b64a381010ff90ba68ee88310e4a0ba24d3c30f052658a24d1c68d2605267e51089b1142e167c9a549938ae612a429b4947836a251a4c1c5570b5d14168e68504928f260c3df87b114421eec49e8a010ba617342eb83b3076e279c3a086c9128e26263929054930f0b1c19f4983927a50042c68983278a4c924c1c93d0b9a175c4c1931926d2283439f8a210a921c8c81f49858e463b5a4b4c0ad27f9255e1d0839f137d254e39f8302928f285c4d886ab144124f651689318ede294216ec72505b90cbe1978838831f4c0ca1c818e913b06ac44e45f1815217c247ac0f124a522764ab8379066222744ae88f51072251a47ad2c911e924962a985ae921b1ed4a33489d877606d444e48f5877a291a470c0f124bd2276a3788e08ffb06d40dc890c8f03152439587628dbf051428d45758dca08f22b8c1c5038e0edc9c4454b8ed6091c35594da8a171ec4a00446188c208dc22f45058b9a17140e2800d002a070c047864d0479127e3b883bb2279126e10a904e85eb166c3fe42e59416271419189e685b70b9416d8fd8857b07140e18fc121aa4032114c6df1f75085eaf7900a82eb1a9417a401d875a007206ac4e909310076006801b003a15c42bb81750052035410b94a329ea035a06ac0d5003a1dbc11489e10ee229dc2e285d70e320d841e58d9b00520f1418685770ae215d42e99635057a470424d818f0a0a276c2aa833914b616944fd4229803a03542e285d70ede1c643b88d9b0e0e278c00e80d50b8a175c3b7871902ea0d841e5877104521f0c6cd8707078a127c2bf8383005215dc2b885750a9658d428591c08a971c1c01485770ae2365c33a94a31399142e0e281c70cce58d4370877f09360a244618505135a44042aa952d13a5)) (q (ReplayFast.packedGroup 6 0x1224a3680ad14f2231448d480b8a7206ac4ac858f10ae217c880880b11d22694339837511de23dc77780f1137a25a448d48ef934a029c9cf8eef137923a62c7839522fe02e40cb80cb0b9a172c4de83bb076629e49d389fc890f473451b84bd07a20f5424284870ce6029c8bf89a48a7306ac8e683d107aa19bc2c18379279214e4465885b090a123425e80a7127e240c2c78a6e91cf152444e48b18b424d6c9898522914b163c1ca917f113f17b40cb453986f2160c29c43f387e6506a44ec3a110cd22661e883d3081611dc9a9909307e60722433c3d707a61c8c9ad85a12b2914e61e883d5098a19bc98893c887eb102c29c94bd2a32138c27286e3114a0b841fa82ac8eab1d54435851a90c34e6433a88cb10b61232421c57112bd20a63e095f68b8b0e642e2452387ae0f4c39185228ffb0f5c1e9872f0a451f76337943e8fb7282447f93ed12711d862ca818f0a191d7e34687af27351d661d193b28eab0f541eb88288abf157c2ae87230a3101ce26e803f0a2a14f404f807300291cc6036912a8e4316343c8471da8be4bf2386c3cf03451c0e1ba83be8def15fc99d937e8d830ea477a93f503f60da438d960105111afe2c7928e8d3711bc2cc82ad024e0d9c1b081a3001e065a093c1270af119fe1c589228cfb0e64b2a467781e212da17ec2fd119519a62fd865d00350036006895a8c1f00344f045f1801a268a2f6c00d120913be00684ee8bd700344dc45db801a227a132c00d04c9175e00687308ba700344ba4231801a08c22e6c00d12dd172e00689108b8b003435f45b7801a24a22bac00d127515c600689448a2700342e543e5801a0f9205bc00d016d003e006800e83b700340ed4505801a35ca24fc00d10cd093e006824e89270034430448f801a1f72227c00d0fb5100e00686c087d300346ae43cf801a1d521e0c00d0eb102f600680bc86db003439042e3801a1c72170c00d0e190b76006870285970034a7e42bd801a19f2156c00d0ced03e600680f8855300343344227801a17aa10fc00d0bb5072600685b6838f003424741c5801a113a0e1c00d0805063e00683e8811b00341e74023801a0db200fc00d0559007600682a88037003411340158046003600d81c3002a071c00681c50392083400f821f003a0af4165808d26be24043af83450ffa0ecc3dd88430b9a0724106801f043e070c0e2800d002a0b2c046935f2872071c00e834521f222740c742cb9dee0af610f801d039208341a1421f83920ccc0068015039208342f6808d020207140e181b10b9a1714328845b083a007c32786e30dca3eb48028fff200e29dc7fd418f801a006c06981c9131623f42f88936803b007c0e4820d0b9a00741c4818f003e0f04489421386b6068a00fc1c9038a070cab182bd0c1e3f947e0820d0b9a171400a801f0ca2498420e845d08aa406c82090290dee017c30d883d23ae144c20392511eee1444938905a8393141417182dd042607242d1821f038e070c16585d30b8a124c170839128ca1a848298999140d0b862e285d70e320b8482c44938b46087c2e285d70f8e1f3424f924f09260e4438c82e10aea455c19f94130ab615c22bac5a30dc6526cafa8571a066169c81e42e183720b8450d450585c6168c10981c9043e1ff224dc3a71dd1124e0e281c30c962262171c2dd042607240e2800d002a070c171858f0a0a15c424992230b66126c4e6823c893707240cb801b09f61b9498193972975124e2e282dd0bae084c0e483910e320e542b885050b1e07140068015038616cc249818d239a023c11e810d0dca23a448c849a892717142eb83910e32163c95f8a330aea15cc24945758b1e16cc9118361038a003400a81c30af24734274808f0aea52fa2b8c9ad04260724282858f038e070c16581c5033251940cb867f076615c411c85e5248519fe0e281c3227a0694014923b0c9608f22b8c2130392087c1d98a628a0b084c0e482dd043e163c2d987c5118a141410942e3843e174c2e282e314521a6c53082e58f9a414a171c21f038a070c171864b047a022c3fe42e394220cc42e285d705c6156c99794130e32295c19f900885c728bc2a890410ffa23143e342dd8426072410f81c5001a00540e18a010732454c9f482e307760ecc1db8571273624f452887bb047608e432586e3011e13f408a82dd043e19fc3b085a705ca3ffa3b0c1c50e8115c610981c905c628041d9821f236215c453191568e8340ec77542dd8b9a175c3a081c5137629ac16e89f28cff06e44d8457185c64fa410f86e5280213f44c3900d206e41042d395b6893b10d480b42e5a65e0b92171c8b114010b8638389c6843f171400e899f0bae28a410f833b0e32071c0e182cb05c2416448c91a5036e295a170c5c50bae1c640e381c3003a0b2c3e083c1179e366c52b81b71231087e00e8389260607140e1955083930b840e48761133e007447e8965148d072617082130b8a00340e38015003e175c0e181c9137e007410f838904da572c24e82e306720cec0a187192b2e2eba171c2e1039226fc00e8389241d072610981c50386072400e821f075a244c1c4921d0cfe251c77686e5022a08f20e4c2e10426291c17181c9002a007c9648157131d07262e681c50bae072446283b328260cdc4a942e3943624dc2e2800d003e175c4e3871902860cac38381311e76) (q (ReplayFast.packedGroup 6 0x137499792251ed245642bc89d9025e027c383832b031e4d54148829313ea1ceca848155061601cc4c94879a23e4e62272c4e5029604d497a47558eaa111c0dc894e8eab111c3aa894e901751ac296853521911f6e223857f0b06291236fc1a10a3703ac073801486a703aca0741db86a6076c0a389350766546a0edc353028e1b7c0ed81b9028a1f8c4f4448790f244220edc38b2412051494181db00da01840b083d107a6399c27d8e7486a71b7c40583d307ae167428d886b220606dc0dc88a1090e1f6c285857d06a6288a243c76f0cfe0f4c1eb859d0a36457446b8487120e454c9f480b3031e142c075940f1139121e8a980a727d20e642cd83d307ae167428d886b10b20f441ea857d091a199c3c8921709fa36ec6dc84869143219c50e88ff29fe26349cc80c714112276529932313dd214e391885290870e64421487989c20ab23d3c7a72305202e40581b9127121be2c9800c90170ef43aac1b70ea91b7e223894f0dbe29b422388671016284a3fec18f21e51b7e223932f13b21ff44fa86df14ce215e1cc8823876615d23fec5a1074a1cbc0a387fd06260a4c41146df888e4cbc4ec86df0b4a27d41d9886f1142243a3d3c0eb0f4d1b7e2238a450dbe21bc48746df8b06111c99789d906fe1684a7f899b0cea1b7c50983a1064644d49cc46df8b2a0f441eb83d307aa45647b483ad014e02cc246818f10ae03ac43486df033d21be223886710db06d450948678716210e1d68574905f53d448d480b836a2314487454783e20bb228cc44714da142e927915327d217b48c1435390f20d4c43344498fb62872223c449239a146450292c9141e151c4058939088e288c997850b1392287441786bf143120be195870706fe18dc52d8767131a22d4068910327922822405c4490a32111c51188c5035223fa28cc4470a32148c4af94f503522482291c589277114662238187273a1ee44214447888e146441792c9276e15c40a289490a46457446b8eef2a5a24b228cc447259211248e683d707a6281450789390a8a1684391851910d222cc99789c910160e6c4578a1d0e0e214e1958762901711249648a0f239a202c502482fa59216842b88948888f060422491cd07ae0f4c417889d0b421c8c2238a0511c628242a285870a3228748ae88d7236228649bd85311365111e44e85a1030247349db814510da148c2bd858710de457442988d711d214fc9e18a3711de246c22384cb267a29ca477d31b2a5a26f2474c57b0b5d22769648449113a283a473d4f5121520be0c0858511c6162441785ae91c74b2422491cd140a283c2a2887890db1dac1eb83d50b4221b429148798ed60f5c1e983d50b421c8c43c482f8a7e16140c092c9276e0514417889da9ea06a4485482f8ed61684243447188e2006a404c58d0f7e16c23aac8e329ea24e2224c8090891121e1eb83d30ea9112641784870892239c529480991d2202441792110a7e06ac4af889d129123a62a9921091cf0e8440592c9147d22c6908919108de1f1428a93e8901320bc22488b114a6031c40448b1a59211244738a3f036a22a6063890a9143069491787a6905f112441788a11152142c52748a9914220bc22488a9105e1124458899511424cbc4e7870706f20cc43388bf291632284417844926b206d448348a98d7e2922450c82f0892250c46281af120d20be8e6885f105e4ab2443d5310c9920be8e6885f090e20bc31b93b10b161dc41e883d3242211bc46281ab0d86174c45084cb2122221c85c48a191c6145406692ee90bf460c257949c905f4ec40d58955249e460c034882f0f4f039c0c787a6890f47342248a27242214fc24391cd10be06ac49f485fa39a112451393b1146a0eec06888af265e264451b913313961c1c33889fb064a0d3c12f812f014e4bba243ca3b113a121a07dc0fb11a91b160e481a08a6311bc2c592e701fe49ac90d86c5265214c442ac0290af1202e2a28866889311243d145cd872a45fc05c819701961732224c8551016202442a880b0356257c99789e50662112453a8065263629e44e085830e0e0e7c36a48559142519c224885510bd228642a84490f6a217e0d58954888f0f441e98079088d215635f85530a7e112423d91cd07a20f4c19883bb265e068c91781a5115e277c4528a730d3e1c1c4d0858309fe19d438d949b25c2433427c90969017154c405482f836a2452405c4490a7e227452c83a103560cc44a4932f00ca275452e87070b061b5236dc6010f1114e6333870114a1121e2a98a2a8893121c0d591cd089224fc25e93eb12be3bbc49686ab0c6e1b6c4509101274e547c49a94131291112624391cd07a222bc8a983bb076e029c2248a3b138212f429c89a926b220260da89208893121c8a988af07660e6ca0f93e90b1a11ec8e683d107a6112440485af0166263c0a281230392562c45884fb145612f48484809a83e4fa48a983990ede56fc0f0867d29760f0496584772325112624388af076e47349ac8809089206d44784449a6b222bc1d991cd0891202625e84c51205112635583d107a620244f588fb0c6e01e436d8449105e22a2404d32f0d560c6c9d388d911ba1f543ec86db23ba18dc1b989ca8a7319cc1ba939f10aa2022244ca0d1005121e29c81ab12b2202c243855d239a28dc25e8489134a4d640da891a89133bbc4de83d10ce6) (ReplayFast.packedGroup 6 0x325c63588e987220852473c5710b1e0e540688197042a332c0978c970b060c84997934118d522a60da8cd49053125c4148cd5036a034a12ed1030ed258948ed856304b922861ca83bb0ae922661ca857489730e8c33d446b88d601c425c488f836a3362430c4772aad20be7778b529053125c43380d303522e523c4c3ed0ab6103a3a3c54f0dab0cac45b4665a962223a24bc1b701a50ba63838bca80df4f74101806f2505034e0698afb0daa2b741b984970cca06ac1918a8b115e0e6c1dd83b3076e2c7c5768acb05260ba236ac0d315f606ac9978a8a893f160c27f4497963a034c57d866503562a2c2c786d50ee20eec9279183245e229455b874715da243450f8a4d269a0e7418c8b1b0ae6172c24f92bf15ba125c90987012c151d1e33280d315f606ac54586d52306493c4528ab70b1e0de410a928f07222c6c1988add0ce227ec3838bd68dab034c57d81ab15160de458f83a106624cbc56e87070daa2bb4149872502be4c7c2ae935502e20b7a36ac0d315f606ac5458b1f06624cbc56e83b3034648bc0a4870701a62bec1d086650daa44842c18667161e14e4a4242158b1e016c0cb803f037f0ecc3a3870c81a719940699331070e2b743dc80970e5a2adc34d8a8b003a2c748dc89170c4a0ebc09887071dda4edc91784a323360bec58794af149a465c5d6914f03da46b410a8f5c81a719942b8866527862a2c58e83850b0e19940df8ab701a62b74098832b226e1c1ca8288c9119a128c14988190fae2c3c57693d1056e062c5d68aa104b60ce480291772011034e54583ad245e4edc58f8e1d15da29349a6919701a61d0c3928f2b03123b0a0dfc66515163bb406f83ad163e20a41c48b1b078a0c340df8add026244dca8288c306aa2034777957d159506fe33283ad071248bc9db83c505e62c7c70e90fd15da1d0c3928789037e448a3c4caa115da2b2c10194b68ccb2c643c48665035a2c623c4c1b915f51d568a1937e8d370e2c998467f82624f42332c867151519861db91748c1f0eb43b7867f0cfa06922f8c7af278114ee09f9324888f0ed439d8154882713742c9876f0f12458c388835b0c1e19843d5400d801a06b42238413142606ac006450781e249aa209d4f5088e00340d4890e8823146c0d2434d8d5e199215ac1df1db100362098447001a0ad41a643d38f9a09fa15ac413088e00342a88a31056a29b44a785950ee213742bc83d307e6002405181da87a7104c22382b5249e29b215ac413088e253c006853f07a617c415a876f0b3650049cd86870e16276419585490aa2295451884dd108615e4334841126a641cc0a9833e856b104c223800d056a0d362a48a54856b104c22385f1129e003429f853b10ce284c2a883311462219c26e8595265e0ad4a09834d0a0e0cfc888908e8be3111c209894f0be2299c006853f0a92154452a8449146114ee2098447001a14fc38d87250a76054c4fa45f18f26104c223894f0eee219c3e3456b831a04f40ed85ed043e01b49a941a78392069a2a6c4dd12c211bc8b885ed238114e605d80cd002914662fa85f314a1112615a93e887e716540a881c9031e0fca209c54f00190f5e1dd85f087ab16543f842b589ba04dc09e81db2842072400a841326a5076e26e85950342069447b81c906ce4a820ddc0f70d3500360ed8755001a146415a81ba87a3146c0d0854d11ed0ad643382b4869b165426e8860856b0ad40dc932f1392504c37b89e8856b167c15a8a3f0b2a06e40db8a0f12160d34985878f132d0d3626188e6856b0ad40db890a856b456c1e841bb83b60d3452e8519001a1d5415a8a3f0ede06ec33f8a0e837706ec45442b58b3e1dac1ea93e9025e04fc15a89d487ab130c48594f507a306e4507434d8eaa0d34421834d105e14621a6c519113214640dc834c86af11dc0c7434d91d204bc00685190b3e1dac3aa844914120d3445089c9056b0cac15a434d8986214447f42b58afa0f441eb83d50b5221f443f856b102e21641a68357090a14e415a444988f614640db844891d34fa43aa4519801a1d540ed844714aa111c28c88671425146622388e914ce06d428c890f11d653fc4cd48eb86f20e8422383bf1066440c9cc80c7148923a62238843142606d4428890e8a33111c18c941313e901cea2f846f0ee600a4a6881c50aaa0fb4a06400d8eaa076c2238073001a146453348e385ea166cacb8a50914304fc47982f4801b076c3aa8073001a20bc44cc1b9143920be0db882e801b1d5444c859b001a06dca7a8920913306e43aa850b144521862aa850890a3166c07881a111ee507c2a6c0b3039101ce039854d10ce283a2a6ca5f036a2314485407380e615342bf8851124206ec4338a2290a3504c4ff931b13820e8ca7a8a2306364cbc4f287070da91536039854d118a15fc1e883d5249e460c42880a70136072406680cb120e21844754851a1e60eec917918309ba50840c7480b875e1edc8b4454d80e606d43b8857f07a20f4c40588751192214444e854d0b2a137450285790aaa226244ec3bb10d9202e1dd880b10db0e2c2ba480b90160eec3bb8447139225443e6480b87a6202c92747db87761ceca8e41558f521eb435c87cc80e7111c536844700e613740aa890f249e05440a5918307ca50843fe4155888e21b2039c77100e6517c3ed4073888e0ebc1c587710b2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15f4ac7863f90a22dd2162c1ad058a15be0788527a8de263c1b2814b02a20f949e787fc858b2d942a782c48a270674af48005036e2b9c57c854f0afa0b14581946727822602162c59f05890fd6a0f81da86c7308c3378c2485eb06941b2856f11ed067617a819d0816168c28993370f8e0fd437186e50c7e251a17ac33f126a06742d1800505ea037c289852706c61f1a293c40b0d7201aca4d90f70bae177432286e913f217fca6b81b120063ff47ff9457200d144e17a85a3000a1f341b1c67d2bd10bd60d0819d0816168c4c9932b096611dc0e48555129d07b60f6804500820bd20cec9950b4606742899337295a1f1c1c981a101fa023c01d803906c6068a289c19d132a149c28986e50d121ebcaf48a5112ca15cc25589490a791a260ce85a3249e1f1a289c52701fa06742898991245a4932293c19d0341144e8b58417132106764ca85a302962664156819d266e52b43e38603007a1a242938752833b266407b8513067e24d44cc819d0b461f1c0aa852d1ffe169c800499982a226542d18999266e52b43e3808f0c0600ec1c981a506c70d8ca2649998b4626544cc87c702a200144cd89910dc612d496184772bd20e64a5d499ba2d6460435a84b693230cfc4c8898b012a2a7a4ccc6b9132f0eec2e187ac932b168ca0481a30b461f344c980f70a27144caf44993a3061f2a4c8c935067e3ffa2edcef90bb52636634867517d1262e11d82410076023a4c0c69f135640ba4bfc725158514de310853692fb00ec01c84952abd25e63ba95aa92eb4b0c286497387124e1a136d18d290609b24b7ceeb0212392a092c1251efd25ae04483ef08c51bae37686eb096e17cc20584150ca125a62fd82d48813186c204496785563e924b2c76f0b26464a4b0d53112c11a2626e868892c7059c7c949618c9e257e2f995d887eb15541fa46558b82195248dd225123525760ea952492a71374a14808f00c6019c9a9427184e2254c34c414d829a2a724add181128b09044a2823884e709cc2864959847a49f48c049578346052c15646838d0653424aac5bd1e0508167b7826e8023004491a4203a2d64f749b28203040a502a4a9c2710bfe09aa39bc29302625322361c6c30e6d253e22f803d08cd25362b6948a9293187caf743f5881652b495d83f4928f43dc8bc8492928b17e432643f588160fd40e4894381ee4aaa49fc03d25a524f625492f286ef0de41bb8a9092770cc49d249398a161f32366c395032d0a867408e850d9a3a0a096c2a1025924d61988934926f074c87c493586420cac62f49338cde1b62266c4cd0986333a498c32117691a5648d87f086170a5c18546838d2a1a0c00d492d87420e9ca7044c98992537a2b7c56f0149246e05c891a92575004528868d0f95249e04786f5253903e61db81a50346052c07c48df90de2a4244dc725142d0b9e0f882e690c31bdc5414729aa52401a38fd53128710f069bf8725062a4cb2180c3290c724c320f9c56b032d001600281f3072a0ace07e821e83e751f40ed413389ca550c1e082ad02a207241808860800b3bbca0989272bd20e241d681a321fa0f140a2830d036e083412a82bb035a29fc46f8a8315020e8c2a7829312522a4c269886f151e2a443b488750e0e0dfc45b88c311924d54394871f103620643e9813305ce0acc3b381f30c6a226c3f980051112092441349298e4a48849bf4927abd2504c77683ad27ba068c0a2892709a606dc0d68a7f14f62a0c0f8854f14f62a3c31c8fdf1fba15543294927871206dc1e2830d035a29fc491ca7b15062a4c392937f03e2242a483c8a9019e1efc41448f1864201dc483412582b63cfa00cc019024a4c12475c0cf0b3622a43b783ad1ed2507c458d0f5059522a606988f1019e22a44759153236222c433e81e12b7e472a475c0d311d623c60da88f091d7033c454839701a64fa42858215036a1d0c9a3891f01a2335c6658cdb187e325c26286ab0e4a4e9c46c87d50db2199c52888eb130e41fa206c40d2b3d22c63b788af077622c2490c33f20fd247e1db88ae915322a4069436d88de35541b6491b8196005248cceef187d2456095958a915306dc454491399b61c9464b49119a1e1c94658490f976e1c945ed490baa4e235a483c63929cd241618d91dc917f21dc75c88be8ba716643b885d292071c6c0aa4901899655e247fcb6b173523ee31c83290ecd223e62b872513e1033e06780d3111e033c41480d3035215c45cc48efa422156409340cf81a606d406745cd8b1e1732093c46f0b1600a44778127032e4afc29c80fd21a50036154946a800b003400245bb801a16ea445c00d11152226006888891eb037c7d548e7872a0852067c8e7019e23d2417c4e92211198e31b8764819f034c0d48829019e2eb40698829019e2e2c3e083ad2bee2d14469882e819f20a447d8829172e23fc5cd8eed01be3bbc5a986ab019e2d141c18671048e2f5424d8663101d033e9088eed239a11bc2c580290af2121c27480cf230d23fe3dc919091f72e5c0698b8b1dda037c47d8b9b105e23f635588f891f73bb406f91b90f721a9447c916d16a523e633784c5220e1b641a58347221923d647380d311e306a45bb48ef88de145490848e79dde20a42b880d3187e15c42c788e7180a234c665921108de47340148515257e065c06681bb21a523ae2b883210656) (ReplayFast.packedGroup 6 0x6e410e4485871e523a235d34d24950a060a384b8843b06dc23585a30afa0874140850b09810a062be821d08d60eec04382810b3a150c2c084851602541c4a8871b0daa2b5a2c0c8c508d5130646287f6843b219c2c085430b3a021c235821d035a53d45488a7d0f1e1304ab48a8e8b03021ca7a80d285032314069421d877648bc92791830ee20e3414093d3050608722bec57d08d622840d687930b0115f62358087110215f4997857d09a60ebca7a80d30a9e16748c1924f245e4d345268157001e199419d85a68afb0e241d7857509a60e241d781ad0ee215f4a7a80d315022a3c2ce85430982493c91785a902ae21fc094910306de57fc54887b32329220670e88808ccb06b42be8a8f14f6130433285a8910311ac1c483af0aea11ac26981ad0afa021ca7a80d315022a3c2ce8543098216a443f91032bfe237a0c9d24f23062934011819285cf0e8c173466586661992362c32b15ad199644087d311061f5431c913929ee52aa312c6250cc9125e128891a88d706e423584970d8a238e0db8b02890b2ac457f8485160121b61ca88228d8b06dc362808708d6125c454886d10fb4cbc56b486d8e46150c2d286d515ce215c58046c588d657a424bc46b092e1b1242cc76f0b36507c45893e88d8b0eb4436866085cf0c741734661836e06b4549449790ce125a261c72f267d12ee07b83ce892f11ac1d68497097606b40db84c3098251c454744c38a86167c2be85a9098621f225dc46b0976125c0d681b714fa2a449cc88c309873bbc880952d124512ee25d86610982130c0d68a8e8cc312ec24b85430b3e15f42d4887d220206b40db8a8f079a248c2cf85430afa16a443e9101111a1a9433044bb875a51c425d84c30712125c2a183ad035a0f14548830d22fa068c4918723028a1b545408e1d21fa238a25dc4970a860eb42cf857d0b5221f443f910122064c8c0d681b728e22a0c5488e1d27c62a0224bc087092d11ae2be80870976266448c94f52822336c6718543098216a443f888310b21f54078898f29fe3024339878f0d8a3394352915327d2029c965846b091524664cc84bb0afa021c2cf94f51dee268426089190a8616a443e9101079a4c8c4cf4919923213041e686ab11b21f5436294ff180926864a08cd70b4a4cbc637462d8e4618b24ccc99929ea06b45bf49999332150c2ce84bb0afa53d40d68b7b098216a443e9101264626024cfceef1861266604394f5035a2dda25dc087097603c477b946f131e0d6c08f92252a55265639186d48977021ca7a9411035a2dfc04381ad16ee1b2c25d89939dde2d3a25dc5430afa0e9ca9688d711b6207c8ae87d310ba16a425d8ef7131e2d940a28321088e545c5258bb30bc207c40fa8f169323454c05993e906a6063a4c0cef716c9253e9978c68925306b40db8a88810f3bbc04346c186721b0248dc3b1208d03ce07993d687b70ccc1ed46eb8d4a03cca72449b81e61af424d828b045a1bb224dc0f30d7a1baa242c4c10f1d0bd608e811f006e036a043c08705ea24a2232c70727050f86986887485eb126c043891b10ce06b40db854f10de001453e8eed075e068c2be8a910cea4e64465885b0faa55a44ab8a8f09820bd49c291bf0f1e1b743528a7b150e159c31987ad0112102c242852d07c211924a4c1ad10ce2e4a24dc49b010e24a648d81ad036e219c544449b9252021c433849a899b01ec715449b899a021c0d681b71dda037ca7a8005151e29f454986ab048e167c24d4929810e246c4338923835a06dc53f44cd810e174426648e3835a06dc49144cd810e504c47181ad036e53d44338a93150629f42668a90923753d404348e3810e53d400248798cea345a3c5c08504791e0618e85468eab0e9c3b593568ea701fc08f42dd8cde19cc5ff414d82a6053416e401f8ede587c23b859312f2105420b801f10f11cde4db8a93015e2afa358c37506f2305a31fc6b10c7d1a0e23786828e1b0e94494454d8aaa1532224c55508910b6e38d82da8bb7491c2ed467d872a246a307c37d0e6d169e1c793808adb53d430744df87661c32264c77309bd0166030805884bf0dd412f444786421e02162c3970d1a1e42043c1b9010d06763d7834d0726251c0e1856d0f161a140e385d72999021e162819d0992021c2238af9197e131c66785c319a6334407892f9192a1bdc0d68c6902762dd2223c2c5033a132404384bb0982331c6628af70b8603c466492f919261bdc4a4813b18cd06761628087033a169c22344cd8eaa4e62223c5a30f8e1554820419d810e0b142d18447118a19f4002819d099a1a7c4d590528cfb168c22385c3033a519a31fc6b50ea5021e04381b7035a18fa043d41311c60b1425d84c3010e0014af48af7033a22e433e840b2555021e0788851131e021c4a4c1ad16e5021e20584b308ee047c04381c8928f0e4c0e1878c91c70b1426681ad11c618fe31f8af891c7130457f885116f516062c095e884ef09dc3e74879831e238a3a9c01f0dc22942389c3190a25170e1dd80f10d72170ca8346d987261c4c3c546c58ce61b62162c1b905891a260e481a28c8b0dd48ee451386f221e2272c11d024203b404942f58706441a09dc4e5027602fc059851b0d8904ee272813b0dbe072428d82f4858b504c28982c5035a15bc2c0c8c516fd04ee1c8813b03250b1628982c50b02)) (q (ReplayFast.packedGroup 6 0x7b620980ef1dee32641ac81ed19c20bac98d8c4085d71c941d2876b16f204c40c0829306260dec1238755104e20743f4881505d624543078145199a1c040d1835b2b05104e0778ef706b20d34adb81ab03da2e841e8931b16a90f461bd88110c8907b62c987af01ba07b435d434d83562db20f6c7af069a51ac0f686850bad07b63d7841281df03bc5f78ef717f60a4cadb83990b36142ca0f8c212bf248941e88c1a81df3bdc9f4941f03da03e4077897728ba047a0f6cef703da142c19f95b70ea61f446318bb11856540464647d18a16507c1cc859b06f625a43e88bdd107248941e88bd88ea7454c059941f27d20e64912818f0a361d4a4b4c871178124565bc89510b0a062a428d503035620e45ca44ef83562e82247c7af091d0d66277835929ea337230fc61f28711fee2cb92b489c71c942714359a9ea0d62394c7fb0e11138e394900a8913057c3cc43599dde13bc620835918da3bdc64c88c519c2301c078898f10a2335409d814b091233342cb84e28913301c5bc83810d56091c24486ea90a3338462086ab0f3a235440294e9265e26cc5bc86eb19990d6677784ef1dee32641498313180e0dec4628ce1074a1dac62082470d56581c66a8851199a165c9f68b7903020d6406f81a10296138a428cc07048e1dac3398851180e2de44a8818126111bae1c093da8d870ccc35bc6391765152e2a486c289df152c37584ef19fd152e2a589a3135d152e4d186eb1dee152c48a85970ede0edca2f86b68a973bdc4d19503296626a40d58b6d0a960c644b446db8db626ce07889b1a4d6176c90d454b97422d542a58b6c935326a42cb8ef70ede26c4078826493630eec35b49a993461bac48ac1ab17191b6e1c989f689df51bc078835b09dd1a4623786908cc7151433146b788de03c40cf8579122a4b42348d59309c5128607480ed002a02dc1fc84a089c749ac90d85db082e26a2132c5970ede11bc935921b2b26105c05b86b704ca138c8fd46818db64e5a154c6810d220aa24d4c0b72569268e37583991346519460a49a38732519428583750dd6340c1d08ef7194e0c6438188312636152c628498786322662375c3bd1dee56dc3758cb513461f2c6898725130e26924d1c9a90dd70ef477b95b70dd62fec4d187cb18421c944d78987a80221449f48743130e423a4d1c6eb0a1626ba375c3bd1dee56dc1ba8673118a32e41df88370faa268c0d591bf19720efc418910116da2e845c18725274e26643cb8b550dd62e524d1c8c5077a1f2c23d8ef72736500410c95ef28020ef4adb885127d213f44c3908f210a15244d149af83562d1a4d4c50b134b06ac5ce48b786ea22da4d1cd0d195d07b61cc859b274207b21abc3570a291b0e391932d2a5916060e68bb8833b1ebc361819c8afb0d343d7857d24521ce42c049a186f20c3c12e93fe933f03b400a4999874238da4b4c831077d19ae04681168cb30a44a60427784ee3f62236c24d26ed092623686a70cd6092432c4951980e02bc5bc494f862a4d2244dc6ab113525260979332928f4b244544939931e03c44d792c325c24ae249bc08d224e0482494c58f28de263c0788ef706b623dc0cb80bf0166048c0e4952b293d246ea9f939891eb0e142d0950c86970c6c9d388dd0fb2236440988d7103e1c948ee834b069255f447a82ea923314ac8e6932891fb13f42d748dfa7ce097a0edc1db03411d16262874483b7076c50548b7a73e50f432248a3814e1bea2f4c5e9126d228607687528207160c33788fd0206228a44dc8d91026235c40f889a91071c9c49c827e91031cc425a487f86724b32113c7b5076a51ec3d582270e661ce435786ef12be006a41fd3650dd904d61c89487026a0f961f28198902315a4418478f852e0b523a2d34b0aba228a37dc0f102391bce1cb86930bea1e4236cc20506d225a236ad3610029123e9cd8685069a0e6424746bb87761dc48c184ad143d17ae408881f0f01094ea3582530e89130610e85eb098206e40db8af88983219c2604665a84a21ea316c72b116d17ae46282ee8afb1ebc1a689470b7a15f22c0c7330552071c36c457d8d6617aa177c21d027e0bbc0dc8cd285df08744a4813f843a021c177857d0b0206e40d68ccb192a2dd42d293e9027e31a22c0c21d0afa0bbc0dc81ad10ae2dd22bec2ef043a210c2be446b866618b2177c21d010e06e40d681b705de332c5ba8af91dee32542d2894e85df06dc10e808705de15f423594f515d616949978ada85df06dc10e82ef29ea2c52177c2ef043a15f40db94f51dde167c564937b11aa440c0f4886d15690bbe10e82ef036e53d4589457da9ea24a2261d323028e130a177c21d0afa0bbc0dc85d119a50bbe2be84c1265e021c10e81b90b0206dc1778af918d226442d28c948b031744665457d837208742be8d07043a19942c08c828ccb021c10e8cfd0a86130436a81b70e562c5c25c8cac8afb13042be8581a65e13022bec21d0afa16044338c688b03150c0db821d0b4a160425c89951955169e2a189948b03150c4ca8b148afb021c47594f5199513060dc821d035a24a4a7a8b7488d753d4067425381ba1abc35d946b07761dc437986fb107e0dbc12980a108d5123e2f586b3091d12e61a988c101ce087c3fe818f06ba02fc1f283cf25190bb60a3872b0cf5064e18c82ec818b0e540628192843b) (ReplayFast.packedGroup 6 0x1302359d4f5035a06e43598b7d19ca169425c8c9c8d6706b40dc84c127da2dfc2d28980869b031c260413f8f6e025c3e8924f069a0374a35813f0d66466a245c48b09811f46075928300c6047a3d7c92d188a0e8c64f47ad88da267a399c37926dd177e39785de87ef15241fb42e18f260b8213ec39f04f90f4619283d089871684261434f8e0e0d3a38bc3730e650db61d1836c829b0ecc0a645678b22159a0f1c71703c51e2607693e08eab01cc6154753854a01ca236c0b508d91cee1b98bcc8e7321d45404185830a3eca39bc0df023d1c662fd87188e670e7445d45db8ce2341a2ddc0af155d015602a85db25a10fae1f585ba8e23033c454890724291c36149830f2bc11676a7180728577051410941eb8576167454081eb15211c2e39b8b16802f005c98f46db862a0a4c38646bba9ea2dfa316cb7f26462d922a0c5410c591ad6391872b16e11a5e9ba88308d2329f453f8a8307461bf2342c861152118c638083c08c5b0c5431645df92164c8a2ecc2a50ba73bbc039456789c2159a1b1c363183103ce35e80f28b53569c16395ac8afb1c8c5dd41e38282078cae74495885643121aac96f205504960928354827f465c09f41d983b2570424a456d8e364ef2250c59108de12822b3c771252d08761c3821c86db091c9d942658ede165c1328690843b0cecab84073837201cc1b6821d29ea309a10ec56729ea08722b3d4f50acd087610e8c3c8acf0bc40d68b4e86db01cc1b681b715810db6997892283d31724aea413f87761dc42c8836d143d01ce03988c5027d01ce09f94f500e606e4639856718de0f3446a910305de15f463881e917d203442b6457d80e606e4177813f27da15b60d68b588acf0bbc283813e8a3b02ac0548bec892711bca68413f80e60fbc09f8073037206dc56b84c1071622142e9413f80e60fbc03981b9092606dc5728199027d124e0db8ad6824b04940b981671e2106661c5819887df06b40db8a8086ab389c732815d1c2d01ce03988c507dd0b9e1aa82e686db15cc1b6431f8e560c7c2a388250ec911ae18f936a87ef051c395851c87df01cc7fa8e1d07de13048c1924f0ee2293424343ef87ee13021b6c5910f121432170c723122503263958af480e706e40d6807329ea0bbc2d1836d05de0bc45bf859f16fa15fc2a7850716f60f3446a88db220621740f485a9167e131c06495a316e501ce0d682e100e60fbc235856687df01cc17084c10b2e12441d6876f0b3e124c0db8a8f0a9e0f3446c88db102621742ec84c7150e11bc0d2913101be0ab45ea83ef0bbe29f2249c07305c211ae26080d10ad90b8603985a305c21302039cff50afa11ac03984c1019e150c2cf83ad0e4654b446b915d0346051429081c5092501ce03984c088d715f42d187c32c2e18c40028971019e54b446b87d3036e2a3c2358a7a8c6313042d1863109de20a2318d52d11aa440c0db8a8f152207a453e45d98b5206dc15d41998b323da42db81988afb4cbc2b3c1b715250fb62c894d107da231c2b989490a190db62cb839301e20db436d4507838a141a2a6c33b233913bea2f80290a9a2472249c3ff2559123623781c529a249ac95687310dd1122e078959a87ef1dc4a2f42e18726122a0e2c6b508de132417081c507ee52fa073c3bb245e493c0a480b72306039c1e7946b29361b84adc81208533052414c430b87764be4a8487db0e76054c18583370ffd0db62cb836d2b05038e07880e289171c5434395830f9511c601b91ac885b1f1cade4317862e26621c0c2930746586478a43418e0e1d8c45988b510d2440c1a042eb8e721ccc0e282ea869b1edc2ec42eb894e46641fb847084bb097441942539d023e7c2168e72847f46ac11f424f80aa25d2077d4f501dd08c6a2e898e833b0304a5040ef833a1a1c077819d2cc623143e5419da9ea3bbc127819d18da3bdc6208cdd19320c4c0778397067e23143e58ce10e4a1aac847908b0b2608c20cec253033a0baa129c34d049f03bc2c982c50e22094c34680f1049e0b8437483598c4212da1a6c19d06460dcc77b94b3134a0d648ee88312202206c2c981ab069a0a4c9d389ed07022e541dd9183249e13748fd84ad028a57143d6438181de4d44277435983562d52129c5930e160b120e3c89b274d070e06486970ff506769a880ef86b203bca7580ef06b255640ce8c0701de06ac9978b46833b03bc0ce955906b10676077868703860d64077819d19c2333477b8c992b6e0e9439281c702762de41c08253122a04bc47986fa84a703bc09d8b790b0a25443f487ef0fda440442d87d30f321e5c2b386a501e2539425a92c3096e330c23a84150aa2124c3b28667091610d424641c799c2326439283a52b6e1d0c66a85a10a9257e40a3932317660a4446b86330e2a53a48f9881f22ba1b840e395170a4207bc1ff8630833b1ebc2be819c838703bc0e18686833b0e4c06e819d0d66094a0e1c3590f5e06ac35d87532b6e0dd4342834d0eaa4c6c5aa82470c8a20c40e18a0c8eab0d643d781ab10a21aea3a9c1ab06ea2644a098b950e830cc441c46bba91a03ba0e1c2750d4a03bc1ac80f129ca500c25a8055096e4b0c5c1899b08ea10542498551038e070ca6685290e811a1699780ee88272224455870883db564c05b40ef86b2174407781ed135e301a0f6c0ef03da31b4175c1ab16bd))) (q (q (ReplayFast.packedGroup 6 0x140c14909800a24224dac0051369077600281dc8e4f0014393427f800a09fa4e5c005183d272600295b6938f0014a8949c5800a52ca4e0c00515dd26fe0028acc937b001462d44d1800a13424ddc005164126e60028d10936f00145cf49af800a2bf24d4c005148126960028b1089af001426b44d5800a13524d1c005186d267e0028b6c932b00146314993800a329a4c8c005194526060028c9892ef001465b4975800a306a4b8c005172925be0028cd492d700146844969800a342a4a8c00519bd252e0028ccc92930014661492d800a3372491c00517dd246e0028c7c922b001456f4913800a3212485c00518d9240e0028c8891ff001464548f3800a3232471c0051571236e0028bfa918f001460a48bb800a301a455c0051839226e0028bd8912f00145e04883800a2d1a430c00516f121760028ba090b700145c14851800a252a421c005171920a60028b5e902f00145464811800a2f72405c00516691fee0028aa2899f001426747ef800a2c8a3edc00516a91f460028c548f4f001462c4789800a31023bac00519fd1dce0028b9c8ea7001465a4747800a33c239dc00519c11ce60028d128def001468a46db800a2c9235dc00518b91ace0028c208d230014679468b800a339a342c005160d1a0e0028c768ccb00146244661800a30322ecc00518de32242ec92c9190d176698d8c2d19220e849ad88dd0fb20cc40d5864516c253fc5f845d381ea0f3a2d3c0f509bd167e3e293250f8515a604d81152bf909b60028cdf0b3e09b42a98cd884db00142b48cdf0a2209b42cec9390b3909b600285a719be002498d8c430a22167c29f8569198e16249478ce50b421c8ca9688d7131e51bc77b80f122ba1f4c0a2934d06b60d9464e87430a420c843b2842308520bd413690a68b4f141c0028cdf0b0246422cfc0050f46337a2cec5b30b0323143e240cd834a50842e54009800a337c2c080cd19a2488c2ac8cc70b3a002400387fd017e00dc58084bf00f239222cec00519be4cbc638858119b2163c2c8918311ee33940df85a51939164607e80f101ee0ab410f87fd072a0782066d2230b1e11bc2c88029105e14548c28197019a121c869459188de163c44b81bb0342434c90d80712596065a2c0c0052592337a2bfc8a5249d15a600291cd19bd0cb63b9877500350c76196831d15cd153e1ad91a08a870d940d244c980ce106a260c00516aa2db45d08b9f129e2d7a245ca69231910368a883ef89564bca1e9c58f290d097e19289fb0ce20d3c0c4825e879b023409043c1a78e30421bdc005180e337c66688d318810d360028c072bca31b2085cee702163ffa18ac00507a50c46338825f27ce1cea177c00517722f7448d8bd0857719d4056825f273107ae3328716837354fc3be41b78342068c1ad94b8835b0c542b44199800a220a064c723019102f600280bc81cf0014aa640bd8b022fea043c005062101ce00293470ebe3382002c1b9035a001403980bd1dde53d40f587530cc20fbc0db8777010e504c2d380ce817b01cc4c9800500e657a42ec8b5903d62dfc05e80e716ee504c37b8b64817b001403985d916b207ac5bf859f0afe2dec99d937a80e73bbc433834d00e6130420680bd0b4e001205ec1eb11c5021e54081eb0d0a2a4a002c1b70916001404380bd000a0bbc2458005010e2a1426080e70a9e1a2c5bb85d928262d645b283c10db60aecb044087810e07ac0cc40878d06021c177c4910981021e9f4812f0732507c3e8859f03d6021c07c88eb05de150c06895831fea2ac43808ad70e460cac1bd81ed90a622cc45a9101102e4e4c3cc408787321f4403981ed01a6021ca0995830b222b9a0f6c7d10ba601ca002c48b0b3a001405eca9129ea2df2002c48b0b3a07b4a7a8eef151e29fc03983cd0d56236440980bd1506169406980051dda037c34840bd951e29fc1e688d9102607ac17783ad017a069453e80df17a907b6245859d16f62a1426085d916b23bdc5b285a516ee4c6c5a783cd11b2204c2648b3f17aa037c0f6459d83d606642ce8683869a2c022cec8430b3918c62d28af08b3b1f447fa8ad70c62034ca09859c8c631f447fa8ad70ba7169442b8ae6891706dc0f586310916174c318c1eb1526219c581448b99ca122c5d245d383d61f4435d45a3871a092c9c3914a8b3b07ac2d18b0115ce1f2ca0085918a9e18c22afc32b0a9509961ff855e8333066417741ed83da09922a0d61f11d507ae0f585d2898f03340dd41eb918a131c0f595e8898f142c26344c983861302263c4c903d6168c3a3871b098d13260db81ad037213040f58b7d0f4e2c02263c3bb02a9103627788ea83d73bbc43794f5036e07aa180c46f0992103434141eb8a8215fc0398753098255a41d781ad230611bc06f8199151e1ce43a381eb11861c6c067880d29360014a0986a50d2107ae2a191830afe1dc439c81eb06561d1c383830111921644263871b14f61f4c8988a8729361d9c16584af0c6625aa2a0c1ad10ce2a42180d3e30e0e0c02245d15b0981079635a88fe832b489c0f2819483db165c3b795a108de1e240f6413f8e461cac64f40e78982167426080e728ca0d6c359880b09161ddc2d189030e8d039e26086b3091614442d1813f035a06e42a0874716ca1c6c07346b3869a122ca7a81ad0372150c4ca8b7e8917122c35947d1a7da) (ReplayFast.packedGroup 6 0x15648c6447983560792173c9c709b609c40d583790ee61f6c42e899f23ba1aac418881b05ce2832138c8970356202a126c6010e41029612680b5014a11e4138470996f60e045cb4631a65e1dca1e4c3c9199e13fc1e48ccf10ce06a45c744ffa9ea076a1e4c3c9036a076a251c55324450f263ba83c9035604040ee855319f50f263ba922303562e3a1c0c10103bb076c77b81dc85474c4c52541dd83b60a8c4628a25063207745d195f9069220e20eec14706321524395839903b6507c28888c50e860ef4997922501de0cfc28d93731efa3bec40d958b116641fc83881dd0ec90d066d7838085470ef42c091a50a220ef43b9800513aa1f3499784b9137203bc512833f0e0e0a8a0edc9bb06822c9c1e4880915fe13fc1a08b2703b60e5c2518b29079226ec997915327d20854077856b15e2169406941db93760d0459383c910122bfc0ed83b3115e13fa0edc1db13760f2490841db93760d0459383c910122bfc27f858d0732507c8a994b903b5128e1e489bb06824da459343c993760d04593855327862bfc06981ab151e0e64997850b042a03bc3188b2886830f2457f877713760d0425180ef064a1c1c98c80d30e122bc419f82a38e56423c151908c8e130d044dd931901a6128c07783c915fe0c941d9870903462ca40a289ea89ff06ac547434187922bfc3898af106361ddc3e2924f028a26ec25180ef0e0e4734584878501a61cac2a283410aba13fa3c2d2c91375128e1e4932f09462a3a389c3c90eee1f14384d24f07922bfc198918313761c2454788e9114a03bc55d8eef159e0e7c28991211626199c4f047098792128e0d58afe879326ec9db8867028a2a3c2c3871301de04c4195870707921ee49b38b2915e227aca0980d287931c4c07787070656219c54781310b0e0f249b38af087931c4c07787070656219c5478131075a26ec9db941301a615249df8b29122e0bec1e483891576128c38447139c3a2bc44dd85890e262494069471393760c843328b29074a0b642c4838710ce2a3c1c28587276e3bb40348511037257e45d981570e020a44091812b05a2142419d855915491c268c88b128d2f0cac4f5466593760e1c99843918722016c1e991830bda493a330c9230d6625d42d288da8bc319c4829459d835622ea26dc951035626da261c1ab0fb50b86170813f19b50f0646286610ae2130c1cf8ef705e20f041a58ca1035625b45b3932f18c10f06964866085e3130c33082f126b20f02178c4c305e20f060d58b8885e30f0433085711822091c77b8ca509860e7c9f682f119f231ec33889a08783304477b8ca509861984a7a85710d960f042ce8b890bc21f148a980a709b517869ce86608b3b33ac77b8ca5098619842b880af09b70c6c45b44c39dee1984a7a86cb131e05146648571074e1aac9648c93198219943ce853f11ae45743e985a50986167452584db23be111c3bb8bb30bbe17848f487850e111a2e18c81ab16cd199649c85ae8cc3198477786648cc300143a38ef713220e8c34b885b10ce25243d78661048e19c44d0868305e21c4c34547af800a1d1c34b885b10ce25241bc8ef713220e8c98580d10af61a2c337831926d91a5ea7a81ab129115c6a7a854d918a1b2c2a68571118a4b2498d87af18ae3bdca6a81ab0d2e2d5a3d7c5710662473446292c926363bdc3a181ab0f5e311c6278b53111e12f499789208f5f0e84198935b1766237431b87d90e061eba34bc33126364d6425c932f17ce30e46178703028e1a5a3d7cb5126b22f7a2b8d31b239a30ec9648c3f118a311431b8ef718621ebc1908bb28a9b4c6c4d989e081430284441854d0ae22cfc4048b4b06fe4edc0a289ef169a0cac38389eb168a504c59e83a50e4a19ec0af8799267220724f5c5a10e4615241a0457193d627c45a480a106460dcc4f78b4d07424c6c59c834b107215c24f8c9ef169a0e842a680a111064d749088b4b1686160c43a88c322024d6c5a281b5282629f459e931b129e2ce23a0c3a5069515c659e941316891536441854d0a7e02844f78b4d259215645a28b410b4216941958723167a0ecc0d1814506822d2c3df87bb167e2d241d086371765028677780a10e822d2a050cb390a9a27bc5a683f7167e0e8459d88830ede0e4c3dd8b4906962cf41d9948f0ae202840d2474187ee2cfc4f78b4d11060de49648741168915368d2888287ef2cec1fb8e1d16790fde4418b3b13e227bc5a68b450b423bb49db8069074a4c8c46b881f22ba1f4c2c482d9070e0fdc4f6844702ae1364148870102720b54168854d0a1927c6964888293df220c2918b3f118a27ae0da8a7c93d31dcc7b3882893cb06a4433880a93c34734908846f233252fc01480d490a7152442948798b164e5a2edc5db17c619d462945db8ce219bc5f0436386c621e433985da90f321e468249df93564f2c4d288e30ce626ea3bcd30d0ef127764e089150b4a1b6a2afc6db122a26fc3f787070abd0ac614981310561276e99787f693ab0cc4195890b13aa26bc4ecd32f2369275677b89c893a74e64277894a8ddf17dc2fe86ee939f1e240f88980939b193c8f1955292070de49b645d9886e509a2b8c76f0726523c32f94e881df240c0778b610ae231bc4e785d91399273e0778b61120615c463788c5139b06d457040ef83522b840d594f518dd001600280ee8307)) (q (ReplayFast.packedGroup 6 0x5542eb95f504362ef2082c9d502021f1c840821f1dfa04240828e65246a3b3210fc0ff05cd05d6205891d12860fca09dd413043e0d7c15881752ad2087c277813b28921ddc05a8275098105d6277821f108605d4172831305260ac409d80f30ee619bcaff84c51186232c40d87d50616217477787db074624cc48086a510b6139ca52891c86171dccaff88cb0faa0c2c1afceef0fb50c2e26286ab12650b962a380f284bb13bc48d421f835203ca055c0ab015a028209dc0f3027605d4a098203043e03fc12e82b1a36a03ca12ec0f304fe1ecc1d681a90a8e17ac2a781a30ee60e8c3928145274e487c33d421f827603cc77691830e4d06b635584e282eb03cc05a81a9105104ee07981a9027621842e889b6827706d4079c0f3027653d4447813b0ade06b409d94f502ea02940d5877303c7141c42141ad827653d40ba80f125f202d407981ad0b8606ac2b785831dde13020d6c0a50356149c3b9413b86f602d448a813b135e03cc3f7832306fe160c43a88cf0fb23bbc8ee89be827703cc3f78867102e02d448a81312826270414983132a0903ce002821f03c61ef40ed87b30db60e3405a891501e6205c27789a502760ad414983a50b0a1dac098837d030206b49d387e91006205446a818b0dd60ac43e780a711c6072c122826a843f0014079874883c7001405a891501e6205c098837d071a021c24889a50b0a578c2c988e30f1a02bc380818b0fda206430793d1138257b43fd413ba8262702079c39901e6054410f83f481e7001443389af0a161b6c05a891506e60c8c97389bf28260b944e0892b035a1c0440a88b32ace05c44d340b5816a03cc09d8005077609744ec81ab10b2205a09dc0f310de02d2079c0f3054a078c433813b04063bbc2f584ef03520fdc4698842827702d40f194f510ce04ec0798665102e1fbc47188771196201c1bd86eb056b3bbc4df41e3827603cc05a830b04ba51dc4ec88c513821fbc47189bf0632144c1bd413b816a55a42e189da81e702d4079813b2ad2276a09dc13b016a0c2c1dc806b077604cc15a81e30bd6151c87e89e503e206a403b87731c6a18e402c89611fbd078e05a82b5026604ec07b80f306160ee4035838f077627044df81db21fa1a241e587fb03e218e47ef95330e3e13bc0f188ac856b04cc07987f6840706a44db413ba30602d2079c8c5016b080c05a84ef040653d4080817502760294079814b83561dca079c14b040603c497c94f5020205d409d82b501e6130a15ac20301e20474101814b29ea04040ba813b01e2001426183b727f21af4a0c836906be571cb25849a8297080c07892f929ea04040ba813b000a136c4c7814b02a206ac4cf80a10632047405b85131085080e15289db075a219c15a8eed1dde504c0d180df028a153c2a385eb040643f44f281a907ee1c942ce420393b6219c15a8eef0bd6504c2a383ad21fa080c4f245eb83521f6a2a3c1a9133d080e15a89db28263bbc1d690fd04063bb44ab81a3028a037c433854f075a151a2a7c1a910b9151e19981f1070e1c942a3882110261d6412294b103be3f8caaf95ae856b276c1d686db1dda3bbca0981a301be255c4df89c1028a0ad43f790fd28e2153a15ac867102e0eb415a459d8bd60db22a7c7fb038e076a15ac38513821b6c87e87fb136a1e0440e8821103e440c40993ad0282445c1b686670e020ad4471437b89de2692173c1b506f50b964d789bf13821b6c47183d1122905d64d780f10a4e26bc07892f913020294496800504ba1cec3e389d50e4a05d435e92e7093612dc29a908e82eb0294496800504da218412e873b01e24be44c087250f8e0e943c482e51176274c461910102ea1e5a172c00504da161c12e873b01e24be44c08789129e02d448541758d4a05d4a01899a84bb09744d780a50b8624b212ed1b501c723144d7850b23060eec4ab924f1dde06640aa86b90a6a4ab4a3e837a814b038c46280a4822f0e7c123825d0c890296a7a8eef014a1cbc00286cb0f92031c4d990530ce2167405040e3814a53d400286cb13961a7c00282e4814b3bbc39794f501c62314a7f80a5022e23041734117814a038c39794ff289253d477788c11296242c43087dd06fe04c446687d7031651bc4c780a701e211b41ad83650392045c135854f010a576a052c0a5016b11b4078946f131e0d940a581510392557c33540a5a9ea1cbc77780e3118a53fc17380a5016a03044c783cf138a06ac44b88da85cf1e244a5873b12de23d443040a5a9fe53d436588c501c63bbc4c7838f000a1f240a2890f124202940a486d903a63b14796818905ce218236cc38f0db209ba490c38f033a077c36cc6d904d5243e1c780050246029400388e0814b146c052811700c6005246dd44906f24db433781ab108523060d5837928921f6c4218829073e19bc191936c912f0c644cf43c7866e0f1a397ceef000a1bdca7a80050d961e4c3e489bd0d56415c92380f111821cbc447c56f09b51cbe4bb879312d253e4397905a85fb0bf4a1f46f7918a1bda18fc549063d202644184291d1901360268f631011220e1298495087e109c73b44958886110424a425384a63e7c222842f2171202621584d08f5f0cc4498479d868a1e3e1c7878e8f0b163437947759c12383421a8e108afb243c395857c88f311e41704713a0ca41e423f8eca8c03) (q (ReplayFast.packedGroup 6 0x2fda12bc8c504390916a7a821d95d20874649886703522d9a10ec1b515d107be9da83fc830302943fb415382a61e240d587db030207bc26e81b503fa460c9279421137e072405f87fc83df1f440a9878903561f6c38381ef097206d44df41ef934627141498447104a27b20c0c18102a753d40a9418183021f6c0d587888303054c3838777054a219c3c483251dee1f1c35d89a3067e1c94b104153937e06a43ed8867036a1e220a1c867003102b67298113206902260f786da80331fdc006c3ad015a00348a088e2801b02b440b800d122a00640a1858710ea1c1c46188c9220220643e980970f6e1b6c10b931f138202240f789bf042e1b040a9885301a5050e056801927461fba056c00d122a00641d6881728e21fbc2c388750e0e230c4649101103202b447184d30db607bc15a40ad815a183c4e040ad8672022633f87fa801b006405680892bbe51e43db821d137e1abc006806b0ff627040f88fe4801b0e1c14b83352b1a0032044ce1d048a0e1c423881700321b2c03986db042e270498f88d5220650fc33383850b0e1df438088d70fa6207c46e83a5048a1dac05683870302050c04482d51db2034c148836b11c61374416939904ae09644d2960b1d59050e19d8817287e199c1c285870efa1c0405683ad004a0b040a1825111c646749cc89a52be21292122c6db137e07bc46b881f21f60c3419a833b13821fec0f89517079d02b605690fa83df54b41e7418b80361d0a056c1ef0db6085c09780190d96205c19a833b05860b1c4e089b500e61fec1d287990b0e0e1446a87eb2206062ca1f80a70cce1c3c47180ad04b60fb43428095099907beab480188287448c15c8e3e8113111c32c89ec80333bbc4df808900320314927814502860cd419d89c10ff618e418f83ce828743ec044c8170032031448a837d02620cac04487ef0b0e44dc38388c926ce1f9440c87d3249e270415b814502a6072c069854911f61d9c0bf87fb0c6601d419c8242811300643d9808680330ad440b81ef1382387448a832b02620df436d82170ed603141d6818104ea0e9c355937b11aa235c88187d3226e1fbc3b7838d0b260b44a0980d30e46214c33186b717661c0434287fb0c661e4419c83410032011404482428033050c901829d23120c14122865f0f3e1f3c00c82a704c23f221a0cf3922323cf2168c1ef1382387404341ef879e1b6c10b83a50e4a1e6446b87d3103e0b6406285110e86144436d83a50e4a0b644ee832113da545c2238147070e1adc5d9829103de1c043fd8633067609047be945d05a10b162c792bf032e48d403090d28497267c0f887da84070de41c188ba83fb493c0349182817b02f44ca419f933e1c9442e4073818a080c0cf8073000a1fdc00289af13820e7418c859b0be21b6c10b89b503fa4e2c38088dd058a1f6438188e2842f16841e741fd800a4eec2a4855101a611243424073833e080c06283f309220d040da859b13920b143af868d073226040398725082e092c1db840b2b9a0cfc0fe8216882f01cc2cd82c50e02272400287890a96105a1a0c005018a06d41a089db12150d061528981062617c445d8005067e0d043c480ff1dcd0d064c0873b0e4a0a9419f83130ed6006c4548743028e0d02248c2032369102e00289da87e7067c10183f287f7015c889819a87e7037c8c1801b236a001445481b50e76260499785a51215067e101895107e6067a1fac08b293d03ae075951487e7080c37b8977003625a42d288ff265e136a101c0c507e61ef410143f3a42a080e433820329ea1fba1e7c01b01a509de43380a08297219c41440c587f603143d383cf2636076a062c40b07ea1d4c248892d04ee006c1f983f5018a052a13bc92d07ea1d4c20588ab06261914418880d106624b41fa8753081622ac24a83bb06e60e741898293054a09dca4886fc84ef09d4035833f1b1209da24ac3f50ea6102c248c7390b4a006c4b54417803622a2205c0ef07f624b40d5863087f70f3c27f43f78eee060a1facef707e70f3c0ed40a3814614521e7c1a9036a1dcc433892c84ef361c13b43b9a49e1c9a1bdc38d29f5063e2d289808107020c044818f079e1b521b4c9af0b2a46d21afc2370ca5094e1298883092a202473a430b80524422173d05105cb415436790348567058470942b18b821752156c0e11f6d087e0f492888437410c3679044834f1634002419f836a1fba056c0ad134a02bc40b40ad815a02a4421419b8c2a49ba0bacac5035629fa0a6c553003504967ff816f1e450416964801a81e716248c940e3a0be41ac2128e5a816b12fc26583c8803f04f409b82ad0b2a15ac47b401b8276006c4b2801f08ee02d407180f3027a069ca04863f096d03ce09d93e90035038e09d801b07320aca05ac01b12ca11dc09d80f3020222e413f401b8276165426e886701e6040405a817510aa11dc00d8417095612a40c792f9020a265c19f819f0f8e04941ad92350335006e09d886709ba1654079831502ea215423b857712f202d4082853d01c61f1c10d92f90e6a1cf407e84ad0036063c373814d07f6459a10dc7c713aa0cfc32a908120e63c14846815100f210a420f8e65210e1c7483441518d061c1c3a340e38276219c07981b501c5041609d886709ba1654079817510aa11dc4bc84ef016a054c0a8833f031e0724a3e81050776) (ReplayFast.packedGroup 6 0x1c8415a81250a865732092c2b5049a01540e181a7072e458c08f808b0462007c00293c326b24d1c77b833f126a400c15d82b9024a1b4c24e42bb9e6210d47974231800a4d1c0d386f304610ae6077813125921c2215ac005072e015438a8720849b00140d3839700aa23f43904231a3f20d643264055800a069c2d9824d0f5a08c400293470d26070c0d3876f0f621e0c286857300a9093611881c3034e09343c1829d89c2143212bc01f04ae44ac50a424da7b20012118c24d1dee08c4a4f424d838600142dc878323490156201805482d739fc0b58e1e83870e5c00281c3239a4b4c12683fc851b001c00588e0811300140444253834e16340444001899e2424431800128a909163b783ad0b2e11bc2bc84d90c15087606480d2842f1c1c41442098eee01ca0f6c0e70859077619987ae81c7038ca028e570856417203dc07b003d071e2338253003d063e485896f031e1cea0d9c82910c221744cf870d12e1057e3898ec708fa3b220a1c4630412007a093c7770d96215c03940898eee006404480730d96049c0cc91b4824f1ddc03986cb04fe219c3d985470a9e3bbc2f581c72a422792044c089283e38743fb40898766069425d81a280330224997801881f314842b2851e8113049c0af87ef003202242c180d113490226093815f0fde2454383801928fa16540a189af2a16230c88087f10cfa07f436d808907424d6c4df80f91151057e0938143003226bc48a8373036627040ee86db125626d410b870102bd077628580188367049c0a189af122a0064191941301a606cc3c983a112561c040a8c5a10e4615249dd41279dde238c0a189af122a0c8c4df8127018a045c3f78019028626bc48a83230c8a20c488080c502a206ce28586da82a3085c9bd41178ce2045a093c6cb028626bc48a8019064626fc32288312202049c03987ef091e0222093c143135e245419189bf073e1ddc17491210a2615ec33389a5092613bc069852f0abd040e2868761288d007e00f812702a225240818cc903661ed466283c1051906ce0a88127129216d40a88127129206cc8c88cbe8367049c0a88103199251ac927852d01ba1a944a4918301be06cc66385b322da24e4a338c3b15ee23e466241b382a2049c4a4810327d633220b8c4e91299040e093801f02060a320afc3a5091104ee19585490e4616840f64103824e05440818cc11dee08741d281010f26280c4a4801f048a0f0498d829d187646c466383850b0e1d0c8ef814726b657840dc8bb30bbe235414a87010e0a18cc0f881f5220618f4a1f88911126222c432866d09ae443a093c127003e09140d494f50d09049ea7a8103024e148c0d94127803e09149e181a91616040c06793b7028a057c09388c322024c8c70e821c824f007c12281a927862c2c2c4933d03b650fc33387dd13c22c12081c01f259204ea00fc86702a225240938151003e040c4338cbf198a24346648eef2362002461d858312522bdc4698c0111ce08744a7932f18cd007e00f810382a2219c4a4401f90ce054465f801f198e05440b881510d960a7408188d3199230042bf9182803f0e6402d80a702a24e743df87b1199232fc00f86cb123e30ec3a2829c803f4e740ee87bf02a232fc3398c0126b2199c52887010f6233241cc858f032e247c45783b31876477c2a5801f115107764338151197e19bc66341719dde30ea00fc553003d05460a88171056a24340ee42b582e20ef415a828d0a1605441c881b515b21c1c58541dd856a0ef415c88a902e2460c0a8828d0afe0e44198850b030e06d40ee8ad916162acc18889fa85730ad40a883bd09460a3215ac8c502e305c40d5824482e3054415c931b123e05c415a42b982a224a415c82b5856a2c3215cc151074205c41cc91b1042a08740da8ac70696076a0a8c2bb000a3bdc10e8151118a1a420b8c151043a0ecca0983bd265e12e445481a3028a06d4585815f8d2e2b620a8c151077a0a340a8932f057105460a882c1263606ac122935902be312c1e88c0e82bf0dcc392831b07421c1c0af931f0aba0b7c0b8936682a31c9418d82d90f260ef43e381ab048a4cbc19f81512c410b0618d81ab048a4cbc9ac931b18f230a45f58513018e31d215cc2bb057206d456c42bb836a1a1215cc3bd0b4a251a15bd3c300090a9e1ae835b227506ce34882a7048a06ac0d48cc9161a0bc40d98cf6854f0a9c10e8691030e33bc19082b510ce2c34664931b05e24d646268381182246c467c8513018e33aa15ac1b505690a9e15382b590ce3322153c2a719f21a4419883b3042a068c91783950292304425c8b0d057633ac9088539257e04f427680cc854f1a44152c39904290a7666283c115ed09d654080ab16b9096628e944a84af1dd412b8f4308863d1212bc43d086e3d42122c85b048a2e1c12b93c30519095e1228b8710b60f048d88b84848b09145b9885b04ae148c5c44257848a2dcc1d6885b04b22d6c12b8b8104ea0e1c1e58e1d21fa1f0410e8b2f170a0e9435b4275870e0c341e2425984b22e241228b73276e051412b8697170109661228b730a46216a12bd2c910b509161de828d048a3bdc10e4245918a2e2416c868b0eee449442d92c913322e0210ec21d13224c6c1228c9304ae329412c911b26b64b246504259848a324c10e8991263630cc46e87d923be06ac3228b6726b2))))) (q (q (q (ReplayFast.packedGroup 6 0x164756400180ba00cc7db847f00fa1ffc070800080fb00cc7db92d5107a475c306804d1f3a017c201405d80663edc306804d041a022c00c80df01f622448b0840325aa3ab402e805f1eca3e742f6822b00fa3c4a07dc20d00663edc30685e3009a105c156840300ba017c7b28f9d04560a147d682ff23c9037e30685e3109221348b08895082e13141f140918aaa0132029c04d08b238ac27d816d1e2501360198fb7009a38ac1918fb2809b00cc7db8fb3079e0df47d78fb109f24af47de874b1f7d00ce0198fb1009a38ac22e80531f660d047d784fb007a3c4c2a9800300c2024c11b807d82de3eb2029c04d1c5611740198fb100a63ebc1a08fb280a70134715845d0ab6014438e404d9f6600cc7d8804d00a6186c7ce822d02ee3eb2029c0331f620e04026820d08ae3ebc01580530226024403e404d809a3ab408780331f620e0422b8faf08fe037c07d864f0c0e4ea48fb840a81f700cc7d88381009a3ab408784571f5e11fc01585dd07ce03ec420404d80663ec41c080df08ae3ebc089816102ee05b47b28fad1e26469c2f68f9d1db6186c026847d1f7217cc4e640fb90ca102a06fc0331f620e0422b8faf02261b2c17480df1f72184c11440df8d960e0420391f7275100ce7d992311eca114407d92311eca00cc2fa820925fd00ce7de803300a2019c22880df058616ac7e040dfa57a3efc033845101be08dc0ae40df9f460252019c62124621144028822700663b6c08d92e528c2019c292827903be4b0c06f88e484f3046c1138fbf0c42114496d835f1f7a05763a78fac82373ecc9188f6508a203ea019cfb308a2014403682c3006638ac1e884f31f5d00ce228873100a2517c02894611f5e089c7df8451095e3eec308806d1f66188408d92390ca24a547de85dd0be63c4c3788fb90066195c23e89a907d5046e02894611f5e089c7df84511f6648c47b28237045e3eb416d830702ba264c789847f11da3ab206fcfbb1f7e3d9406f926b023608dc11782db060e3e7414582791345046e06f8fb31c560f440848faf00321134021811a844f3ecc9188f6508a24af407d41df8dc63f0207dce2b07a2056c7d784fb1e2502360d582d100ca118c9ac808d16d20194168935906f247341f688c517264b245c58147065e03ec59886670bd10676a3a946e811b118c03282d126b21ddca0983b306a62e2c0d181a50a9205140a4851b011a06740ef866701f62e4c11381410db103ee9c6946901f5118e99781b515110b4603281ab108606d4a7f801880cb01940da8ab480cb231c19882d10792119c35f8c190742019499792c9182e2fb4609870702a10b4623382d108c63064238883122024e9c77b8bf888e30cc446391dd06e21ac402d941f037e1d045fc446388ce0cc423142d1877a0b42233c1ab0141118e46383bd27d6305c358932f239a2fb418883ed0e0e1d9c45e87d923ba0b42224c3330ca60c7403d8e5e888b3a4c86d83812195046631384af0836530c08c44439d0212046ff44418d2e2b0221fd327014110f6277897084ef04c413b414b8352052a083c743020d10ee20d8142886f019c25b4435874a1b0a219c673085d0bbe177889a88630294039442f84620c4436e442d814a03121c1c38507060282215c5f723f10d1e9ad83470ef910a638086f8884f0c440ed44258c4a1eaa211c03d03dd10862c18732883f0df41aa90a4883b0ac47b6407d883a01f220bc41d0c79102e20e84d0880f107426a43e3883a0f8a1f3c41d07cd101620e8406880710742024401883a10021f9c41d099d007e21d801e87e310f400f43ef897e007a1f6c551003d0f76265801e87a310dc00f43cf886a007a1e5c441003d0f062a2801e876f10c400f4397885e007a1c0c42b003d0df6214801e86d7109c00f4359884a007a1aac423003d0d2e210801e8683107c00f433b888a007a191c443003d0c7e21f801e863b18ec00f43118c6e007a000c42900010c1633389de809b10ac026419990ce066209ec1bb0b21033609e80cc85e3083418e42e98056176216fc5a707e10026433800883370454238405780ae066a168c54d014901960328004859f09b458042538ae20292112c253059d086e0ac816f1ef1082611b92a282fb10cc00f415382a61d520b5c90711524f7c067410b8f961f1c365820880f301e400f40b5803e3afc08080d90d3e272c05a8ed0818752d419f40278dd205a40ed4025804e042c01286050c5e030c0b58173823e00620b5c0250916162422585ae82d340c40b4821a804f00940b589d1004e089401286050c5e030c245844b06a105ae012848b0896009c11286050c5e030c280835082d340c436886d32099042e012848b0896009c11286050c5e030c168816b02d205cc085416982d60094245844b004e0894302862f0186398480081691ee105ce2f6835082d70b44012848b0896181431780c305d205ac17882df0bda05f40b98f4e85e305ec1aa42e982260b7e012848b0896181431780c3058d0b4601286050c5e030c08642c782f6392a161c62104eb0fbc20d425984b209d2160c3310d890aee1988af881c7007c1ed8345012a038a15cc08500fe005215ac00b0026024a0b5c16b02fa258a126c93507b9015602a80c10df508c625e801e838712047e241a79d0a05b47aa405581e20152092c4eb24e50156002839700aa) (ReplayFast.packedGroup 6 0x43e3d0836e81bb434485d94dd1f2d02c62218e9081330ec40ec828881133e140b1906080eb279c3c7406f82a626f2016c31107821d92006cef70fed001603a899f005a0284037800d10c200144db837903022314a37898f018a006c42e835b06ca0514a4f934312e20c5c0d9945d2892202c0e981b90e0238f203acef700dd00b600687f7005a3bdc4cf402d801a218416c802d00e626dc04488290e2e20c440d800500321b2c3938075013246a443d4099828a0b6401680730d9600344db80050772006203ac2d9005a00344db8861011220a438b8831061e0dd43ed824700ea4c7419f8d8680eb00344308829061e0b6419f8d88805b00344308319001a218403a80191dde1f6c01680c50a26078a03ac10100df00343fb402d801a218418d8671001a218436587770ed20e741ba88510e06240c41888330ac6160ca24880d100a440c3bd806f00ea1f6c45b824713c609ec016882704fa17bc04c82950d4e1aa444487e1062a02c203ac00d10c20dd4ad8800d10c221744cc843c80df2144006886100de1f6c338839d0e0620c488089030aba01d4352879b0d8e217203ac00d10c219c41ce87031062240c2ae86cb22021ddc006931f0f9a037442e406f8ce20e7438188370faa1b5c1ba883322061dec40289030ac615844188769116e045c12389e303e200b441385ef052a07443f988890d4e20aa006c075105201bc43789b71dde1f6c006899f0e0e043c0a7407580de0ebc77787db001a267c1c390fd2516202c062824b0c7201d403580a523063f7c00c953300ee257c02c954680eb01bc1c3928b018a0ebc87e880b0c723bbc3ed800d04960f14186899f01420504400880f11e2088c1b6801900ea1cda0a0c06f075e0e1c94580c510de26dc1c180a10ce23bbc3ed82470ed21dc4006899f0746201488189e30ef61dfc0e587010af6158c3e7829105aa0504458406f801a267c19083ad10ba00344cf806f21fa20a4149801b2bba25c2037c00d033e3bbc405806f0496062c7f1415da9ea00620aad07720be0d54835414f803625c2087c72b05022094223400d829e202c006885d0122001498d9413136e38743ed897110520ca40a540ff8d2e056409d409180323874414800d029e202c193810f012203fc4db801b12e221740c1814b22fa1f6a07fc14f101638740878091003625c4006885d2bc603143618eed074e03fc3ed409180323afc06c809082971c1c2a5410f829e202c00c8077003625c470e8829001a2174391810f0142073400081e71f9e0ac4729410f8036043c0a7880b003238744148327003625c4006885d018a060c31c8bb30b460e9c3ed400d829e202ca7a80191c3a20a400d956912e2031400686390f6626dc1bf89e9225a028442183010ab6194c0a5414f803625c419c81550fb603fc97381fb21fe499470c814f02920a3c145871b1052094400a885d0d4a2dbc2d086330f2a235c2a4832b2c91055619c83a92c6e05540ae9141003625c42a494f500321ecc4db87710142234c421846f221240042758515201219e410b415d86563874414415590ba006c4b885a129ea006419c8155018a1aac9bd88d711b245743e987d502ba26dc044838d1052214c2a487230e0209142c988430f221314af9415da9ea0fdc00c4155803625c4a7a801907521ef44db85492282006c4b883a726b6235c8ae88d5220602841c188d3108612340e28667255a09943bf414b87820c4481c411b814a0062087c68f0919042603682c2801b219c13f800c81f71ec42c5947b05521a0415e40e585ae174a070c247117d037e168894a812300640a580771bf25744aeb8fcf1d460f7c13b408b803206d43fb83690fe101f60d181450d2d017673883411cf9014e85390c106b23a22028ce7b06823a1a026d21b25ee12ca019c72b0e4632f2015c2e1035e0792010d26b085616b2001c003079605f472240039c92007c8084001800638ac00081791f69000e0008fb525b20084001845b1f6e00047da87570a063ef2001c0011f6a008400184551f6e1d5c7de87511f7e1d747d691e102ca3d92001cfaf00063ecc01080011f6a3ec422f8033080221248b0804d00563ef43a685e71f7e3f0430f8fb8805701347d880010042117c01980031f6600ac7dd8401109621947d785f500a23eb402986cb0d9e467c7e08fb90b92171c3c186992ba611ec2d4840b0202033a029cfb300420fcc203847f00fa44fa028c00102f63ed2026c001004201347da402b800200847da802b009b1184072402b9f620004010845f00663ebc0018fb31f6a3b947dc802b1f7a1d6c3a685e71f5a3efc41e925b23ae3e7402f840480570004010802b08bd00ce0008fb50c2e184c30d8fbf1f763e74117925b1f5a1d6c7de802ba4ee3f02010c0011f6a00847d8836b1f6500867d980011f6a01440be831f1f5e51847db4003800215247da4001809a15640298faf009a00047d884531c5600ac0198fb70bc6000c448916125d1000e010800300023ec40198fb700a63ebc2f18fb3009a12bc0708fbb0c12105a010c04d00023ec42298e2b00423eca001c04d00023ec42298e2b1f6600cc7db8051041a4d7c1108fad0006008676d810902e5000e28782f9040e0ec47d987ff0042038406286ed0dd20f0c3c381550f8d00060298faf1f6600cc1ff81430122000c02e800100fb)) (q (ReplayFast.packedGroup 6 0x8c01a80030bea191c84089d50fbe021a01ac05f118a008c32485f7006a0ffc04e85f50bee008c00185f91f6608340ce87f3222608bc01a83ff035d00d632480230006025c01a906b24623de40b0821b1cb63cc4033927e806b19240118029006a025c2d580b5021205dc0b78e731e9200e47f940b5a306017a04bc7a3006b017c32480290006008c2fb85f30bea191c01a80df0032058c04b87b3108a52fc05a89cb0a820f04868416381be006400185f90be6191c0b185930de5058e21c831481bf191c21640358006008c01a809793aa3ffa01ac0230bea40cc01a805f0f6617e40118fb30c8e031400185f50c92025c169896711fe19bc12e855a812f000c2fc85f70be6191c27b93970872272a01ac5f900463ecc29f80030bee17cc2fa86490b7a083483c90a121c200d495387f323ae025c1178ff1250e058c3a780df2175017e2f9802300be40ba04bce8306b2059c06e405f8006008c2fc85f70be617d432381e710f206041ad805f0f8a089428c8785012e51bc06c40979f6606140328153012e0aaca3782591d6d025e85281e31da5017e0c085f30bee192432385f503e2008c0f388790b5617e47d98029000608340178389012e05ac0e787f32226070c182810d1d4208bc084805e8387025c32381f10c92079c2d580290242047411781090385025e32385f303e2192401181e70bee21e40c08389071616ac01480d9012e047c084809c830317cc2fc80030c8e079c2fa87210f8a4cd40e885f710f20d8c0ec85bf0b7a0f149c389890caa060439282e483a3191c2f985f50c92008c0f387210f8a17dc43c80030bf216f40e8816b01b2025ca618847270e256a0e8c5f30bea191c01181e70e4217dc43c83630f8a17e47d981d9000616fc2de825b03a20f140ef83ab1312081c35585db17c9081e87282ab20f505ae3e28fb31da63b24155816b03bd079e2fa85f303cd07c63d185f30bea191c0f3c7c306f61f2a0f1c48304b601920efc7c50872083a0ecc1d90006008c7ff41d98c8e17d42f985f90046000c7d981d101de0aac81941d1844a0b2487e87c48237046c74241c38bf2008c7d980030bee17d410681af0ff21fd40cec19d202106be00180230bee1924106805e826b04d471d405f9ffe40447ed901d0696017c4539255205618647ba82d9206a14b4a57409d813a40420cec0351ffe4a9c819417b9dda460c86987210f89058e02f8408811b023485041359fda0d647f7411b8386428a001c237004617dc3249011000640ac724809d246205847ba40e184b637e204ece4906b24072046d0bb06b23a0a044c3ed0e0e0f82011c5f70be617d432386490b7a00a404680c5013a0f241f781db004605f423e83d10682408c04482371d1e3a6c2d5811f11420b0a044c0c507de076c23e8341204602242dc92e481bf4af4828408987a205f40148e8f1d3625142d5840d023d008e32485f7011a191c04e83c907de076c0448023046e047c0908e45070205b40b08f410bda3e02011c6490bee0224011822f1c8a0e040bb905c804702343238649013a0f241f781db0bf208e404285f50bee037c2fb85f3023a054c0b781630bee17cc07084811d52008c75240e19e8e008c7c440df9ff6076c11c8115018a05bc0b18f731e3e048c2dc92e2811319242fb85f501be08dc1f680e125ca046c83080890e9e14d4857411ba46214a47fd81630e9e3e32070d06702f6058c85692311f15037e3248647011a02741e483ef03b6047c32486470bea17dc04680c50b721cc204ec5f70c8e023408d80c4811b17dc2f9957b013a1ddc32482310be6191c0d7808d01be1f342f0408d835e023404e8649046217dc2f981d1033a0194118863307da296c0708331202e40141e882371c9d038663488a1026a2dd412988a301c1067604685f90be606720e8c1af011a027432482310bf217cc338819d00cb019460141afa9ea02320b5c2c921f9023604e87770c9208c41ee85f70be617d43238633003205ac04681af019e16249dc85f30c8e16fc2de85c1162e1cfc3919051060a0e245e486c905cd06be2dc8018811b08c41ee801903b200642c48777011a16cc3e281fd230603dc3fe819b83562a22046c0a706f20fb41988eef1592477441a87d30eca1d9c0d78707011a2b6a0b5c64907ba00642fb811b8be621e204ec64904620f742fb85f30bea046c04e8019005e21e458a409da9ea046a04bc6470b7e16f40428237045e066c06d8097013a027c3dc84b50d922624143411b8c920f7408d864904620f742fb85f303a2076443c85f70be617d458a858d044a213c3d88adb162e25b42dc816a83b321e457c41d18be617dc43c864904620f742fa81d1109e4e7416781ab1721074632385810be617d44d68720839b07341a083811cd9073684b83d11cf1072e6fd84811cf107160e581c507a20f3c72f41cba0be396c1f89076838b395c191906283870d641e890bc826b163c09a41b39d1e0e0486341af8ce20de445b939f0e9e56a2028c051217e3a1c1ac90a4833f43641e88e9083170f3c1f88e828307028433a8b748303250416e8cab0ce22fe20b9c3d1079642aa0b2cfb32aee00d4734405180a242641c08e6e80a30f44028415f866e0b4a019c0331221054e38981c302bd053e0a7816d02b2388a0a7c2b31e1d050621287a8822f112c27d81ef0835) (q (ReplayFast.packedGroup 6 0x5e044805b03b6061c00b93af0031005e00c87c10f26016410e8743002e275c06c80831dad005e06985a10032005c4eb808a8113006402d81db0f8201640c389d72826031c04580d9015e2614069405b870a01649e488c32202016c044888d01a5016e02c83852792230c88086cb0f261a94355805b0112034c10e87432646025c8b98ac281134b2400c405b8d56504c02d407d8656022202dc0d31c3a4edc77781450881016603e8aeb2826034c02c8adb0032016c57c93b7028a4f0c58a886715120cac38386970a92023458b407d80b22b6c189829300b62be44338a89026200649e195051629016600c805b15f20e1c02c9331162d016602d8af900323874575838727862c544338a890b0e0e1477693b700d201642c485110372055c38084e1027238c428486010a19016e0668adb00b60ecc06f405b80b62c5400c88af0335016e1de80e31152033456d80bd162e016c57583b300f9038e0668adb2826037e02d8aea819b06ac9978a8880b702f458b801903562a242d2858f01a613742a980cd06b607cc02d40cd8b1e22640d280cd2b024afa05ec1ab00322a24486924f0722076c8c188a515b602f455a40c78a2e4eda05ec0c7017a066a063c3bb077a00641cf8ac927de0aec06385c50335031e0ed801925d62c5412f89fb069e237c54440bd8a16589c58a40bb8086048205cc7231551028619587070a92006405c8af90b0621d446487d3088e02843b140b986561c1c05d8b0302a202e434b40bba7620062050c8530e362b9c58187b528f5022e00c802f00b34b24069402f80b22ac40178aad070e144400c808b075e1ee48dc8eed05060502048c8870006194a045cabf0116076c02c8ab1075a00bc55690fd1c3a2a5421a8aae811700642c48059267a2ac202cc46700b24cbc556405980b22af400c8467011602441528aae80b30dcc02c4091873a0bb2045c46706e6207c46b938d157e142c55e8059805e2ac419280190e0e022c0488abf0b1e1524927890d077605140ed81a5245e02845578149017622d445e91030fb24f248ee8ab5155614e402c40bb80321d9c351831081430e743958447104a19ea048c02f08ce2ac2045c707005e2ac419283a102a100be00c802f27862af2017c32b0a9200bc00c808b157e1a6c48b856d0141022e1bf832b0a9204ec9df843e805f00643808707005e2af200ec0a10032022c385809100de007405d4091814202445568e1d017706ac558409181161c2c050854900320cac0d58707156202362b689168117028400c81ab1562387412c93b72786051434b806e810716ec541406f962a2a440578abc806b018c01a400d801a53d40468018801b3bbc04191830106003499780910be201bc25c80190116254405d894b11a621b445d40bb8122020c006961101fa159c29c82ea8117003425c808a8123003425c80ba810702f400c8083011b219c0d480908107020c05e8019036a1cea041c0bd003246d405e80190e4e049c06f808307da4cbc48580bd0f8e254438394131152156c39190ed043e43aa041c08d265e242c06380bd01c61f1c4a8870701d6020c74e801b043e3a7c45440eb817a031c4ea80f707664be4454814b0f1207ec94940e3817a00640938726811b4cbc05e80190e4e049c05e890b12a20234383801b11521a5c0ad813a81bf02f404540c7817a006401391b4817b53d425c800c8177066400c40b98736546a05ad281000647e204bc3050d3e4142043c53b0031009e043932f004e025c2cc81970b5e13ec01385990b5e025c10a8867018e065c442805b017602d40dd81a0816b048c0e485592b16038a04bc02721a6131c1ad802725de02f48c34027a65e009a046c37306fe254202cc0f50ff9009e02c802680ef0734046402780ee021c06880b9004e163ca5c818d016a219c1a28096817301dc04380d1016a163c43390d311ee0854adf81e1067a055c2a980b881a3163c0db40cb868a071205ec4f1019902e605c900102f2390a05cc177058d009e04392bf0b1e23dc8a98059016a01dc43385af09f6461c01391cd01c5009e2d79231095e0434013942f123102d605a8063147a54f495f40b58342068c030835b2a810166043858f135a085402d8197293e01642f281a0812f025c0bb816f1c09025e721816d1e39021e04b89ad010e01dc04b80b50b2a48941f240b5a8ca07f41a980eb0862219c101932f23160cf405a86b3102221c447940b5800202f44c3866105de21c44894097810e022e0da8018810f01dc433932f069a00042ca819480ef219c1ca807729fe006404581b5019602e4043809710ce460c9278369113d025e00d84df031d021e43389da80ef4d641ca8215012e219c03b82f122fe02e4065858f032e172c1dd80870686390c0bc807b2002155c3a1821d201501de04b807722fe0e542c7819726b2219c0438215068607747214097a2fe02e406583950b1e065c2e583bb26b2219c04380d10b9a085404b81b5177e2e9c5e38bb5016a2f142c1894f0e4a2eac227813301fa041a05ac395042a219c5da8bc70b9a2e9c9a38bc3068607740d64097a6b20e5410a8a9922fe02e4065858f032e172c1dd8aa9012e034c0e4813d0341025e2d2932f152d021e02c8a3d0341017e0d481b516e900d62c4808f149a154c4a9402387ba0fbc1e44003800600d48d240038bf2) (ReplayFast.packedGroup 6 0x4348c781db02ea1aac111ca9303562c0a110c16f1c19064603a804f006e00ec0c885f32292081ca1a808d0c460d7c4aa878704d64b1c01a419180ea013c0cc819129ba4a6c4aa81070f06022488742099ea205bc83b4191927e01d40c880890425064601b86fa80eb06640a680750dc219dc061415f8a364b8a0a5c3b30292104209fcb7f0d2e2d62061c04f0dca01d40cc80c30286018c0b1815d02a2051401489070c06025491a80350dea43cc01d805f032204fc07681b503520fbc5bf8723044504fe14d815f078e13d4a17866881db02840d58a8115261a5c54840c38332058c0ae8151009e04cc01484fb03b24b4c2fe9259127e083c27c84e9149a43cc08689070af219743508eef0f1e028416081750356052a03ac04f033204cc014852b00e201d496984e9001649cc92f4075833204cc027807102c65374a17852b04564a6c919815d0dca054429f802900ea11b414680ed247a0054091829d0e021c6410483c7061a030c23c813f16ee2e6424f8b8a827f06ac9de826c8187088435a81ab027d01d60cc8133009e01c40b194dd285e14ac115862f25361b840ae86e502a2241c03a80c284571b3409b8694818724bc06180cd131656cc2be40758a565374317942f00e200a437f8175076605240d282cb24e604942768075012a2dbc1e3830d0452052c0d580a1859e028456b414b95022a4c0a58a90845306d40d48b5916fe052c5be407584ae58140b781c500ea0d12113ca7b03562a6a110d019206a0f3c8244135826a08841e783412195088684c837d2165087e808901506fa403a027c98f009d085610a8f5083f30df47c340a3a1e6028c3fe40ed823e03b4939821f09c20f34a17404f8442013c370816302ba1b940a88199026600a4113822b02860684114806d06ae07e2115c03924fe3fcc21b4227829a089a114c1a1082a087a113c1f921e61b34adf942f2c3a10ea0fcc1a103460d6c1b283b30e8600ac066809500c23fcc4ae9433285e087c0fc8669096108860278151033213ec0ec893f09f2068c11383b31c7a0932027c19904424ac402784fb03b217f449f820f09f21a640448141133a089e78481a2809f263c027404980aa04f498d8048809f0884044804f286a084e113902c809f0684110804f0ca602540a14135a1b6107c85f404f81120884958804f0bfe099c0ea8699031a3fcc0a1810d229202d404686230466014c18384b1255e0872027c21304aa083402781990266018493f86cd0ad204d20fcd27f2b7612c209ad16504d5013e04482212562050c2f99149016a0234311869900a612c4303804f026a1e0c2b980510a7a059448387f322261cac0fc416582ca3c2c7d94227a0220d5480e4223a18243741aa90a684430664099802904422554083862b083210543c380890342068c93983b302820634099822309da00ac7cc81591ead088e1ab81968443066409980290342087e036827480bf017c02c4217a2a208f20bac175035206d45a742159e920d547a1420f81764b4a104c38f12fa024c9878014840f1b94083808c8407059c4a941fda5ca1cc408f402b805608720f9c10b08e507c604680830a6d07b626e81ec804b09040128242800b23bc0024117822e0012068c0d1000905ee0bd8004806b00d400241ef88460012010c021000907b641d800481f703ec00241e7885200120f1c1ef000903ce079800483c30b1400241dfa78600120ecc601000907462518004839f23a400241cd87a600120e4c87f0009070e4c180048377247c00241b9975a00120dbc531000906c68d88004835f469400241ad975200120ced1910009066e396800483331e8c00241958b5a00120c7d33d000906369f5800483134f2c0024187a51e00120c0d319000905e6911800482d7473400241678b1200120b1c7bb000905763da800482af1ec400241518f8200120a0c7bf000904f63dc8004827716c400241398b5e0012099c5ab000904c62c78004824f1634002410b8b160012083c21900aa2552080c3cb21d103d6908800481d700140149211105e461c073811525c249aa073c0050b16461408a921a81c700a441740df89c24422066c0cd01be3a241e78e9481bf0fc41e890dc819b42d47388323214d031e1be83b71d11031605d8142817b156400240a58b66001204bcf831f1e0d547ca40898046022402c408d8ca6000c3264073870e0b5200dc707261a471200cc6ef2c610036895800725f5001600d800d012e1d0c073808d021600142ad8ced21d90016039800507ea0062035c8d722ba03e2002c08d004e09c40138005035600341a189c7004e00140398019014a031477789cf018e01ac085883f017901ae777806b230656cc0d8803b022a0f5c75881891e35031e006807300323bbc4e789c706864c5c46280bd82163faa05dc03d017502be04280ba812f01cc4628018811b0574039c07303520012039c867236a02bc4ea808d0d960034039877713b20cfc00d81ed249e1ae4a4d81fd02ae048c8c183bb0aea0e5404b40af801a006c08089d5011a1b2c039877713b20cfc0f6924f149a33b42ad80792b3a397204bc9d9011a1b2c00680730eee006ca578f050b9e0cfc4ea81ed0b2a3bbc04b80270c96165403586b9096215cc207850d08b208fa04bc4ab07d102360d4819900090226118802303b5020e32980032291)))) (q (q (ReplayFast.packedGroup 6 0xdc05e80c50016194c109400b818a00dc05e81af007e054406e9473023a139401d806100160614a88806481bb02f406e81af016a19da06ec0c5017a4a440a140c5806e02f40d7803f005205340b384f909d213ec8c680bb25f60ff42728579013e036c0628151030e0d141ed82b120fa041c3a580c6818b02f40d7803f0176139427c84fb231a00a40b384e907fa15e404f80db25f600dc06e811f096e4acc062834507b6086c79840dd835e02f40844037817a06bc01f8029029a059c37d803709f213a427d918d01764bec2bc809f017e036c08080dd02130454256804b008d04060a8810081b74cbc76c80da82030d141ed810881bb02f401b811f256602ec15a86de818b16fc2de813d26361b2205fc4e9017a00a40b38049254900de05e81af007e053401b818902a202fc02392e1095e55aa05fc0bd035e00dc0a886530df6270c0a14037817a00dc05f82b5247a1b7a05fc0bd035e00fc0a6811f017e07f4257804b023502fe05e80370df602fc06e81bf068502fe0df81dc806f1bec05e814d017e00dc08080bd035e00fc003800b029a0314025811902371ba4023411782a60192087c21f06820f3c8104109830e02ec97d83fd0562031c083837d0e9641ba083cf3502da056472f923d1ef5040e0818341079e41b2080c1af016a07f433b40f381d64b8408080f28207418c1be905c820300fc37440f3a5ca4b8437640dd81ba0d041e88e5881bb395c1c0905c80ef01dc1a083d11c8d01de7228381201d015e033893d25c100c60b68f508043088472d401f82da05dc798400d803e393c1c0839721a2003403b84fb02da3d4a00fce4f001a01dc85d83cb036613ec0b68f4c801b007c006818b033d007e00680310042007c741817d1d1e04cc74d401f801a00c4010801f07a2434409990e2806334b41e88dd4804304e491881090341003606e802100620034085846f00ae06540809193016a220202bc82f2af5003606e800d0063378c6e085f70a0900360068021214205cc06e90b12462040a006c02101ba00c4079800d02ce43642bc83cb09d243a2018d18d0042037425584a9020a454400690d904220f2c87484f909f63f5478390ef1fee43c47ad8057222a00c2080c10121b1008606e8e6d1d2217dc01083fd02ce001c895814d02710086696846f221213a4ad287310041037606e8e6d020e3a3c18f8e82820f046c6968633105e45447208d2d231a13ec71982111c26059c27c84e924e63a642bc8e01006212a43f983fb1d2d0376191810700f6045c08d9151021e463427d816709f213a47a9815b06460cec1ff8dd51fe23ecc87080dd24e600c43138eff0fe6437c889876c823714ac27d814e822f0c8c19d90d0821f3754417410786464282081cf8902c239b207bc11100b10126033803d009103ae03380ea81970ffc7918d4b1e4e0dac0658f25105e4bf206bc0d706fa0f3c7a040d79e960d047a240cb9e3e0d0479040c7a09240d41be90268183059c36690f30932035a04dd04900bb031c73e83232181014e029805d07a20e0484d408d8c420232049c61d011901c610581a480c71bbc1fe405187422eca027c3db0195012e02a812728e6047c04d804b09f613b427e814300da040a025c14d28e6047c04d818d00aa049c3b793e901b6530c05d80c50082106c25791510b7a171c315878b0362049415b828d0d3a0334112816929f60a9c019404781e2047c08e84b700ce00dc023804994e2045a023c0f1023e12d408e809f006e00fc02380db096e047c03384b5023a027c01b80150126012402581d303ae013c295812d05c5013e25b841b03d2093a025d4750349012608f811d006e12dc03384b5013e0054091898e808f03c425b811f00ce12d408e809f006e005495e81370266167c7e88196808b1384939400b801624da01fc029033204cc0278075007e4b4c0228107040e53740a18063008e11dc00a8129024607540258477095a0bd408e80550092098c134810f0f89012e0278075008a081c01f92d30332041ca6e8143005204cc02384770cba15cc25b8115001e09ca023c579248a04ac0af4045807e4b4c03a804f033204cc014804529ba14ac03892e112aa1e0c0d3829d049e03dc00a4045807e013c37a807501124b4c04e403f80ea013c0cc803f02821a7c4aa808d29ba011402381430bfa4ac434c4047812a25cc01a4045809e066403a803f02822554a6e808d0d3e0e241078045018200e401d82050bf604d40f3828c808b01d40278045033100fe03a804f0332064401f8045820e081ca6e80c4807f06440038075009e066409980290112012c0238045007e3ecc0de81a7028617cc8a480b5286a02343298053023609541ea860712aa08340c687830f0e01448c785ef0de205940ba87f311121a9c35681db03522e8a0d3c52b259613b4939404b8322001c03a804f033204cc01481a703aa012c0ec8143038a14ac0b7825683b300a40cc8133009e01d40c881a701120754025820924b2043421341d5a7d21b3434f404b801607540258007001607640a194dd0a56562c10c82f307660982025c04b0bfa13e4274814d0af2293432e82f70d3a08f43ce41d5a4b20364131826702865374295958b040212141a241a780ea02240c8804f033204cc05a9435011a194c91881a70d9a07544aa818d0f0e08ac92c809c8457) (ReplayFast.packedGroup 6 0x13c0194003918a00840cc84f909f60074003803d03de01241fe80030562031c810874b2049001e010801d0332001c09980750052047c37484e92415001e010819909f2007432d8007001500860718198803b00740d786e3033202ec97d814d03fa4ab200ec653015602bc97d4013807a5672008d0f309320402000c0190e2200840b3800100ea0292000c3ff004e008400080d7003200bc0d7815102c6057400892c102ea004c01c801d00be0514497803b066e08a4076401182a200441ff8633046e08d4995807b00c205bc93f80ca805f000400c808e804f000400c80528043000400c83ff243601847f9803d004d00061ff803100420ffc01b8167014a00c42fb8e4d231a006448380c3021a0004137802e806300641ff81c70286002c27484f909f6059c0188069221215e423a8007018604043748073095a010c0264007a31a08f412186ed0dde018c16686bd000e256417c808080630ffc0e3814309f600c41ff81c7028613a41db8d2700ba44248c6405d838e050c27c80770016090c02e823c806300c4740405d8e96017474582f902ba1d0a00cc003293d000600681850702038400040038332002c04e84e90032000c32092fd065a442200cc199013a03c400c8071012e0472038c199001601fc374862900e100660cc809d09f613e4005808507fe486c259893f231a006423b823b02a2047406d804f067d02761ff80e7013a0312073c3ff0ced037e0ae81ae81bb1c1c43a931510a5035e00581988183002c09c40b990ce2d8c0d494f515c502c60ab80b0816b049c09c40b18106024c3d240aba4ba0082054c70706fe03fa047c1e10072180c7f981a080df01bc04780ab01522e42047c06f0156305a009cff3011e068400992e281370534101407b84de026a032c06500f6054a04ec6e3035d026e7598116812f02f492c4095817a04e203dc33106422fd203bc44500ee0edc1be8e8680ef39ec19190be80e701cc1be832301ba072c02c4073801a01cc05880f71bfd01ce089838100b212047674021833a02d4956401d8042056400e406980d20e041918dca80d334ac1be8d2480cf13240338954804f039c013406780ce03ac013d23523a1008604b802700423e0202fc16f0039014e01e8926809f0ecc0a581a28057025403392e522a2262a013c3cf06823e42010c1f9012d007e00f8020803b035c10a4017852e45449ea95488017007405e800b012a009c0a180bd10be005a013c017017a059c0c38652802f005c0a6804f017a01e4015800b012a017c00e80bd001602540b3818f004e194c94d80cc809f02f400b8079005600740058095029a009c029932f068a0f6c027841d1cc5014e00b81b5035202f403c802b001602540a68b2d00be0ccc18e92310171009e00e80bd001602540a68143083a014a00bc073029a002c06980bd004e01a40bb816100f601dc53d81df154e005c34b81b9152e109c5d983a51c3a2a62034c14d001600ac00e80bd012a059c04e809b00be037c77680c100d234ac0d3814281bf02f40058095029a037c20e80b9066638e206fc00b003a02f404a81071d29017e9db805e81370274276802b003a02f40058095029a059c3198103034606841b383b324e61d0c04d409d8056007405e800b012a053406f809d0206017e0d183b30686077402f41038c6602f4081929b0285040e31980cc813b007405e800b012a053404e815902de040c20e8e25020f48c402941038172388206fc02b017a002c04a814d276e03040648427013a05bc05c40c982ce063a060c0bd02ce063c32940b99d2a397c17d874280e700ac05e800b012a05340b38aa900f60c740138a9303562c0c0ef8b2b0b0e063c32980730e863a5204ec0bd001602540a68e11083a3852015c027001600ac0a680d3017206ac04e8723160502e63918a92813b002c015814d01a602f40b3872303be034c05c80c9012a2cac2c3818f00e70c74224833500fa2b92015c00b029a1c4439180bd029a002c039831d036a06a40158027017a002c04a816716fe063c3298ba307ba3a02039c0730e4606a40138b3680e723ac0d48b32805701e4069807b0171007605e81af005213a400e800b012a0534039815102ba13ec1fc81f3018201dc26f834303ba00ac02fc7431cc500760d7807302a202f4014800b09f613a40808077001613a427d80bd0052040406f809d00be002c27484fb035e02f40148101012a01cc0a680c3001a46340a8890709f23ecc0108dfd068a0d0c12d878f00390276005805f00b206bc05e809500e60534061800d090237e202fc00b09d213ec0d780bd005204040398151013a0fbc02f410182ce43cc36685790086562206fc04301a9027605e800b012a01cc0a681af018600348c6816302a213ec27c8021068a0d0c997878f013901ce05e81af005213ec27484f9001602540a681670ca6037c8c68089007e3ecc08080211d023a1c7068427035206d415781590af2387c013817b00d212b417982a116f601cc07741018ca601e4213803081bf13a405e830a81bb0df40888dfa81ab13a40b3857901aa4bda04ec1b50352060c5be407780f601e4113403b8206055201bc0770139002e00580372436002c05e80290075031608782128077037c2504037817a00a40058167006e0114250400b817a002c0788037823e047403392748017)) (q (ReplayFast.packedGroup 6 0x9400b80590b06006406e887d150900660008003002e1684012802700b2076c1c2950d1dde2b1200bc0010006009402c801b002e00640a08b2b0b06076c337816700622b94383832b005a00bc3bc403181ae548400b40198006006c00b801903be2caa00cc0010006006c0ed802500b2006457a803115261f7446487d302ce0c8409d81ad030214fc188821d0ec900c6001801b004a01642c180172756021c097846515c900660d680010006006c0ed802500b2160c00b831100fa006200dc0030002005c44e886f027a009400d808b13561a7c06c803100de3af2018c0010006009402c81db2732232c3ea81ad0865006e0cd80178006009c581818d002e05ac1f640178002000c01382cf03b6009402c801b150a1f7446487d30b0619bc0b58089062201f417e8ad70d4a005c3b2871b2935005e0008003004a0c3449d83b52a12005c1ec8091007e0314029800c80370004001802702620094016805903b60b3c337932f15ae0b0400d802f812a0c42016c53f0271009e0008003004e076c0cc80bd029a00a418880d3005a00bc0188b2b15e60ed4048885f018a06ac0088a908063000c0008199017a076c01280590cde25ec882842e805f000400181db0332053406980bd062200b401381ab005e00040ab80b1209500be017808b00062bd44368a92805f000c2a4833106ea06ac41c802f152500b61988050804f000c1de80271152053405a8003077a009c454839d035600cc0e88a90804f000c1ce83310e56051c0f58033005a207c40d883511660efc22383710e02009c01b402d800600041ce81db005a00cc3958025028e07ac2a4833100b227b40c9834903820a540fa8905106220d412487d3088e00c43b240378002000c0ed802500b220843ea816b085d00ce0018001004a0cc40ed842100b100b60018001004a051c395839d0662076c02c81eb0842000c00081470e5615241ce833103b600b41df8831106a206c43487d313da064c07c844708d61d9414a81f70c6a1ca2016c0010006076c395839d06620d244f6881b116605ac01640278cce53ec013932f15c500c631a8412805f0004001802504aa0344098805903b619cc198876f0a160e648a981bb104652ec0538a0b013e22dc0a6857915a614cc4bf903e804f000c1bb402581ea11bc08580270ee20094922924e804b009c1dd877108de042c0058025143d009e05e8003000200a40db9109029a002c417817123a226c407e8487246a010401b808d042d009600083b5017a024423780fb0ee2145441784f5236652fc062915100ce08f41208337057d0086000831107da07c4841401d82ce58f2004c14d03d900060648003020a037c0d880cf004e00840008131014a002400e816b265e00fc047800d004a21b43f18145131a1a5c604867519a5009664f80a918bd007600181b1004e00040cc810501be033c010801d193e208c1b08024803b0024054816b00520072012c025193d0076997802518bd00060018021003a009c01787e3028a066429f810501be06c406780d703522df45bf813f066e05ac0008a4b22ba235c446952d0d4a2d3c0fd809905bd00be0d48b64804f06d400e4025876648bc3f181a5029214e40514011800613a427d8010803b000c01081b1004a00740138a83026204e40c3800315ea053499780cf01522b52013c0030042007406481ab15cd00760018025076648bc0d181a50292059c0528139004e21b4411808b06c205ac051808f0a72016433a801c804f000c06f802701ae07241114027800606c406b81c928260ecc0d18145019e069401280270142152419b81cf150a161c0b58001149621ac8ae910311ae0d1ca96870101ca2b12013c0030362504c06783b3034605140cc816b0a7e0004151938c804b000c01081b101ae2bcc0e482cf004a2a440988139030e14fc59583b32826068c0678145271a235c0b5915d0002292a012c0030362035c0108af3039206ac1674021819200840da800300420c6c16c81b1020a033c0a3872b0356059c09c80270006037c3a180d7017a4cbc000833f20e23df49188035004a0332013c0030362033c06f81670272152454980bd271a00040354021820a000c0d88021019e15240a3872b02d6000407c915d11ae4c8c06f8b028043037c0b580030362041406781470a9200840d4832105b2000403c80f910e6457443487e711ae22cc0bf812f264618b467281cd18e61c1c223402185b20414170401d807e003200cc29f15c9001e00184dd029a01e41f68311013607c4746400382d6066406b8003003206bc042807f026600a400e82b909c2015c0229109020a07f407984c9008e015400382f4803b00640d78029033204cc00180e908ee015c25a40198006047c0368121005200640858045016d006600c8003023e12bc0cc804b02ce029401f811a8033000c08281fc800f454c1cc80b32721000e0038003012619da001c0030189001e00180c501ae000c0d786e502a200640038121094e021411b823504de11a40278064800f06bc0038003006d001e08a932a800706640058003000e23140cc802109f6007405d81e307fa0ac405f80c68007000c4628021003a02ec10783fd02d216f42df8642800f00848c6801d000e090c00188c5033213ec05d804b03c606bc3e283390065001e00188c50332008427d803d03de) (q (ReplayFast.packedGroup 4 0x640004005803205ac0038005004e00060008017001d0016003800502d6008c00c8017001e2dfc1888eef169e1aac468952c800f00140b58023005e00ec003800d035d001e9978399104624d419f8e5a800b05ac0ce8017001a00a400c8005001e2dfc0008031004e1684003830d06660cac1908b2d16b22d941c994e90e2a0a5c14c81ff0cce570c00a934b092e2d3a003c019001e0004013831117660e9c0db8b4e8003002c00080068007000c009403b8006023a01cc00301a900ae001802a80470004011800a806b000c01a403780020242019c0031fe500c61ee800a805f01e4005402d815a002a013c00311510096001860280430004041401d821a002a00dc00101dd00660d4800a802f06d4005400f80022dea006c0010f89002e0b5800d03be000c0008167020a034c014800d004a076c1888019002e387477693b7075a4d345268a1f21fa003c2b9800b0039005e0008003004a003400b805903b6006c02d858301ba2a0200dc003002e003405c832b17660e9c7778ad08033219c006c001000600644548025004e01640ed8167030213740a681c3007e254c006866f059e00b4160802128260cfa00cc01b004e0064167802d804a1a1ca74816b007d006e0008003004e005c0ed82c11dde2b141d38bb302d60c4200cc003004e) (ReplayFast.packedGroup 3 0x33202f400093b71dda066400380052756000c0148105149a059c00492730016031401c801c8017000408283ad000e00149d58037001600640f2400b8042000c016400982ce00041d680070ae6137450f4007800238740b38001000e0ce40604007800a000c1a880bd005e007c018801b0656390a002c0010b6e0074001c16b01ae00049db803506723bb4019803d004a00241d6938700560d740628021045e0c0a000c005000205e41dd8771017a004401b885f018900060b580050776006401780370002000c00b800f062200c47404003877600dc00194a9018a4b84184949a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32885 : (runProg 6 (evenMask 217) (s32885,get4 s32885 0) p32885).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h24 h60 h64 h76 h79 h80 h88 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s32885 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3509,(R (R Z7636 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z971,Z4512,Z971,Z971⟩,⟨(R Z1786 u39 39),Z5454,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2556 113),Z6743,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z174,Z3760,(R (R Z7711 u64 64) u104 104),Z174⟩,⟨Z1186,Z4755,Z1186,Z1186⟩,⟨Z1940,Z5623,Z1940,Z1940⟩,⟨Z2768,(R Z6857 u104 104),Z2768,Z2768⟩⟩,⟨⟨Z353,Z4008,Z353,Z353⟩,⟨Z1407,Z4857,Z1407,Z1407⟩,⟨(R u106 Z2180 106),Z5809,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2946,(R Z7150 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4310,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),Z5151,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),Z6440,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3183,Z7353,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3577,(R (R Z7654 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z1009,Z4550,Z1009,Z1009⟩,⟨Z1820,Z5502,Z1820,Z1820⟩,⟨(R u113 Z2604 113),Z6773,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R Z7743 u104 104),(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),Z4793,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z1972 u104 104),Z5666,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2785,(R (R Z6889 u24 24) u88 88),Z2785,Z2785⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4047,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z4894,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2214,Z5988,Z2214,Z2214⟩,⟨(R u60 Z3004 60),(R (R Z7229 u24 24) u88 88),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4355,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u29 Z1557 29),Z5186,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),Z6496,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3246,Z7494,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R (R (R Z7672 u24 24) u64 64) u88 88),(R u65 Z67 65)⟩,⟨(R Z1040 u88 88),Z4601,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1836,Z5537,Z1836,Z1836⟩,⟨Z2661,Z6813,Z2661,Z2661⟩⟩,⟨⟨Z285,Z3868,(R Z7774 u104 104),Z285⟩,⟨Z1344,Z4813,Z1344,Z1344⟩,⟨Z2044,Z5711,Z2044,Z2044⟩,⟨(R u103 Z2829 103),(R (R Z6979 u24 24) u88 88),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u106 Z505 106),Z4152,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5092,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u60 Z2248 60),Z6092,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3047 u124 124),Z7248,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4419,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1639,Z5368,Z1639,Z1639⟩,⟨(R u113 Z2508 113),Z6552,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3310,(R (R (R Z7511 u24 24) u64 64) u88 88),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3689,Z7690,(R u65 Z115 65)⟩,⟨Z1128,Z4694,Z1128,Z1128⟩,⟨(R Z1866 u104 104),Z5588,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2719 113),Z6834,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3978,(R Z7809 u104 104),(R (R Z322 u15 15) u39 39)⟩,⟨Z1375,Z4834,Z1375,Z1375⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5746,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2868,Z7088,Z2868,Z2868⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4188,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u93 Z1488 93),Z5123,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),Z6252,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7291 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z927,Z4462,Z927,Z927⟩,⟨Z1712,Z5422,Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z6648,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,(R (R Z7575 u24 24) u88 88),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3533,(R (R Z7640 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z986,Z4519,Z986,Z986⟩,⟨(R Z1791 u39 39),Z5463,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2576 49),Z6754,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z183,Z3765,(R Z7726 u64 64),Z183⟩,⟨(R Z1196 u88 88),Z4759,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1947,Z5643,Z1947,Z1947⟩,⟨Z2773,(R Z6861 u104 104),Z2773,Z2773⟩⟩,⟨⟨Z360,Z4016,Z360,Z360⟩,⟨Z1411,Z4864,Z1411,Z1411⟩,⟨(R u106 Z2185 106),Z5853,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z2971 u42 42),Z7160,(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u16 Z682 16),Z4322,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1528 93),Z5156,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z6451 u24 24) u88 88),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3205,Z7357,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u1 Z38 1)⟩,⟨Z1019,Z4556,Z1019,Z1019⟩,⟨Z1824,Z5511,Z1824,Z1824⟩,⟨(R u113 Z2614 113),Z6793,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z261,Z3831,(R (R Z7747 u64 64) u104 104),Z261⟩,⟨Z1321,Z4798,Z1321,Z1321⟩,⟨(R u103 Z2015 103),Z5676,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2794,Z6922,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z446 65),Z4132,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1428 60),Z4900,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2223,Z6004,Z2223,Z2223⟩,⟨(R u60 Z3008 60),(R (R Z7235 u24 24) u88 88),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z4367,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u93 Z1580 93),Z5340,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2456 u64 64),Z6512,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3260 u111 111),Z7499,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R (R Z7676 u24 24) u88 88),(R u65 Z71 65)⟩,⟨(R u29 Z1057 29),Z4607,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1841,Z5546,Z1841,Z1841⟩,⟨Z2670,(R (R (R Z6821 u24 24) u88 88) u104 104),Z2670,Z2670⟩⟩,⟨⟨Z289,Z3876,(R Z7781 u64 64),Z289⟩,⟨Z1352,Z4817,Z1352,Z1352⟩,⟨Z2048,Z5716,Z2048,Z2048⟩,⟨Z2835,(R Z6984 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u79 Z550 79),Z4167,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1469 29),Z5098,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6180,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3051,(R Z7257 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4427,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1655 u80 80),Z5373,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2512 113),Z6576,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3314,Z7518,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,(R Z7696 u64 64),(R u65 Z125 65)⟩,⟨Z1141,Z4704,Z1141,Z1141⟩,⟨(R Z1870 u104 104),Z5599,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2736,(R Z6840 u104 104),Z2736,Z2736⟩⟩,⟨⟨(R u103 Z330 103),Z3990,Z7818,(R u103 Z330 103)⟩,⟨Z1382,Z4839,Z1382,Z1382⟩,⟨(R u106 Z2164 106),Z5757,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R (R Z7110 u24 24) u88 88) u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z574 12),Z4266,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1493 93),Z5129,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2305 45),Z6288,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7313,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z932,Z4471,Z932,Z932⟩,⟨(R Z1736 u42 42),Z5432,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2528 49),Z6668,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3451,Z7583,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3539,(R (R (R Z7644 u24 24) u88 88) u104 104),(R u65 Z24 65)⟩,⟨Z992,Z4534,Z992,Z992⟩,⟨Z1799,Z5472,Z1799,Z1799⟩,⟨(R u49 Z2586 49),Z6758,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z190,Z3794,(R Z7733 u104 104),Z190⟩,⟨Z1254,Z4766,Z1254,Z1254⟩,⟨Z1956,Z5649,Z1956,Z1956⟩,⟨Z2777,Z6869,Z2777,Z2777⟩⟩,⟨⟨(R u16 Z368 16),Z4032,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1415,Z4871,Z1415,Z1415⟩,⟨Z2189,Z5864,Z2189,Z2189⟩,⟨(R u106 Z2989 106),(R Z7187 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z717,Z4331,Z717,Z717⟩,⟨(R u93 Z1532 93),Z5163,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3209,Z7364,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R (R (R Z7663 u24 24) u88 88) u104 104),(R u1 Z43 1)⟩,⟨Z1029,Z4571,Z1029,Z1029⟩,⟨Z1828,Z5521,Z1828,Z1828⟩,⟨Z2626,Z6800,Z2626,Z2626⟩⟩,⟨⟨Z269,Z3854,Z7754,Z269⟩,⟨Z1328,Z4802,Z1328,Z1328⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z5694,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R u103 Z2816 103),Z6960,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z471 12),Z4138,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5079,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨Z2230,Z6020,Z2230,Z2230⟩,⟨Z3037,(R Z7240 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R u16 Z792 16),Z4378,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1590 93),Z5347,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6528,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3293,(R (R Z7503 u24 24) u88 88),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,(R (R Z7680 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u93 Z1082 93),Z4616,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,Z5554,Z1852,Z1852⟩,⟨(R Z2678 u124 124),(R (R Z6826 u24 24) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z293,Z3880,(R Z7798 u104 104),Z293⟩,⟨Z1356,Z4824,Z1356,Z1356⟩,⟨(R Z2052 u39 39),Z5723,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2846,(R Z7011 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R u79 Z556 79),Z4172,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1474 29),Z5105,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6200,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u60 Z3060 60),(R Z7266 u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z907,Z4436,Z907,Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5385,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6604 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3318,Z7546,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,Z7703,(R u65 Z129 65)⟩,⟨(R Z1145 u88 88),Z4714,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1905 109),Z5606,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2749,Z6846,Z2749,Z2749⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z3995,Z7834,(R u103 (R u79 Z335 79) 103)⟩,⟨Z1388,Z4845,Z1388,Z1388⟩,⟨(R u106 Z2171 106),Z5781,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u49 Z2895 49),(R (R Z7116 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z4277,(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨Z1500,Z5137,Z1500,Z1500⟩,⟨(R u109 Z2316 109),(R (R Z6404 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7332 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z941,Z4492,Z941,Z941⟩,⟨(R u106 Z1752 106),Z5439,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2532 49),(R Z6688 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3456,(R Z7607 u104 104),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3566,(R (R Z7650 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z999,Z4539,Z999,Z999⟩,⟨(R u103 Z1810 103),Z5480,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2590 49),Z6766,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3801,Z7738,(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),Z4787,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1968,Z5658,Z1968,Z1968⟩,⟨Z2781,Z6875,Z2781,Z2781⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4042,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u12 Z1419 12),Z4889,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2210,Z5964,Z2210,Z2210⟩,⟨(R Z2994 u124 124),Z7210,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4350,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1536 93),Z5181,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2364 109),(R (R Z6480 u24 24) u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3234 u64 64),(R Z7375 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R (R Z7667 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R Z1036 u88 88),Z4586,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1832,Z5531,Z1832,Z1832⟩,⟨(R u60 Z2646 60),Z6809,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z281,Z3861,(R Z7770 u104 104),Z281⟩,⟨Z1335,Z4808,Z1335,Z1335⟩,⟨(R (R u103 Z2029 103) u111 111),Z5701,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u103 Z2821 103),(R (R Z6975 u24 24) u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u106 Z495 106),Z4147,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1444,Z5088,Z1444,Z1444⟩,⟨(R Z2237 u111 111),Z6052,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3043,Z7244,Z3043,Z3043⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4388,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u93 Z1594 93),Z5358,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2495 49),Z6541,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3300,(R (R Z7507 u24 24) u88 88),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3672,(R (R (R Z7686 u24 24) u64 64) u88 88),(R u1 Z101 1)⟩,⟨Z1105,Z4679,Z1105,Z1105⟩,⟨Z1859,Z5577,Z1859,Z1859⟩,⟨Z2705,Z6830,Z2705,Z2705⟩⟩,⟨⟨Z297,Z3884,(R Z7803 u104 104),Z297⟩,⟨Z1360,Z4828,Z1360,Z1360⟩,⟨Z2083,Z5741,Z2083,Z2083⟩,⟨(R (R Z2864 u24 24) u64 64),Z7054,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4183,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u29 Z1483 29),Z5116,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u106 Z2279 106),Z6224,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u60 Z3067 60),Z7273,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z923,Z4451,Z923,Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5403,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2520 113),(R Z6624 u104 104),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3339,(R (R Z7567 u24 24) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3737,(R Z7707 u104 104),(R u12 Z159 12)⟩,⟨Z1167,Z4731,Z1167,Z1167⟩,⟨(R u109 Z1917 109),Z5615,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2757,Z6851,Z2757,Z2757⟩⟩,⟨⟨(R u103 Z342 103),Z4002,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1395,Z4850,Z1395,Z1395⟩,⟨(R u106 Z2176 106),Z5788,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u113 Z2933 113),Z7125,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z4294,(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u29 Z1504 29),Z5143,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z6424,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨(R Z3179 u64 64),(R Z7345 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z960,Z4498,Z960,Z960⟩,⟨(R u106 Z1756 106),Z5445,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2552 113),(R (R Z6719 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3500,(R Z7631 u64 64),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3527,(R (R Z7637 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z983,Z4513,Z983,Z983⟩,⟨(R Z1787 u39 39),Z5455,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2557 113),Z6746,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z177,Z3761,Z7712,Z177⟩,⟨Z1190,Z4756,Z1190,Z1190⟩,⟨Z1943,Z5624,Z1943,Z1943⟩,⟨Z2770,(R Z6858 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u16 Z355 16),Z4011,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1408,Z4858,Z1408,Z1408⟩,⟨(R u106 Z2182 106),Z5810,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2953,Z7152,Z2953,Z2953⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4312,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1509 29),Z5152,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),Z6444,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3195,(R Z7354 u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,(R (R Z7655 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R Z1014 u24 24),Z4551,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1821,Z5505,Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z6774,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3827,(R Z7744 u104 104),(R u65 Z233 65)⟩,⟨Z1304,Z4794,Z1304,Z1304⟩,⟨(R Z1974 u104 104),Z5667,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2786,(R (R Z6905 u24 24) u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z434 65),Z4048,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1425 12),Z4896,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2215,Z5992,Z2215,Z2215⟩,⟨(R u60 Z3005 60),(R (R (R Z7230 u24 24) u88 88) u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4362,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u29 Z1564 29),Z5189,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z6500,Z2435,Z2435⟩,⟨Z3255,Z7495,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R (R Z7673 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R Z1041 u88 88),Z4602,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1837,Z5540,Z1837,Z1837⟩,⟨Z2664,(R (R Z6818 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨Z286,Z3873,(R (R Z7775 u64 64) u104 104),Z286⟩,⟨Z1347,Z4814,Z1347,Z1347⟩,⟨Z2045,Z5712,Z2045,Z2045⟩,⟨(R u103 Z2830 103),(R (R Z6980 u24 24) u88 88),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z506 u76 76),Z4155,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5093,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u12 Z2249 12),Z6096,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3048 u124 124),(R Z7249 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4420,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1645,Z5369,Z1645,Z1645⟩,⟨(R u113 Z2509 113),Z6560,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3311 u124 124),Z7515,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3690,Z7691,(R u65 Z116 65)⟩,⟨Z1131,Z4696,Z1131,Z1131⟩,⟨(R Z1867 u104 104),Z5593,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2720 113),Z6837,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3979,(R (R Z7811 u64 64) u104 104),(R Z323 u39 39)⟩,⟨Z1378,Z4836,Z1378,Z1378⟩,⟨(R u109 Z2121 109),Z5749,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2871,Z7092,Z2871,Z2871⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),Z4254,(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u93 Z1489 93),Z5125,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2301 45),Z6256,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7307,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z929,Z4466,Z929,Z929⟩,⟨(R Z1733 u42 42),Z5427,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2525 49),Z6656,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3385,(R (R Z7576 u24 24) u88 88),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3534,(R (R Z7641 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z988,Z4520,Z988,Z988⟩,⟨(R u103 Z1796 103),Z5464,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2577 49),Z6755,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z186,Z3767,(R Z7729 u64 64),Z186⟩,⟨(R Z1197 u88 88),Z4762,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1948,Z5645,Z1948,Z1948⟩,⟨Z2774,(R (R Z6862 u64 64) u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u16 Z362 16),Z4027,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1412,Z4866,Z1412,Z1412⟩,⟨(R u106 Z2186 106),Z5855,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u106 Z2978 106),Z7177,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z696,Z4326,Z696,Z696⟩,⟨(R u93 Z1529 93),Z5159,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),(R (R Z6452 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3206,Z7359,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3594,(R (R (R Z7660 u24 24) u88 88) u104 104),(R u1 Z39 1)⟩,⟨Z1023,Z4567,Z1023,Z1023⟩,⟨Z1825,Z5516,Z1825,Z1825⟩,⟨(R u113 Z2615 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z262,Z3842,Z7749,Z262⟩,⟨Z1322,Z4799,Z1322,Z1322⟩,⟨(R u103 Z2016 103),Z5678,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2796,Z6930,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z447 65),Z4134,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z4903,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨Z2224,Z6008,Z2224,Z2224⟩,⟨(R u60 Z3009 60),(R (R Z7236 u24 24) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4368,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R u93 Z1581 93),Z5341,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2473,Z6516,Z2473,Z2473⟩,⟨(R Z3261 u111 111),(R Z7500 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨Z87,Z3645,(R (R (R Z7677 u24 24) u64 64) u88 88),Z87⟩,⟨(R u93 Z1070 93),Z4608,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1846,Z5549,Z1846,Z1846⟩,⟨Z2673,(R (R Z6822 u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨Z290,Z3877,Z7784,Z290⟩,⟨Z1353,Z4820,Z1353,Z1353⟩,⟨Z2049,Z5719,Z2049,Z2049⟩,⟨Z2840,Z6987,Z2840,Z2840⟩⟩,⟨⟨(R u79 Z551 79),Z4169,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1470 29),Z5100,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2259 60),(R (R Z6188 u24 24) u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3054 60),Z7259,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z883,Z4431,Z883,Z883⟩,⟨(R (R Z1656 u80 80) u88 88),Z5377,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),Z6580,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3315 u124 124),Z7519,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,(R Z7697 u104 104),(R u65 Z126 65)⟩,⟨(R Z1142 u88 88),Z4706,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1871,Z5602,Z1871,Z1871⟩,⟨Z2737,Z6841,Z2737,Z2737⟩⟩,⟨⟨(R u79 Z331 79),Z3991,(R Z7831 u64 64),(R u79 Z331 79)⟩,⟨Z1383,Z4840,Z1383,Z1383⟩,⟨(R u106 Z2165 106),Z5760,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7111 u24 24) u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z575 12),Z4270,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1495 93),Z5132,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2312 45),(R (R Z6356 u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7314,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z933,Z4475,Z933,Z933⟩,⟨(R Z1737 u42 42),Z5433,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2529 49),(R Z6672 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3452,(R Z7587 u64 64),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R (R Z7645 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z993,Z4535,Z993,Z993⟩,⟨Z1800,Z5475,Z1800,Z1800⟩,⟨(R u49 Z2587 49),Z6759,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3795,Z7734,(R Z191 u76 76)⟩,⟨(R u29 Z1255 29),Z4767,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1957,Z5653,Z1957,Z1957⟩,⟨Z2778,Z6871,Z2778,Z2778⟩⟩,⟨⟨(R u16 Z371 16),Z4034,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u12 Z1416 12),Z4872,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2197,Z5865,Z2197,Z2197⟩,⟨Z2990,(R (R Z7203 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4334,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1533 93),Z5164,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z6468 u24 24) u88 88),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3211,(R Z7370 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R (R (R Z7664 u24 24) u88 88) u104 104),(R u1 Z44 1)⟩,⟨Z1030,Z4572,Z1030,Z1030⟩,⟨Z1829,Z5522,Z1829,Z1829⟩,⟨Z2628,Z6801,Z2628,Z2628⟩⟩,⟨⟨Z275,Z3858,Z7756,Z275⟩,⟨Z1329,Z4803,Z1329,Z1329⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z5697,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨Z2818,(R (R Z6971 u24 24) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u12 Z473 12),Z4142,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5082,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨Z2231,Z6024,Z2231,Z2231⟩,⟨Z3038,Z7241,Z3038,Z3038⟩⟩,⟨⟨(R u16 Z793 16),Z4379,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5351,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),(R Z6532 u64 64),(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,⟨Z3294,(R (R (R Z7504 u24 24) u88 88) u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3656,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u1 Z92 1)⟩,⟨Z1091,Z4619,Z1091,Z1091⟩,⟨Z1853,Z5555,Z1853,Z1853⟩,⟨(R Z2679 u124 124),(R (R Z6827 u24 24) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z294,Z3881,(R Z7800 u104 104),Z294⟩,⟨Z1357,Z4825,Z1357,Z1357⟩,⟨(R Z2053 u39 39),Z5724,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2852,(R Z7013 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u79 Z557 79),Z4174,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1475 29),Z5109,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u106 Z2269 106),Z6208,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u60 Z3061 60),(R Z7267 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z920,Z4446,Z920,Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5386,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6608 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3333,Z7550,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,(R Z7704 u64 64),(R u65 Z130 65)⟩,⟨(R Z1147 u88 88),Z4715,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1906 109),Z5607,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2750,(R Z6848 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u103 Z336 103),Z3996,(R Z7842 u64 64),(R u103 Z336 103)⟩,⟨Z1389,Z4847,Z1389,Z1389⟩,⟨(R u106 Z2173 106),Z5782,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u113 Z2921 113),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z579 12),Z4278,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1501 29),Z5138,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),Z6408,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7333 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z953,Z4494,Z953,Z953⟩,⟨(R u106 Z1753 106),Z5441,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2549 113),Z6696,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3488,(R Z7610 u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3572,(R (R (R Z7651 u24 24) u64 64) u88 88),(R u65 Z29 65)⟩,⟨Z1003,Z4546,Z1003,Z1003⟩,⟨Z1815,Z5494,Z1815,Z1815⟩,⟨(R u49 Z2591 49),Z6768,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3806,Z7739,(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z4788,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1969,Z5659,Z1969,Z1969⟩,⟨Z2782,(R Z6877 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4043,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u60 Z1420 60),Z4890,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2211,Z5976,Z2211,Z2211⟩,⟨Z2999,Z7216,Z2999,Z2999⟩⟩,⟨⟨(R Z722 u77 77),Z4351,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1553,Z5182,Z1553,Z1553⟩,⟨(R u109 Z2365 109),(R (R Z6484 u24 24) u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3235 u64 64),Z7386,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R (R Z7669 u24 24) u88 88),(R u65 Z64 65)⟩,⟨(R Z1037 u88 88),Z4587,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1833,Z5532,Z1833,Z1833⟩,⟨(R u60 Z2648 60),(R Z6810 u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z282,Z3863,(R Z7771 u104 104),Z282⟩,⟨Z1336,Z4809,Z1336,Z1336⟩,⟨Z2041,Z5703,Z2041,Z2041⟩,⟨Z2822,(R (R Z6976 u24 24) u88 88),Z2822,Z2822⟩⟩,⟨⟨Z502,Z4148,Z502,Z502⟩,⟨Z1450,Z5089,Z1450,Z1450⟩,⟨(R Z2238 u111 111),(R (R Z6056 u24 24) u88 88),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3044,Z7245,Z3044,Z3044⟩⟩,⟨⟨(R u16 Z797 16),Z4402,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5362,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u49 Z2505 49),Z6543,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3304,(R (R Z7508 u24 24) u88 88),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3675,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u1 Z102 1)⟩,⟨Z1114,Z4686,Z1114,Z1114⟩,⟨Z1860,Z5579,Z1860,Z1860⟩,⟨(R u113 Z2708 113),(R Z6831 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z298,Z3885,(R Z7805 u104 104),Z298⟩,⟨Z1368,Z4829,Z1368,Z1368⟩,⟨(R u45 Z2095 45),Z5742,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7083 u24 24) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z567 12),Z4184,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1484 93),Z5117,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6228,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z3068 60),Z7278,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z924,Z4452,Z924,Z924⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5407,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3351,(R (R (R Z7570 u24 24) u88 88) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3756,(R Z7708 u104 104),(R u12 Z161 12)⟩,⟨(R Z1169 u24 24),Z4752,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1924,Z5616,Z1924,Z1924⟩,⟨Z2762,Z6853,Z2762,Z2762⟩⟩,⟨⟨(R u79 Z343 79),Z4003,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1396,Z4853,Z1396,Z1396⟩,⟨(R u106 Z2177 106),Z5803,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u113 Z2934 113),Z7126,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z4296,(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u29 Z1505 29),Z5144,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,Z6428,Z2329,Z2329⟩,⟨(R Z3180 u64 64),Z7347,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z967,Z4506,Z967,Z967⟩,⟨(R u106 Z1758 106),Z5449,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2553 113),Z6722,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3503,(R (R Z7633 u24 24) u88 88),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R (R Z7638 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z984,Z4515,Z984,Z984⟩,⟨(R Z1788 u39 39),Z5458,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2558 113),(R (R Z6752 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z179,Z3762,(R Z7717 u64 64),Z179⟩,⟨Z1193,Z4757,Z1193,Z1193⟩,⟨Z1945,Z5638,Z1945,Z1945⟩,⟨Z2771,(R Z6859 u104 104),Z2771,Z2771⟩⟩,⟨⟨Z357,Z4012,Z357,Z357⟩,⟨Z1409,Z4859,Z1409,Z1409⟩,⟨(R u106 Z2183 106),Z5813,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u60 Z2957 60),Z7155,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4314,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1510 29),Z5153,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),(R Z6448 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3198,Z7355,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,(R (R Z7657 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z1017,Z4552,Z1017,Z1017⟩,⟨Z1822,Z5508,Z1822,Z1822⟩,⟨(R u113 Z2612 113),Z6777,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3829,(R Z7745 u104 104),(R Z244 u77 77)⟩,⟨Z1307,Z4795,Z1307,Z1307⟩,⟨Z1975,Z5671,Z1975,Z1975⟩,⟨Z2787,Z6907,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),Z4126,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1426 60),Z4897,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2217,Z5996,Z2217,Z2217⟩,⟨(R u60 Z3006 60),(R (R Z7231 u24 24) u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4363,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u29 Z1566 29),Z5192,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u16 Z2450 16),(R Z6504 u104 104),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R Z3258 u111 111),Z7496,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R (R Z7674 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z1042,Z4603,Z1042,Z1042⟩,⟨Z1838,Z5541,Z1838,Z1838⟩,⟨Z2666,(R (R Z6819 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨Z287,Z3874,Z7776,Z287⟩,⟨Z1348,Z4815,Z1348,Z1348⟩,⟨Z2046,Z5713,Z2046,Z2046⟩,⟨(R u103 Z2832 103),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z512,Z4156,Z512,Z512⟩,⟨(R (R Z1465 u76 76) u124 124),Z5096,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u60 Z2250 60),(R (R Z6124 u24 24) u88 88),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3049 u124 124),Z7251,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4422,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5371,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),Z6564,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3312 u124 124),Z7516,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3691,Z7692,(R u65 Z117 65)⟩,⟨Z1139,Z4702,Z1139,Z1139⟩,⟨Z1868,Z5594,Z1868,Z1868⟩,⟨Z2731,(R Z6838 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3980,(R Z7812 u104 104),(R (R Z325 u15 15) u39 39)⟩,⟨Z1380,Z4837,Z1380,Z1380⟩,⟨(R u109 Z2122 109),Z5752,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2877,Z7093,Z2877,Z2877⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z4258,(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u93 Z1490 93),Z5127,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),(R Z6264 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7308 u24 24) u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z930,Z4467,Z930,Z930⟩,⟨(R Z1734 u42 42),Z5429,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2526 49),Z6660,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3434,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,(R (R (R Z7642 u24 24) u64 64) u88 88),(R u65 Z22 65)⟩,⟨Z989,Z4530,Z989,Z989⟩,⟨(R u103 Z1797 103),Z5468,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2578 49),(R Z6756 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3773,(R Z7731 u64 64),(R Z188 u76 76)⟩,⟨(R Z1198 u88 88),Z4763,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1949,Z5646,Z1949,Z1949⟩,⟨Z2775,Z6863,Z2775,Z2775⟩⟩,⟨⟨(R u16 Z364 16),Z4030,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1413,Z4867,Z1413,Z1413⟩,⟨(R u106 Z2187 106),Z5856,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2979,(R Z7180 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z714,Z4327,Z714,Z714⟩,⟨(R u93 Z1530 93),Z5160,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),(R (R Z6456 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3207,Z7360,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R (R (R Z7661 u24 24) u88 88) u104 104),(R u1 Z41 1)⟩,⟨Z1024,Z4568,Z1024,Z1024⟩,⟨Z1826,Z5517,Z1826,Z1826⟩,⟨(R u113 Z2616 113),Z6795,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z263,Z3843,Z7751,Z263⟩,⟨Z1323,Z4800,Z1323,Z1323⟩,⟨(R u103 Z2019 103),Z5679,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2802,(R (R Z6947 u24 24) u88 88),Z2802,Z2802⟩⟩,⟨⟨(R Z455 u77 77),Z4135,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u12 Z1430 12),Z5077,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2225,Z6012,Z2225,Z2225⟩,⟨Z3012,(R (R (R Z7237 u24 24) u64 64) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4370,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5342,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R (R Z2482 u104 104) u111 111),Z6524,(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩,⟨(R Z3263 u111 111),(R (R Z7501 u24 24) u88 88),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R (R Z7678 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),Z4614,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,Z5550,Z1847,Z1847⟩,⟨(R Z2675 u124 124),(R (R Z6823 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z291,Z3878,Z7788,Z291⟩,⟨Z1354,Z4821,Z1354,Z1354⟩,⟨Z2050,Z5720,Z2050,Z2050⟩,⟨Z2841,(R Z6991 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z554,Z4170,Z554,Z554⟩,⟨(R u29 Z1471 29),Z5101,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u12 Z2260 12),Z6192,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u60 Z3055 60),Z7260,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z894,Z4434,Z894,Z894⟩,⟨(R (R Z1657 u80 80) u88 88),Z5378,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),Z6592,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3316 u124 124),Z7528,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,Z7699,(R u65 Z127 65)⟩,⟨(R Z1143 u88 88),Z4707,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1879 45),Z5603,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2742,Z6843,Z2742,Z2742⟩⟩,⟨⟨(R u103 Z333 103),Z3992,(R Z7832 u64 64),(R u103 Z333 103)⟩,⟨Z1384,Z4843,Z1384,Z1384⟩,⟨(R u106 Z2166 106),Z5774,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7112 u24 24) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4274,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u93 Z1497 93),Z5133,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),Z6360,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7318,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z934,Z4476,Z934,Z934⟩,⟨(R u106 Z1749 106),Z5434,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2530 49),Z6676,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3454,(R Z7589 u104 104),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,(R (R Z7646 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z997,Z4536,Z997,Z997⟩,⟨(R u103 Z1808 103),Z5476,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2588 49),Z6762,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3799,Z7735,(R Z192 u76 76)⟩,⟨(R u29 Z1267 29),Z4784,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1960,Z5654,Z1960,Z1960⟩,⟨Z2779,Z6872,Z2779,Z2779⟩⟩,⟨⟨Z380,Z4035,Z380,Z380⟩,⟨(R u60 Z1417 60),Z4874,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2198,Z5868,Z2198,Z2198⟩,⟨(R u106 Z2991 106),Z7204,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4335,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1534 93),Z5178,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z6472 u24 24) u88 88),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R Z3232 u64 64),(R Z7371 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R (R (R Z7665 u24 24) u88 88) u104 104),(R u1 Z45 1)⟩,⟨Z1031,Z4575,Z1031,Z1031⟩,⟨Z1830,Z5526,Z1830,Z1830⟩,⟨(R u60 Z2639 60),(R (R Z6806 u24 24) u88 88),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z276,Z3859,Z7757,Z276⟩,⟨Z1330,Z4804,Z1330,Z1330⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z5698,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R u103 Z2819 103),(R (R Z6973 u24 24) u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z491,Z4143,Z491,Z491⟩,⟨Z1440,Z5083,Z1440,Z1440⟩,⟨Z2235,(R Z6028 u64 64),Z2235,Z2235⟩,⟨Z3041,Z7242,Z3041,Z3041⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4380,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u93 Z1592 93),Z5352,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),Z6536,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,⟨Z3298,(R (R Z7505 u24 24) u88 88),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3658,(R (R Z7683 u24 24) u88 88),(R u1 Z99 1)⟩,⟨Z1095,Z4675,Z1095,Z1095⟩,⟨Z1854,Z5572,Z1854,Z1854⟩,⟨(R Z2680 u124 124),(R (R (R Z6828 u24 24) u64 64) u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z295,Z3882,(R Z7801 u104 104),Z295⟩,⟨Z1358,Z4826,Z1358,Z1358⟩,⟨(R Z2055 u39 39),Z5738,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2861 u64 64),(R Z7030 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z558,Z4175,Z558,Z558⟩,⟨(R u29 Z1477 29),Z5110,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u106 Z2270 106),Z6212,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u60 Z3062 60),(R Z7268 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z921,Z4447,Z921,Z921⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5388,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6612 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3335,Z7552,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R Z7705 u104 104),Z141⟩,⟨Z1148,Z4719,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5608,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2754,Z6849,Z2754,Z2754⟩⟩,⟨⟨(R u79 Z340 79),Z3998,(R Z7852 u64 64),(R u79 Z340 79)⟩,⟨Z1391,Z4848,Z1391,Z1391⟩,⟨(R u106 Z2174 106),Z5784,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u113 Z2927 113),Z7121,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z580 12),Z4280,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1502 29),Z5139,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),Z6412,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7335 u24 24) u88 88) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z954,Z4495,Z954,Z954⟩,⟨Z1754,Z5443,Z1754,Z1754⟩,⟨(R u113 Z2550 113),Z6704,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3489,Z7612,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3574,(R (R (R Z7652 u24 24) u88 88) u104 104),(R u65 Z30 65)⟩,⟨Z1004,Z4547,Z1004,Z1004⟩,⟨Z1818,Z5499,Z1818,Z1818⟩,⟨(R u113 Z2602 113),Z6770,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,(R Z7741 u104 104),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),Z4789,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1970,Z5661,Z1970,Z1970⟩,⟨Z2783,(R Z6882 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4044,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u12 Z1421 12),Z4892,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2212,Z5980,Z2212,Z2212⟩,⟨(R u60 Z3000 60),(R (R Z7227 u24 24) u88 88),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u79 Z767 79),Z4352,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u29 Z1554 29),Z5183,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),(R (R Z6488 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3237,(R (R Z7489 u24 24) u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R (R Z7670 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R Z1038 u88 88),Z4588,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1834,Z5533,Z1834,Z1834⟩,⟨Z2651,Z6811,Z2651,Z2651⟩⟩,⟨⟨Z283,Z3864,(R Z7772 u104 104),Z283⟩,⟨Z1337,Z4811,Z1337,Z1337⟩,⟨Z2042,Z5704,Z2042,Z2042⟩,⟨(R u103 Z2823 103),(R (R Z6977 u24 24) u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u106 Z503 106),Z4150,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1460 u76 76),Z5090,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R Z2241 u111 111),Z6060,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3045,Z7246,Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4415,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z5363,Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z6544,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3305,(R (R Z7509 u24 24) u88 88),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3677,Z7688,(R u1 Z103 1)⟩,⟨(R Z1117 u24 24),Z4687,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1864,Z5580,Z1864,Z1864⟩,⟨(R u113 Z2713 113),Z6832,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z299,Z3886,(R Z7806 u104 104),Z299⟩,⟨Z1369,Z4832,Z1369,Z1369⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5743,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z7084,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u12 Z568 12),Z4186,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1485 93),Z5118,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2297 45),Z6244,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3072 60),Z7284,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z925,Z4454,Z925,Z925⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5411,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z6636,Z2522,Z2522⟩,⟨Z3357,(R (R Z7571 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z164,Z3758,(R Z7709 u104 104),Z164⟩,⟨(R Z1170 u24 24),Z4753,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1936,Z5620,Z1936,Z1936⟩,⟨Z2763,Z6854,Z2763,Z2763⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4006,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1402,Z4854,Z1402,Z1402⟩,⟨(R u106 Z2178 106),Z5806,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u113 Z2939 113),(R Z7127 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z585 12),Z4298,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u29 Z1506 29),Z5146,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),Z6432,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3181 u64 64),Z7351,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z969,Z4507,Z969,Z969⟩,⟨Z1761,Z5450,Z1761,Z1761⟩,⟨(R u113 Z2554 113),(R Z6723 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3505,(R (R Z7634 u24 24) u88 88),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3531,(R (R Z7639 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z985,Z4518,Z985,Z985⟩,⟨Z1789,Z5459,Z1789,Z1789⟩,⟨Z2575,Z6753,Z2575,Z2575⟩⟩,⟨⟨Z180,Z3763,(R Z7722 u64 64),Z180⟩,⟨(R Z1195 u88 88),Z4758,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1946,Z5639,Z1946,Z1946⟩,⟨Z2772,(R Z6860 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u16 Z358 16),Z4015,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1410,Z4863,Z1410,Z1410⟩,⟨(R u106 Z2184 106),Z5816,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u60 Z2959 60),Z7158,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z671,Z4318,Z671,Z671⟩,⟨(R u93 Z1527 93),Z5155,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2339 45),(R (R Z6449 u24 24) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3199,Z7356,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R (R Z7658 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z1018,Z4555,Z1018,Z1018⟩,⟨Z1823,Z5510,Z1823,Z1823⟩,⟨(R u113 Z2613 113),(R Z6778 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z247,Z3830,(R Z7746 u104 104),Z247⟩,⟨Z1316,Z4797,Z1316,Z1316⟩,⟨(R Z1976 u104 104),Z5675,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2791,(R Z6916 u64 64),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z441 65),Z4130,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1427 12),Z4899,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2219,(R Z6000 u104 104),Z2219,Z2219⟩,⟨(R u60 Z3007 60),(R (R Z7232 u24 24) u88 88),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4366,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u29 Z1568 29),Z5329,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u16 Z2453 16),Z6508,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3259,Z7498,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R (R Z7675 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),Z4604,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1840,Z5545,Z1840,Z1840⟩,⟨Z2667,(R (R Z6820 u24 24) u88 88),Z2667,Z2667⟩⟩,⟨⟨Z288,Z3875,Z7777,Z288⟩,⟨Z1349,Z4816,Z1349,Z1349⟩,⟨Z2047,Z5715,Z2047,Z2047⟩,⟨(R u103 Z2833 103),Z6982,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z522 12),Z4166,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1468 29),Z5097,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2251 12),Z6172,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z3050 u124 124),Z7252,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4426,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1654 u88 88),Z5372,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2511 113),(R Z6572 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3313 u124 124),Z7517,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3696,Z7694,(R u65 Z118 65)⟩,⟨Z1140,Z4703,Z1140,Z1140⟩,⟨(R Z1869 u104 104),Z5598,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2734,Z6839,Z2734,Z2734⟩⟩,⟨⟨(R u79 Z328 79),Z3986,(R Z7815 u104 104),(R u79 Z328 79)⟩,⟨Z1381,Z4838,Z1381,Z1381⟩,⟨(R u109 Z2128 109),Z5756,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2887 u104 104),(R (R Z7107 u24 24) u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u12 Z573 12),Z4262,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1492 93),Z5128,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),Z6284,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7310,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z931,Z4470,Z931,Z931⟩,⟨Z1735,Z5430,Z1735,Z1735⟩,⟨(R u49 Z2527 49),Z6664,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3439,Z7582,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,(R (R Z7643 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z991,Z4531,Z991,Z991⟩,⟨(R u103 Z1798 103),Z5471,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2579 49),Z6757,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3793,(R Z7732 u64 64),(R Z189 u76 76)⟩,⟨(R Z1199 u88 88),Z4764,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1950,Z5648,Z1950,Z1950⟩,⟨Z2776,Z6864,Z2776,Z2776⟩⟩,⟨⟨Z366,Z4031,Z366,Z366⟩,⟨Z1414,Z4870,Z1414,Z1414⟩,⟨(R u106 Z2188 106),Z5859,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u106 Z2982 106),Z7183,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z716,Z4328,Z716,Z716⟩,⟨(R u93 Z1531 93),Z5161,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),(R (R Z6460 u24 24) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3208,(R Z7362 u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R (R (R Z7662 u24 24) u88 88) u104 104),(R u1 Z42 1)⟩,⟨Z1025,Z4570,Z1025,Z1025⟩,⟨Z1827,Z5520,Z1827,Z1827⟩,⟨(R u113 Z2617 113),Z6799,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z267,Z3847,Z7752,Z267⟩,⟨Z1327,Z4801,Z1327,Z1327⟩,⟨(R u103 Z2022 103),Z5693,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2815,(R (R Z6959 u24 24) u88 88),Z2815,Z2815⟩⟩,⟨⟨Z459,Z4136,Z459,Z459⟩,⟨(R u60 Z1431 60),Z5078,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2229,Z6016,Z2229,Z2229⟩,⟨Z3018,Z7238,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z791 16),Z4376,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1583 93),Z5346,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),Z6525,(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,⟨Z3292,(R (R Z7502 u24 24) u88 88),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R (R Z7679 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R u93 Z1077 93),Z4615,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,Z5553,Z1848,Z1848⟩,⟨(R Z2676 u124 124),(R (R Z6824 u24 24) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z292,Z3879,(R Z7797 u104 104),Z292⟩,⟨Z1355,Z4822,Z1355,Z1355⟩,⟨(R Z2051 u39 39),Z5721,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2843,Z7003,Z2843,Z2843⟩⟩,⟨⟨(R u79 Z555 79),Z4171,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1473 29),Z5104,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6196,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3056 60),(R Z7265 u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z906,Z4435,Z906,Z906⟩,⟨(R (R Z1658 u80 80) u88 88),Z5384,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6596,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3317,Z7529,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3721,Z7702,(R u65 Z128 65)⟩,⟨(R Z1144 u88 88),Z4708,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5604,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2748,Z6845,Z2748,Z2748⟩⟩,⟨⟨(R u79 Z334 79),Z3994,Z7833,(R u79 Z334 79)⟩,⟨Z1385,Z4844,Z1385,Z1385⟩,⟨(R u106 Z2170 106),Z5778,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7115 u24 24) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4276,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5134,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2315 109),Z6392,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7323,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z936,Z4479,Z936,Z936⟩,⟨Z1751,Z5438,Z1751,Z1751⟩,⟨(R u49 Z2531 49),Z6680,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3455,(R Z7597 u104 104),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3564,(R (R Z7647 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z998,Z4538,Z998,Z998⟩,⟨(R u103 Z1809 103),Z5479,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2589 49),(R Z6763 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3800,Z7736,(R Z193 u76 76)⟩,⟨(R u93 Z1281 93),Z4786,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1967,Z5657,Z1967,Z1967⟩,⟨Z2780,Z6874,Z2780,Z2780⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4036,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1418,Z4875,Z1418,Z1418⟩,⟨Z2209,Z5871,Z2209,Z2209⟩,⟨(R u106 Z2992 106),Z7208,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4347,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1535 93),Z5179,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),(R (R Z6476 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3233 u64 64),(R Z7372 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),(R u65 Z62 65)⟩,⟨Z1035,Z4583,Z1035,Z1035⟩,⟨Z1831,Z5527,Z1831,Z1831⟩,⟨(R u60 Z2645 60),Z6807,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z277,Z3860,(R Z7769 u104 104),Z277⟩,⟨Z1333,Z4807,Z1333,Z1333⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z5700,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨Z2820,(R (R (R Z6974 u24 24) u88 88) u104 104),Z2820,Z2820⟩⟩,⟨⟨(R u106 Z492 106),Z4146,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1441,Z5087,Z1441,Z1441⟩,⟨(R Z2236 u111 111),Z6036,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3042,Z7243,Z3042,Z3042⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4384,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5357,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u49 Z2490 49),(R Z6540 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3299,(R (R Z7506 u24 24) u88 88),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3671,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u1 Z100 1)⟩,⟨Z1102,Z4676,Z1102,Z1102⟩,⟨Z1858,Z5576,Z1858,Z1858⟩,⟨(R u49 Z2682 49),Z6829,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z296,Z3883,(R (R Z7802 u64 64) u104 104),Z296⟩,⟨Z1359,Z4827,Z1359,Z1359⟩,⟨Z2056,Z5739,Z2056,Z2056⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7036 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z562 u76 76),Z4182,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1478 29),Z5114,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2273,Z6216,Z2273,Z2273⟩,⟨(R u60 Z3066 60),(R Z7270 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z922,Z4450,Z922,Z922⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5389,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6620 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3337,Z7555,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3735,(R Z7706 u104 104),(R u12 Z158 12)⟩,⟨Z1161,Z4730,Z1161,Z1161⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5612,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2755,Z6850,Z2755,Z2755⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4000,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1394,Z4849,Z1394,Z1394⟩,⟨(R u106 Z2175 106),Z5785,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u113 Z2928 113),Z7122,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z4292,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u29 Z1503 29),Z5142,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2325 109),Z6416,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,(R (R (R Z7342 u24 24) u64 64) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z959,Z4496,Z959,Z959⟩,⟨(R u106 Z1755 106),Z5444,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2551 113),(R Z6712 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3498,Z7618,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3575,(R (R Z7653 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z1005,Z4548,Z1005,Z1005⟩,⟨Z1819,Z5501,Z1819,Z1819⟩,⟨(R u113 Z2603 113),(R Z6771 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R Z7742 u104 104),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),Z4790,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1971 u104 104),Z5662,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2784,(R Z6883 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4046,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1422 60),Z4893,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2213,(R (R Z5984 u24 24) u88 88),Z2213,Z2213⟩,⟨(R u60 Z3003 60),(R (R Z7228 u24 24) u88 88),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4354,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1555 29),Z5185,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2385 45),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3242,Z7490,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R (R Z7671 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z1039,Z4599,Z1039,Z1039⟩,⟨Z1835,Z5536,Z1835,Z1835⟩,⟨Z2660,Z6812,Z2660,Z2660⟩⟩,⟨⟨Z284,Z3866,(R Z7773 u104 104),Z284⟩,⟨Z1343,Z4812,Z1343,Z1343⟩,⟨Z2043,Z5708,Z2043,Z2043⟩,⟨(R u103 Z2827 103),(R (R Z6978 u24 24) u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u106 Z504 106),Z4151,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5091,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2242,Z6080,Z2242,Z2242⟩,⟨(R Z3046 u124 124),(R Z7247 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4418,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5364,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2507 113),Z6548,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3306,(R (R Z7510 u24 24) u88 88),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3679,(R Z7689 u104 104),(R u1 Z104 1)⟩,⟨(R Z1119 u24 24),Z4691,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1865 u104 104),Z5587,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2714 113),Z6833,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z3977,(R Z7808 u104 104),Z300⟩,⟨Z1370,Z4833,Z1370,Z1370⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5745,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2867,Z7086,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z569 12),Z4187,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1486 93),Z5122,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2298 45),(R (R Z6248 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7286 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z926,Z4455,Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5421,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),Z6644,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3359,(R (R Z7572 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z173,Z3759,(R Z7710 u104 104),Z173⟩,⟨(R Z1172 u24 24),Z4754,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1937,Z5621,Z1937,Z1937⟩,⟨Z2764,(R Z6856 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4007,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1406,Z4855,Z1406,Z1406⟩,⟨(R u106 Z2179 106),Z5807,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2942,(R Z7147 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z589 12),Z4306,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u29 Z1507 29),Z5147,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),Z6436,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3182 u64 64),(R Z7352 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z970,Z4511,Z970,Z970⟩,⟨Z1765,Z5452,Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z6725,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3506,(R (R (R Z7635 u24 24) u88 88) u104 104),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32885 ok32885)
