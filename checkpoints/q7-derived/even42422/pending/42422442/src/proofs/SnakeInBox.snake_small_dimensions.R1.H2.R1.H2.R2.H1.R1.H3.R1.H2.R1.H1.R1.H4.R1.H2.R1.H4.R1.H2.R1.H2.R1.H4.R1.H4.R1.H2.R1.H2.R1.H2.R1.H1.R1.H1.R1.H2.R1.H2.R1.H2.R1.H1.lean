import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s19351 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139651399532616) (lf 57349) (lf 57349)) (node (lf 95119232770189) (lf 6789149506826970382372) (lf 95119232770189) (lf 95119232770189)) (lf 7852466197) (lf 3547567)) (node (node (lf 110512261111943) (lf 1044920335768289302) (lf 110512261111943) (lf 110512261111943)) (lf 64324987297813) (lf 1843297) (lf 3260743)) (node (node (lf 3422724115) (lf 1130538758749208632) (lf 3422724115) (lf 3422724115)) (lf 1466523) (lf 108807456308923179341512744) (lf 6346382602065745772560)) (node (node (lf 125906229502117) (lf 17181016076) (lf 125906229502117) (lf 125906229502117)) (lf 1035945575462789254) (lf 16577880275) (lf 1753174))) (node (node (node (lf 1409392645) (lf 1130511267736879112) (lf 1409392645) (lf 1409392645)) (lf 11745452199) (lf 135804250415255) (lf 3211543)) (node (node (lf 24740957888523) (lf 15570526312) (lf 24740957888523) (lf 24740957888523)) (lf 31339772698647) (lf 1990891) (lf 3539297)) (node (node (lf 98966516703364) (lf 1130534361642156102) (lf 98966516703364) (lf 98966516703364)) (lf 12953559213) (lf 1941613) (lf 86871887822876)) (node (node (lf 1035927981531652230) (lf 7305658333195195957270) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 57730333810761) (lf 69826975031351) (lf 131951865233436))) (node (node (node (lf 1105927) (lf 1130504670935449612) (lf 1105927) (lf 1105927)) (lf 16174817455) (lf 15034163400) (lf 3162407)) (node (node (lf 25839664226311) (lf 1130512369127571492) (lf 25839664226311) (lf 25839664226311)) (lf 7010591510958326464662) (lf 15638241445) (lf 3285391)) (node (node (lf 7896026205551422750854) (lf 1130534364192292972) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 17114341567) (lf 69826438291503) (lf 95668786282536)) (node (node (lf 12416524455) (lf 127555697705016) (lf 12416524455) (lf 12416524455)) (lf 1044945627757707400) (lf 208914994790460) (lf 9371846801737359360040))) (node (node (node (lf 10134610055) (lf 1130494775867523092) (lf 10134610055) (lf 10134610055)) (lf 1080969475229286544) (lf 6510338135) (lf 3506491)) (node (node (lf 11745222791) (lf 1130533259983028262) (lf 11745222791) (lf 11745222791)) (lf 101717040857256) (lf 7986798631) (lf 3383707)) (node (node (lf 1302559) (lf 127552476479496) (lf 1302559) (lf 1302559)) (lf 1459221259681832964) (lf 62129856913489) (lf 109963242962996)) (node (node (lf 3154485291) (lf 16375513168) (lf 3154485291) (lf 3154485291)) (lf 15973728398) (lf 141304291786976) (lf 7379562419573154644020)))) (node (node (node (node (lf 1106053) (lf 698139315229851656) (lf 1106053) (lf 1106053)) (node (lf 12684992653) (lf 1153022670817132582) (lf 12684992653) (lf 12684992653)) (lf 1761367) (lf 3293449)) (node (node (lf 7379454313395251101828) (lf 11007123492) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 101716973625493) (lf 141302345474265) (lf 3342667)) (node (node (lf 14161207443) (lf 1130522266879852612) (lf 14161207443) (lf 14161207443)) (lf 9224227824150015983770) (lf 128108474212521) (lf 86871082516496)) (node (node (lf 1026915284316102788) (lf 9530114062) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 57729259987013) (lf 7852679221) (lf 2080894))) (node (node (node (lf 4630683653) (lf 1130522262853320712) (lf 4630683653) (lf 4630683653)) (lf 16040452263) (lf 9076798002144061571270) (lf 3490077)) (node (node (lf 86321394720907) (lf 16846274670) (lf 86321394720907) (lf 86321394720907)) (lf 65425170161703) (lf 7852597349) (lf 3260771)) (node (node (lf 10256632915856606773254) (lf 138004279394384) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12684992669) (lf 7315693613) (lf 100066027552796)) (node (node (lf 57727112241189) (lf 118758262374436) (lf 57727112241189) (lf 57727112241189)) (lf 119310502125765) (lf 140204310323415) (lf 105563719991326))) (node (node (node (lf 4764803079) (lf 1130531059214909452) (lf 4764803079) (lf 4764803079)) (lf 16174653609) (lf 1810643) (lf 3326247)) (node (node (lf 9961376916589078724614) (lf 1071946881670430756) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 9076653869361651826838) (lf 16443547845) (lf 3252619)) (node (node (lf 1286299) (lf 1130538762373087342) (lf 1286299) (lf 1286299)) (lf 12819226783) (lf 17114734831) (lf 131952670539816)) (node (node (lf 128105521160359) (lf 108864805060676) (lf 128105521160359) (lf 128105521160359)) (lf 15906611397) (lf 1720444884563509310) (lf 95669054717996))) (node (node (node (lf 13355901063) (lf 972862741596012564) (lf 13355901063) (lf 13355901063)) (lf 12282405043) (lf 6376054815) (lf 3408193)) (node (node (lf 9346855575561) (lf 1130538757541249062) (lf 9346855575561) (lf 9346855575561)) (lf 499755) (lf 15638257863) (lf 3539327)) (node (node (lf 105014031999119) (lf 6789140484234552836104) (lf 105014031999119) (lf 105014031999119)) (lf 125357748953220) (lf 141303419363565) (lf 139650057355316)) (node (node (lf 11611234443) (lf 129756868477016) (lf 11611234443) (lf 11611234443)) (lf 62127843385361) (lf 1157564758318907584) (lf 139650057355316)))) (node (node (node (node (lf 1204359) (lf 16845438984) (lf 1204359) (lf 1204359)) (lf 130303739076749) (lf 65426915254295) (lf 3244301)) (node (node (lf 1138699) (lf 12349300792) (lf 1138699) (lf 1138699)) (lf 134702322458773) (lf 140752589652184) (lf 3391829)) (node (node (lf 3557007381) (lf 1130534361507938372) (lf 3557007381) (lf 3557007381)) (lf 532541) (lf 1049465172316979368) (lf 7379508356586416799760)) (node (node (lf 56628540203047) (lf 135249863294996) (lf 56628540203047) (lf 56628540203047)) (lf 57730333745223) (lf 134706416615604) (lf 94568469331996))) (node (node (node (lf 11074084997) (lf 1130534357481406472) (lf 11074084997) (lf 11074084997)) (lf 8781505959233624260750) (lf 9076798002144061472918) (lf 3490079)) (node (node (lf 10537279629) (lf 16846340214) (lf 10537279629) (lf 10537279629)) (lf 105015777091751) (lf 7315693637) (lf 3228009)) (node (node (lf 100615985488007) (lf 1044953871208480856) (lf 100615985488007) (lf 100615985488007)) (lf 8523358271) (lf 16175177957) (lf 1277980)) (node (node (lf 31338833158153) (lf 101166210285606) (lf 31338833158153) (lf 31338833158153)) (lf 119310502125705) (lf 1144050111280365750) (lf 131951999451166))) (node (node (node (lf 2617434119) (lf 16845488142) (lf 2617434119) (lf 2617434119)) (lf 12953395345) (lf 2056415) (lf 3457327)) (node (node (lf 9731956875) (lf 828753601303609382) (lf 9731956875) (lf 9731956875)) (lf 35737953558569) (lf 7449944167) (lf 3375485)) (node (node (lf 1279055281468424212) (lf 7305586267904576503816) (lf 1279055281468424212) (lf 1279055281468424212)) (lf 1441187619047702584) (lf 16040943791) (lf 98967589650476)) (node (node (lf 15637749925) (lf 17181474884) (lf 15637749925) (lf 15637749925)) (lf 15839297676) (lf 9445881521099734106334) (lf 98967723868206))) (node (node (node (lf 22541129293831) (lf 1130538756333289492) (lf 22541129293831) (lf 22541129293831)) (lf 16308953267) (lf 17114603743) (lf 3178821)) (node (node (lf 1224988445433233416) (lf 138001057972280) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1548459) (lf 16040911015) (lf 95667175669776)) (node (node (lf 999903581552459918) (lf 8560036922513145774088) (lf 999903581552459918) (lf 999903581552459918)) (lf 1468220762355195910) (lf 17248952559) (lf 139650191573046)) (node (node (lf 1053937981860438154) (lf 17181638744) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1728595) (lf 3195139) (lf 131953610063926)))) (node (node (node (node (lf 872488965) (lf 1130494775062216712) (lf 872488965) (lf 872488965)) (lf 11142328850567594852390) (lf 122610110881991) (lf 3408145)) (node (node (lf 11476787339) (lf 1269840) (lf 11476787339) (lf 11476787339)) (lf 9002857884217955877012) (lf 1925349) (lf 3375457)) (node (node (lf 85771907383428) (lf 1130522267014070342) (lf 85771907383428) (lf 85771907383428)) (lf 4094009373) (lf 7315742763) (lf 117657408552976)) (node (node (lf 819750800968704134) (lf 10066984982) (lf 819750800968704134) (lf 819750800968704134)) (lf 44535120437257) (lf 2023543) (lf 105563585773596))) (node (node (node (lf 13221601413) (lf 1130538755527983112) (lf 13221601413) (lf 13221601413)) (lf 16174669997) (lf 6510288969) (lf 3227941)) (node (node (lf 11610988677) (lf 1130494776941264932) (lf 11610988677) (lf 11610988677)) (lf 135802102669463) (lf 6778560549) (lf 3195245)) (node (node (lf 963857191810515078) (lf 1130538760896692312) (lf 963857191810515078) (lf 963857191810515078)) (lf 8523341855) (lf 1957999) (lf 98966650126366)) (node (node (lf 11342766245) (lf 135251071254566) (lf 11342766245) (lf 11342766245)) (lf 128106595131529) (lf 9372058511608756486326) (lf 7379508369780556333096))) (node (node (node (lf 9597689991) (lf 1044920335231418382) (lf 9597689991) (lf 9597689991)) (lf 1080969475363537064) (lf 1126021967398977690) (lf 3277113)) (node (node (lf 11745239183) (lf 137999850012710) (lf 11745239183) (lf 11745239183)) (lf 101717107974313) (lf 7986864231) (lf 3473789)) (node (node (lf 990878240020267148) (lf 107761266884616) (lf 990878240020267148) (lf 990878240020267148)) (lf 17248559295) (lf 9372026984762366017710) (lf 139649520484396)) (node (node (lf 12416524425) (lf 17181491270) (lf 12416524425) (lf 12416524425)) (lf 16040648847) (lf 141304358904033) (lf 9371846805035894243374))) (node (node (node (lf 79791760605864921497911300) (lf 1130494776001740822) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 64324987412517) (lf 14967038111) (lf 3342661)) (node (node (lf 9731956873) (lf 1130533261190987832) (lf 9731956873) (lf 9731956873)) (lf 1564843) (lf 9076870068535266164902) (lf 117657408552976)) (node (node (lf 10773348927599102173188) (lf 1153049057083326472) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 15503794375) (lf 1990771) (lf 139650862661696)) (node (node (lf 11068532865973856059404) (lf 135255903092846) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 16309182611) (lf 3326211) (lf 117660629778496))))) (node (node (node (node (node (lf 155653) (lf 139654083887216) (lf 155653) (lf 155653)) (node (lf 12684992677) (lf 8560036937906308562980) (lf 12684992677) (lf 12684992677)) (lf 7852302357) (lf 3522823)) (node (node (lf 110512261111941) (lf 1130531059885998102) (lf 110512261111941) (lf 110512261111941)) (lf 101716973740197) (lf 193520556818520) (lf 3293511)) (node (node (lf 82814444134824463330082835) (lf 1130512371275055172) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 2056371) (lf 13282128667113555558440) (lf 8855139796094808195088)) (node (node (lf 125906229436549) (lf 82472901722126) (lf 125906229436549) (lf 125906229436549)) (lf 1646665) (lf 16577880243) (lf 1835104))) (node (node (node (lf 2483134469) (lf 1130512367248523272) (lf 2483134469) (lf 2483134469)) (lf 11745452175) (lf 135804116164807) (lf 3277079)) (node (node (lf 24740957921293) (lf 16846225512) (lf 24740957921293) (lf 24740957921293)) (lf 65424767508519) (lf 133056612319460) (lf 3162467)) (node (node (lf 1237015) (lf 1130538759688732742) (lf 1237015) (lf 1237015)) (lf 12953559197) (lf 7584194667) (lf 94568469331996)) (node (node (lf 1384489) (lf 91270471270436) (lf 1384489) (lf 1384489)) (lf 48933703852041) (lf 13798700558169410289718) (lf 139648446742556))) (node (node (node (lf 1006706695) (lf 1130512367516958732) (lf 1006706695) (lf 1006706695)) (lf 16174669969) (lf 778267) (lf 3211559)) (node (node (lf 25840603766799) (lf 1130522264732368932) (lf 25840603766799) (lf 25840603766799)) (lf 9076653869361651925158) (lf 16443613413) (lf 3408241)) (node (node (lf 237595) (lf 1130537662727225452) (lf 237595) (lf 237595)) (lf 12819292335) (lf 13503521126143666995246) (lf 98967321215016)) (node (node (lf 11342766217) (lf 134152767569976) (lf 11342766217) (lf 11342766217)) (lf 1044953874296258696) (lf 25502318652) (lf 123156577386536))) (node (node (node (lf 11208351879) (lf 1130504671472320532) (lf 11208351879) (lf 11208351879)) (lf 3691421747) (lf 8523620447) (lf 3522875)) (node (node (lf 11745353871) (lf 1071947981182058534) (lf 11745353871) (lf 11745353871)) (lf 105565532897448) (lf 6912794663) (lf 3408255)) (node (node (lf 10551960965571011592206) (lf 135249057988616) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 15369576645) (lf 62129722695761) (lf 117659824472116)) (node (node (lf 3154468875) (lf 16509747280) (lf 3154468875) (lf 3154468875)) (lf 130856783495310) (lf 141304291786944) (lf 105565196386356)))) (node (node (node (node (lf 1138821) (lf 698140414741495816) (lf 1138821) (lf 1138821)) (node (lf 15906349229) (lf 1153049059096592422) (lf 15906349229) (lf 15906349229)) (lf 48934106587207) (lf 3326217)) (node (node (lf 900812293645844612) (lf 16845668388) (lf 900812293645844612) (lf 900812293645844612)) (lf 134702591025317) (lf 123709958095064) (lf 3178833)) (node (node (lf 7748434236364146507923) (lf 1130531062973005892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362575925) (lf 1080992019110461640) (lf 7379454313390888255504)) (node (node (lf 1026919682362613892) (lf 127552879132686) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 40136939708425) (lf 958565) (lf 7379409283991684235292))) (node (node (node (lf 4630814725) (lf 1044920334828765192) (lf 4630814725) (lf 4630814725)) (lf 16040583343) (lf 8191327264458147414166) (lf 3359007)) (node (node (lf 10537246859) (lf 16846323828) (lf 10537246859) (lf 10537246859)) (lf 65424633159703) (lf 7047258181) (lf 3309923)) (node (node (lf 10256777044238822162438) (lf 138004547862608) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 4362592311) (lf 13429734148749317144620) (lf 109961632350236)) (node (node (lf 31338833174537) (lf 127554355527716) (lf 31338833174537) (lf 31338833174537)) (lf 128106595147973) (lf 140204310323383) (lf 8855337962174994251806))) (node (node (node (lf 1543626759) (lf 1130533258238197772) (lf 1543626759) (lf 1543626759)) (lf 12953428113) (lf 2056413) (lf 3391789)) (node (node (lf 9961448974183116652550) (lf 1130534359360454692) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 9076653868811560468630) (lf 16443547813) (lf 3449251)) (node (node (lf 1302683) (lf 1130538762775740532) (lf 1302683) (lf 1302683)) (lf 17114325167) (lf 140203907735727) (lf 1376296)) (node (node (lf 128104447402121) (lf 13153992772) (lf 128104447402121) (lf 128104447402121)) (lf 15906414733) (lf 1720444884026638398) (lf 7379508371979579588652))) (node (node (node (lf 13356032135) (lf 1071941933398343700) (lf 13356032135) (lf 13356032135)) (lf 12148170899) (lf 8523603999) (lf 3506497)) (node (node (lf 44531361898509) (lf 140754334040102) (lf 44531361898509) (lf 44531361898509)) (lf 516139) (lf 15638257831) (lf 85771570872336)) (node (node (lf 855771350710796430) (lf 8560027915313891016712) (lf 855771350710796430) (lf 855771350710796430)) (lf 1630279) (lf 16175194349) (lf 109963377180726)) (node (node (lf 15772000427) (lf 130856380121176) (lf 15772000427) (lf 15772000427)) (lf 62128917192721) (lf 141303352131776) (lf 7896107283534492270646)))) (node (node (node (node (lf 1204363) (lf 738675560167014408) (lf 1204363) (lf 1204363)) (lf 8707709974640019669132) (lf 65426780905495) (lf 3293453)) (node (node (lf 1006739467) (lf 16845832248) (lf 1006739467) (lf 1006739467)) (lf 6936804533563976614036) (lf 843877) (lf 3424597)) (node (node (lf 99516339626131) (lf 1098986071620747332) (lf 99516339626131) (lf 99516339626131)) (lf 4094074925) (lf 1080992019110232232) (lf 98965710602256)) (node (node (lf 10846928735012546469894) (lf 17181081620) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 48933166964745) (lf 16443654324) (lf 95667980976156))) (node (node (node (lf 13221568645) (lf 1098963530357309448) (lf 13221568645) (lf 13221568645)) (lf 11745468585) (lf 9076798001593970114710) (lf 3522847)) (node (node (lf 11611021453) (lf 2097307) (lf 11611021453) (lf 11611021453)) (lf 135802505339063) (lf 7315693605) (lf 3260777)) (node (node (lf 118208171532423) (lf 1130531064315183192) (lf 118208171532423) (lf 118208171532423)) (lf 4228309039) (lf 16175177901) (lf 139648446742556)) (node (node (lf 57728185999397) (lf 11140726822) (lf 57728185999397) (lf 57728185999397)) (lf 128106595147913) (lf 1144050111280234678) (lf 139648580960286))) (node (node (node (lf 4764917767) (lf 738675560569667598) (lf 4764917767) (lf 4764917767)) (lf 16174620817) (lf 1826971) (lf 3277107)) (node (node (lf 87420906365063) (lf 1130504672680280102) (lf 87420906365063) (lf 87420906365063)) (lf 1405154423445291048) (lf 7986815079) (lf 3391869)) (node (node (lf 1279055281468424204) (lf 90169080578056) (lf 1279055281468424204) (lf 1279055281468424204)) (lf 175926223028284) (lf 17114718439) (lf 105564659515436)) (node (node (lf 101716168319113) (lf 13288210502) (lf 101716168319113) (lf 101716168319113)) (lf 15839494284) (lf 9445881521099733975230) (lf 100067235512366))) (node (node (node (lf 40133315338247) (lf 10403102742) (lf 40133315338247) (lf 40133315338247)) (lf 16308920467) (lf 15101321375) (lf 3195205)) (node (node (lf 1225023080250851336) (lf 1130522266074546232) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 1548443) (lf 16577781959) (lf 98965710602256)) (node (node (lf 8191210140077751713934) (lf 1153012773199069192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1468229558448218118) (lf 16175177961) (lf 117660629778496)) (node (node (lf 1417261) (lf 135255500439656) (lf 1417261) (lf 1417261)) (lf 712787) (lf 3219847) (lf 9372026953419035902006)))) (node (node (node (node (lf 1409359877) (lf 828747552714588168) (lf 1409359877) (lf 1409359877)) (lf 11142328842320922066958) (lf 122610110881943) (lf 3522833)) (node (node (lf 765696608578928779) (lf 2056272) (lf 765696608578928779) (lf 765696608578928779)) (lf 1499191) (lf 1990885) (lf 3408225)) (node (node (lf 98966516703378) (lf 1044943975603830854) (lf 98966516703378) (lf 98966516703378)) (lf 499757) (lf 16040960235) (lf 131951059927056)) (node (node (lf 1035927981531660455) (lf 118757322850326) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 57730333745221) (lf 69826975260759) (lf 109961632350236))) (node (node (node (lf 11074183301) (lf 140754333794312) (lf 11074183301) (lf 11074183301)) (lf 12953444521) (lf 123709622509769) (lf 3260709)) (node (node (lf 11611119757) (lf 828752501791981604) (lf 11611119757) (lf 11611119757)) (lf 100617327796375) (lf 15906709733) (lf 3244397)) (node (node (lf 963870386419851410) (lf 1130537662458789992) (lf 963870386419851410) (lf 963870386419851410)) (lf 12953575607) (lf 62129856929839) (lf 131951999451166)) (node (node (lf 101716168335525) (lf 17181229094) (lf 101716168335525) (lf 101716168335525)) (lf 128107668906121) (lf 2089211) (lf 105564391079976))) (node (node (node (lf 10134560903) (lf 1130538755930636302) (lf 10134560903) (lf 10134560903)) (lf 1080959579624636560) (lf 1843421) (lf 3359035)) (node (node (lf 10671480971) (lf 1130522264866586662) (lf 10671480971) (lf 10671480971)) (lf 106115288703145) (lf 7449927751) (lf 3506557)) (node (node (lf 990895282651873428) (lf 108860778528776) (lf 990895282651873428) (lf 990895282651873428)) (lf 17248559289) (lf 1974385) (lf 131953073193006)) (node (node (lf 15637881001) (lf 14496235600) (lf 15637881001) (lf 15637881001)) (lf 15973728454) (lf 141304358904001) (lf 131953073193006))) (node (node (node (lf 9740205152082650513412) (lf 1130504671606538262) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 31339638464533) (lf 2089183) (lf 3162439)) (node (node (lf 9731940489) (lf 1071957876786708536) (lf 9731940489) (lf 9731940489)) (lf 1564827) (lf 1908841) (lf 131951059927056)) (node (node (lf 99517413531813) (lf 101164465455116) (lf 99517413531813) (lf 99517413531813)) (lf 13490512007) (lf 7986913395) (lf 131954818023496)) (node (node (lf 11611234469) (lf 135256305746036) (lf 11611234469) (lf 11611234469)) (lf 133055269986450) (lf 3350935) (lf 139650862661696))))) (node (node (node (node (node (lf 155659) (lf 138004682096667) (lf 155659) (lf 155659)) (node (lf 11611185293) (lf 8560118002699601379364) (lf 11611185293) (lf 11611185293)) (lf 1531272257321074708) (lf 3178761)) (node (node (lf 756683911430455428) (lf 1130537656955863062) (lf 756683911430455428) (lf 756683911430455428)) (lf 99517816152213) (lf 193520556818512) (lf 3342663)) (node (node (lf 10134659219) (lf 138001863278660) (lf 10134659219) (lf 10134659219)) (lf 2056363) (lf 13282160193960348811304) (lf 85771570872336)) (node (node (lf 810742502202318980) (lf 90169483231246) (lf 810742502202318980) (lf 810742502202318980)) (lf 44535120453701) (lf 2007157) (lf 1966192))) (node (node (node (lf 4630618117) (lf 137997836746760) (lf 4630618117) (lf 4630618117)) (lf 12819226791) (lf 118211661586583) (lf 3375389)) (node (node (lf 9887580933094851559428) (lf 15838961772) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 65424767508503) (lf 1876069) (lf 3195235)) (node (node (lf 47832447049751) (lf 138003205521488) (lf 47832447049751) (lf 47832447049751)) (lf 12685058221) (lf 7315742765) (lf 95667980976156)) (node (node (lf 31338833174565) (lf 101166076067876) (lf 31338833174565) (lf 31338833174565)) (lf 57729796874249) (lf 140204310421719) (lf 92369580261406))) (node (node (node (lf 1543577607) (lf 137998105182220) (lf 1543577607) (lf 1543577607)) (lf 12953428137) (lf 1558297153620230170) (lf 3260711)) (node (node (lf 25840603750411) (lf 1044925283906158628) (lf 25840603750411) (lf 25840603750411)) (lf 9076653869361651925142) (lf 15906676933) (lf 3482023)) (node (node (lf 253979) (lf 1099009161364930670) (lf 253979) (lf 253979)) (lf 12819292319) (lf 140203907735787) (lf 100066832859176)) (node (node (lf 15637749927) (lf 135252279214136) (lf 15637749927) (lf 15637749927)) (lf 1044953874296242312) (lf 25502253116) (lf 131952670539816))) (node (node (node (lf 13355835527) (lf 882790749048438804) (lf 13355835527) (lf 13355835527)) (lf 3557187603) (lf 6510338079) (lf 3350935)) (node (node (lf 6420178585566483398790) (lf 1130534359494672422) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 105565532881064) (lf 16040927463) (lf 3473791)) (node (node (lf 10551960982613777399830) (lf 17180983304) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 13490495621) (lf 1657386792662171728) (lf 131953475846196)) (node (node (lf 7181033515) (lf 2097232) (lf 7181033515) (lf 7181033515)) (lf 62128917192777) (lf 141304291655872) (lf 109963242962996)))) (node (node (node (node (lf 1204357) (lf 1130485978969063432) (lf 1204357) (lf 1204357)) (node (lf 15906218125) (lf 1153049060304551992) (lf 15906218125) (lf 15906218125)) (lf 65426915254343) (lf 3178765)) (node (node (lf 900812294115631238) (lf 11141341222) (lf 900812294115631238) (lf 900812294115631238)) (lf 134702591025301) (lf 140752589668572) (lf 3211601)) (node (node (lf 1220629) (lf 1130533261996294212) (lf 1220629) (lf 1220629)) (lf 4362575917) (lf 1080992019110461608) (lf 92368640737296)) (node (node (lf 1026919682631049348) (lf 135249460641806) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 57729796874311) (lf 958517) (lf 86871887822876))) (node (node (node (lf 9463472261) (lf 1130531058946473992) (lf 9463472261) (lf 9463472261)) (lf 16040452239) (lf 9076798002144061571222) (lf 3408159)) (node (node (lf 86321394720901) (lf 16509747227) (lf 86321394720901) (lf 86321394720901)) (lf 101717107957927) (lf 7047258149) (lf 3178857)) (node (node (lf 100615985488019) (lf 138004682096720) (lf 100615985488019) (lf 100615985488019)) (lf 4362592303) (lf 16175177963) (lf 117658213859356)) (node (node (lf 57728185999399) (lf 135250937036836) (lf 57728185999399) (lf 57728185999399)) (lf 110514274869385) (lf 140204310192311) (lf 117658348077086))) (node (node (node (lf 2617368583) (lf 1130537656284774412) (lf 2617368583) (lf 2617368583)) (lf 16174817453) (lf 1810587) (lf 3457325)) (node (node (lf 87420906365067) (lf 1130537657895387172) (lf 87420906365067) (lf 87420906365067)) (lf 1515577) (lf 15369543845) (lf 3187075)) (node (node (lf 1269907) (lf 140754334695542) (lf 1269907) (lf 1269907)) (lf 17114325151) (lf 16175194287) (lf 139649252048936)) (node (node (lf 12416524453) (lf 127556503011396) (lf 12416524453) (lf 12416524453)) (lf 15839494340) (lf 141304358953199) (lf 9371756731943835041836))) (node (node (node (lf 7305658333200028598407) (lf 1098963531162615828) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16308936883) (lf 15101321431) (lf 3522881)) (node (node (lf 44531361898505) (lf 1130511270958104632) (lf 44531361898505) (lf 44531361898505)) (lf 11584834534455200006170) (lf 16577847527) (lf 86871082516496)) (node (node (lf 999886538786652302) (lf 6789149491433807593480) (lf 999886538786652302) (lf 999886538786652302)) (lf 56630687883271) (lf 141303419363561) (lf 131953610063926)) (node (node (lf 11745452171) (lf 134154915053656) (lf 11745452171) (lf 11745452171)) (lf 1513271053890756680) (lf 3162371) (lf 8855401025763917086774)))) (node (node (node (node (lf 80273610948740) (lf 1130493675550572552) (lf 80273610948740) (lf 80273610948740)) (lf 1433647) (lf 119311441748167) (lf 3162383)) (node (node (lf 9597722763) (lf 16845930564) (lf 9597722763) (lf 9597722763)) (lf 9002857885867424759972) (lf 1594336947366314084) (lf 3391835)) (node (node (lf 99516339626117) (lf 1130538759554515012) (lf 99516339626117) (lf 99516339626117)) (lf 4094074909) (lf 1080992018976014504) (lf 9371756716550672252944)) (node (node (lf 10847144907794660253702) (lf 101165136543766) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 57729259986953) (lf 134706416615604) (lf 7379508363183486566428))) (node (node (node (lf 10000375941) (lf 1130537656016338952) (lf 10000375941) (lf 10000375941)) (lf 12953444525) (lf 1777753) (lf 3178789)) (node (node (lf 95118293049477) (lf 2097403) (lf 95118293049477) (lf 95118293049477)) (lf 101717107859607) (lf 7852564549) (lf 3309929)) (node (node (lf 118209782210711) (lf 1130533263338471512) (lf 118209782210711) (lf 118209782210711)) (lf 4228243487) (lf 15906676909) (lf 92369580261406)) (node (node (lf 57727112224777) (lf 118758396592166) (lf 57727112224777) (lf 57727112224777)) (lf 128107668906181) (lf 1112522164304265398) (lf 94569274638376))) (node (node (node (lf 4765048839) (lf 1130512367651176462) (lf 4765048839) (lf 4765048839)) (lf 16174817425) (lf 2056403) (lf 3178809)) (node (node (lf 9731956871) (lf 1130511269750145062) (lf 9731956871) (lf 9731956871)) (lf 1405158271937314856) (lf 7047274567) (lf 3416479)) (node (node (lf 103914386137229) (lf 91268592222216) (lf 103914386137229) (lf 103914386137229)) (lf 175926223028280) (lf 16040911023) (lf 131952938975276)) (node (node (lf 128105521160357) (lf 127556637229126) (lf 128105521160357) (lf 128105521160357)) (lf 16040845511) (lf 9445881521099197104318) (lf 9371765740242601426990))) (node (node (node (lf 9740061023700435124228) (lf 16845553686) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1482805) (lf 1827031) (lf 3227973)) (node (node (lf 79724190736521) (lf 1044936279022436408) (lf 79724190736521) (lf 79724190736521)) (lf 2056381) (lf 16577781927) (lf 100065222246416)) (node (node (lf 29140078338053) (lf 8560117987306438590472) (lf 29140078338053) (lf 29140078338053)) (lf 12027736550504451858438) (lf 17248952557) (lf 131954281152576)) (node (node (lf 59926403915789) (lf 17181769832) (lf 59926403915789) (lf 59926403915789)) (lf 16309215443) (lf 3227907) (lf 109964048269376)))) (node (node (node (node (lf 2483101701) (lf 1130504670667014152) (lf 2483101701) (lf 2483101701)) (lf 11142328850567594852366) (lf 135804250415303) (lf 3490067)) (node (node (lf 1155085) (lf 14496784472) (lf 1155085) (lf 1155085)) (lf 31339772796967) (lf 1925351) (lf 3490145)) (node (node (lf 98966046916740) (lf 1130531063107223622) (lf 98966046916740) (lf 98966046916740)) (lf 499741) (lf 16040943787) (lf 9372026932528314974224)) (node (node (lf 1035923583082487942) (lf 135249997512726) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 48933166948361) (lf 69826975260727) (lf 9371846795140289593372))) (node (node (node (lf 13221666949) (lf 1130484879725854732) (lf 13221666949) (lf 13221666949)) (lf 16174669993) (lf 15034163414) (lf 3309861)) (node (node (lf 6346382602072256233604) (lf 1130504672546062372) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 105015642742935) (lf 16443580645) (lf 3309933)) (node (node (lf 963870385950048390) (lf 1108013062084804712) (lf 963870385950048390) (lf 963870385950048390)) (lf 12953575599) (lf 69826572574767) (lf 1294366)) (node (node (lf 92919941079177) (lf 12348686392) (lf 92919941079177) (lf 92919941079177)) (lf 1044953874296258756) (lf 2056435) (lf 8855337967672552390696))) (node (node (node (lf 11208302727) (lf 16845537300) (lf 11208302727) (lf 11208302727)) (lf 1080969475363537040) (lf 15101304989) (lf 3391803)) (node (node (lf 11745222795) (lf 1044926383417786406) (lf 11745222795) (lf 11745222795)) (lf 864792845495992488) (lf 7449927719) (lf 3539325)) (node (node (lf 990895282651873420) (lf 9127460872) (lf 990895282651873420) (lf 990895282651873420)) (lf 1153027620231151800) (lf 62129856946281) (lf 1425454)) (node (node (lf 15637749897) (lf 15570108496) (lf 15637749897) (lf 15637749897)) (lf 14899789966) (lf 141304358772929) (lf 139649654702126))) (node (node (node (lf 9740205152083120300038) (lf 1130512368188047382) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 64325255864357) (lf 1826975) (lf 3211591)) (node (node (lf 79724123619464) (lf 1130534360702631992) (lf 79724123619464) (lf 79724123619464)) (lf 2056383) (lf 13282160193960349040712) (lf 1179664)) (node (node (lf 125906229469349) (lf 118756651761676) (lf 125906229469349) (lf 125906229469349)) (lf 15503909063) (lf 16577896691) (lf 1638472)) (node (node (lf 11611234445) (lf 17181868148) (lf 11611234445) (lf 11611234445)) (lf 7852466245) (lf 3416479) (lf 131954818023496))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1130481580922486792) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15906218149) (lf 8560118003799113007142) (lf 15906218149) (lf 15906218149)) (lf 1531287650886631444) (lf 3211529)) (node (node (lf 900799099506311300) (lf 1130538756467507222) (lf 900799099506311300) (lf 900799099506311300)) (lf 103916265447589) (lf 193520556769360) (lf 3293515)) (node (node (lf 14161191059) (lf 972885282054144068) (lf 14161191059) (lf 14161191059)) (lf 2056347) (lf 13282160193960214593576) (lf 9371648630159615164432)) (node (node (lf 1026919682631073957) (lf 91268994875406) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 48933166964805) (lf 958579) (lf 139654083887216))) (node (node (node (lf 2483200005) (lf 972862740790706184) (lf 2483200005) (lf 2483200005)) (lf 11745419407) (lf 135804116066455) (lf 3391773)) (node (node (lf 9887652990688889487364) (lf 16846258284) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 65424633258023) (lf 7315726437) (lf 3228003)) (node (node (lf 47832446984199) (lf 127553751547984) (lf 47832446984199) (lf 47832446984199)) (lf 12685058205) (lf 7584194605) (lf 98966515908636)) (node (node (lf 22542605918217) (lf 11006509092) (lf 22542605918217) (lf 22542605918217)) (lf 57730333745161) (lf 140204310421687) (lf 95668115193886))) (node (node (node (lf 2617319431) (lf 1044920335097200652) (lf 2617319431) (lf 2617319431)) (lf 11611218065) (lf 1827037) (lf 3309863)) (node (node (lf 25840603750407) (lf 1130533259848810532) (lf 25840603750407) (lf 25840603750407)) (lf 9076626847213796245654) (lf 15906676901) (lf 3211639)) (node (node (lf 221203) (lf 1130537662861443182) (lf 221203) (lf 221203)) (lf 17114325175) (lf 16175194343) (lf 109962437656616)) (node (node (lf 101716168335497) (lf 17181376568) (lf 101716168335497) (lf 101716168335497)) (lf 181426532737034) (lf 2089087) (lf 139649252048936))) (node (node (node (lf 11208417415) (lf 1130512368053829652) (lf 11208417415) (lf 11208417415)) (lf 11289920813158069854226) (lf 8523604055) (lf 3375425)) (node (node (lf 1187857) (lf 1130537658029604902) (lf 1187857) (lf 1187857)) (lf 516157) (lf 16577798375) (lf 3506559)) (node (node (lf 10551960982613777399822) (lf 6125057697579801018376) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 15369543813) (lf 132507192107241) (lf 1474612)) (node (node (lf 11745468587) (lf 127557845188696) (lf 11745468587) (lf 11745468587)) (lf 53331750363153) (lf 1157564758318907584) (lf 9371846808334429126708)))) (node (node (node (node (lf 1138823) (lf 10402988040) (lf 1138823) (lf 1138823)) (node (lf 103915460010125) (lf 140753863868496) (lf 103915460010125) (lf 103915460010125)) (lf 48934106488855) (lf 3195149)) (node (node (lf 900812294115631236) (lf 16845684774) (lf 900812294115631236) (lf 900812294115631236)) (lf 103915996881045) (lf 140752589668568) (lf 3244369)) (node (node (lf 1946329107) (lf 1071964473856475204) (lf 1946329107) (lf 1946329107)) (lf 4362575901) (lf 8855486620552901755048) (lf 95667175669776)) (node (node (lf 30239724199943) (lf 101165002326036) (lf 30239724199943) (lf 30239724199943)) (lf 44535120453641) (lf 16443654372) (lf 92369446043676))) (node (node (node (lf 10000343173) (lf 1130533257969762312) (lf 10000343173) (lf 10000343173)) (lf 131403384938639) (lf 9076770979996205891734) (lf 3473695)) (node (node (lf 95118293082253) (lf 16510050422) (lf 95118293082253) (lf 95118293082253)) (lf 135802102669491) (lf 7852630117) (lf 3211625)) (node (node (lf 118208171532435) (lf 138005084799056) (lf 118208171532435) (lf 118208171532435)) (lf 4362592287) (lf 15906726061) (lf 131951865233436)) (node (node (lf 57727112241161) (lf 17181212708) (lf 57727112241161) (lf 57727112241161)) (lf 128107668906183) (lf 1144050111280365782) (lf 9371909846634584522782))) (node (node (node (lf 4764852231) (lf 1130538755796418572) (lf 4764852231) (lf 4764852231)) (lf 16174653585) (lf 1827027) (lf 3359023)) (node (node (lf 96216999387275) (lf 1130538757407031332) (lf 96216999387275) (lf 96216999387275)) (lf 35737953558581) (lf 1892455) (lf 3219847)) (node (node (lf 1269899) (lf 6124994647185017716744) (lf 1269899) (lf 1269899)) (lf 1581121) (lf 17114718443) (lf 95669054717996)) (node (node (lf 11342749833) (lf 135253084520516) (lf 11342749833) (lf 11342749833)) (lf 14765555852) (lf 141304358887615) (lf 9371846803936382615596))) (node (node (node (lf 1122313) (lf 1130537656821645332) (lf 1122313) (lf 1122313)) (lf 12282388627) (lf 1843423) (lf 3547567)) (node (node (lf 44531361882121) (lf 1130512370469748792) (lf 44531361882121) (lf 44531361882121)) (lf 1564861) (lf 16040911047) (lf 94567664025616)) (node (node (lf 999903581552459926) (lf 7305658325498614562824) (lf 999903581552459926) (lf 999903581552459926)) (lf 1468229559387750471) (lf 16175194345) (lf 1490998)) (node (node (lf 15772016811) (lf 135254426697816) (lf 15772016811) (lf 15772016811)) (lf 1513271052884049936) (lf 3187075) (lf 117659958689846)))) (node (node (node (node (lf 1089541) (lf 747682759421771784) (lf 1089541) (lf 1089541)) (lf 61026049777679) (lf 119311441748119) (lf 3244303)) (node (node (lf 11476770955) (lf 16845946950) (lf 11476770955) (lf 11476770955)) (lf 9002857885867424759956) (lf 1892581) (lf 3318163)) (node (node (lf 810733704834072708) (lf 138001997496390) (lf 810733704834072708) (lf 810733704834072708)) (lf 499765) (lf 7449976939) (lf 109960827043856)) (node (node (lf 10847144912192706764806) (lf 108861718052886) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 57729796874309) (lf 16443539636) (lf 7379562406379015110684))) (node (node (node (lf 11074117765) (lf 1107970729612066824) (lf 11074117765) (lf 11074117765)) (lf 11745468561) (lf 6510288983) (lf 3195173)) (node (node (lf 10537246853) (lf 747687708499165220) (lf 10537246853) (lf 10537246853)) (lf 135802102669479) (lf 7852564517) (lf 3342697)) (node (node (lf 819742003734659206) (lf 1098997066737025112) (lf 819742003734659206) (lf 819742003734659206)) (lf 8523341871) (lf 1080994218402152620) (lf 94568603549726)) (node (node (lf 57728185999369) (lf 127554489745446) (lf 57728185999369) (lf 57728185999369)) (lf 119310502109321) (lf 1144050110474928310) (lf 95668786282536))) (node (node (node (lf 79187223900077411688054791) (lf 137998239399950) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 864786797510852752) (lf 1728667) (lf 3211577)) (node (node (lf 10671497359) (lf 1130512369261789222) (lf 10671497359) (lf 10671497359)) (lf 106115288719541) (lf 7047274535) (lf 3441021)) (node (node (lf 846763051944411276) (lf 101164197019656) (lf 846763051944411276) (lf 846763051944411276)) (lf 175926223011896) (lf 17114718383) (lf 1409068)) (node (node (lf 128104447385737) (lf 135253218738246) (lf 128104447385737) (lf 128104447385737)) (lf 14966907023) (lf 9408965512754617893054) (lf 8855337970971087274030))) (node (node (node (lf 9740205138888510980100) (lf 738675561106538518) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 29140480991253) (lf 17114587351) (lf 3293509)) (node (node (lf 9731956877) (lf 1130531062167699512) (lf 9731956877) (lf 9731956877)) (lf 1564851) (lf 15503777959) (lf 109960827043856)) (node (node (lf 10773348923201055662084) (lf 1153022668803866632) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 14430052551) (lf 17248952553) (lf 1572928)) (node (node (lf 11068532865973856059428) (lf 135255768875116) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 14430134419) (lf 3293443) (lf 9371846814931498893376)))) (node (node (node (node (lf 4630585349) (lf 882790748243132424) (lf 4630585349) (lf 4630585349)) (lf 11142328850567594819598) (lf 119311441649815) (lf 3162391)) (node (node (lf 15944059559947) (lf 16846094424) (lf 15944059559947) (lf 15944059559947)) (lf 34638441930791) (lf 1990887) (lf 3514795)) (node (node (lf 810733704834072708) (lf 1130533262130511942) (lf 810733704834072708) (lf 810733704834072708)) (lf 12953559221) (lf 1126030764565946538) (lf 139647641436176)) (node (node (lf 1035927981128999046) (lf 17181098006) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 57729259970569) (lf 69826975162455) (lf 117658213859356))) (node (node (node (lf 13221798021) (lf 1130494775330652172) (lf 13221798021) (lf 13221798021)) (lf 12953444497) (lf 14564376776) (lf 3326245)) (node (node (lf 1171471) (lf 891802896575283236) (lf 1171471) (lf 1171471)) (lf 135801968320663) (lf 15638241477) (lf 3211631)) (node (node (lf 963870386419851398) (lf 1130538761970434152) (lf 963870386419851398) (lf 963870386419851398)) (lf 12953575583) (lf 69826438324271) (lf 139648580960286)) (node (node (lf 128104447402149) (lf 118759604551736) (lf 128104447402149) (lf 128104447402149)) (lf 972888033719779464) (lf 2056427) (lf 109962437656616))) (node (node (node (lf 13355786375) (lf 1130493676355878932) (lf 13355786375) (lf 13355786375)) (lf 1080969475363504272) (lf 1810589) (lf 3473723)) (node (node (lf 10671480967) (lf 1130531060959739942) (lf 10671480967) (lf 10671480967)) (lf 105565532897460) (lf 7986798663) (lf 3359103)) (node (node (lf 8117414155484147122316) (lf 118756383326216) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1613893) (lf 62129856946257) (lf 105565196386356)) (node (node (lf 8560118005452542083208) (lf 15972810832) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15973531790) (lf 141303419248833) (lf 100067638165556))) (node (node (node (lf 9740205152083120300036) (lf 1130522263792844822) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 64325255864341) (lf 17114587295) (lf 3227975)) (node (node (lf 1543675923) (lf 1130537659237564472) (lf 1543675923) (lf 1543675923)) (lf 1466539) (lf 13282160193960349040680) (lf 139647641436176)) (node (node (lf 99517413499013) (lf 135249326424076) (lf 99517413499013) (lf 99517413499013)) (lf 14430036103) (lf 16443662547) (lf 131955757547606)) (node (node (lf 15906218155) (lf 17181884534) (lf 15906218155) (lf 15906218155)) (lf 5973254165) (lf 3514795) (lf 9372026963314640552008))))))
set_option maxRecDepth 524288 in
private def p19351 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12fc2864b53881216ca0b7c16f15a12d4607f812a960713a41d78b0294fb089c53e4b4f8556104c59b8b1f963e1a0a59dc4bf16752d3626d8372969702640f84b4980922cb25a3c1c50ae614325a2c3ab0a1d2d0e36786a509292d0627483ab167f12fc2884b3d8cfa173a561cb3100ed1386023807f89c22b0a03ec07d000201fa59dc3ab0a150ade15b819e95632ac43394b39807a2cd259bc4e3032d277e27589de966b0ed41b44b338d062c7c0ca4b318c162cbe33286850b9d2cb626f840d06e92cae1148a7c965307640464b27869a11fc0e94b258d6a140a35bc6b70c912bde150827f0caa2bda591c4d705422bdc5578b1a841308240fe83089643296433e41518b6616d42768150963f1a5c3234acb89da17345658b1d8942156258dc4a70a05106e20d8417882e116258cc503162f2a7c3564aa78a6e12842c74431875a2a9a217c42f089e10c258ac44106ee10f2589c4c91551000e022812b000601ea588c2ab15ed1ade33286b709fd104e26f841306e92c3e5758049161b1ad4585c07b0c131a5c3044b0980b6022a164c4f300be0e02163c2c705ee0b22583c4bd0a212c1615181ad032e2abc28246178d92185a581c41f07012c060068009026d2bfe004813895fb06ac0ca8afb956e01ea57cc49f044e018c0ce4af789ae01440cb4af581fe0a840cb812b0c8a188e360862295e711d41bb842894af01ac52b4a6188de12322e8c47b0a92174209fc34b14c104ee09f801102752bc65788af3135606c44e04af3836a06dc4d24af192c2255c0d9895295df00dc0c24597865e11945464117820a045a2c9c5970936164a576c013015628a2362c6d90c9b1b143264aeb89aa140a574c1e104392b9e266818c95cb025405e417185e60bbc239817095c7036c00a4ae18a720f6a0d0c3450692068256fc4cd031a044c055801495bb0d0c1604adb820a04e256cc49715af12642ac46e58dca0872566c6650d6d192e566864a95ab131428a45ef8bde1ab2569c02303ea05da568c09501c92b3e23a84588b6f16ec2f245b38b66127c2db4acd8daa1b8a51cc14b14721162248c45b152905be23e816e891f1244223848e8cc70bb43378662959713b42e685b094c70d245314ac98b6216bc15f842a82bb05240ae4ac788e6122a562c1e900292ab60248aac95870a8c0cb4ac18c0a17be2f7867b06e5173e2718372845708ac2e78558957f01541ba4abd84d20c2255dc29905c92ae627884a2956f288c3024ab58212105c1fd4ab388de0f7231bc63715631b3c3034aaf94461ab2556c37300f22aae33d86cd0c0921be1d2838d10451b2e47f827b10dd1a4e365869295530edc553c03306d12a9625185bd0b021162551c4810bd52a86272850c8da7001c31a86cd0bd917f636985fd0d36120a54fc6cd0cf52a7622683ce9537016c0434a9980be0f7237ac6f90dea0494376457f8b7a15fa54bc4ab072e0d8254ac46f091515fe2bf8458952709ec256802702f10e6e255839b0a05195616986410d9a19520f3c1e701320392548c10502312a3e23f834d0ba92a365428482951716ec23b85ad0ba529de1968a7695130c442308a87890a2a161a9869d0d3e19aa0e9c14b02dd054623885bb0bba0d042ea41218286120c20081508237046c0068120811f00c4265828b03a6062a046c08f00120232541c05b011917ce30385f1800e17cc2f84a81890a29fe2e58a4b8dbe1a624f0c34b0bad277e15a81c9033d01ce02480ef00e6274a4c4c4ad02ed01ce0778045133203bc024804300e6262453289de80e703bc0388073008e010c0208001131226cc11384f714fa297c0ce89dd056a06e426889bd134e12b4525850313961abc2f9863702f209d413e89e10992165a53ec4eb038a067253dc269058529e601e811c94ef0c441a9465794ce195a53ac6cd0d5929ce082813c8baf16ec2eb46598d821962538c03f002929be28186af14cf1b3c31b463f84ea0b7a319c03b052204722fdc5fb0c7d026e0a7809a8443089411083088c0318cc24286010d4118ae533862a94db16ec0d084f109ea175a535c4f5033d29a6082813694cf1b8434c4a6587b2274a528ca510909298e23e814b01c605c2527c149149d29862dd847b0aae175252fc4f7034118463648610949713445254a4d8292293235dc6c90d7529762be858e94b7116c1e74a598d9e19ca52bc4f7033d2956313869a94a71b543254a51943a1a6a527c45f149b0c8c0ae46778cee1a5c31e462988be18a2525c001095629261b08503148f19cc36786ae8a2b146c29b45138a26125c28a4a4586ae1b6a521c4ed0b61290618c8a32947f1b7c3684a3d816e057251dc6690c4f1b543134a39821205ba51bc0b902fe084a51ac52703f128ce29385c4946309a4517c1e7064a0c22516c14302a128ae50e8668945305740ac83270239289e2648368944b18d4511c6cd0c811ba63748a2186a219b6300866c8d4717bc35184948dcb172c37286518d8a1942327c6e10c9d287e08280148d87052c0b845658aca17143618a1d8daa1b4a50dc145065e0d4c0b38a198cce285e370862a942b1b9c318c69f0c611b7e37086de94270d4c36f86e10ccd18a60a480bb0652057230cc32d0bff0c3c0a18353014619ac0a983578bfe18a21aac6270daa18620adc14902b50b9e1ab82e706a928460a1830f02a1) (ReplayFast.packedGroup 6 0x1812288c4bf076a1442614c4e907562c1a613c06b15012ade26e804701da085c03c8ab7032930962748c23875e1442610c0671815307e1018a81092e062c0c4828303f6088418482b10331080e10182870309307627b819c969b010c5a68aab00ed083e143820e98370174045474585421d12523c361148e1402584c02904f605e20ebc3bb0062075c5844b5780a22d5a60cc4cb031530460158389182205e260bc26906860b1260ac1d7006201746054c1389820622608ca670d5e2baa607c6b50a0930365ec8500841f083c0c24bc189ca2f02605c4eb098230260cf819d031628c40c44c07899a062a602c4cd0311300e5de83de980308140c44bff80b602125fec03103092fee26b8bf9952612b45374bf788ea0f825fac05d038602125f9c033077202225f8c32708be056a5f7c4ad0a052fb633086b517d7135c5e94b8780562e1c0bc4be989ae06bc0ca4be7808e06bc5c04bab89ee03640ce4b7d820a033456d422f845e2d3a5b5c015025a0392346cbab1795160e1fc8583021504a607f81288d17014c5be43ef804a0fbc346868b14b22a7c5b544f589ea06725f2c45307b914765908b4c812f147404b81f097c7291c27e456789ca12ec2b3850c8a0f141c1f74be18ade2a825efc34706112f761ad857104bd2f6e253856309f919ee028867a975300b45d44b9b89562e6a58bc3730ac22c5a5ecc6ad17af2a7c2e74b1989aa0dcc2558b1897ab11fc3614bd38956140a5e8c47d07b92f3e25385630a012f3622d83cc9797009454b40cb800e032a5e4c05d038602225e3c32302b52f161a2816a978709ac0854bc18ada142a5dfc1cb00ba02220acc45f02b1001e30b8006977b070c02e8b588a0f197c33a45058a0e124c2824bbb88e605b25dcc4c507a52ede2bb8512976b017c5874bb389ca0f7a0b9c47f02e51a5634a83de917f22fc4608458975b11f40b64b6b96d60d825d5ca47174b12ac2804b9189de0e025c7cb1f166d2cce0828b32889f113c1ee4b8b8ae209625bcc0a900292d9e23986c296c311bc1f04b5984522d3e278819c968f11f41a686c2966704e409e834508fa1b0a591c4f707012c3e2748380960b03142f84afd8986163a564c4f515912a060e08b8e947b135c5824a35808e2bf2514c395161d1b560a48a288d9f135c5c846cd89da2e2a364c4db1665195602386548d8301545b046ab835a2c8a354c31b14691a9e0318bac8d3f00b45d5469d80b22e9234bc39116f11a562728a808d1f01445ac468989762d1a343c055169d1a0e02a8b66845715c41154167828a059a337c45f1479054e0a1815282cb05140b24163828a058a02bc66f00ad186e337861a82071a7c08146658d3e1a722fcc6650bf1182e332860a8c3b1a5c30e45f78d2e17da330c6970d05184e34b8612888b1b5422245f58daa17d2133c6c104cd197e364868e8c1f1b3c30745ed8d9a17b224ac6ab0929197635484948ca71a9c24a44458d2a11121e3c689078d187634383c685db198417646038cbe0bb22fac65d05d9099e32982668207187408140578c06015a003c5f5000d17b62f680068bef17dc00345f98bf2001a553c4c3154d2ec62508536969b013c5a64ac788ba2b1a59bc055166d2d261c98b4895a712cc56945d18b7617422e7c0550b9d2a4e0d98a928217053408545d38b76174a2eac5bb0ba9055e0a4815682b305240ac415f8292057a28fc5bf0a3d05b60a5816c82e7052c0b9416b829605aa5d7c31d0b850afe03382be96eb11ec5ba46a589e61a924efc06713bd29f60318a7c95170d1c5454a8f8b762a3a52fc06b14bd2eb60e180f901112eae0ec8ba981f60212066c0cd00292a0e0ec8a8294d7135c5358196974f01740e1822703392e960ec8ba381f202125d0c55d09f92e7e07c8b28973b004c05e4b9b89a629ac58842c9876210741644a75888e0f72320c4d50c8229d45754a31868628c25c3c2750239192633286488cf706b45c346418c8219ec0cb83750536102409e4b99855a0c225cbc0e504ae2b4412f80990aea084a557caaf0a012e5601983b716112e4e26a85ee95ef06b457b4b91835a01fc535caaf0a050afe15f8a6a962f2c5c2804b8f833e0674156822095db117c57646918daa1a425c6c1c116f52dde023850316ee2e025c5cb1d0b5d2e262548502970f135c5ab4b33969a085c5994ac189aa2b025c2c0e900f12e0e26a83729703006c03d4b7f81ba00525bec40f06e92dee15a8a5696f312a457542b789ea0ada566c60b159a14025bbcacd0c152dd62ab89e0960701a458146bf87ae1162352c069084e0e022a1c543092a1afc36786a495eb014457a4a8183ba2dd2002c00501951b1e2318a808b47136428b85a316861b1a5bac56f0a1d1ae636786b88cab06ac151865500fd1856366861496e700bc0454b39897e2ce2370c091019517662ec847188e2123232dc6e10cb60bb259dc4e916752dc610480fc96df2d745a64b6d96d201da5b0c40f16c12dae249837296d3182c332868506e12d860d584e316c22d9e1508b3696cb00bc0434b63805e0212596c05516592cbe02a807f165e19225b0cb1f06e92d7e1b98b5d8196185c33f4b5b897a2cf6273850c8ce719cc36780551679187e366861e96b3124c5abc2a1032d2cb65968b1f00fd2cc60248b3100f50ace28b852a855f0abc159820896ab)) (q (ReplayFast.packedGroup 6 0x84652885c4823300dc1084005914a046400242ab86b6178a08cc453055613a45708118855715cc25d8cae828322240d3888c8233068c2b38141023212ec0d188e31192069c0d58207056e21aa0a0c1a3097615cc47d41198ae612ec0d188fb153a0464405881710b2209c2b984bb0346114c17d830108ae2cf421682cb106e0aac20887ee8233050442c85730976068c0a6845308ae052c59e8119001204e4662842882832a7442c88271012050415f840110650afe0d184531852243a15bc03f18f9050654e8573103e050425d81a30a1a127c2c74141953a216441383fd106500164528005098e068c103881b192e216463e803f007605044838869126d05060a0886d07fa21920a0c3ff0802244a002c8d1153a220441580050012018c429814101ce03a461688468283068c42c881b153a22040a08877105624c4002806b1236103c1c988c5003a01145b640058346216440d8a9d1102050443b882b118a0074498804508a6115c15b893d085a0afc002860500ee0e0c1c98b2312350016208804503462a7c30a861f1692246c60e8a57042a089c14d8853000a04aa15fca9d110220ac0738cb110a603b44934141829a114c22b814b00ce0afc15a8b7b08520502415c1b51111206e54e88bb1036333447a481b9036333c41548bb953a068c63e88b70346002446e48b7917620ac40b81ad1035204e45b8813102e069440d4859953a068c2298cd110b212ec65d4cd18346113463e8037007e0f3a616c149029e30b2464c8e3034e232265dcc25121d23765ac845319760f82440c8dd19a620aa42cccd7101d214e42c81b510a521de44081b510ed234654e880e9177334466a48b7917606c40d588b6917723440d388ba99af22240da88a091eb23d40da88ba999b06dc66648dd99ae23740d388c499af06bc0da88b699ab23d40d788d099a7205c0d4881299a306dc0d588dc999f06cc0db8812999b20ac0d888c48a1f15cc275850e9963053c0a5822701c930b610680bc8423131c1088188953b32c454e888d0d1313ac3444a9d953a22440d181a5185932c654e81a3112222840d98c2d911200c463e4be58ae612ec6164a9d97ca00b40198a9c97cb068c2268be5175232c41e74be580be1a745f24c7d840e31f2621c4cb1885332e33882151446065231bc6371525289651281769993114c0a7814b01ca08b41ed4cc7836e01f2662c4e90a1932ee113806316b232ea661c1a700f1330615a8198997f11ac0b34cad845a32b265ec4a7035e140265dc453183a0f6a65cc3b107b532de18e85c4983b01ac60e4cb5874a12b40da8c3e89b70e3c26d450f8976143a360c3930d8132ce2078c5e996305340a780330029251630780a6921f159c1ed48fb89d61432435c90f10d623ec2018c97128921ae46488fb186e21aa2f8c10f0be1072627581c890d3100c1fe8868839307242864c838076320a657c1a30a1932b622983da96bf013c5af411f8522047a55cc51b157104660a68149023132ae2698502995306ac03d4ca78aba13fa651cca315a532961cf8360994718f43048072994311946454c9f88120a6c0228b50993b13ac0ce4c9b883a0b1264cc4d515590a3e27b806b051d325e14581868e2f10e438b45318a5a14c42514c9586ca0f12649c12f02660052648c441085d320e1488c82991f0d1423c813503a532361a2813102d529566438a550905186e30d86a082bf02dc0af4c8b82ce3226315848287c71b7c50b833918fe059c29c80bf07c5321e18c80a302a5321620c83dc9907132c0c64c8188ea0dfc1f1410b87ee042a36bc0630331101e20386d698ff0ce423585ca98fb131c0c44c67821a319a58ec49f163931ee22e847098f30c7c1ae44718bba11c22ecc45b0bb131de0588a4e83f307840fc46938a9a03641f044078d26101a2fbc5f7092931d618b858d0b8531ce22d848a98e314f42e54c6f81a2026a636c4c506d128ae51585c498d7066c52f855307bd31a6278819a98cf161414b4c65815e055a631c45d0bbe2982630c3390b9228540b34a4d88ba2f1a131c2630cb52686260818692df1174526495188ba05724a7c9a112a20154029894e92a326844b7805112a1268602280470092268262fc0470726138c03d8aab06e92ed61d98bb4968b12fc5a24c5d986209f432b4c5b961218dc03e4603853e180a50fc061143d3166271819498af12b400e86070c0a299c511898902f22fa418981e118a901ce03d807300f9315626b804717d2065c13183330c070874328860298a7039c556422f80c608ba5bcc6090d6a2c1626b85028737135c1cd4193806a2de408f41298c0a187c5118607054203fc0c98b05025131062668c4098a30ebc2894c37807630da5c3c4b9170d313e23c86c2989b00d400a80ab023d302632c82d2851f133401f8c08822f00ec14781850652045a625c03b09960a440c54c49803628a2607c0790c12303a623c01f00f52e1600c80431709311620f83a91645310e0e6828b0315310601f8368987f006426880ef187b1584566cacd00f1106620c841508b12c963048b249877085c5f44adf95be02f258bc4d1162d30e601f8c0a944f00f45134c0b837e302a61bc1d5098230d6144818a986309f46184c33897a142a618c4b702f130be25c836089b7136c00c80ef155930b6274850e8caf195c1694c2b97ae) (q (ReplayFast.packedGroup 6 0x11f419f88dc947f28fc2e24a1b8622286a69ec4cb0b21206e00f881a9a3b259468e898086ab01641aa80869a77004409b4c7985be271a60ccc1914412a96018808480270ddc1ee4011802600440724209879a0f44226820894a7159c1e842db85b631e22fac3f508b117062798aa484f328742e08a530bea09e40fb4d358a2a146c69a4d3988fa117c3378a3919a10d9e1b383d09853015458c43338b9a30a44f042638666098a69bc47b094627842a985d684e309c416146e986621ba2139c5bd04e60c22522cd31148a31d269ac4970ab134ce2d68b74946b0e4c2718a3499af08a41f042eb868e335a10fc4c10315086e10f82eb043534c618a81111459301e01f8c069a0b12f42c84c19801a004404249c1806e306240fcd0513810a6640f82989a5f0a5c01d8294979300b45e44cbf867232fa2aac55500620a4a2c0c5570b0134b62a683e092e706b44b94d2b88fe038c694c55707c110ae23a842a9a4f044c0854d25894212742da46e98dd2172a691c1ed0135348623b85d68aab0a4c60881888a6f131c29b45518aa215542514d1f893a14da098c53918fd04b6098812d002909b62de826c92ab0b6412b495392c225540d489529a3b03bc4f2415f88be0c9c0af4913985e11fc2dd89129a370fdc22c4cd188fa334268cc30d06a5262e193814908be19bc576898b17d1345e05f853917ed304614984cb052d0bde23e82f6827b01a409e45f784d230420c8c33106a5063e0c8818f0bed04de03081369a130d046844d1580b20212689c03915c93446568800915c9343e1a6847f1a1b074c23f8549185e1a941ed4d0b88f615241f04971867e1b0a4b6cc1d07bd259e23e83e08be713cc2d840f18be601ea051c0a301e115164b68967036625c2296c5450a5934262ed8cae9a0f338c4ab89b1035e2702679c4e519e534160d489b09a0713c42ac4d0195c62eb267fc31d145932f619c846b197a31fa67ec269058133ee23e8cf983a6018436140b5864a045405a815699ef00b40424cf595421434679c4e70bad33c61bb8cec99df163c14c4ced88ea0f6a675c05906aa0212674c4e70b61339e02c808906ab002c07240f196120d540784a15866a2852672cce5036206ac4d14ce592aa06944a94ce399c606b40d5896099c726dc0db895499c306cc4d1498380c6019c4c14a2180b604f20cfc05d033d285629e8a21142a31fa60fcc1f0db931a623a83470b5a3352227cc6919c102ee05d8c708857113c2154ce194be1b5c1ef4cdf84920b8a66ec47f069a29b266dc26b020a0a4a66cc3110b85335e2d685d685730d1423f81d3057233562a485d699a716dc45a42f785ee09ac668cae30d8532ee29c8cba999f17a44e34ccd88ea24f2296c52d0a3d30161928c05052507be0f7851e877f0ddc1df4caf8a9232ba662c47b0a9222ea65eca1502c932ee05f83e098b716fc0f58308944311ac62d491b92362882658ca3b14592b8e06f8ae2995f11ec2ea491387c2037c4894ca9866a059a5bfc0e116fd160e193826b02260a5c2c1858e82bf04540af4c2181860cd46104c6b8dae31aa0cec0670339328e0a783db07c20dec0724c978b1e0a5a5eac113022a00522a5c54b0b03052423d845f0b020f6a51dca3b06a5286650c816694db29b40318bd498e3117c1e942f185fe0bc414a4c6784d60052616c31b190e29142e249e18b5630b24c5c1130029261e27985b48b0316ec4f0845909e6160421185b4930b261c4c281a91315318601b8c1284db09b41844c5b8186059a62cc3ad07a1311624d84970b6930fe60282988c731aec31c4c3b80ba0662617c47f069a175a616c5a7094530a60f5851e984f0ae40e94c2188d2059a60fc66d06a530461a28308980300dc6004a41948229146434c0585fe084a5f4c32702b504a6028812897cf0e9461f43ef870a0fba5e2c1bb183d2b7e01f8ade9067138c4194827871a209a5dcc57505552eae26b8cbc9743011c6544b878046328a5bdc4f7184d2dbe0278b6e962f0e3458b4b49897230420dfc1bf18411a361cb868c96330e2458c4aed80162bb25a2c33718e1214e2688852905712a465544b7896e20aa59ec46b18c101ce00c8072873706b41cd4b23874e2f9a58fc06b17552c2e0238c3a828f008c6174103828e040a2e4c46b0b912c2618e815295cf116c1e94ae1805630ba287c1c50a1d2b6e02a8c58955f13a45a24a9d80b62b6a107c037041d080e0e6820294a301a4622441380a6104a525c33f16cd19be0a4866e945300fc602493d80d62c8a49bc03f15cd24c636e866d14ed172619c85c8924f0c743138a1d145a319c5d7491b88d6285c36f8165054a1722489c3db08b213cc2118380921f118c241490797720f3a47dc5eb027d23d62308482826b04d45e248e388fa237606b86c291a3120c52585c89193152454748bb91760f82462c45f02b922ee56888a580ca0f6a0b9c34d02e521de01881cf18f921b61e4845890d7007c2558a2890d300742568a2890cb011c5f4485994ce2e1a429c4a71741211e25f8430906f0eac1b448338d162c7c5ab482b850205e2413c055162d207e0e68296832b2abc0ca46c9854229aa0bbc4b9005605da33bc0550d9105de1b0867702ed206e4048b0b0c79205e05c8536901712e462d480989722c22375c6f302221baa3f7c6350c3e04aa15fc4ab06c1) (ReplayFast.packedGroup 6 0x16ec674489f913e0e8444d4c5598aa0e341cb890298ab245c1c48904988b0e344924c3f8b7616ca613c5b111d1307e27984270b712fa62df85bd099a128a5f3c91d12160e2c4164bdf89560e245754bc98646055a1b9c38509620dcc0008360975f157c28b81f50a552e2e1ad8b8a832b135c0ca49a392a606d40d789a296fb116c5304b6b865a0d4c174821c969714f4363462b87d6030c3154b1f865e119454342118636149c108462b88ca18aa576c6690cd62afe3138a1d0cca29fe0908bae94db11cc19f81d293830a2c4e04833834a20ca52ec05b16e5280e0e88a02940f00746614a05840a28a2501c20518c126c62718abe934b0a6c0cf4957934a26c40d38956940310dc47a42d185a21d224f5c4390ef527a6192817b187d276e1888527145634624dac55308f60f6a203cc750b1a101a18ac315145926a60318c9c93370cdc16c4869836a21a24cac14915d9261e07d8bc8896f009c25b41c9897a07224bec0dd1a4525ee0d78c5492eb06bc62b464180aa19024b5c47519090f8e23583e292d301845be4273829a09ca489c46314fe120a468c41f07011f56198832d06561f52462c31b0b851ebe231846508c21eba40fc0c312251dae0618ca88deb11441f0438180d20e0205ec00f001202f2349c4f7094517de2318a86826b297c09a893c8bb70f041b184a28b5711441ed45a7829617da2a2cc41040a0f42296cbd502b5147e187815283230c440c844f5897a130414a43c58662080216cc46311a1058e2328c8902c509c6197835283df018c0f74209903e26920b2c00b00120392041c08304a6020c23d854907c203541ed81650b561a4c10485db0aea15dc12780f701f20f4451482e304d7037c3a541658106094c2a4808308f60f6c1bb83e1163e15d42bb80f701f20f441d4833302c908262d58a5e83df11ec63584f5068e175a0b2c9e712be0b640d789b481c70d1c2d382708107152423d808307c1034602f8031011102662328c8902c9020e06885db0a9211ec2ba85770106038c1ed8549049208f40f78d11017e019407280990a3e08242d58a5f06aa068c24081df059a110416c87f50e7a0b9c232832f1431082623d8cf107a20eb41d483630412077c52f834713c2175a104c1a3038214b20f7c47b0372073c1ed8d1103de31041e841ef9a22068c67883d1075214b2071c54908f6038c1ed413b8b7609a45ef40e38bb6034404185770aea019407185ab027602341718af10e95060e150876a8277019423d8549188208245ba823903de13cc1c085a50946060c09d4209988222ec1e8413b95ca0f42071c54919e201942ed8083090215dc2ba847b162a082452b813b05c6038c1928239172e22ec552826b19c61d2a135c13b132a26f44ab897b01de1bd2071c2e30a9233c41c180e3066626a44f389bf133626d425681b300a21b22104c0650a9211ec2dd8269068e0824192823903ce328c18442098a9211ec1a385d709022c54032825703de08245d48c5884130f141b189e081c728a455283c4810711ec2a4808307b5037e06f820901c606a40da85448413037c0db81ad0a89038e4b481af1401037e06f80e3034a06c42a240e3940e069c4ba40df940a280c0d5896a81070d342bb857501a211ec1048d0d0492152461784f319e2020c1d6836307520d9452e824915ca152467881a3185e037c06d80e3069a11ec1358a6d0a5b0ccc16cc2d912f90cce21b878085b3279c4ed89eb136a27a44af84a7008e2f9a135c34d0b4e309c13582f10a5a128a135c1b916d633f2041c48107a22b94041843d19290826071834d08f6176c12b8d0d029616ec1a683250a9230bc2ba847b0bb633c4104836306ca0ccc57182d9118a09ac2be81fb05c60a52104c3d1041202e464b45ab8a9211ec6348347070216ac2eb49558702127c1fd40d18a9211ec06883e0918b175c13689868dab0c9c0a48c6706110abe24f84970b1d034606880bb8a6602ea100c311183e3362068c20101aa0344157454b81622312157c32701ee2f540ab4201855e0d2c100801102be117c66286d4855f0abc100854908f6175c4aa85750a96117c66283d292ab0c9c06c80d501a225545ea8be902ae112405682d907b600543528bc28c571214315816692ab0c9c0a484a1169609b23fac4390fe9244e19a8ca0914b137457a42d999e2261c1ed42af8a9211ec1f0854908f60d1c2eb89130b4e0c9c2dd814904d20c2404c8223055e044c4528014855f09a4193814905720b644aa82af02ad25560f88499031233ba489cd0b022a0d1c19385bb029209a418482010012002c11180e5015a055a2c1c465065e322a100c201168d0ae614b857d0c95080648989550572337c1a68549185e16ec2c18ae3064e0524135811319b60c2410081568b07349c622858315c5337e2ed8cde8573255448983270b7605241a68549185e09a42d38d0b0612037c15c864b02262b12608c665090d255605a891394c60c9c2dd8149069a152461785db08f6244c134830912aa342c61380db16961264571812d0b0525561348549185e169c56b89551821244e2a48c2f069a052423d85bb02be117c1f08d2519e2244a692c327029234945a58c970611349e571826b1a4d325e1358ae298230c9c08a864b9822325a0fcc1f90c962d12471c34511c52b5e06b8b4695432a842728ad691bb)))) (q (q (ReplayFast.packedGroup 6 0x195626686478b7a163a27cc39503462cba02ac413099a073c44985bd1032163c5f481cf034620d42548c4100aa0e0c36788251072209c2768830823f00fc08f441397d2133c26681cf1126068c2df830708a20bf422585bb0606104c40c88230b8213bc161883910620a8c322883b09f214dc3f9882f094e145c63586af1686166c1be87ec89f32fa426781cf034609242ba8937105e09d46358c090d65104e44981a3082613e432388d7123e011c1e5891710860e940778019181d191e27c8893082613342df830708a2112c2e086870c8e081c29b89370aea09d447586551299191e47089f7126a011c1d38a3c89f3068c44984130006191c27c86878752310227ccbe909de1144266844b0b7e0c1c2e08069094e133c34384f9111d1a1e2538be9099e23a44a48939008e0e9c58d81950d6a085c304885b164601cc03e88710d6e213a323c4a70346224c2098be9099e000c46b804709f2248c27689210c8e1ab435a8a230c12065c585829b10aa01843438919074e2c8c039807d10ce210c35bc0e7040a025456f46878b7610842d9464797d2133c25384f9124613b4635892089f31adc270441397d2156c29b84f911ae247c02384a70aba24842768413124513e65f484cd0b7e0c1c228844b0b8213bc27c89490aba27da27ccbe909de0b4c4a088e5094e011c209c4f90d9d0b4e2ae856112550ae61d38ba0854b006407780788543109c0c6c4f30b5d000e0e781a305fa0c0c16081d10006207446988f7008e135c0c68901054a0ae447682d30b7a16ec5d2855b0a6e290c15088f885a71ad4304837485732fa427688fd08a2112c2df8307099a170447781d111ee068c2de82d311fe0ae40bd8d3c85a712a441388f0857324dc17a830319060ae2152c39f072a23b447784f317d106360e78003103a234c023887b03a223dc0d18b110c8e288c30486ad031a0a941c1839f188223b2152c82b11fe320c5c08862831b074400188f711a6068c43d8b1114461ab426b81cf103a081c0c688f9074a2f3a0c6c1d1000623dc46981a310f62c4451186ad0c86296426b81cf103a081c10288f910820634152839511de1a1c63588fc854b129c469887b1622288c356859909ae318428086870543157447e418d8032129c652400383a2068c00182a1031a237c02384e10c8e1824152890b003e01ec1cc8928854b068c0e888df09c2191c30482a5107e24da152c1d111be011c0d182051092006403a80ef12510636001830305fa0b040c682d30a6e104c43c88e1054a15743f8441385a6134c15081a309c2288c3568c6b0a6e229a169c2a10346156c12482d30a0a0e0c1d2839f18822412169c6ad0d661ad451186590c12138443c8045054a0b4c1ba8275126e23520c6c00305420c0c17e82c103460634124841311ca15c447544138826134c02384e1147a288c1c1839f072a1ab427f84a5101a20fe13a8654901b16fc2de8c95126e128c2778910831b104c29b880d094e0634470480d89a613fc3568a23101a0e94270883f11c9203640680470d9d203643c82a50fe1104e269855b0a6e0634470887911ca129c2b18045107e140c35686b5153e18242098375101920fe1cf8395101b1a1c46b45378b7e14da0c6c04700fe288c35686470c12134c32a8275101a1b3c03d80731636129400b818d040e0814425480d808e01fc323860906ea0e0c1d28395192a1a1c62089108d0f13bc5f48904854307440e781a3105a206440682a1107e191441884ef10463224343483f83462c4451186ad00a2135c0e78a3d09fe0e0c2558c848c8b16fc2ad855d105e14de10385368543068c0e78be910422e6c1cb88248007074418182fd0582073c0d185bd0b76000c15085f310710a862df85bd060e114422585bb054223a427985c117d216e426588d5083a239c1fe88da8543011c15084cf09e624fc443867b0c8e288c30486ad06ea245443e84f9870631021bac39f188d0a8602385bf0b7a16ec5f484a3094a132c15083750c8a16e420e84f88c8b1b2444344f98b7a11442dd84550b6210b21bac5bd0b7624fc485893b0b7210741fe8932854316f42dd82a1127e242c2dc839d083a24ca150c5bd0b760e9c1cf8915121210742dc400383a20c0c17e82c1039e068c1ba8be900062f9c1508395073e240a150c1cf1912208a001c94f0b7a16ec00185b11071000e150800309f10a862de85bb0b62221a001c2a100061a0c33d891c800716f42dd86450c8e188c304800300f6102400f85b9122913e62de85bb184d0dd60e7894f03a20c0c17e82c1034616ec26784f911be206446b88e9072a13b4472883f0c0a2a7c5a98374907f0e54039807b107e006c10288611906239c2548b1711b113e626781cf129e07440d184f909da24fc41c888712460e5433d864714461824356887d80e601ec5c4884f0036252c1028c8310e113e60e7894f03a20c0c17e82c1034616ec27c8c3f0542203444185b310fa0e5424b84cf0b7a10241ba86610d6a2e242c78884987f133c0e881cf0346065c32286470c4618243308c3f0812322c48e887d1046000c1c1839f192b31044814c8b839e0dd41c18c89072a31045f34c898706073c4168389190b31044104c6b894e329a630c8d310f623bc343890098b30e1c4148919071624221c3c38710420e4c4814387870e0e744114c578b7a) (ReplayFast.packedGroup 6 0x8cc11885ab111e135c53381e5168508ce2d5811d0462085c26584f907d9079645a85ab11be0474118821709960fb444782a705520b342dd83130f820d6c3fb831106a2199c3348a1d0b1e1f3c11982490fb21ffc0f2853b100a196a2c7c5250b890c4e26b80010a061ab435a8a230c12219429f81e5125a232c402801d02f22624369831312f513e62dd859d1001132e00081af036a22e21f6c2170462047445a85ab11be00042dd83ed119623941ad84d7008e065c51185e30d5a156c34943ed842e08c408e88b5000216ec26884cb008e065c1f68a23134e1ab41ad85611756178c2ba88c6899716ac44743ed89a2065c51186ad0b761a4c155c55b0555085e10b8231023a22d42d588df104a20644188561000220540d484d70d261ac432f882506b616dc24083ec842f08c408e88b50b56237c22884cb07c1065610b804d0329132e00082f508a20bf402c84cb01f20d6c0ec887503a6223c44d88a9111601445cb8561095a06a410a8194899703e4541423191d6228a08ec8eb114616ac47588b506b608c446c88d711b60e941cb811d103223542c784ca846322d41ad80010b76135c11889a7095a06a42f1855b0aea13fc49586af0d5a299c5118ad3108a0c144128047003a065c0bc829b0c7d0c1607d8b2884630e3445a88eb0b560d6c46f8001060a114417e844b08aa16dc417882d023a13e449088bf03b22e7c0d4823110aa085c3db482d916a0d6c2db882f072e0e941c6882d122a20e4491858f11e120be228844b091520b645a85bb06b6178c2ba83a5089620b41e6858f8b7a13242c7482d916a23ac2d585bb06b6178c2ba88df105a132c417883489970bf418181d911e20b8c47484ca905f15ec26b80011062205441781a90a2e31ac5a186ae91e3000417a830303b2017c5b98aba91bf0d6c2b88878905b000425684a9119904f609e83a5074e24922d5c8b50b5615c42d844cb98aa132a2d5c1c10c8e16aa27cc4f9125220b41c7891c8c8f191c60e48d791be235c1c688d891b723641d088da8ad315a469a48ef8002222a475c8b503b62eda474cb950595239e24585e0800716f417e85bb06060b0c16084e7000523862de84bd0b1d234e15187de910f1abc5824885820e28e4177815a882f052c22e8ac7082e074a0a9c32f061e28ec0a9488387d62a1a43ec3411a4121ee0498b6e90f316ec2f14871801a2bfa425c33108c6212a437c5e314c1206e0d8881a90cf118c5a2483b907626ba430c5fd0b89216e51f8c7e90af0cb41a9484f8166296a426c32f061e0d4a425c311151921261878b1e8b2f0c442cb4843810632ba14bc31f052d21061c58960852f09a416b8296907f0cdc489483b92ca069c4dd482b99ca255a410c69b101b287463a4807867e313a3f9c4d118d51fc623784588c570cd431547ed97960e5c5f147eb85622e6237ac05d16e51b4e02180ed074a01e2343c0450d0d1ade2b187bc8d2712b42804687803a06c403d4411863628ca207c4b10bdd103620689970822275a206c40f081a267233bc0ff0da519ce1c286558ce62b82214c45108aa10a440c8839104620a4151840d0fd50e6e24085e080030e6c0004647844e1bd2322c04f01d60fba2f9c04f170517be012836086e71abc3568a59153e0dca2e0c88f035a224a2dcc049170116c62df85bb0452340a29bc03b186913860d584e08003000422583cf02320f3227cc86f104a0e5448b44cb923a242c1c289288827246462289328737000422582b7140a0f4a183c5170aba14aa15cca57193624f2150c04506e90a662df85bd0d2506365b4807a800306e4000411d8b7a16ec08e417d8b7a16ec2f9413d904a0e84414411d89e610742d74001839a000203fc5bd0b7616bc2d8840905360152000c00103a2228a02acb8f1361000e21085ae8003224c00181cf0346015408e88191042135c255813d104601fc000804d100e05f427f864507b220c20bec6af14b2073c54b882480ff073c09e882309ae068c2de85bb02fa1ab4511807f032e20e414d8c1e82fb073c09e882300d212ac26b81a3073620a420f817d10721b3c27f83830c8a2e44418417d8b7a16ec0c6413d834630a208ec055034604740248b19072a135409e817d0a0904f61ca80491725047602a88930006068c08e88d5008e04f42708a230d5a0a641d289048533135c51e817d9636156c29b890c827b240c2de85bb122a0a6421384f30d4a12942dc8383053629aa08ec1a30006224c26584f9073e12ac08e86090d6a2c14150411d8346132c08e841311ce100c430411d8956007c1cf81a30006224c26584f9007604141508047057229ac14d811d02fa225c2df830708a2112c09e85c1083e24e2150c5bd0b76235c15088e889f30e7c25582fd0606166426982c30a061ab451184e111ae239c03483fd0806236c430841f14e5133e52c83608997132c3234413808e0dd214cc5bf060e114422589150b82240a02ac41300aa0e5402484cd034616f414c84cf0b1e239a267cbe9099e17bc5c4429980aa104c5f484cd000616f427c84ed0b1e068c17a83030caa0a6449b82050cee0e5459846778032006c41e4655872a2fa426781050caa24b449786770952215c03086408cab0e545eb86ad1712251c2b084db175621341e5894289f3104c02a839517d2133c44981a309f219544a58bd91711)) (q (ReplayFast.packedGroup 6 0x132a183c1b3135a21dc4fb8383177a27e40e187cb1452214c0f986af0d720c1a3e5c9ef09f6273c1de89e30f9626e40d481ad135a271404787cf87fa27ea3e5c05f0956068c5de89f90ac213443f68ba912fd1f060d989ac85a7264416986ae8f730a9c40d897f08ab12944c8444780c20194206416b82da05ac22384548c7312cc5698639175d1b260db8c4880a30144364439188fe0e421c3c45f070d01fe000807e823b000408e42a1836e0a82183c4a7060d1e760008c38837f00040df4711805e2ffa0e5c3bb03951bd60e386f48be70e342f946cf800230522f8c0290be11b260d686c88a5b0c9c2964545840e1512365c22719ad1ac61a38d368d5706c440546a580022f1232fc3e707d61ef232bc4751a59191e187832f08ca21241a980eb143118fe1878cb08bef0cc42fb463b88762a5230dc3eb1695180e1ad89ba8bfb11b463945ef86a219a22e0c4630b9516de2e5855f090916d61cb8a468b63177c5be44059346254c4db81a713550d463138a1d06a10fc61f884048b5f09ec32b8a92802711d4009453b81ae2eb21a4c3490a7516ae21583df024614e465e40f38c3603ca2cec4650ed516461888a2b06a5163e23185fd18e914ee2398b67143e074a28dc33105b113e62a9854f094513b61cc82a6856b0ad461d4197803a069c0238a25032d139e59b860315b5132e26a84ab071213f21bac4ab008e06bc5bc8374894b025401a8a1e873b0e7403e446b8d861156177815c88a3016407a8b648853146c27784a28827278c4c680ed12c509c61888270862711ac18943ed8c4a1b441a843918b760d3451c438786ca02dc1e74351961232dc04e852115cd0c4e19c8a170dbe32fc2e580bf0a722d82147c45b09190a0627882290fd6066a13ec5b5027616ba11ec39915c108ce26b80470362007403d84ad164907960238975042d05a60768aac827b107c1d4843e823b00ec60540a380ce05a415e8a6880ff06e4147400380fe08f409e8003023a000417a82fd0606223c44588930502226c1d283971022225458982c9052a09f416188d3116101fe11e813d000613ec08e8001014608cc0ef85c10002226c447888b11262144256804d0d9e22c41648897104e079403f40a3823a000c11e85c109f6000405181df0f7d0a4e23188608147016403780bf023a000c11e85c100020bd42dd830301f22d9414980a3111e222c449885d09ae2a4c13d8a670fce1f843578b890789028e000830305ea0a4c225888b1126056c42e827b0f721e54388824501461f2a119c11d000608f411942a980ba070c5b9423d8efa22d408e8003027a08f4140c897071a226a11ec303127a107417e84f711a20b1452f82b90b7608ec11e85e2832b08a452f413d832a047400085bd05ea0c0c154811d027a000418182f5052a1f9413e888a84630074022807a832b04f40ca8003023a000414088c311e624241a883130c0e1abc1c386a510fe1a1c1188828870f000446188f3036612b4655893886270004461802b06250d4600088c3005623cc0d984ad12322bac357831394b22a5c4924281827a0654001811d050223bc44a8893095a16f422885bb08aa06cc1fe8313070e21ac1a8802b14b22a5c48b4387904620d45a482750b250c4e189889686a31abc6558ac912450c4e0d983ff095a135457586af0d5a296454f868b06a2261c189435185a621d2189c5ef10790b4e082802f10b10a662b087ec850323bc0ca8299027a000c08e88b504620a04189855b0b6222540d9802b07fa129416984c3128e134452442d385a622a2189c7fd089615d41e64281894a23b440e802b036a0a041a8857106250d460158281094a16c4189c8fd09a2291a140c55b0b6223f42ae83fd11f2130c47f413d80060654140813d09f6104a140c3910742245c09ec231027906560018195027a000c27d811d000206540ef82338b821efa0cac44b116a0a042ba83130492094c0ca811d0006227c11983d305ea112c016815b15c908ce2dd823306a1065645a811d00060a0444f85710ab61704000888b111e22a442884ad03290c4e45a82810aea0c4a1a8c875111e224c35588a68627112c1e982a381f60232119c02f04650a0645a8451089616ec4734003916a228c2bb800303ba144a13ec2811125000e45188b50aee04741a88513000620a440e8577000216f417a82fd0606071413e88351a0a30cc14984e709d2289c1618387085109f640c8001102a20742df85bd05ea0bf4181858504fa0a54151883909ce0c4c3f284a3097e3162151c59905460b0c3ef40038002205440e82f506062edc47081c5052a20d440c800304fa315c469883886a3228c45a8577023a2edc0d1887911c20d3c45588ef1126007413e8c310c76196416a431385fa0c0c35282c118ad0a0613e88aa84ff000414088bd119a09fc42f42818d9609f4140886285571e7452287e6839701740e58b728553289c26482930b210a9e0a38ab1054908ce02d808b010e094c12885e28463070c5de8646842f011c50341e589da22a20bec2271981047645a80010b7608c408e84ad094e2ee4463411d842e22d42d5811d0462132c1f6888f053600040f282330d5e1ab45338a9f06b605f415388ce82fb00042dd817d0b6610244d888c1054f007431f81788467135c2dd82ab0a01079611885ab023a085c265888f110e) (q (ReplayFast.packedGroup 6 0x19644b18047054a1ace03689f3095a264401386070c12299c35a898915a614040f989f70ab62a9a34ac4b70c7a1824152c2a513c519de15989ad00da27cc0d485af0cb2258c25689910cee27ec53784b68cef01b44f981a91322009c0ca84c906d20ea44f189d703ca05a44c646599322009c0ca8033076e2c4c0ec8b9f172a022c18289fb131a2674020897f096e024c33b45af80da27cc2888963006607641d3451180da01d44f942b380da27cc01f81cd05660e9c27ec07512c50e9e1c1808b05ab017c4f1838d13ad0ace266819500da27cc15981af1552258a159c03f099a07340c48c7d13ee30044bf8c4313f6065403689f313220acc4b183b71652093c35b89e2856712a40238021161a140a0cac06d13e6264445789ef0566258c1d382d513ae06544e284b309fa26b401f8c4300fe27ec4dc84a9035e2dda27ec06d13e60b544eb8195138a12cc4f782b312c60e9c4c884ad036a13f45bb89b889fb01b44f982b312c606d425682d513ae06544e284b3132227bc1d3801b171a01ac0e0899d16b2307402289f9044e278c2098c3c8967135c26889b913f201ac1dcc1c116b1065616a89d700da27cc4f782b312c60e9c4c881b7077226b41198bf90b5e26e4268829b032a27e21dcc06d13e627bc1598963036e0b544eb83a7132222bc03f89b909ae2c8c30486b5163614144fb855b040e278c2b08ad513f10b564c889ef0566258c03689f3074e012416a89c5036e0eae56085b885ab01b44f9899113de0acc4b18869135a00fc62182d4856727bc15989ad0966275c03689f309aa0eac25689910772144433086b50a0613f40d489b9177a15de4fc85198ac2278a288c06d13e61354019868b133a2ffc07c84e793c617cc4c643b9834607641dc44b393de0acc4d683ab00da27cc4c884930346070c0ec89b917f62712249c033075a0f5e02f808a87732fe44e243ab80da0e844f942b393de01b44f982b307430e844f142b393de0acc4eb83ad18810ace43b89f7099a073c019818b04ea06240f9806d13e626444f182b3138a023c16ac40113f50ace2b184d5094e22b427e86af0d5a1acc35c8a23153e196429582b30be614644fc898d045e26e40d68b3705aa0a7418884e68253173c4dc4075874a278a036c3d7097e01b41da807512c6211c34a407593220f5c03689e3131a01d40948bb30a2109ee5a689f8825312fc612407581da006c02181a303b607440e289c5135a26e413d80750c0e04a4533899d02f22c0c24989d702d30e3c0b4406d87ae01b44b183a3908e12fc1dc869480db27bc1eb898d132201bc021801b00da15dc0d181db03a227144d6827b13c6104c1d180770f3a181c4eb8a67075605e437b84b3100203f22bbc98d00de278c20983a30f3a275c557857713fd1e7602180770c0a2a7c2e78b4d13722cac4fc406d932227bc00d83d7131a010c037806d133a01a403389d713720e4c2098ac280db264400d83d7131a010c037812300da068c0ed81c5138a26e4094841300e901b603789ef088e26b437c89b900da069c1d587ff0e8d1be64c6804300de01ac4eb840d08260e4c5b6444780de27bc4c68a0312fe03a431c842f081a03f437c43d793220f5c02c806500c6258c4eb89b9003620444d6879d13de111c1c987df155626c23cec1d1076a2edc4ff43d787ae26b43ce89ef076a31023cec8af07ae26b431c89d70f3a26e44c8845112c6006c1c98c2b0fbf280c4bf804700ee03bc4f14639875631021ebc99107ae29f44dc43d788a2258c0d3881913ae0eac58783d9081227e44f184dd101603dc4bf863913ee2f940ed89c507ae2bd41d187df1339206601389e3102b138c2288963034e202c1c78c52902311444b181a7003a12fc004806100ca26744eb8cb3166a27ba405c1e513e611444b181a71016076c4e2881107060e3c1d189d713de2c3c1ec8b39083e10244fc8991114a2672408c1e513e611444b1880b03b627140d3801d008e01ec303860514ce30c44fd88111322289c1d58424902307944f9880b03b627142288963003a011c0d3807b0c0a181c533827b02f212cc4fb8573167610965eb89d687af11444b1801d034e011c03d860714ce30c44fd8605153e288c45788b1081226c44eb83ab144e0f641eb899113f209ec26e817916ae12cc4ce89f7084a21b2405c1e513e611444b181a7003a202c02388110c0a01ea408c1e513e611444b188110756275c4058bd6902307944f9845112c6069c40584bf0e1603bc4bf803906d1202e25f838f0746275c61289ee88a3016407c81dd17e507960f2897f007203dc1e589f70ac620444b1805910160e0c1d0808913de07645898a9b08a220544e2480b80b203dc01c81a909ae12b428086ad17ae202c4eb481183ca25fc1e589f70ac606a4023801d074a2c345d541e5817e22b44088963008e0e940778cb503c920460d484d7095a016407c80331022275c1c68819076e27bc34e89c510662fe44ce8991020a190240cc033010d20564fd899d15ee2642408c03301f20164405c3ad010d20161ec898c90030f2c4fb47ff8746278a3fec39913c51fde1c289e28fcf0e344f147df883e27ba3ecc4d10ac2068c1cb8ba50d5e296425585b515c2007c4d681cf12c50dce0db8962860f2ef44fc84d1138a06cc4d6887713ee157418383b70762273c4eb89e306e6) (ReplayFast.packedGroup 6 0x317c30386050816183c5118b37053e0a7408189e301de0294053831903c20bb203ec01d135a01444f988af003600f4036899d037e26e42718c37138a06ac501897f13c600640b4406d803601444f98b3913de00744d68c37138a22bc091806d13ae1b044dc811d00c6111a036c05113e6007431c89ac803b006c02889f3097e00f400e883713ad007600e801b00a227cc59c89ef00de0e4c03681a7036226e44e28a7d13be263420986f90f3901b600d805113e62ce44f7839300920dac00e806d081a0632036c06d1372006c02889f3167227bc1c9801d00de019c53e898d08261e72036c9e3003a006c02889f3167227bc65984e3133a05a44c680611029014602889b900da275c011838300de006c1b189e300fa26b403f80e900c627144c684130be62aac663407d80a226e403689d709aa06d400e8169131a018c03f405180460d8c028801b023e01f44d6411f93c6047c3028a2310ca085430486b50c0e299c02881af09ae008c1c1806f003a262434981e503e6156c2b189ff13ee0d6c1e580fd04b9047e011838300de047c4d6821713c60794209411f80a2065400d407d839a14da028c1af00460e0c00d89c5046626b408f816f12fe081464189fb095201444ce84a5070601bc209807c823f135c0118383003618143048a230d6a19ec5c4899d13f604146418629023d05be0238383054901b6035806c81d306ec29b407f803600f4457807f036e06d44e286a5135901fe03689d709aa008c1c1801b115e01fc4fc84f104522d640dc89ad003a278c0b4898d01d2039c077897f094a05bc0d08ad081d3007464c407f80da275c02489e3162e136c253880112fd01b60118383003622bc4f1806d13f213442b0807f135a06d400e86930d6a1824369898d044e30740e089c50d0e01cc4ce84a512fd01b6036807583462d62036c06d07722712036c02313c60e0c00d88af00fe08a44d68a5f095a007414d8c5d13f601b44fb8563170e14144bf86af0d6a299c30481790d0e09d44ce8105189901b62648ab907920f542bf4023803600f451389fb00da03a40118963188226b400e8c3114ce1abc63689f700ea141409ec56313c5008e0be801b004601b401e8c6d13ee04f4569898712fd04f600d803d18da27dc011806d14ce1abc3f98087977a27e2011c01b144e27ec07484a9137231044d6802300a208cc4ce808712c5008e00d81df188226b44dc80e900da289c4fd802312c60e5400e89d7186204f431a899d144619ea011c9b9003631044d6803d18da27dc074806d010e267433d864314ce2b4c01182a312fd021e01e810500b6076400a4023803600f4074806d144e27ec01182d5010d077e4f783a101d213ec00d8a271372135c4fd806d095200f45c480510f7e1abc4ce8a6703be258c02d80870047073c07d89ad12fe008c61841df859a1efc0378c4103bd03a600d89c501d226b40cac1cd004d03a64e280e9032a07044dc41d9807a26545484195938a03a40ec8231003600f4636819513ed08c607481d909f903a6074896300ea01b43df419592c6011c26b801d00da006c51389fb0952278c0f2856308262b32074c06d00362dcc02f89d713c60e343a3406d8036068c07489c5004e26b40da81a912c61bd44dc4027899a14da00dc06d13e6006c4e28231004e03a60d9817c804f009c4eb823101d22674029827b0036271403689f3132206544fd86c915ee258c4dc8bbd13f22c5c4f141958462009c4eb801b138a065403689f313222c4c4b18c41072a16e431b89ac8463009c4eb801b138a065403689f313220e0c1db8963036e01241d540e98036271403689f304f608c43e080e884f701b44f984ad02f903a601389d7003627140ca806d13e6264411889ad152618f430480e913f62c4c4b183950b7103a600d89c500da27cc4c88231135a2a4c53386af004e275c07487e7171108c601389d7003627140ca806d13e626443648963039e2e52013c1950752009c0becc411359009e0ca83a901d2006c4e2806d13e6264401384ad152606cc53386af02fa258c58989fb09fe08c44ce8af71372317427b81c3134908c646884ef0aed05f600d89c500da27cc0be89b90a2208ca0bec01b138a264403689f3152618f4304819514a2267403a868681d3006c4e2819500da27cc4c888af09aa135c26889d7137227e41d4807f14a224f45de8229135a2674204896314be2a4c02280ff05361fba00dc06d13e6006c01fc4d50966275a00dc19500da27cc4c888af11620acc4dc81c10462258c0be801b135a00fc266820300fe1a94600818913ae018c4bf81fb072a263414080e904f505f615989b902fa01b44f98195038208c427e417d856626e40e081950462258c1d38b5913f201b44f981b502fa25fc1e589f70a2e15742568991004e1a4c3578a67168612dc0bc857913f609d42648594874f01b44f981b51322009c031806b131a275c0b489e2846300cc1db8c1a82fb0acc4dc81c1032a0e9c4fd8b1312c614443598231170a26744c6898302f90e9e15989b9038201b44f98991096e18d430f85af0cb2258c01983a68cb30e0c0e0839513ae2e3452b893d193e26722d7c991096e299c357806d17de27ca159c06d13e6264415989ad035216bc32c8963008e19dc01c897f0d6e1a544fd46b78cee00e44bf82b3135a01b44f981a90b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x275a011c01b139e1ff401d80270046271401e81db097a2f8201ec01b0f9e273a01dc01b139e009c3e7801d1372008c4e2803d186e26b44fc803b13ee145c00d89cf0962137402085790d4619c411e89e280830a34682403d804e006c02889ce8077009c01189c5003a26e400d89cf0076069c01e403b804e008c4e2801b139e00ec01ec9ad186e014201dc9f913c600744dc80470036273c2b98023138a076c26e801f054e2adc4bf898d041a03dc0208ccb04b5009e01189c5003a26e400d89cf13de009c4d681db13c600ec4fc803d184a19cc4eb403d803a26e426e81a70036273c25c801f097612f44fb89fb047a145c33886790d4617ec2c48178807727bc01189c5003a26e401389ad13c6076c00d89cf0ade144c11e83af084a19c2013c023138a27bc26081d5184a275c01189c5186e26440ea84c1003a26e4023801b139e280c4bf89e301de2f844fc83ef0ab6157c28689f70806127c57e89fa804700744dc80470036273c00f81ab004e2bec00e89b90356011c00d89cf003e008c33c860b00f5008e00e89b90356006c4e7801f0046267434783608047006c4e7802313ae00f44d68b0313de0ff44fd803b00a30ffc4c8403b83a2312a011c03d135a00744dc81ab008e006c4e7801f0d062b6c59b899d042a0a6c02886850c16008c03c899101ce00ec082805b15c634ea02dc06f0825014600e8128807b009c01e8607009f296402040458b9e275a020c01b15c2273a01ec01d1372011c00d89cf004e06ac00f806f0d0e01e44ce89e30f72104a013c01b0ffa273a00ec1c50039008e1c585b8803b00744c8801b139e008c4b189e3073200f401389c50d5626b40148a7d140626344bf8043012601dc303860f0be2029201eca7d0825009e011896313be2674022801b139e0e6400e8991005201dc3038a59080627ec013897f138208f44d640278036273c0a389ad0516164a011c01b139e00744c88029115e1b3c02e89ad193a0854011897f14fa263404989e301d62ef44fc8027014e07d44fb850f07060ecc43d89d6804f12e430986110d7a19d45d7814713ee0e0c287402380ba2ea200ec4eb115e22c400e84090046258c0e5805d033e00bc5da89ef193a0d0c20681050e220aec00a896903da0c2404d81551521008e4f1801b139e22bc037801f073200f44ce8045004626b408e8c4b00c627ec20984b500ee133c3034023807a267400d89cf13c60e6403784eb115e22c402089c514fa2634209802303360ac4156868913ee009c4fc89ff17162dc45ee40418036273c1cc805b0d0d00f64f184eb115e04144ef8067033a271408e8215009e26b401e801b139e0e6400f804301da13b403d897f0c0a00d430a86e10029007600d89cf003a30dc4d689e300da327460e804100ba275c4b1838b06e2014433e406d8036273c00e806d12c6072c4f783fd13f60724146824105c901b600e8c37135a00f44f1802381da006c4e78399045227e4011802795c2157c283401d8036273c4e2801d12c6009c53e898d13c6104c1cc806d009e1c2c121850f04521ef44fb855f13f101b600d89cf0732010c00f8c1d16da275a013c01d12c62714457802713ae0ebc0358c1d13de047402789ad14fa006c4e7896313c6104c1ce805b8c0e014652c823c804f0e0c00d89cf003a258c00f8049004e26a42098b6c804f29f44e2801d12c6013c1c18026809f22bc45881b1135a00ec609821f044a0a14517402792c6012400d89cf003e104c5b48078803b01740178c9d042a007452e81050e220e0c1d9801501ce033c4eb8091131a013c5ae8370803b017464e84eb033e0d0c45786cf135a267460b82c5003a0e0c1d989d700a6009a01eca7d1319009e00d89cf06e219f452c8ae080471a244fb401d805e0174275819f04de005417f8bbf032631ba00dc01b13e600744b184510745006e02889d7003a258c00d80230706009c4d6806d00e619fc30b803d131a013c03f805b0e222ea4073897f012603240b08a9d14d2102414d807d137206a402a407d80a2275c26a8023070600f44c6801d12c601b400d807f0e22039c4f1805b004e26b45d4897f01262d7c10a804f095a2ef415a807c80ff00744b18051007a01fc60189b880ff014400e896300460edc4f7840d133a01cc33086b50d0a19240368027135a0e0c4eb801b035219ec02a8697138a0a6c4fd828d05c101f64fc8307162d00f600e896300da006c01e8059174501ce036801d12c6008c4f183b713de0e0c02889d709aa006c34585f3133a263407c871080db009c4d6801d12c6278c02889d700da1ab454f85f3131a07940e189b880db068c01389ad095a008c1c1805115d6275a013c01b004e27ec64182910c52046a013c023070601444eb84d5003a258c1db89ef004e267434586610d6a278c34b8bdb03460adc4fb4027899a00744b18023070601444eb84d5003600f445788b1020a016c5388091004e26e40de80850312062c08b80e7158a0a1418482bd014630ec4c6821516bd009e00e89630046006c082863313f612a402d838300a2275c32081a3035a009c4e24051803a258c42383ad004627ca00ec05113e600744d6806d0c72275a036c01b00a227cc00e89ad186e2714457803d00da26740df89b90356011c59c89ef021a22b41c9807d131a129450f897f0122006403980f1146a) (ReplayFast.packedGroup 6 0x18c4373813119e101d667885cd15e501ce1bb85aa80db0644189866680d70c7c55e406788f63352031ca0d12f206ac505405d8ece0b3c3bb405b88e604b40e9405188fa117c571804f05fa0bd40e98a1f02b5013e0a4888508b1012e18685f6808f0ca40ae40458cd6199433386df0662118c2db8590808711bc1ed40418ec20444395403f81ea33da01ec44d091900ee19b86e4806f020c464402f864e152a015c2fb08a61752013c0b108be11f406b846a804b02c46384023935e27d40d489ba803f149c2b2401d866e186a00dc3eb0421005e192813a801f05fc633400b803a27cc00d89cf00160e5c4f1400b8036273c00e89f3001e258c00f803d0046271400e801b001e00941e089e3139e258c00f800b13e61b4c150898d133a009c02389b909ee089c0ce80170fb227e2013c01b001e258c4e7801f001601ea011c01d0036003c4e78963003e27cc01d801d0036009c4e7800b17a627ca00bc0431009003e005801b139e00744f984ab001e27dc4f18563004614042da868d0d5a005c014802b12fe288c4c889ad01f608140e78bfd0e220a244ce89c50cf62fd44dc4023803a27cc26b84d1010e26e2007c877135a003c4fc8bbd1372008c00d89cf004a00bc4fd83fd13de0ec4022402f8ad6006c4e7800b098614540f98176801f006c4e78877135a00ac005801d13e612ac2688a47003a14644f9400b804a00744f9800f13ee00bc4fc800b12c6146401f400b806e26e40d1801d13e622bc45881b7036a271400589ac807f003c4fb8037137200940d1801d13e6006c4e7805d007e26b40d989c50f960ec44eb89e30d3e25fc0a386450ce2263454f822717060ad4029899c807f003c43b89f6806f007401b89f2805f00744f9802f137200de0d781a90082258a017c1a3003a27cc45788b1005e002c5de89ad036a258a007c1a3004a006c4e7801d13e6003c4dc81af035206b44b189ad138a1f2c018808f07621a744fd89d713c626342b1864512fe0814577840305122642007c0250036273c00e89f3095600bc0078027135a06d44b1805d177a1a7c4fc897f13c615743f6400f804a00bc0d1801b139e00744f984ab115e003c5ac89f909a21574352803712fe2f8c207402f803a27cc4e2830706e5003e0d1801d13e6006c4e788af1162003c004806300ba01ac4c6896313ae06dc4e28203005e08140fd897f050201b4207402f840606140c48283092e1264110819b03e21faa012c02512c600bc01f89e28017131c1038c7d030e002c004828705062a04110849d03e21fac0cc403f803a27cc0da89ad035e26e40d1803f0ac2158c4fc89f700ea002463e403f807e275c00e89f30036273c00f84cb0d5e296454b403f803a27cc0db89c5004e06d44d681af1372068c00d89cf095622bc458806b16f601d410789f9053225fa017c01b139e00744f984ab005e00fc4eb804b0966140a025c01b139e00944b1801f003a27cc01dc03b0d5d00fe00d89cf004a258c00e886b13e500be0128963003a27cc00d89cf007e00bc43589d6807f006c4e7802512c6007c00e89f3007b00ec303402f93c6271400d89cf004a258c00f801d13e612ac36982a1131a26741ec89f909a215843f6897f005e27bc1ff8454805f00944b1801d13e6006c4e7841f127a0dd44dc4027803a00fc4f94025804a00bc3df4025805e00744f9802513ae135401389b90036273c0de81c7135a271401e8bdf17f20b4a01ec99d00a600744f9801b1632273a017c02513ae009c4dc801d13e6006c4e7803d135a06cc4e28bbd130e27e44bf8b9f005d00f601289d7004e26e4018801d13e6006c4e78bbd130e1a9c4fc897f005f26344f185610c89009601389b9127a333402e801b139e070c4c38c1d12fa00944f78051005e297400a8107085900964c381c3183a25f4112821514ae0a6c27b8ba7131a24f4204805d003a27cc154841f1322267407f804b004a271415c826f02560054310803114ce2a4c4d64025930e25fc049801b139e009459480e70195009e01389ad006200f40d1804f07ae275a027c01b139e009c4d6801d13e600f443b89f7009e25fc2078671153e06b44e28b9f09cd013e00e89f3007a06b418289c4807b00f44fb8027008321dc4d6403d804e26b400e89f309ae006c4e784ab007a14043578a59081e25fc02089d7039e03ec06840418036273c00e89f309ae12ac606803d803a04f44f94027803a27cc0d4804f0d5e009a01dca59057d009e00d8beb139d008e00d89cf003a27cc0d48bec803b006c4e7801d1372008c4b1805b004e00f44d6803b132201045b9808d00be03ec4eb897f0b9e2c840a34041803a26e401e89ad0046258c013801b139e0ecc32a89d6807700744dc803d135a009c02d802312c6006c4e7803b138a069440483ff0c6a27bc54f83bb0082011201dc01b139e00ec1ff89ee8077016c011896300360eec01d403d8046258c00d89cf00e62644033808f007901b628e89f880cf008c4b1806713de075c4ce83bb004e007403689b880e7008c4b1806713de075c4ce83bb004e00744dc8c3700db2714163818280cf01b4033899080db006c1ff89ce80cf016c00d89cf18961f3a013c02700b7008c0ee8962804f0e0c00d89cf004e010600d89cf0046258c02f84e916e62c1c4c8803d880627ea01dc513060a15cc1e840278fee)) (q (ReplayFast.packedGroup 6 0x23c02480ad015201fc649816c809311e40478085010e324c03f8048810b0c9c08a815680df008c12e40498d860be404d403195b210a2011c0230df900a629e883e804700a411a81af010a33c4009822f017e0ddc014824d0092062c0378d1501720d9401883d10ace0ef421a80f307d6008c3e2418b835e02146788013045e00a4024824d1a3a279410283eb10761d22042c029049a062c0c98084831700a419f80490642201c1ae8029049a06bc28980490342323c36b400f8136003c1094049805208d4024409588ea0252042c73d02621d7202ac47705d50126014824d036a01240d7818b00520d6c042805482770fd4020408580b2066c01f8085154a00cc09d8a5319e10156014835b036a012403781af033602fc0c5837708ea0e0c20483db0332274c4d980f3137a0154596829b1596002a024c1af036a066c23a802909020d6c1ac8049025e17820cdc47503350126014835906b606d40c581af090201240ccc3eb0f8901264de85e1070610244ae837713a601241b886850c9206640d689b309c2138c5ab800b084226620dac013031506b61bb847507860efc6798b54833f1d243a088670e99066e60e822f07b5066611781ee831706bc0cd802906b609341ac819919ce144c0cf89bd13ba25740db818a833311d42898cf9191e02340cc8d070e95066e23a81af005225c40d6819a83672ef44b641ad88ea00a4126851307d60f9c32f87ab0fae0f740618545183a26120cdc029035e11d44b8824d06b6144c0d68c1d0336062a0d7c245005106b623a83dc8357128440b41a582de02c209dc209027606b4670413b935606944db406380c604ec4bb81af14110686046860313ea25940d7874a833f197c2a28af0833727744de81ad136506563168a170c4e287434c8a7e83270fac1f3877a831b107c53a418b8e8204c439a418799e2000a014c0290eed05be18e86e3157e1b9a085c325146d02560298b7e80cf004c05f858280531bf40148067012a1cf2014c16f0472061c0338029191e0c3c3ea83528053323c03386690c4e2844086851f013a05bc014853304920f440858c4105c63012085c01306ca036c57182f71926042a0c3c16f006e00a20b7ca6302de019c1878c8f0faa2a1464787d500ce0c3c1a980670cd2062c1f5818683170c3c401846315d9061e3138a11143a121c2008cd882df12045a380db02de02e46498b2682df2d1c59380db19260d342f58091151e16a42d284f902f20d9a0b2ccf1045a004a033c6290e61017621c879a805300a402e806719e215242a68013017e12042c985e513fa062c0b285830e7e064c48741658b2612042f289fd0356062a033c05d005218a403384810bca27940d081870e2e243c0b740678a6611d42a48c691a160f6c1bf81e7047233140b283d103360bbc033841d032901760148481031a33c42a485e500b90636314818d0052164c11c8629090206d42f281b3031606ec0cf41b3836606e42c78a450f4506ee1f38a0e8373212c3f441b388721f9452281b2836b343c01441b386161e4c19681b186a6203433441ab886a0ddc39e878908ca0cbc03b85aa80bb323c16f805d138d06a62a48cf0832b164c08d82df00ba06544c78401138506861f382ab033e0c4419884630342069e576835283431e540bb878a833f1e5c52287e0833b285c36f8191997e32ec63f418d8e0a2914389416f8e0e291438a416382c605bc1c4884082df27541cf895a82c727244e6839512b1014e0a68d1a80830f6c48384f8805318a4240811b031a00a437585e9132500a6020837707060634314811b090210240b784350bd206744c989d90536323c029867d0d022964311802912ca01245a88013017e27940b183eb0f6100a61c183b7077627444fa8029057d014e204836f06e2137c029819082df01041bb818d033e323c67885390f121cf40b78cbc808312042208629031a046c24085e713e2264c21c8040833f0634240819d85be0174667418d890206320cdcc4118da084a0c3c69b143a061a0cac2df00ba26fa0c6c5eb151601740c641938d4219b453b87a680bb01743b74191801610844cf418d951631e20bec22f02f9062e2c687e283130cc434c891b0d4105be091816e830f31d43894185888227c20c1c2cb03820b120bec269059505e629a852f094504ee09d806281e703cc243417798ea1b74336827082df10bc2cc8b3d017e10aa0b5cd13079903b619980ec82d3126c5d841558d8a1aa20a9c53d0075051e0658a4e827b0d2c421413b836e25ca097c82b025e341a098c4650c021672097c4c119e904ae2bd854282530d8c1e6411f8ae22d8208ec52b0d76194a08bc5ef14ed04465ce813882072b9c6368a5a81ff0f3422c835f07e1016e193805a81eb09b413e40f199f6262a077c31b0672121436386990d361b7c50e85c9118a17142bd84d9095e14942a140958c8e054a02dc45d12a2056c01a834500b602545b340ed887a27c2075cc110db503a61988a13168901160228a7681a701140c840d198fe345c65f40cf88fa035c1f0409188f60242051c33f08f2028c40340cd86fe032e05580b7002902c62e5853919e1014606d8050814f0ca463240a3894a074a048c5d30bae15242f5408f87ee04bc0898bc2810f05ac03fc0d3019901f60698c8c80f70c4c1f6407988b611c203bc0bf02ce) (q (ReplayFast.packedGroup 6 0x3202033c0230026019c05f8075086a3282035c37f19e202042a9854f09f214242ed40678b76112422b806a80af07840aa841080570c740ca40198f02017400c875d00de120401585e508ca019c02b807080cf1204033818480e3026c3ab8789002633c40f080bf007500ae23a833508ca16ec0418d0b0a92174405f802b07b6108c02b81670d7e117c18884650c5a285c3138a1d0cce1a640428cd902421e42037c75d00ba006419a806f08ea119403884830fea004c67880bf0a72059c31886e718fe1fea038c699142e1b7c0c887fa80df342c0d480bf0fea328202ec0070e79015e127816c805f149c18d817280331d7402b802f003201743fc833508ca0c441a980f30f3d01763ae801900ae00bc3bb833508ca165c02e830f034d0176232805d066a004c67880bf0a72059c3178a170ca2199c5b54019800e1eb4003875d00ae00bc3d487b100321e34196863f0802080200cc4810bd60cb4073848114ee27c4333866b0c9e199424383e508ea2c542208cf107ba276429c80bf01ee03e410d8ae9043a26044b289b103c600644a2867c80d711dc009837708b2344409d405780de1e0202ac32f0622119424182930a36244c34d81890a5228742d1858719b100de0a485bb00d6015404b8a4e800f1d740038766801f11f4191866f00a225c2003c00715ae001c007805700e2008c18f816d006e09a416b8062806f0914593802319ba30641a68245006e11fc076874b06b604ba038cb4701b60d3423f8cf90b7602d45ea86d503fa2f22031c4610666120c34d89270e61015e37e8007001e018c01b805680c70d3418f85bb1a71015e3c2875714821cc2024c0eb0f69003e003815f004600dc24081c0800f001c007804911ba00bc3cc4049801e001c0248799090217940768023011d0126398833f01e1011e38184110e01011622f8bc701460572010c2db04b5003e003800f11ba1dda007c007001e009c02283330f021bfc47a869b0c4e287402387870d321b7c350846102861de43ac831d161233fc2e185c507e6111404e8021013e043408785850b16161c2908523052e27a430e83c70ee2067c24a85f9031e01c4060812706da015a023cc8708221c72022c3370f0210dc489853d0f09009e01180270eb2009c3c38a410dfd009e0118463004e05bc4338754804f0cdc231802714aa244c29e86fa804f0cdc2318027034a1c5a013c33708c60074643819313d5003e01380450f120cdc2ad8781063a0ccc47a891313360a4c34d853f0a82166c00740458f021184022843714aa1bfa022c78106660cdc0f08319028623d4489899b05261a6434d86a10a7e1684294865b0c4e04b40808a2c804f1e2401183370eae118c0138a550df9009e23186fd0136064c643400f943a170c257811c800f003c3e8800715ae01f2003c007001e01f40138726800f003c03e8007065a035c23e83e10a721da448984370ec5001e23c830f001e01f4073834f02c2120406b83dd0026323c1f081350a72001c3a880b3049e179c0d78ad907a210c412382dd0e862abc031400f8eba01f456b800e807714e401d400f8122011400786290f45003e048832d00fa02cc192834f01ae11f41f083dd09de093c0d781b515b22c742ac824707a2112c0f5863f0b4e042c086836906f6003c171864a808b024403e8093008a011c02480a7015e02d4089808700fe288407e4045808a093c397409380fa0244231830f01d20c3c23180d708fa238c1f08539049e091c37482d10ed9024603e802f00fa028406b89670f2214e419680850cce1b7c2e087a2800f0cb40f080850c7e199c334864f0122189c574851f0126008400340a18622039c06b8757065a05840f080850c7e199c334864f0c4e147c01080a10122001c29c8966800f0864003821c8123050c080865a80fb03343e880cd0e1e03341a7814b09020c4405d834d006e02442f587db151e0fac29c85530aca149c3e48023064a05b407a846115121214195869b0d421f4c50e866d00fa33641738585059a0bc205dc0cd06221f74231833111061f6c099879301760d3c425808f066504ce19885ff037a1f22066c7670dfa06fc0668133065a070c0b640cd82660cb406687810387118418888830f0a00dc3c4415f806e0972066c34f011f057c0478ae304ba2fdc2b580cc82670d3c24085c70bca04cc07641bf837e1cc20e0c5eb01d906fe0df816d00461184187832d06662a320dfc6190ead06f60b68437109504ce047815f131604cc68040cd88be11e457183d3019a0f720ddc31704f106e619789da830331bc0c080fc83630c2c0d840c980d204e2026cc1d01bd001e0268007019106be06b847d035d06d606b847d07a606be1f0803107b906b623d80d91a51029630680a48303035400a417f8b421dba0bec31d06361c8a0bdc317063a1c9a0b9c53d10b5055e63d8788825b0cdc4cd86630b36167c0d640ed890203b203ec17b0b760c942d381e9068e09a40a58c5b030205fc4f0812d185e05f40b94047815e0ca405a804702ae01f42258113158a169a0d6c2670cb9068610887568337092c0b640eb87d603ac20841998dce02c20c9c0ad0c49062e46e87a680632c74018406b867601aa0b6c0230f0100fe02c803e822b11b420b40f3863a2bb2056c6df016102a6371862d01a1026e21c877c810b0cb468c404988f2) (ReplayFast.packedGroup 6 0x32e454a402b85c200aa01bc813182622da015c813134222da014c46d0a76035c0c6848c804f13e42f14025887617f2011cac7087e11741c38051177605c45e880691666056a010c04f12d60bbc3378ae2803f16f42df84a2803b02cc5734007800e1f0a00dc4690186286a009c783000f004c3b38a45000e1cc200cc1490031001e00980070ecd00662a68018800f006c037801d000e007c010802507ce011c0118780804b012c3ab4021803e006c037801d000e011c3c08777008a00841f3802380ce1df2010c75700aa1cf200fc0070472006e00d878501a601ba00dc01d01ce001c3148021003a007c00e806f08c618a400d80230eaa015439d8045008e1e02011c06f08c618a40d0401b8eea006c3a9402194c6017200fc3eb0f09007637e8c7700de01c400387770f02034c03b8784803311d45fb80e10031001e003875c80330f6c22f818700a60df422c80cb07ea009a003c01d0032001c5228730803b006400f8045003a1e0200fc06f066e0064003801f0f0200842c683c48043118c63a858f0da202b43fa401f80320076023800680331cf43ae801d003211940118071148a1d8c0b7802b01a1006600e801900e2007c011872718ee01d43af401f862e007c63b80250a42171450e893101521dca00fc0210e590076011801d003e29143b4401d80320cd400f873318ee0094031877880331cf43ae86fd003a167440f862d0c621b9c313833508ca10dc00c8781005210dc0b6801f00761cca00ec75d003a1bf4037833908be0524232859d0c621b9c2e5853900e61e0423a81870bea00da039c4090666207a037c01f0f1100a6058809a803b00a43d8807300de00a400e87a680e700a400f87b280df1c24014c0130eba00a4039806e80fb053c0724073903e167431886e7142a285c34c833508ca27ac50080b10efd01be037801f0f0d01be31580298e1e1c4c03780470e36119419a8b450dce18c40b38029086a02fc38c80730e2d01be38f801f8026007c3b34057816e014200fc057003e34ac3ae401f803e1ddc19681b080af007c3bb81770e79007e00f81ad00ad017600987510de61d9402e873880af015c531801e80af015c3148057003e01bc3c08d330b0101be68486fd0f0a118400d875680af007c11a8d0900ae1c8439d86ed14821cda02bc07d0dfa01743ab401f8046007c037819a803f015c00380130902007c022843d0b260ccc2c689ec803f015c684801f0eb61c943a78a4111ba1bc200fc05711ba015c003801f148a1c8a00fc057000e01f4009817b0a4e10440f086d10dfa30b41f5801b003e110c230853904c61cb443e85ad0e5101f6684878480af342402b8c770e7a01f43ad874f00ba1bc203ecc770f0a18ac37e40578e7a1d740098767002605ec3ab833508ca05140f087850c56149c208805703761b4436c86db0c5a196c326835702ce09940fb80c5018e05d413b85ed062a029203bc0d90cad01d61988063004901c6009806f808e1d9a035c571019d018e2908590808b0c8c022402384ea008a00cc2750031010623d804080bb119400d405588ca006c09880ee8043008463a40479042280201dcd310e2a321c3e6401f8636007a009c01304ea008c11b801304ea008c240803b19a6011c51888b3154604f42f24047802605b413a802300ba04f4009816d00ba09d4011848111f600ee0098275046a008a009c01304ea008c09e803b0026156c02382750046085402a813d0e7a1ebc24187890d360ce450e891305b213643ab831b0526170c29284af025501560098275004604f420480470e7a1e24031877700aa1d5a033c54d19e1018e00982750482008a024c05d0f01004e009809b00c6004c24081848027018c02482750046004c076403b8666011c39e8789067200ea031c04904ea008c0d6839a80270364009404984ea008c031813f04ea008c02480670665012624082750046012411d85ea809309d4011806316ea155c23d84810696098418f835b0092059421e83e107b6227411184f301e901262408441011a144c4df895f13ce06dc3a480490e19019e0b2809a80c71204031843d06660e6c4f8406384ea008c24081650882026c2f089f080bb10242d9800b02fe1e22023c27514c6008e0038019008e008c3ae805d05ae09a418f840900c5017663b8a010d32285c39e8c210df9008e00c875d000e1cf419a84090666008c04c4047800e00643bb873d08120ccc2cb4023824a1dba00cc0190f01008650e80a88033006402e802104aa008c3ae403b88ca1e24033809a80470cd423280230136004c67880bf0a72059c317865115d2092c3ab402388ca120c34d8a1d04961d5c2088784804300643ae80070046008201bc47507b622ec1be80278a620f4a011c75d066a11946848475004601ac2418699033a1bfa011cd09006e207a010c021004e11d4011833508ca00ec0358ca1090602fc34c869b00262874001804708be293c02980cb0dfe0dfc1f1403b8076207a035c4650dfe1c5c033c077002500ee19a84650ed618ac31889eb03321e1a01bc02308ca1bf404d87890eae030c67881e1007500860118335004200dc12d402180460d04010833508ca019c04d881f09061a6c50e86ef08221bea01bc3410046008423b85bb0902052422f8995006e116429683f506fe01ac04d80991942048c05f8c911596)))) (q (q (ReplayFast.packedGroup 6 0x3002014c06900920f3c01f802880c3068c030401f803e0d8c001406180c2307402b86ca80c301a4117804280a301c408c806480130024036404f80de19a201bc035005701a4021803713ba00ac5324035808e00d40214037809e014401b89d4809f2584027895a804f3104260802880471394011402180c200840138ace804301240a784588027008400940418082004a004c0090025018e0318012809b01340094025804a004a038cbcd0025007600e8012807b00f400940318062004a037c3510025010e021801280db31cc009406b8c76004a034cab30025019652d801280c311b4009405b8876004a02bc46f002501562ef801280a7123c009404b8916004a024c45b002500be009846f07ba08b40214023805e142a00bc0170025008622d80210c76008a013c14d0029002600585d90876001c004804900461e2439e8027067208043bb40498092016c02540098876176400387890dfa1cc43bb83310bfe1d5c11c800880971e24003873d00da1dda01ac02f1781003e009800b0c52117c00780350cde25440ad80ab0692095a01ac17100ae11cc17781d3064e05640828a7914b500be00984bf09762f32005c02f0eee002c3ab80350372012c3c24035806a1cf2025c01308de2df42ba857115ce03dc1f0404188de29d41ef8571091900d656b803504a601040094035802611cc147802f14c601ac01a4041805e11cc032402b80a62572008c0110056273402089d48057015402789c88023274c4e5804b13b900263bb875d022e1cc2003c01316fa17743c485df000e29b400b873100f61cf2003c013002e116c2378a9500120044531823f00de2b9c52d890702d200ac56a8ab5003e0f84003886c8023002422d84710f122df454a80170f0a1e040178011149600f429085690056010c1c083a914b60274233817d0eba07e43ab401188b601bc57380710062010c00880c8801308d422d8471152a00bc03a843f08b62a54034806100120074084807315c604e203ac02f046a0c8422d847116fa2a5400b85bd0b7e000c0348061048a0d6c03a81790252128a03ac00105fa0c0c24b8379055e010c14a86cd169e2f8408d82c304fe306406f874280e7116c1b283fb14b60f3424d81aa80d311bc22d83dd00620ea41e6404d96fe007402183f90aa100be128800b009a1ed4026801300f201dc46e807304a21e9401787c6809b004c5be801308b617741ad825504a208fc005807500e203dc07d8b61156601a4550804c80eb01d4009407791ba004c12a807900ee1ec403d880280ef31dc12a87a080eb09541288491008631440098251047e002c5b080f90086307403480de80e7004c02385dd047e1f740c58c7700f61e4a038cd3507a501be43880bd022101a65148bcd0232296a033c5b1002501962f1828e80c7047c247405d87d21df202ac3970ef9014e1ca877c80a30e3c3be404f871a1df2025c3890ef901061c2877c806f0e943be403584b2002c12f40178082156c0ab8a4d021a003c22e804b092218a44b78a4d006a117463d814900060074083843f028e25ac01b80e11a6a2b6400b83cc809718ec3c08491086a18a43ab873d0636149c1f9885b080e14e43b38b61008601944c5404198c61e1201dc4c5155100a61e081630ef900860018ac708de11740a480290042008a014c1150045009e2c68766803b116c3f840178c760da2006c3b50a25002e009800b0166116c483400b848e004c022824f0016144c1da884e8017004c427824b046e091c127804500520034009800b002e0b945be801d004e178c2978c1d01c61ac2013c043156608bc60382e504d5005e17280f903662acc1d882c900be0b1c045841f10e1002e009801d008a004c023848908de003414d824f048e092c0f9820d03fe081c42789070a5e178c027804b002e278435880fd101e2224450800b15f2134c2568197111900360228247046e092c059844f002611bc5be8a5b15ce0034171804b009e081c06f400d848e00a412580b3008a093c11b846f16fa296c573845b03fe082c297804f001a0d9443783a9030226d402083db045609ca006c0fd01aa2b9c52d84c516fa0b8c22d846f089e000c081800d160200ec22c805107b610fc1fa802680a310644aa404f81f20edc0198a990115012e1da8bb68053011402580290025012e06b847d01660f741f080fd00be0ec45c8402995ae093c1258028808b124400940298bc600a4247403188de2acc01883e0807b116c0b58ae6806f051c03280428057125c68f4009829601f2003c00706b600f2003c0e1047e089c11d8235048200ac19e804f008a00240a682f30602053c0a58015027234bc56e80070afa0542004c2f3060200dc0048d2f00962d6c45b404585e60c0453d8045006e0024025830105e600dc00488b709ea14342898379199100de68a8036809f00ac120823b045a089c11f814d05e6114c1808457029e052c19e804f14f604dc2198065002a33c4697837d011a30cc45b803a809f090411d822d044e08fc027841d1959013e229844d19e2023428988b70916001a025cb630aa900ae1168227029a0c040a5833d0056012c16082c300c204e42138cec80970d6c023cb7d002500f60098453007900ae11d82e1047608fc113822d046a00ac022c14b029a04dc01dc891111a1d14439402b80560234229844d0026) (ReplayFast.packedGroup 4 0x3840078149003210fc1c383a906f200540028070801f002c01e8575008d00160028530801b08e4000c067000200343db87bb009e29da006c00d001e00043c7400d808a002c00e853300920f3402b83d31176009c2a3801f0172003400d843f00560dfc20a80208037011c000805500b6006c3c040278a8e15b459f83b500a5006e00587bb0e1a1e9400d87b6803b019c0058256801b002c675808d001a0ec4020400d801633ac03140058b7a0fe400e40018346015c00080051682012400683a9009500360018001000a018402b80490096068c249843f1882220420c40058002015c02481a3079e001402f802d001a0ec4025400d80160222002c00500c2068c0288404800b068c02480710002015c27484bb1846012a000c1a3008600040388567005100060218069008e01840d1804500760014000800b005e0adc5ee80de8003068c0238043008a00140058000800b15b40064001834601a4022803b0086011c03080050002037c0178bdc800b01241e981a300d2011401d8061000a281406f40058086011c002804907a600e40138069009a068c5ee4027834601a4022803b0086011c030804906c6009c21f80df012a2f7201dc049007e00ec1e94005809201a4002852107a605340a780710072005402c80610346203c01b814106c6)) (q (ReplayFast.packedGroup 3 0xdc01a8355012a00cc00840158002005444c805d0f09004e00b80130e79005e00080170eee1e14197862913b61d5a006c04300462b64006400f804a000c024841b0089002629080708003015c0078009009201b421f805700d6012c647800100ae002c01b806907b615341aa40018092000c0008415083a107c567830105f6060a007c00f0edd005600586fc801f019c00586fd0eee015c1958009009201b40018435001e1cc40a486290eae346410085910cd2163429086910ece2fc408680fe801f0cac00085ff04921d5a006c02b15520042002c05700620f741d480708003000402b854d008a34b41ed800d01ba) (q (ReplayFast.packedGroup 2 0x3c3cc8793065a00041a6839119a216441b28008800300043c980050f4602fc233815305d203a2007c00b0eee0c3c007804f10ad003e531875c801b00043c2400b8e621ddc39e804f1099001e0018025000d000e0008045000610fc005814b14c6003c20c8b270019002e0058045087e000c00a841912d6) (ReplayFast.packedGroup 0 0x490026011400180250f02001c0058a63001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19351 : (runProg 6 (evenMask 217) (s19351,get4 s19351 0) p19351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h60 h62 h64 h76 h80 h88 h102 h103 h104 h106 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have u42 := (R (R (R (R (R Z5039 u12 12) u60 60) u76 76) u106 106) u124 124)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have good : Claims4 f s19351 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5787 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1127,Z7490,Z1127,Z1127⟩,(R u42 Z2152 42),Z3339⟩,⟨⟨Z177,Z6270,Z177,Z177⟩,Z1327,Z2435,Z3647⟩,⟨⟨(R u1 Z414 1),Z6528,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u93 Z1494 93),Z2651,Z4753⟩,⟨⟨Z927,(R (R (R Z6945 u16 16) u64 64) u80 80),Z927,Z927⟩,(R Z1815 u97 97),(R u113 Z2933 113),(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5992,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u88 Z1175 88),Z2225,Z3424⟩,⟨⟨Z255,(R (R Z6326 u16 16) u80 80),Z255,Z255⟩,Z1368,(R u113 Z2515 113),Z3764⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z6588,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,(R u93 Z1528 93),Z2734,(R (R Z4904 u12 12) u76 76)⟩,⟨⟨(R Z988 u81 81),Z7323,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1835,Z3018,(R (R Z5187 u60 60) u124 124)⟩⟩,⟨⟨⟨Z88,Z6060,Z88,Z88⟩,(R u88 Z1236 88),(R (R (R Z2294 u76 76) u106 106) u124 124),Z3498⟩,⟨⟨Z306,Z6368,Z306,Z306⟩,Z1407,(R u113 Z2552 113),Z3823⟩,⟨⟨Z564,Z6676,Z564,Z564⟩,(R u93 Z1583 93),Z2805,(R (R Z4938 u12 12) u76 76)⟩,⟨⟨(R u88 Z1020 88),(R (R Z7438 u16 16) u80 80),(R u88 Z1020 88),(R u88 Z1020 88)⟩,(R Z1867 u104 104),(R (R u62 (R Z3180 u61 61) 62) u64 64),Z5381⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6184,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u88 Z1253 88),(R u45 Z2383 45),Z3595⟩,⟨⟨(R u103 Z345 103),Z6432,(R u103 Z345 103),(R u103 Z345 103)⟩,(R (R Z1463 u76 76) u124 124),(R u49 Z2590 49),Z3881⟩,⟨⟨Z724,(R (R Z6787 u16 16) u80 80),Z724,Z724⟩,(R (R Z1735 u33 33) u38 38),Z2846,(R (R Z4981 u12 12) u76 76)⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R Z3311 u124 124) u126 126),Z5598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5962,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1135 88),(R Z7587 u64 64),(R u88 Z1135 88),(R u88 Z1135 88)⟩,Z2189,Z3357⟩,⟨⟨Z190,(R (R Z6294 u16 16) u80 80),Z190,Z190⟩,Z1347,Z2473,Z3670⟩,⟨⟨(R u65 Z447 65),Z6544,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u93 Z1499 93),Z2670,(R (R Z4781 u60 60) u124 124)⟩,⟨⟨(R Z932 u81 81),(R (R (R Z7074 u16 16) u80 80) u104 104),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1821,(R u62 Z2953 62),(R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6004,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u88 Z1181 88),Z2236,Z3456⟩,⟨⟨Z275,(R (R Z6336 u16 16) u80 80),Z275,Z275⟩,Z1378,(R u49 Z2524 49),Z3771⟩,⟨⟨(R Z533 u12 12),(R Z6608 u104 104),(R Z533 u12 12),(R Z533 u12 12)⟩,(R u93 Z1534 93),(R u62 Z2752 62),(R (R Z4909 u12 12) u76 76)⟩,⟨⟨Z993,(R (R Z7404 u16 16) u80 80),Z993,Z993⟩,Z1846,Z3042,(R (R Z5265 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6080,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u88 Z1240 88),(R u109 Z2314 109),Z3506⟩,⟨⟨(R Z322 u39 39),Z6386,(R Z322 u39 39),(R Z322 u39 39)⟩,Z1411,(R u113 Z2556 113),Z3854⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6696,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u93 Z1593 93),(R u103 Z2821 103),(R (R Z4948 u12 12) u76 76)⟩,⟨⟨Z1024,(R (R Z7444 u16 16) u80 80),Z1024,Z1024⟩,(R u102 Z1967 102),(R (R Z3234 u61 61) u64 64),(R (R Z5428 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6206,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u93 Z1281 93),(R u45 Z2395 45),Z3615⟩,⟨⟨Z354,Z6444,Z354,Z354⟩,(R u29 Z1470 29),(R u113 Z2604 113),Z3886⟩,⟨⟨Z767,Z6795,Z767,Z767⟩,(R (R Z1762 u97 97) u106 106),Z2868,(R (R Z4990 u12 12) u76 76)⟩,⟨⟨(R u93 Z1076 93),(R (R Z7469 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2049,(R Z3315 u124 124),(R (R Z5651 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5972 u16 16) u80 80),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1140,Z2199,Z3375⟩,⟨⟨Z194,(R (R Z6306 u16 16) u80 80),Z194,Z194⟩,Z1353,(R (R Z2487 u80 80) u104 104),Z3708⟩,⟨⟨(R u42 Z478 42),Z6556,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u62 (R u29 Z1504 29) 62),(R Z2678 u124 124),Z4828⟩,⟨⟨Z954,(R (R Z7200 u16 16) u80 80),Z954,Z954⟩,Z1826,(R (R Z2994 u124 124) u126 126),(R (R Z5099 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6016,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1200,Z2240,Z3465⟩,⟨⟨(R u102 Z288 102),(R (R Z6344 u16 16) u80 80),(R u102 Z288 102),(R u102 Z288 102)⟩,Z1391,(R u49 Z2528 49),Z3795⟩,⟨⟨Z555,Z6630,Z555,Z555⟩,(R u29 Z1557 29),(R u102 Z2772 102),(R (R (R (R Z4918 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨Z1003,(R (R Z7412 u16 16) u80 80),Z1003,Z1003⟩,Z1853,(R Z3047 u124 124),(R (R Z5307 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z6112 u16 16) u80 80),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u88 Z1244 88),(R u109 Z2320 109),Z3540⟩,⟨⟨(R u103 Z330 103),Z6406,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1418,(R u49 Z2576 49),Z3873⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z6770,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,(R (R Z1628 u24 24) u64 64),(R u103 Z2829 103),(R (R Z4953 u12 12) u76 76)⟩,⟨⟨(R u88 Z1028 88),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R (R u102 (R Z1973 u101 101) 102) u104 104),Z3258,(R (R Z5518 u60 60) u124 124)⟩⟩,⟨⟨⟨Z147,Z6228,Z147,Z147⟩,(R u93 Z1293 93),(R u109 Z2411 109),Z3632⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z6504 u104 104),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R u93 Z1486 93),(R u113 Z2614 113),(R (R Z4737 u12 12) u76 76)⟩,⟨⟨(R Z774 u80 80),Z6812,(R Z774 u80 80),(R Z774 u80 80)⟩,(R (R Z1787 u33 33) u39 39),(R u88 Z2875 88),(R (R Z5001 u12 12) u76 76)⟩,⟨⟨(R Z1091 u81 81),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2083,Z3319,(R (R Z5702 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5980,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1170 u24 24),Z2220,Z3393⟩,⟨⟨(R u65 Z232 65),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1358,(R u113 Z2507 113),Z3758⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z6576,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,(R u29 Z1508 29),(R u49 Z2688 49),(R (R Z4891 u60 60) u124 124)⟩,⟨⟨(R Z983 u81 81),(R (R (R Z7299 u16 16) u80 80) u104 104),(R Z983 u81 81),(R Z983 u81 81)⟩,Z1831,Z2999,(R (R Z5145 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6024,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u88 Z1231 88),(R u42 Z2253 42),Z3491⟩,⟨⟨(R u102 Z292 102),Z6352,(R u102 Z292 102),(R u102 Z292 102)⟩,Z1396,(R u49 Z2532 49),Z3811⟩,⟨⟨(R Z560 u76 76),Z6648,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u29 Z1569 29),Z2787,(R (R Z4924 u12 12) u76 76)⟩,⟨⟨(R u88 Z1016 88),(R (R Z7421 u16 16) u80 80),(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z1860,Z3051,Z5342⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6146,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u88 Z1249 88),(R u109 (R Z2328 u101 101) 109),Z3585⟩,⟨⟨(R u103 Z336 103),(R Z6420 u104 104),(R u103 Z336 103),(R u103 Z336 103)⟩,Z1441,(R u49 Z2586 49),Z3877⟩,⟨⟨(R Z719 u80 80),(R (R Z6783 u16 16) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u88 Z1641 88),Z2835,(R (R Z4965 u12 12) u76 76)⟩,⟨⟨(R u88 Z1032 88),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u88 Z1032 88),(R u88 Z1032 88)⟩,(R u103 Z2022 103),Z3298,Z5550⟩⟩,⟨⟨⟨Z164,Z6244,Z164,Z164⟩,Z1316,(R u109 Z2421 109),Z3641⟩,⟨⟨(R u88 Z385 88),Z6516,(R u88 Z385 88),(R u88 Z385 88)⟩,(R u93 Z1490 93),Z2626,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R Z907 u17 17),(R Z6873 u64 64),(R Z907 u17 17),(R Z907 u17 17)⟩,(R u103 Z1797 103),Z2893,(R (R Z5011 u12 12) u76 76)⟩,⟨⟨(R Z1119 u24 24),(R (R Z7484 u16 16) u80 80),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u109 Z2128 109),Z3327,(R (R Z5740 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5870 u60 60) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1132 88),Z7495,(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u42 Z2156 42),Z3349⟩,⟨⟨Z183,Z6272,Z183,Z183⟩,Z1335,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3649⟩,⟨⟨Z429,Z6536,Z429,Z429⟩,(R u93 Z1495 93),(R Z2652 u60 60),Z4764⟩,⟨⟨Z929,(R (R Z7053 u16 16) u80 80),Z929,Z929⟩,Z1818,(R u113 Z2934 113),(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5996,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u88 Z1177 88),Z2229,Z3427⟩,⟨⟨Z261,(R (R Z6328 u16 16) u80 80),Z261,Z261⟩,Z1369,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3765⟩,⟨⟨Z512,Z6596,Z512,Z512⟩,(R u93 Z1529 93),(R u62 Z2736 62),(R (R Z4906 u12 12) u76 76)⟩,⟨⟨Z989,(R (R Z7398 u16 16) u80 80),Z989,Z989⟩,Z1836,(R Z3023 u60 60),(R (R Z5191 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6068,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u88 Z1237 88),(R u45 Z2305 45),Z3500⟩,⟨⟨Z308,Z6376,Z308,Z308⟩,Z1408,(R u113 Z2553 113),Z3827⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6680,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u93 Z1590 93),(R Z2810 u39 39),(R (R Z4939 u12 12) u76 76)⟩,⟨⟨(R u88 Z1021 88),(R (R Z7441 u16 16) u80 80),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R Z1869 u104 104),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z5409 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6192,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u29 Z1255 29),(R u45 Z2385 45),Z3596⟩,⟨⟨(R u103 Z346 103),Z6434,(R u103 Z346 103),(R u103 Z346 103)⟩,(R (R Z1464 u76 76) u124 124),(R u49 Z2591 49),Z3882⟩,⟨⟨(R Z746 u16 16),(R (R Z6791 u16 16) u80 80),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u102 Z1750 102),Z2852,(R (R Z4985 u12 12) u76 76)⟩,⟨⟨(R u29 Z1056 29),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u103 (R Z2029 u101 101) 103),(R (R Z3312 u124 124) u126 126),(R (R Z5605 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5966,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1136 88),(R Z7622 u64 64),(R u88 Z1136 88),(R u88 Z1136 88)⟩,Z2191,Z3359⟩,⟨⟨(R Z191 u76 76),(R (R Z6296 u16 16) u80 80),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1348,(R (R Z2483 u80 80) u104 104),Z3689⟩,⟨⟨Z455,Z6548,Z455,Z455⟩,(R u29 Z1501 29),(R Z2675 u124 124),Z4789⟩,⟨⟨(R Z933 u81 81),(R (R Z7076 u16 16) u80 80),(R Z933 u81 81),(R Z933 u81 81)⟩,Z1822,(R u62 (R u42 Z2963 42) 62),Z5063⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6006,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u88 Z1183 88),Z2237,Z3460⟩,⟨⟨(R u102 Z282 102),(R (R Z6340 u16 16) u80 80),(R u102 Z282 102),(R u102 Z282 102)⟩,Z1380,(R u49 Z2525 49),Z3773⟩,⟨⟨(R Z536 u12 12),(R Z6612 u104 104),(R Z536 u12 12),(R Z536 u12 12)⟩,(R u29 Z1554 29),(R Z2757 u38 38),(R (R Z4911 u12 12) u76 76)⟩,⟨⟨Z997,(R (R Z7405 u16 16) u80 80),Z997,Z997⟩,Z1847,Z3043,Z5273⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6084,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u88 Z1241 88),(R u109 Z2316 109),Z3528⟩,⟨⟨(R Z323 u39 39),Z6388,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1412,(R u113 Z2557 113),Z3861⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6704,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u93 Z1594 93),Z2822,(R (R (R (R Z4949 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨Z1025,(R (R (R Z7445 u16 16) u80 80) u104 104),Z1025,Z1025⟩,(R u102 Z1969 102),(R (R Z3235 u61 61) u64 64),Z5433⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6218,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u93 Z1286 93),(R u45 Z2398 45),Z3618⟩,⟨⟨Z357,(R Z6448 u64 64),Z357,Z357⟩,(R u29 Z1474 29),(R u113 Z2605 113),(R (R Z4733 u12 12) u76 76)⟩,⟨⟨(R Z771 u80 80),Z6800,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1765,(R u88 Z2870 88),(R (R Z4992 u12 12) u76 76)⟩,⟨⟨(R u93 Z1077 93),(R (R Z7470 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2050,(R (R Z3316 u124 124) u126 126),Z5666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5974,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1146,Z2209,Z3378⟩,⟨⟨(R u1 Z195 1),(R (R Z6308 u16 16) u80 80),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1354,(R u49 Z2490 49),Z3710⟩,⟨⟨Z491,Z6558,Z491,Z491⟩,(R u29 Z1505 29),(R Z2679 u124 124),(R (R Z4835 u60 60) u124 124)⟩,⟨⟨(R Z957 u17 17),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z957 u17 17),(R Z957 u17 17)⟩,Z1827,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z5112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6018,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u88 Z1228 88),Z2241,Z3467⟩,⟨⟨(R u102 Z289 102),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u102 Z289 102),(R u102 Z289 102)⟩,Z1393,(R u49 Z2529 49),Z3797⟩,⟨⟨Z556,Z6632,Z556,Z556⟩,(R u29 Z1564 29),(R u102 Z2776 102),(R (R Z4920 u12 12) u76 76)⟩,⟨⟨Z1004,(R (R (R Z7415 u16 16) u80 80) u104 104),Z1004,Z1004⟩,Z1854,(R Z3048 u124 124),(R (R Z5311 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6114,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u88 Z1246 88),(R u109 Z2321 109),Z3559⟩,⟨⟨Z331,Z6408,Z331,Z331⟩,(R (R Z1437 u12 12) u60 60),(R u49 Z2577 49),Z3874⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R (R Z6779 u16 16) u80 80),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u103 Z2830 103),(R (R Z4955 u12 12) u76 76)⟩,⟨⟨Z1029,(R (R (R Z7453 u16 16) u80 80) u104 104),Z1029,Z1029⟩,(R (R u102 (R Z1974 u101 101) 102) u104 104),Z3260,(R (R Z5529 u60 60) u124 124)⟩⟩,⟨⟨⟨Z148,(R (R Z6234 u16 16) u80 80),Z148,Z148⟩,(R u93 Z1299 93),(R u109 Z2412 109),Z3633⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z6508,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R u93 Z1487 93),(R u113 Z2615 113),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z776,(R Z6817 u64 64),Z776,Z776⟩,(R (R Z1788 u33 33) u39 39),(R u88 Z2879 88),(R (R Z5006 u12 12) u76 76)⟩,⟨⟨Z1095,(R (R Z7477 u16 16) u80 80),Z1095,Z1095⟩,(R u45 (R u42 Z2084 42) 45),Z3320,Z5704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5986,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1171 u24 24),Z2222,Z3399⟩,⟨⟨(R Z244 u101 101),(R (R (R Z6320 u16 16) u80 80) u104 104),(R Z244 u101 101),(R Z244 u101 101)⟩,Z1360,(R u113 Z2508 113),Z3759⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z6578,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,(R u62 (R u29 Z1509 29) 62),(R u113 Z2708 113),(R (R Z4898 u60 60) u124 124)⟩,⟨⟨(R Z984 u81 81),(R (R Z7300 u16 16) u80 80),(R Z984 u81 81),(R Z984 u81 81)⟩,Z1832,Z3011,(R (R Z5154 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6028 u64 64),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u88 Z1232 88),Z2273,Z3493⟩,⟨⟨(R u102 Z293 102),Z6358,(R u102 Z293 102),(R u102 Z293 102)⟩,Z1400,(R u113 Z2549 113),Z3813⟩,⟨⟨(R Z561 u76 76),Z6664,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u93 Z1580 93),Z2791,(R (R Z4933 u12 12) u76 76)⟩,⟨⟨Z1017,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1017,Z1017⟩,Z1864,(R u109 (R u93 Z3147 93) 109),(R (R Z5370 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6164,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u88 Z1250 88),(R u109 (R u102 Z2357 102) 109),Z3589⟩,⟨⟨(R u103 Z341 103),Z6424,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1450,(R u49 Z2587 49),Z3878⟩,⟨⟨(R Z720 u80 80),(R (R Z6784 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,(R u88 Z1650 88),Z2840,(R (R Z4975 u12 12) u76 76)⟩,⟨⟨(R u88 Z1033 88),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u88 Z1033 88),(R u88 Z1033 88)⟩,(R (R u103 (R Z2024 u101 101) 103) u104 104),Z3299,(R (R Z5581 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z6252,(R Z165 u12 12),(R Z165 u12 12)⟩,Z1321,(R u109 (R u103 Z2422 103) 109),Z3642⟩,⟨⟨(R u88 Z391 88),Z6518,(R u88 Z391 88),(R u88 Z391 88)⟩,(R u93 Z1491 93),Z2628,(R (R Z4747 u12 12) u76 76)⟩,⟨⟨Z920,(R (R Z6935 u16 16) u80 80),Z920,Z920⟩,(R u103 Z1798 103),(R u49 Z2895 49),(R (R Z5017 u12 12) u76 76)⟩,⟨⟨(R u88 Z1122 88),(R (R Z7486 u16 16) u80 80),(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R (R Z2133 u97 97) u106 106),Z3328,(R (R Z5751 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5938,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1133 88),Z7516,(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R (R u42 Z2158 42) u46 46),Z3351⟩,⟨⟨(R Z188 u76 76),Z6284,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1341,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3651⟩,⟨⟨(R u65 Z434 65),(R Z6540 u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u93 Z1497 93),(R Z2653 u60 60),(R (R Z4765 u60 60) u124 124)⟩,⟨⟨(R Z930 u81 81),(R (R Z7068 u16 16) u80 80),(R Z930 u81 81),(R Z930 u81 81)⟩,Z1819,Z2946,(R (R (R (R Z5051 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6000 u104 104),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u88 Z1179 88),Z2230,Z3451⟩,⟨⟨(R Z269 u38 38),(R (R Z6330 u16 16) u80 80),(R Z269 u38 38),(R Z269 u38 38)⟩,Z1370,Z2522,Z3767⟩,⟨⟨Z531,(R Z6604 u104 104),Z531,Z531⟩,(R u93 Z1531 93),(R u62 Z2743 62),(R (R Z4907 u12 12) u76 76)⟩,⟨⟨Z991,(R (R Z7400 u16 16) u80 80),Z991,Z991⟩,Z1837,Z3037,(R (R Z5205 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6072 u104 104),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u88 Z1238 88),(R (R (R u45 Z2312 45) u46 46) u61 61),Z3503⟩,⟨⟨Z314,Z6378,Z314,Z314⟩,Z1409,(R u113 Z2554 113),Z3830⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6690,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u93 Z1591 93),Z2815,(R (R Z4940 u12 12) u76 76)⟩,⟨⟨(R u88 Z1022 88),(R (R Z7442 u16 16) u80 80),(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R Z1870 u104 104),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z5412 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6194,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u29 Z1260 29),(R u45 Z2386 45),Z3613⟩,⟨⟨Z347,Z6436,Z347,Z347⟩,(R (R Z1465 u76 76) u124 124),(R u113 Z2602 113),Z3884⟩,⟨⟨(R Z747 u16 16),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u102 Z1751 102),(R (R Z2864 u24 24) u64 64),(R (R Z4987 u12 12) u76 76)⟩,⟨⟨(R u29 Z1057 29),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u29 Z1057 29),(R u29 Z1057 29)⟩,Z2047,(R (R Z3313 u124 124) u126 126),(R (R Z5614 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5968,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1137 88),(R Z7722 u64 64),(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z2197,Z3372⟩,⟨⟨(R Z192 u76 76),(R (R Z6298 u16 16) u80 80),(R Z192 u76 76),(R Z192 u76 76)⟩,Z1349,(R (R Z2485 u80 80) u104 104),Z3690⟩,⟨⟨Z459,Z6552,Z459,Z459⟩,(R u29 Z1502 29),(R Z2676 u124 124),(R (R Z4796 u60 60) u124 124)⟩,⟨⟨(R Z934 u81 81),(R (R Z7080 u16 16) u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1824,(R u62 (R u42 Z2965 42) 62),(R (R Z5070 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6008,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u88 Z1184 88),Z2238,Z3462⟩,⟨⟨Z284,(R (R Z6341 u16 16) u80 80),Z284,Z284⟩,Z1388,(R u49 Z2526 49),Z3793⟩,⟨⟨Z550,(R Z6616 u104 104),Z550,Z550⟩,(R u29 Z1555 29),(R u102 Z2763 102),(R (R Z4915 u12 12) u76 76)⟩,⟨⟨Z998,(R (R Z7409 u16 16) u80 80),Z998,Z998⟩,Z1848,Z3044,(R (R Z5300 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6092,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u88 Z1242 88),(R u109 Z2317 109),Z3531⟩,⟨⟨Z328,Z6392,Z328,Z328⟩,Z1413,(R u113 Z2558 113),Z3866⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6712 u64 64),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u93 Z1595 93),(R u103 Z2823 103),(R (R Z4951 u12 12) u76 76)⟩,⟨⟨(R u88 Z1026 88),(R (R Z7447 u16 16) u80 80),(R u88 Z1026 88),(R u88 Z1026 88)⟩,(R (R u102 (R Z1971 u101 101) 102) u104 104),Z3242,Z5442⟩⟩,⟨⟨⟨Z139,Z6222,Z139,Z139⟩,(R u93 Z1287 93),(R u109 Z2409 109),Z3619⟩,⟨⟨Z360,Z6496,Z360,Z360⟩,(R (R u29 Z1483 29) u61 61),(R u113 Z2612 113),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R Z772 u80 80),Z6807,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1785,Z2871,(R (R Z4998 u12 12) u76 76)⟩,⟨⟨(R u93 Z1082 93),(R (R Z7471 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R (R Z2051 u38 38) u39 39),Z3317,Z5694⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5976,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1148,Z2217,Z3382⟩,⟨⟨(R u65 Z221 65),(R (R Z6312 u16 16) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1355,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3735⟩,⟨⟨Z502,Z6564,Z502,Z502⟩,(R u29 Z1506 29),(R Z2680 u124 124),Z4837⟩,⟨⟨(R Z959 u17 17),(R (R Z7296 u16 16) u80 80),(R Z959 u17 17),(R Z959 u17 17)⟩,Z1828,(R (R Z2996 u106 106) u124 124),Z5117⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6020,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u88 Z1229 88),Z2242,Z3488⟩,⟨⟨Z290,(R (R (R Z6348 u16 16) u64 64) u80 80),Z290,Z290⟩,Z1394,(R u49 Z2530 49),Z3799⟩,⟨⟨Z557,Z6636,Z557,Z557⟩,(R u29 Z1567 29),(R u102 Z2779 102),(R (R Z4921 u12 12) u76 76)⟩,⟨⟨Z1005,(R (R Z7416 u16 16) u80 80),Z1005,Z1005⟩,Z1858,(R Z3049 u124 124),(R (R Z5324 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6136,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u88 Z1247 88),(R u109 Z2323 109),Z3581⟩,⟨⟨(R u103 Z333 103),Z6412,(R u103 Z333 103),(R u103 Z333 103)⟩,(R (R Z1439 u12 12) u60 60),(R u49 Z2578 49),Z3875⟩,⟨⟨Z714,(R (R Z6780 u16 16) u80 80),Z714,Z714⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u103 Z2832 103),(R (R Z4962 u12 12) u76 76)⟩,⟨⟨Z1030,(R (R Z7455 u16 16) u80 80),Z1030,Z1030⟩,(R u103 Z2020 103),Z3261,Z5531⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z6236 u16 16) u80 80),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1307,(R u109 (R u103 Z2419 103) 109),Z3635⟩,⟨⟨Z380,Z6510,Z380,Z380⟩,(R u93 Z1488 93),(R u113 Z2616 113),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z900,Z6833,Z900,Z900⟩,(R Z1789 u33 33),(R u88 Z2881 88),(R (R Z5008 u12 12) u76 76)⟩,⟨⟨Z1114,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1114,Z1114⟩,(R u109 Z2121 109),Z3321,(R (R Z5714 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5988,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1172 u24 24),Z2223,Z3408⟩,⟨⟨Z247,(R (R Z6322 u16 16) u80 80),Z247,Z247⟩,Z1362,(R u113 Z2511 113),Z3762⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z6580,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,(R u62 (R u29 Z1510 29) 62),(R u113 Z2720 113),Z4900⟩,⟨⟨(R Z985 u81 81),(R (R Z7305 u16 16) u80 80),(R Z985 u81 81),(R Z985 u81 81)⟩,Z1833,Z3012,Z5156⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6036,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u88 Z1234 88),(R (R (R Z2291 u76 76) u106 106) u124 124),Z3495⟩,⟨⟨Z294,Z6360,Z294,Z294⟩,Z1403,(R u113 Z2550 113),Z3816⟩,⟨⟨(R Z562 u76 76),Z6666,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u93 Z1581 93),Z2796,(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨Z1018,(R (R (R Z7436 u16 16) u80 80) u104 104),Z1018,Z1018⟩,(R Z1865 u104 104),(R u109 (R u93 Z3150 93) 109),Z5378⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6176 u16 16) u80 80),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u88 Z1251 88),(R u109 Z2359 109),Z3591⟩,⟨⟨(R u103 Z342 103),Z6426,(R u103 Z342 103),(R u103 Z342 103)⟩,(R Z1460 u76 76),(R u49 Z2588 49),Z3879⟩,⟨⟨(R Z721 u80 80),(R (R (R Z6785 u16 16) u80 80) u104 104),(R Z721 u80 80),(R Z721 u80 80)⟩,(R Z1655 u80 80),Z2841,(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨(R u88 Z1034 88),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u88 Z1034 88),(R u88 Z1034 88)⟩,(R (R u103 (R Z2025 u101 101) 103) u104 104),Z3300,(R (R Z5585 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z6260,(R Z166 u12 12),(R Z166 u12 12)⟩,Z1322,(R u109 (R u103 Z2423 103) 109),Z3644⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z6520,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R u93 Z1492 93),(R Z2649 u60 60),(R (R (R (R Z4748 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨Z924,(R (R Z6939 u16 16) u80 80),Z924,Z924⟩,(R u103 Z1808 103),(R u113 Z2921 113),(R (R (R (R Z5018 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨(R u88 Z1124 88),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u42 Z2150 42),Z3331,(R (R Z5783 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5960,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u88 Z1134 88),Z7582,(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R (R u42 Z2159 42) u46 46),Z3352⟩,⟨⟨(R Z189 u76 76),Z6288,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1344,(R (R (R Z2461 u16 16) u46 46) u64 64),Z3668⟩,⟨⟨(R u65 Z441 65),Z6542,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u93 Z1498 93),(R Z2654 u60 60),Z4767⟩,⟨⟨(R Z931 u81 81),(R (R Z7069 u16 16) u80 80),(R Z931 u81 81),(R Z931 u81 81)⟩,Z1820,(R u62 (R u42 Z2952 42) 62),(R (R Z5053 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6002,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u88 Z1180 88),Z2235,Z3452⟩,⟨⟨(R Z270 u38 38),(R (R Z6332 u16 16) u80 80),(R Z270 u38 38),(R Z270 u38 38)⟩,Z1375,(R u49 Z2523 49),Z3769⟩,⟨⟨Z532,(R Z6606 u104 104),Z532,Z532⟩,(R u93 Z1532 93),(R u62 Z2749 62),(R (R Z4908 u12 12) u76 76)⟩,⟨⟨Z992,(R (R (R Z7403 u16 16) u80 80) u104 104),Z992,Z992⟩,Z1838,Z3038,(R (R Z5232 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6078,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u88 Z1239 88),(R u109 Z2313 109),Z3505⟩,⟨⟨Z317,Z6384,Z317,Z317⟩,Z1410,(R u113 Z2555 113),Z3852⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6692,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R u93 Z1592 93),(R u103 Z2819 103),(R (R Z4942 u12 12) u76 76)⟩,⟨⟨Z1023,(R (R (R Z7443 u16 16) u64 64) u80 80),Z1023,Z1023⟩,(R (R (R Z1894 u33 33) u38 38) u39 39),Z3211,(R (R Z5416 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6200,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1278 u17 17),(R u45 Z2394 45),Z3614⟩,⟨⟨Z353,Z6440,Z353,Z353⟩,(R u29 Z1468 29),(R u113 Z2603 113),Z3885⟩,⟨⟨(R Z748 u16 16),Z6793,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u102 Z1757 102),Z2867,(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨(R u93 Z1070 93),(R (R Z7468 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2048,(R Z3314 u126 126),Z5616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5970 u16 16) u80 80),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1138,(R (R Z7816 u64 64) u104 104),Z1138,Z1138⟩,Z2198,Z3373⟩,⟨⟨(R Z193 u76 76),(R (R Z6300 u16 16) u80 80),(R Z193 u76 76),(R Z193 u76 76)⟩,Z1350,(R (R Z2486 u80 80) u104 104),Z3691⟩,⟨⟨(R u42 Z466 42),Z6554,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u29 Z1503 29),Z2677,(R (R Z4823 u60 60) u124 124)⟩,⟨⟨Z953,(R (R Z7191 u16 16) u80 80),Z953,Z953⟩,Z1825,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z5085 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6012,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1193,Z2239,Z3464⟩,⟨⟨Z287,(R (R Z6342 u16 16) u80 80),Z287,Z287⟩,Z1390,(R u49 Z2527 49),Z3794⟩,⟨⟨Z551,(R Z6620 u104 104),Z551,Z551⟩,(R u29 Z1556 29),(R u102 Z2770 102),(R (R Z4917 u12 12) u76 76)⟩,⟨⟨Z999,(R (R (R Z7410 u16 16) u64 64) u80 80),Z999,Z999⟩,Z1852,(R Z3046 u124 124),Z5302⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6096,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u88 Z1243 88),(R u109 Z2318 109),Z3536⟩,⟨⟨Z329,Z6396,Z329,Z329⟩,Z1414,Z2575,Z3868⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6766,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z1606,(R u103 Z2827 103),(R (R Z4952 u12 12) u76 76)⟩,⟨⟨(R u88 Z1027 88),(R (R Z7451 u16 16) u80 80),(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R (R u102 (R Z1972 u101 101) 102) u104 104),Z3246,Z5472⟩⟩,⟨⟨⟨Z141,Z6224,Z141,Z141⟩,(R u93 Z1292 93),(R u109 (R u103 Z2410 103) 109),Z3620⟩,⟨⟨Z366,Z6500,Z366,Z366⟩,(R u93 Z1484 93),(R u113 Z2613 113),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R Z773 u80 80),Z6809,(R Z773 u80 80),(R Z773 u80 80)⟩,(R (R Z1786 u33 33) u39 39),(R u88 Z2873 88),(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨(R u93 Z1083 93),(R (R Z7472 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R Z2053 u38 38) u39 39),Z3318,(R (R Z5695 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5978,Z35,Z35⟩,Z1167,Z2219,Z3385⟩,⟨⟨(R u65 Z226 65),(R (R Z6316 u16 16) u80 80),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1356,(R u113 Z2506 113),Z3756⟩,⟨⟨(R Z506 u76 76),(R Z6572 u104 104),(R Z506 u76 76),(R Z506 u76 76)⟩,(R u62 (R u29 Z1507 29) 62),(R u49 Z2682 49),(R (R Z4865 u60 60) u124 124)⟩,⟨⟨(R Z960 u17 17),(R (R Z7298 u16 16) u80 80),(R Z960 u17 17),(R Z960 u17 17)⟩,Z1830,(R (R (R Z2998 u106 106) u124 124) u126 126),Z5138⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6022,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u88 Z1230 88),(R u42 Z2243 42),Z3489⟩,⟨⟨(R u102 Z291 102),Z6350,(R u102 Z291 102),(R u102 Z291 102)⟩,Z1395,(R u49 Z2531 49),Z3800⟩,⟨⟨(R Z559 u76 76),Z6642,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u29 Z1568 29),(R Z2782 u126 126),(R (R Z4922 u12 12) u76 76)⟩,⟨⟨Z1009,(R (R Z7417 u16 16) u80 80),Z1009,Z1009⟩,Z1859,(R Z3050 u124 124),(R (R Z5337 u60 60) u124 124)⟩⟩,⟨⟨⟨Z113,(R Z6140 u104 104),Z113,Z113⟩,(R u88 Z1248 88),(R u109 Z2324 109),Z3582⟩,⟨⟨(R u103 Z335 103),Z6416,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1440,(R u49 Z2579 49),Z3876⟩,⟨⟨(R Z718 u80 80),(R (R Z6782 u16 16) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u103 Z2833 103),(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨Z1031,(R (R Z7459 u16 16) u80 80),Z1031,Z1031⟩,(R u103 Z2021 103),Z3263,Z5547⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6238,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1315,(R u109 Z2420 109),Z3639⟩,⟨⟨(R u88 Z382 88),Z6512,(R u88 Z382 88),(R u88 Z382 88)⟩,(R u93 Z1489 93),(R u113 Z2617 113),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R Z906 u17 17),(R Z6838 u64 64),(R Z906 u17 17),(R Z906 u17 17)⟩,(R u103 Z1796 103),(R u88 Z2884 88),(R (R (R (R Z5009 u12 12) u60 60) u76 76) u124 124)⟩,⟨⟨(R Z1117 u24 24),(R (R Z7481 u16 16) u80 80),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u109 Z2122 109),Z3325,Z5716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5990,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1173 u24 24),Z2224,Z3422⟩,⟨⟨Z249,(R (R Z6324 u16 16) u80 80),Z249,Z249⟩,Z1365,(R u113 Z2512 113),Z3763⟩,⟨⟨(R Z510 u106 106),Z6584,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u93 Z1527 93),(R Z2731 u101 101),(R (R Z4902 u60 60) u124 124)⟩,⟨⟨(R Z986 u81 81),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z986 u81 81),(R Z986 u81 81)⟩,Z1834,Z3016,(R (R Z5180 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6052,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u88 Z1235 88),(R (R (R Z2292 u76 76) u106 106) u124 124),Z3496⟩,⟨⟨Z300,Z6366,Z300,Z300⟩,Z1406,(R u113 Z2551 113),Z3820⟩,⟨⟨(R Z563 u76 76),Z6668,(R Z563 u76 76),(R Z563 u76 76)⟩,(R u93 Z1582 93),Z2802,(R (R Z4936 u12 12) u76 76)⟩,⟨⟨Z1019,(R (R Z7437 u16 16) u80 80),Z1019,Z1019⟩,(R Z1866 u104 104),(R u109 (R u93 Z3151 93) 109),(R (R Z5379 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6180,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u88 Z1252 88),(R u109 (R u102 Z2364 102) 109),Z3594⟩,⟨⟨(R u103 Z344 103),Z6428,(R u103 Z344 103),(R u103 Z344 103)⟩,(R (R Z1462 u76 76) u124 124),(R u49 Z2589 49),Z3880⟩,⟨⟨Z722,(R (R Z6786 u16 16) u80 80),Z722,Z722⟩,Z1712,Z2843,(R (R Z4980 u12 12) u76 76)⟩,⟨⟨Z1039,(R (R (R Z7464 u16 16) u80 80) u104 104),Z1039,Z1039⟩,(R (R u103 (R Z2026 u101 101) 103) u104 104),Z3310,(R (R Z5595 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z6268,(R Z167 u12 12),(R Z167 u12 12)⟩,Z1323,(R u109 Z2424 109),Z3645⟩,⟨⟨(R u1 Z408 1),Z6524,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u93 Z1493 93),(R Z2650 u60 60),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨Z926,(R (R Z6944 u16 16) u80 80),Z926,Z926⟩,(R u103 Z1809 103),(R u113 Z2927 113),(R (R Z5043 u12 12) u76 76)⟩,⟨⟨(R u88 Z1125 88),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R u42 Z2151 42),Z3337,Z5785⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19351 ok19351)
