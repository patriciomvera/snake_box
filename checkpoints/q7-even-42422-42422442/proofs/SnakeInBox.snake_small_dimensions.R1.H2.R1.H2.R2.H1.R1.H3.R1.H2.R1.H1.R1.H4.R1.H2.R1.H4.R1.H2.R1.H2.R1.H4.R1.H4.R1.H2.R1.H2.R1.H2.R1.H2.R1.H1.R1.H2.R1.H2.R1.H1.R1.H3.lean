import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s30076 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023543) (lf 57349) (lf 57349)) (node (lf 221195) (lf 918826693899681832) (lf 221195) (lf 221195)) (node (lf 135801968418967) (lf 7379562407478526738462) (lf 135801968418967) (lf 135801968418967)) (node (lf 7852433477) (lf 101166882029576) (lf 7852433477) (lf 7852433477))) (node (node (lf 22541666230281) (lf 3244301) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005875314855) (lf 684626313834856464) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575607) (lf 810743596075876398) (lf 12953575607) (lf 12953575607)) (node (lf 6376054815) (lf 11812388886) (lf 6376054815) (lf 6376054815))) (node (node (lf 7527046286980976582788) (lf 3547567) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11068532865973856010252) (lf 810733705034629144) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 127008023060679) (lf 963880277192114248) (lf 127008023060679) (lf 127008023060679)) (node (lf 15503777959) (lf 135253889826896) (lf 15503777959) (lf 15503777959))) (node (node (lf 10182981059645284720644) (lf 734173610343907344) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 132504104607913) (lf 918821195871780894) (lf 132504104607913) (lf 132504104607913)) (node (lf 121510062301381) (lf 13154607172) (lf 121510062301381) (lf 121510062301381)) (lf 1974511))) (node (node (node (lf 1335443) (lf 1007723) (lf 1335443) (lf 1335443)) (node (lf 10551960982613777399830) (lf 900815593925050414) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115288703129) (lf 8265105202209998159902) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804116066455) (lf 11812306956) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 92919001391241) (lf 3326231) (lf 92919001391241) (lf 92919001391241)) (node (lf 1333122667058069512) (lf 7084261372214724771856) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 21475369020) (lf 963865983540953134) (lf 21475369020) (lf 21475369020)) (node (lf 1990887) (lf 127554355527716) (lf 1990887) (lf 1990887))) (node (node (lf 10671497359) (lf 3178833) (lf 10671497359) (lf 10671497359)) (node (lf 8707709974640019669132) (lf 7084306412609045069848) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436416069) (lf 1269883) (lf 5436416069) (lf 5436416069)) (node (lf 1049465172316979368) (lf 828753601907441700) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 47830433718291) (lf 900803493190197272) (lf 47830433718291) (lf 47830433718291)) (node (lf 16308936883) (lf 918829991964803118) (lf 16308936883) (lf 16308936883)) (node (lf 16040730823) (lf 747687708499165220) (lf 16040730823) (lf 16040730823)) (lf 1657386792662171728))) (node (node (node (lf 11074084997) (lf 17181884654) (lf 11074084997) (lf 11074084997)) (node (lf 29140078370853) (lf 105558753960000) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564861) (lf 8265042157312772997160) (lf 1564861) (lf 1564861)) (node (lf 696393) (lf 792724803277864972) (lf 696393) (lf 696393))) (node (node (lf 11476787339) (lf 3309863) (lf 11476787339) (lf 11476787339)) (node (lf 128104447385737) (lf 8264925050528321617936) (lf 128104447385737) (lf 128104447385737)) (node (lf 680003) (lf 8855446060660679245876) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 13154779204) (lf 7852564517) (lf 7852564517))) (node (node (lf 1225023080250851340) (lf 3309923) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 97318524477583) (lf 7084360455804573614104) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035269) (lf 936833944040112140) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722466349) (lf 7305793448880598712356) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 100615582834823) (lf 112161126056012) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702322573477) (lf 105563585937472) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395921) (lf 107764488822852) (lf 53331750395921) (lf 53331750395921)) (lf 141303419347153))) (node (node (node (lf 4764852231) (lf 3195139) (lf 4764852231) (lf 4764852231)) (node (lf 8412490009117514285188) (lf 1008918479804039244) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953559213) (lf 8264961094718503436332) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 792723703900438542) (lf 1728715) (lf 1728715))) (node (node (lf 112711552835723) (lf 3359031) (lf 112711552835723) (lf 112711552835723)) (node (lf 11611234443) (lf 7896107262643771342864) (lf 11611234443) (lf 11611234443)) (node (lf 125907571875973) (lf 7527172407557188288576) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 16510287990) (lf 7047274535) (lf 7047274535))) (node (node (lf 936845489248239752) (lf 3482023) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 106114751783085) (lf 7896107267041817853976) (lf 106114751783085) (lf 106114751783085)) (node (lf 1663115) (lf 10403102742) (lf 1663115) (lf 1663115)) (node (lf 15906676941) (lf 130854233178222) (lf 15906676941) (lf 15906676941))) (node (node (lf 1253401) (lf 900806791724818462) (lf 1253401) (lf 1253401)) (node (lf 65424633258023) (lf 7379454321087469649950) (lf 65424633258023) (lf 65424633258023)) (node (lf 16175079633) (lf 792710509358055432) (lf 16175079633) (lf 16175079633)) (lf 16443662547)))) (node (node (node (node (lf 1106053) (lf 16577880279) (lf 1106053) (lf 1106053)) (node (lf 1269899) (lf 783720904101576748) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925158) (lf 8855301933377975222302) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726246480931749908) (lf 7674728314962298044424) (lf 102762974726246480931749908) (lf 102762974726246480931749908))) (node (node (lf 79791760605869319544422404) (lf 3244303) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6715398561535624495238) (lf 711654512695427088) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819292335) (lf 8264961095818015064110) (lf 12819292335) (lf 12819292335)) (node (lf 15101296848) (lf 130851950936086) (lf 15101296848) (lf 15101296848))) (node (node (lf 25840603766799) (lf 3260741) (lf 25840603766799) (lf 25840603766799)) (node (lf 130303739125925) (lf 85772108202008) (lf 130303739125925) (lf 130303739125925)) (node (lf 8486466154191170060422) (lf 8855401035659521736776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274537) (lf 135255500439656) (lf 7047274537) (lf 7047274537))) (node (node (lf 86321931657349) (lf 864780748316999696) (lf 86321931657349) (lf 86321931657349)) (node (lf 8855301943827497320616) (lf 1080950782457413662) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 130306960629957) (lf 15570264168) (lf 130306960629957) (lf 130306960629957)) (lf 16040943791))) (node (node (node (lf 872488965) (lf 17248919773) (lf 872488965) (lf 872488965)) (node (lf 855771350710796430) (lf 963865988708352046) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864792845495992488) (lf 8264916056523206393896) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135254360244374) (lf 114358605185036) (lf 135254360244374) (lf 135254360244374))) (node (node (lf 6198790635083801870468) (lf 3473695) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402149) (lf 8264852992934283558928) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115557171377) (lf 8855446057362144362542) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925315) (lf 135250937036836) (lf 1925315) (lf 1925315))) (node (node (lf 11745222795) (lf 3359067) (lf 11745222795) (lf 11745222795)) (node (lf 61026049810471) (lf 6420241640352802766872) (lf 61026049810471) (lf 61026049810471)) (node (lf 4899512329) (lf 101165472743432) (lf 4899512329) (lf 4899512329)) (node (lf 7449976939) (lf 882802294994272292) (lf 7449976939) (lf 7449976939))) (node (node (lf 30238650327059) (lf 963877532842246168) (lf 30238650327059) (lf 30238650327059)) (node (lf 1482805) (lf 864790094971142196) (lf 1482805) (lf 1482805)) (node (lf 13624729743) (lf 891802896575283236) (lf 13624729743) (lf 13624729743)) (lf 141303419363565))) (node (node (node (lf 13221601413) (lf 16510730430) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414891845003001860) (lf 1080969474624847936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564851) (lf 8855355982071061905448) (lf 1564851) (lf 1564851)) (node (lf 598041) (lf 6051207674188580175886) (lf 598041) (lf 598041))) (node (node (lf 24740152582155) (lf 3457321) (lf 24740152582155) (lf 24740152582155)) (node (lf 128105521160329) (lf 7379517363785671557136) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728707) (lf 8855301946572114755638) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 15839133804) (lf 15638241477) (lf 15638241477))) (node (node (lf 97316511015053) (lf 3309929) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403519221903) (lf 8855247886883911794712) (lf 131403519221903) (lf 131403519221903)) (node (lf 1044949476249747652) (lf 738675560569667598) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16175177963) (lf 9002893903664964468772) (lf 16175177963) (lf 16175177963))) (node (node (lf 118208171532435) (lf 123155772080163) (lf 118208171532435) (lf 118208171532435)) (node (lf 134702591025317) (lf 918844285615964232) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843385361) (lf 891820488761327684) (lf 62127843385361) (lf 62127843385361)) (lf 141303419314353))) (node (node (node (lf 9597689991) (lf 3326211) (lf 9597689991) (lf 9597689991)) (node (lf 30239724216359) (lf 117660831105108) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685058205) (lf 8265006130714777223212) (lf 12685058205) (lf 12685058205)) (node (lf 1810525) (lf 91269397528596) (lf 1810525) (lf 1810525))) (node (node (lf 95118293082253) (lf 3506487) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633859947400709554314) (lf 7896125277042280857616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412634141899923931268) (lf 918839882737614912) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 127556503011396) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161191059) (lf 3277173) (lf 14161191059) (lf 14161191059)) (node (lf 97318524493969) (lf 7896125281440327368728) (lf 97318524493969) (lf 97318524493969)) (node (lf 59928820162629) (lf 96767089795094) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855504637150434525356) (lf 1044942878038360132) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677893641) (lf 89620801552414) (lf 1677893641) (lf 1677893641)) (node (lf 11437512784544503578662) (lf 774706002963824670) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 132506252353741) (lf 11812274184) (lf 132506252353741) (lf 132506252353741)) (lf 16309182643)))) (node (node (node (node (lf 1597573) (lf 16577650871) (lf 1597573) (lf 1597573)) (node (lf 990878240020267148) (lf 963864889196724268) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9076653868811560468630) (lf 8265042151815214858270) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7986667591) (lf 8560226073697495678984) (lf 7986667591) (lf 7986667591))) (node (node (lf 110510650499207) (lf 3490065) (lf 110510650499207) (lf 110510650499207)) (node (lf 8486322024707295297670) (lf 864776900026302480) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564847) (lf 7896071250339426730030) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 7231862349700968775702) (lf 876647) (lf 876647))) (node (node (lf 9961448981879765196806) (lf 3211591) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 130304007577765) (lf 6641539518842936737816) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259987013) (lf 1080976068271833164) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047028777) (lf 17181802604) (lf 7047028777) (lf 7047028777))) (node (node (lf 6641530511650192507012) (lf 963877532305375248) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8855301943827363070096) (lf 810742501396086828) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8117504253868195217548) (lf 15972917358) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040911023))) (node (node (node (lf 1409392645) (lf 140753864851644) (lf 1409392645) (lf 1409392645)) (node (lf 855771350710796430) (lf 864790095440904244) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864792845361676440) (lf 8264952085320225423400) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 712789) (lf 134149814779916) (lf 712789) (lf 712789))) (node (node (lf 7379454317793767399558) (lf 3195173) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716168335497) (lf 7895963147455695224848) (lf 101716168335497) (lf 101716168335497)) (node (lf 9445602264933595545776) (lf 8265006135112823734324) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8929278100447367282850) (lf 108862791794726) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745353871) (lf 3375457) (lf 11745353871) (lf 11745353871)) (node (lf 11142328850567594852390) (lf 774702704428941336) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 57729796874249) (lf 140747891343368) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 1098975077108449316) (lf 15906726091) (lf 15906726091))) (node (node (lf 84023517546404981246148614) (lf 94568940011564) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11363464594523139899412) (lf 1008905283047260212) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 130855844003982) (lf 101166211096614) (lf 130855844003982) (lf 130855844003982)) (lf 132507192074449))) (node (node (node (lf 7231862348606289805445) (lf 17248952545) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517145063557) (lf 1008916274136809539) (lf 99517145063557) (lf 99517145063557)) (node (lf 1466523) (lf 8855446054063609479208) (lf 1466523) (lf 1466523)) (node (lf 778323) (lf 12349194254) (lf 778323) (lf 778323))) (node (node (lf 42334217707533) (lf 3457325) (lf 42334217707533) (lf 42334217707533)) (node (lf 8560118005452542083208) (lf 7379562399781945344016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 46734412128261) (lf 8855337975369133785142) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676901) (lf 2097328) (lf 15906676901) (lf 15906676901))) (node (node (lf 97316510998665) (lf 3244397) (lf 97316510998665) (lf 97316510998665)) (node (lf 131403384938639) (lf 8855256894083166552088) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044949476249747592) (lf 10403086356) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726061) (lf 1153030367264423972) (lf 15906726061) (lf 15906726061))) (node (node (lf 118209782210711) (lf 131952335356016) (lf 118209782210711) (lf 118209782210711)) (node (lf 6936804533563976614036) (lf 963882480913006668) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716473473078722576) (lf 1044942876092203076) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 9445818464107210014896))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 88859811120685952419553314) (lf 1008923975214694486) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1548445) (lf 7896125292435443646508) (lf 1548445) (lf 1548445)) (node (lf 15101305037) (lf 114359142055956) (lf 15101305037) (lf 15101305037))) (node (node (lf 112710479093893) (lf 3473723) (lf 112710479093893) (lf 112710479093893)) (node (lf 59926403964941) (lf 1008885487811330064) (lf 59926403964941) (lf 59926403964941)) (node (lf 12027736550504451858498) (lf 963875879145603136) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16577798375) (lf 114362497499206) (lf 16577798375) (lf 16577798375))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849681) (lf 1008889885857841176) (lf 132503030849681) (lf 132503030849681)) (node (lf 100344237589254090412032012) (lf 11007123492) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1648379043718709350) (lf 140753327554668) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 101715094446217) (lf 1008895937332641822) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107957927) (lf 7379481342685233922078) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178546321) (lf 129751499767816) (lf 132505178546321) (lf 132505178546321)) (lf 7852679221)))) (node (node (node (node (lf 1597575) (lf 974953) (lf 1597575) (lf 1597575)) (node (lf 1302559) (lf 810743601377476654) (lf 1302559) (lf 1302559)) (node (lf 106115288719529) (lf 8265060166213724373022) (lf 106115288719529) (lf 106115288719529)) (node (lf 103367511432038389123694614) (lf 81373255860236) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 84122371432581) (lf 3162391) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112241161) (lf 963856091828633616) (lf 57727112241161) (lf 57727112241161)) (node (lf 175926223028284) (lf 8855337970971087274030) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990885) (lf 12349374500) (lf 1990885) (lf 1990885))) (node (node (lf 87420906365063) (lf 3342663) (lf 87420906365063) (lf 87420906365063)) (node (lf 6936768500368374268044) (lf 711652309645639704) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120453641) (lf 1008923970718318676) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789159081) (lf 135256305746036) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 810733704834072708) (lf 1080971122617221136) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7717953587) (lf 1008900885000749100) (lf 7717953587) (lf 7717953587)) (node (lf 8707854109071898083468) (lf 16509788278) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856946257))) (node (node (node (lf 4630683653) (lf 17249001711) (lf 4630683653) (lf 4630683653)) (node (lf 1368227) (lf 1008906383028650038) (lf 1368227) (lf 1368227)) (node (lf 516147) (lf 864783493069537320) (lf 516147) (lf 516147)) (node (lf 712729) (lf 828752500785184780) (lf 712729) (lf 712729))) (node (node (lf 80396297311661228071944203) (lf 3326245) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 97318121808009) (lf 774698306382430224) (lf 97318121808009) (lf 97318121808009)) (node (lf 1153027620096901296) (lf 918833285667848244) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047258149) (lf 130853024677926) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361898509) (lf 3514795) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318524510375) (lf 783709903683698712) (lf 97318524510375) (lf 97318524510375)) (node (lf 110514274869385) (lf 738675560435449868) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 1044936279626416164) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879251) (lf 105563585773603) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740197) (lf 1008906382558887990) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 1071947981182058534) (lf 53331750395977) (lf 53331750395977)) (lf 132507191877809))) (node (node (node (lf 2617319431) (lf 17248952513) (lf 2617319431) (lf 2617319431)) (node (lf 125905692565637) (lf 112163272949836) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362575925) (lf 810742496564248620) (lf 4362575925) (lf 4362575925)) (node (lf 104576584825608356753915930) (lf 129751902421006) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 95117487743115) (lf 3375413) (lf 95117487743115) (lf 95117487743115)) (node (lf 7181017131) (lf 8265006115321614434320) (lf 7181017131) (lf 7181017131)) (node (lf 97926681115941660810297348) (lf 1080963973643927606) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 15570763880) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 792713258540826760) (lf 3244399) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8781505959783715651726) (lf 8265006119719660945432) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1679563) (lf 101165002088468) (lf 1679563) (lf 1679563)) (node (lf 132507057823917) (lf 8560172046994641551398) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7896026205551489900690) (lf 878297595452440606) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9002857884217955877012) (lf 123155772080212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14027432081) (lf 1099009161364930670) (lf 14027432081) (lf 14027432081)) (lf 7986913395))) (node (node (node (lf 13355901063) (lf 3227913) (lf 13355901063) (lf 13355901063)) (node (lf 100617059377319) (lf 702645114417381392) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592287) (lf 1080958476085788716) (lf 4362592287) (lf 4362592287)) (node (lf 14832738461) (lf 17181081620) (lf 14832738461) (lf 14832738461))) (node (node (lf 7526974222789667537028) (lf 3440961) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11068316684945203691532) (lf 8855446040869469945872) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12027736550504384708614) (lf 8855446067257749012544) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 135253218738246) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801122309) (lf 3416479) (lf 46732801122309) (lf 46732801122309)) (node (lf 106114751766673) (lf 8855446045267516456984) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724082829) (lf 1441915) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194347) (lf 1153035866970128452) (lf 16175194347) (lf 16175194347))) (node (node (lf 101165338640520) (lf 878297596123529256) (lf 101165338640520) (lf 101165338640520)) (node (lf 101717107859607) (lf 8264952079822667284510) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309215443) (lf 792723703497785352) (lf 16309215443) (lf 16309215443)) (lf 13724904574675183108148))))) (node (node (node (node (node (lf 155653) (lf 7986896951) (lf 155653) (lf 155653)) (node (lf 1286299) (lf 963862690173468712) (lf 1286299) (lf 1286299)) (node (lf 135802505322663) (lf 864777995511398430) (lf 135802505322663) (lf 135802505322663)) (node (lf 5704818709) (lf 1044931879700856840) (lf 5704818709) (lf 5704818709))) (node (node (lf 40134926016521) (lf 3293453) (lf 40134926016521) (lf 40134926016521)) (node (lf 127004935774343) (lf 7895891089861657165840) (lf 127004935774343) (lf 127004935774343)) (node (lf 12953575599) (lf 8264952088618760306734) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 12349259798) (lf 1843297) (lf 1843297))) (node (node (lf 1171471) (lf 3178821) (lf 1171471) (lf 1171471)) (node (lf 97318390292645) (lf 864776900563173400) (lf 97318390292645) (lf 97318390292645)) (node (lf 118210990497927) (lf 1008916274136907848) (lf 118210990497927) (lf 118210990497927)) (node (lf 9076870068535266164902) (lf 17181573200) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321931657363) (lf 756694357259911184) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030800529) (lf 86871888265246) (lf 132503030800529) (lf 132503030800529)) (node (lf 130306155323589) (lf 13288824902) (lf 130306155323589) (lf 130306155323589)) (lf 16175194287))) (node (node (node (lf 1597587) (lf 17248985325) (lf 1597587) (lf 1597587)) (node (lf 10551960982613777399822) (lf 918829992434565166) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 101716973658265) (lf 8855401012569777553438) (lf 101716973658265) (lf 101716973658265)) (node (lf 135254360342726) (lf 12349177868) (lf 135254360342726) (lf 135254360342726))) (node (node (lf 110511187435657) (lf 3359007) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318121824421) (lf 7379409277394614468624) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691389105) (lf 1008901980485746734) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892547) (lf 129753378816036) (lf 1892547) (lf 1892547))) (node (node (lf 11745239183) (lf 3244369) (lf 11745239183) (lf 11745239183)) (node (lf 8707709976289488437388) (lf 7379454317788934766616) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 57729796874309) (lf 10402988040) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110232232) (lf 9002758795676143108132) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 30238650343447) (lf 918823944382414872) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388627) (lf 95667981287470) (lf 12282388627) (lf 12282388627)) (node (lf 14027382927) (lf 747687706351681572) (lf 14027382927) (lf 14027382927)) (lf 1657386792662138960))) (node (node (node (lf 13221568645) (lf 140753999085758) (lf 13221568645) (lf 13221568645)) (node (lf 55528894341157) (lf 1008911876090232867) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548467) (lf 8855337967672552390696) (lf 1548467) (lf 1548467)) (node (lf 696345) (lf 101166882062348) (lf 696345) (lf 696345))) (node (node (lf 13624270987) (lf 3326247) (lf 13624270987) (lf 13624270987)) (node (lf 101716705222793) (lf 8855220860888101011472) (lf 101716705222793) (lf 101716705222793)) (node (lf 1614019) (lf 7379562420672666271798) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 13288996934) (lf 6778560549) (lf 6778560549))) (node (node (lf 1225023080250851336) (lf 3342691) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 131403519221927) (lf 7527082313574408159256) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455598217) (lf 1044920335097200652) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429734148749317144652) (lf 8560172045895129923620) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 118207768879239) (lf 10940022868) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702322573461) (lf 963875883843240000) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843418129) (lf 127555698122856) (lf 62127843418129) (lf 62127843418129)) (lf 141303419347121))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (node (lf 8412526037914533249156) (lf 1080976071694614604) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559197) (lf 8855256905078282829868) (lf 12953559197) (lf 12953559197)) (node (lf 1728667) (lf 9002749776382260445198) (lf 1728667) (lf 1728667))) (node (node (lf 86321394720901) (lf 3408183) (lf 86321394720901) (lf 86321394720901)) (node (lf 15772000427) (lf 8265042144118633463824) (lf 15772000427) (lf 15772000427)) (node (lf 125907840311429) (lf 900825484228100160) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986864231) (lf 2097336) (lf 7986864231) (lf 7986864231))) (node (node (lf 1543675923) (lf 3539313) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526737) (lf 8265042148516679974936) (lf 97318524526737) (lf 97318524526737)) (node (lf 1679437) (lf 738672804676984854) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 134152768061556) (lf 15906676909) (lf 15906676909))) (node (node (lf 13745439023113) (lf 900809546275553310) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424633258007) (lf 8264898036627138740254) (lf 65424633258007) (lf 65424633258007)) (node (lf 15101206673) (lf 78074452492296) (lf 15101206673) (lf 15101206673)) (lf 16443662515)))) (node (node (node (node (lf 1138821) (lf 16577880247) (lf 1138821) (lf 1138821)) (node (lf 103914386137229) (lf 810742501865848876) (lf 103914386137229) (lf 103914386137229)) (node (lf 9076653869361651925142) (lf 7527172388865490616350) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 8560172030501967134728) (lf 1761367) (lf 1761367))) (node (node (lf 79791760605869320014209030) (lf 3375377) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8486322024707362447522) (lf 756690508969213968) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12819292319) (lf 8855256906177794457646) (lf 12819292319) (lf 12819292319)) (node (lf 17181712604) (lf 135249997512726) (lf 17181712604) (lf 17181712604))) (node (node (lf 25840603750407) (lf 3293509) (lf 25840603750407) (lf 25840603750407)) (node (lf 130303739125901) (lf 963856092365504536) (lf 130303739125901) (lf 130303739125901)) (node (lf 1646665) (lf 8855446071655795523656) (lf 1646665) (lf 1646665)) (node (lf 7584161893) (lf 17181769832) (lf 7584161893) (lf 7584161893))) (node (node (lf 99516339658901) (lf 900827137522073616) (lf 99516339658901) (lf 99516339658901)) (node (lf 8855234388183685070992) (lf 92369446404136) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 121509793800333) (lf 15838961772) (lf 121509793800333) (lf 121509793800333)) (lf 16040943791))) (node (node (node (lf 1409359877) (lf 17248919741) (lf 1409359877) (lf 1409359877)) (node (lf 87421510402190) (lf 963877534318641198) (lf 87421510402190) (lf 87421510402190)) (node (lf 864792845495992472) (lf 7084333443002902364200) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1108003719927611542) (lf 127552744914956) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 7379382255801213173892) (lf 3490079) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222823) (lf 8855148803294062952464) (lf 101716705222823) (lf 101716705222823)) (node (lf 141300197728433) (lf 8264961099116549947444) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925283) (lf 17181212708) (lf 1925283) (lf 1925283))) (node (node (lf 96217938911367) (lf 3391835) (lf 96217938911367) (lf 96217938911367)) (node (lf 61027123585063) (lf 6641602569237720039448) (lf 61027123585063) (lf 61027123585063)) (node (lf 57729259970569) (lf 1044920334828765192) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 891809494249029668) (lf 7315742763) (lf 7315742763))) (node (node (lf 30238650327047) (lf 1008889885857701912) (lf 30238650327047) (lf 30238650327047)) (node (lf 29140480991253) (lf 900818891990171700) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040648847) (lf 1044925283906158628) (lf 16040648847) (lf 16040648847)) (lf 132507192107217))) (node (node (node (lf 11074183301) (lf 2105585) (lf 11074183301) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 918844288233209928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564843) (lf 963862685006069800) (lf 1564843) (lf 1564843)) (node (lf 778333) (lf 90169483231246) (lf 778333) (lf 778333))) (node (node (lf 42332338626571) (lf 3375405) (lf 42332338626571) (lf 42332338626571)) (node (lf 6789194545579406164104) (lf 819734302656217104) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1613893) (lf 7527172402059630149686) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 15973351534) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697059469) (lf 3342697) (lf 114908697059469) (lf 114908697059469)) (node (lf 96218744414351) (lf 7084369463003828371480) (lf 96218744414351) (lf 96218744414351)) (node (lf 936859236700815496) (lf 96767426281486) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507057873101) (lf 9076680879959936892964) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118209782145171) (lf 123156242333792) (lf 118209782145171) (lf 118209782145171)) (node (lf 134702591025301) (lf 109961632448584) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192721) (lf 891820486613844036) (lf 62128917192721) (lf 62128917192721)) (lf 132506789224625))) (node (node (node (lf 10134560903) (lf 3350935) (lf 10134560903) (lf 10134560903)) (node (lf 30239724199943) (lf 123151745450051) (lf 30239724199943) (lf 30239724199943)) (node (lf 1548469) (lf 900814489111822380) (lf 1548469) (lf 1548469)) (node (lf 6510321749) (lf 11812372500) (lf 6510321749) (lf 6510321749))) (node (node (lf 112710479126669) (lf 3359035) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417261) (lf 8265060158517142978576) (lf 1417261) (lf 1417261)) (node (lf 1026930679425286276) (lf 7896125303430559924288) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798631) (lf 130855037943876) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013723795) (lf 3162487) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849705) (lf 8265060162915189489688) (lf 132503030849705) (lf 132503030849705)) (node (lf 44535388872717) (lf 96767090581526) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 1044949475108126800) (lf 1957999) (lf 1957999))) (node (node (lf 84122774184073) (lf 86867056287774) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512784544503578646) (lf 7895981169550786134046) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709085556881) (lf 12349145096) (lf 123709085556881) (lf 123709085556881)) (lf 1108019665060905138)))) (node (node (node (node (lf 1138823) (lf 1112522164304265398) (lf 1138823) (lf 1138823)) (node (lf 990895282651873428) (lf 1008900885470511148) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115288719541) (lf 8855337962174994251806) (lf 106115288719541) (lf 106115288719541)) (node (lf 5839052823) (lf 1153035862943596552) (lf 5839052823) (lf 5839052823))) (node (node (lf 92919001325703) (lf 3522833) (lf 92919001325703) (lf 92919001325703)) (node (lf 1384489) (lf 900805697045331984) (lf 1384489) (lf 1384489)) (node (lf 1564831) (lf 8265006131814288850990) (lf 1564831) (lf 1564831)) (node (lf 106994141370981130044981282) (lf 140749300744214) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 87420906365067) (lf 3227975) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915728511117) (lf 7084261376612771282968) (lf 103915728511117) (lf 103915728511117)) (node (lf 40136939708425) (lf 8265105227498765598796) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 134156391448686) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 702645114753925252) (lf 1008895936393117712) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1466419) (lf 864785696924631084) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 16375832692) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1958063))) (node (node (node (lf 2483134469) (lf 140753864720572) (lf 2483134469) (lf 2483134469)) (node (lf 303139) (lf 963869287243235380) (lf 303139) (lf 303139)) (node (lf 516157) (lf 7379517376979811090472) (lf 516157) (lf 516157)) (node (lf 794711) (lf 135249326424076) (lf 794711) (lf 794711))) (node (node (lf 7379454317793767399556) (lf 3227941) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128105521160359) (lf 8264898028930557345808) (lf 128105521160359) (lf 128105521160359)) (node (lf 1153027620231151800) (lf 900818887158333492) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 114360350015526) (lf 1876069) (lf 1876069))) (node (node (lf 6420178585566483398790) (lf 3408225) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11142328842320922066958) (lf 7895981166252251250712) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7047028745) (lf 9395462156) (lf 7047028745) (lf 7047028745)) (node (lf 15906726059) (lf 1107982276363206692) (lf 15906726059) (lf 15906726059))) (node (node (lf 84023517546408279781031942) (lf 95668451639342) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11363716799950764785700) (lf 1080962877085319220) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 130855843971214) (lf 882796796832153638) (lf 130855843971214) (lf 130855843971214)) (lf 132507192074417))) (node (node (node (lf 1105927) (lf 17248952513) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 1080973869248479267) (lf 125906229469349) (lf 125906229469349)) (node (lf 1400987) (lf 7379481350381815316524) (lf 1400987) (lf 1400987)) (node (lf 778315) (lf 108861181181966) (lf 778315) (lf 778315))) (node (node (lf 9887797105876965343236) (lf 3522861) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8560118009301034107016) (lf 7527136352371890192400) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 97926681115943860034904130) (lf 8265060179407863906358) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547845) (lf 13154844740) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697043081) (lf 3309933) (lf 114908697043081) (lf 114908697043081)) (node (lf 7010555477762724118670) (lf 7527136356769936703512) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1044949476249731208) (lf 738675560972320788) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307900154029) (lf 101166882275366) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 118209782145159) (lf 756694358199435294) (lf 118209782145159) (lf 118209782145159)) (node (lf 9002857885867424759972) (lf 1008918477186793548) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432137) (lf 1044943975603830854) (lf 14027432137) (lf 14027432137)) (lf 9445818464107209818288))) (node (node (node (lf 11208351879) (lf 3547567) (lf 11208351879) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 1008923970718318659) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564735) (lf 8265060173910305767468) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 127553281785876) (lf 1843421) (lf 1843421))) (node (node (lf 112711552835717) (lf 3350935) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538124849165) (lf 1080943082922999824) (lf 33538124849165) (lf 33538124849165)) (node (lf 12027664485213765386246) (lf 1008911876090396736) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257863) (lf 127556637229126) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 106114751766697) (lf 1080947480969510936) (lf 106114751766697) (lf 106114751766697)) (node (lf 100344827885064449117683724) (lf 11141341222) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13503521126143666995246) (lf 7674737355146901635140) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 84122707067016) (lf 1008893184392585246) (lf 84122707067016) (lf 84122707067016)) (node (lf 101717107957911) (lf 7895990176750040891422) (lf 101717107957911) (lf 101717107957911)) (node (lf 132506252353681) (lf 130851011411976) (lf 132506252353681) (lf 132506252353681)) (lf 64329148440629)))) (node (node (node (node (lf 1204363) (lf 958569) (lf 1204363) (lf 1204363)) (node (lf 52228882882575) (lf 819750800632234030) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115288719513) (lf 963857187447930910) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116164807) (lf 6051207673089068548108) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 92919001325701) (lf 3211543) (lf 92919001325701) (lf 92919001325701)) (node (lf 57727112224777) (lf 1008892088102420496) (lf 57727112224777) (lf 57727112224777)) (node (lf 175926223028284) (lf 918829987132964910) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876163) (lf 107763145932836) (lf 1876163) (lf 1876163))) (node (node (lf 96216999387271) (lf 3391821) (lf 96216999387271) (lf 96216999387271)) (node (lf 8707709976289488486564) (lf 7895918115857467949080) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028807) (lf 1080981565829988436) (lf 7047028807) (lf 7047028807)) (node (lf 1080992019110461640) (lf 17181868148) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 810733705035423876) (lf 89620667891736) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 7717969971) (lf 1080958479038808108) (lf 7717969971) (lf 7717969971)) (node (lf 14027415751) (lf 2097179) (lf 14027415751) (lf 14027415751)) (lf 62129856913489))) (node (node (node (lf 4630814725) (lf 17249001663) (lf 4630814725) (lf 4630814725)) (node (lf 1400995) (lf 1008906378532118582) (lf 1400995) (lf 1400995)) (node (lf 516139) (lf 8265006128515753967656) (lf 516139) (lf 516139)) (node (lf 6510256201) (lf 7231862344203410636812) (lf 6510256201) (lf 6510256201))) (node (node (lf 9597722763) (lf 3162407) (lf 9597722763) (lf 9597722763)) (node (lf 128104984289445) (lf 7895981161854204739600) (lf 128104984289445) (lf 128104984289445)) (node (lf 565315) (lf 8265060178308352278580) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 135251071254566) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361898505) (lf 3539297) (lf 44531361898505) (lf 44531361898505)) (node (lf 97318524510351) (lf 7895990173451506008088) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107132035271) (lf 96767426265100) (lf 128107132035271) (lf 128107132035271)) (node (lf 62129722712141) (lf 1062950678135930916) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 87421443301511) (lf 105564056289344) (lf 87421443301511) (lf 87421443301511)) (node (lf 101716973740181) (lf 1080963976596946998) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843418185) (lf 12349472795) (lf 62127843418185) (lf 62127843418185)) (lf 141303419347177))) (node (node (node (lf 4764803079) (lf 17248821441) (lf 4764803079) (lf 4764803079)) (node (lf 125906229436549) (lf 963882481382768716) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362575917) (lf 8264952087519248678956) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 130851414065166) (lf 1810643) (lf 1810643))) (node (node (lf 112709673787531) (lf 3391797) (lf 112709673787531) (lf 112709673787531)) (node (lf 3154468875) (lf 8855301925681393827856) (lf 3154468875) (lf 3154468875)) (node (lf 97926681115943859833552900) (lf 8265105215404137693238) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 15839199340) (lf 1892455) (lf 1892455))) (node (node (lf 936828446616682632) (lf 3285391) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8781505959783715618958) (lf 8855301930079440338968) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15772262603) (lf 101165472841748) (lf 15772262603) (lf 15772262603)) (node (lf 16175177933) (lf 107764488994884) (lf 16175177933) (lf 16175177933))) (node (node (lf 7896026202252887867526) (lf 810737553727979550) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424645268) (lf 131951865233492) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101206729) (lf 1108016360619688046) (lf 15101206729) (lf 15101206729)) (lf 7852679219))) (node (node (node (lf 13356032135) (lf 3293449) (lf 13356032135) (lf 13356032135)) (node (lf 96218610196615) (lf 5829855753602429288464) (lf 96218610196615) (lf 96218610196615)) (node (lf 4228309039) (lf 8265105209906579554348) (lf 4228309039) (lf 4228309039)) (node (lf 1810589) (lf 792723704303091732) (lf 1810589) (lf 1810589))) (node (node (lf 7527046280383705464964) (lf 3473729) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068532865973856059428) (lf 711654513232298008) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14430052551) (lf 918844280784126024) (lf 14430052551) (lf 14430052551)) (node (lf 16040911015) (lf 17181491270) (lf 16040911015) (lf 16040911015))) (node (node (lf 10182836929063844724740) (lf 3383707) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 132504104607917) (lf 774706007795662878) (lf 132504104607917) (lf 132504104607917)) (node (lf 130305886871749) (lf 1507355) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194347) (lf 1153049061109858372) (lf 16175194347) (lf 16175194347))) (node (node (lf 101165338624136) (lf 810740302842593320) (lf 101165338624136) (lf 101165338624136)) (node (lf 135802102669479) (lf 7896026205547059920926) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 828752500516749320) (lf 14430134419) (lf 14430134419)) (lf 16443662517))))) (node (node (node (node (node (lf 155659) (lf 7986667575) (lf 155659) (lf 155659)) (node (lf 1302683) (lf 1008898686447255592) (lf 1302683) (lf 1302683)) (node (lf 135801968320663) (lf 7896071241543333707806) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852433429) (lf 1044936277747367944) (lf 7852433429) (lf 7852433429))) (node (node (lf 79791760533807327459983364) (lf 3162383) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059360903) (lf 8264825971336519286800) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575583) (lf 7084369475098456277038) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348688) (lf 108861718052886) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 17043571204107) (lf 3195205) (lf 17043571204107) (lf 17043571204107)) (node (lf 97318390292621) (lf 900805697582202904) (lf 97318390292621) (lf 97318390292621)) (node (lf 15503909063) (lf 1080973869248577608) (lf 15503909063) (lf 15503909063)) (node (lf 1908841) (lf 129757942218856) (lf 1908841) (lf 1908841))) (node (node (lf 99516071190675) (lf 783715955024183312) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607889) (lf 963857192145567774) (lf 132504104607889) (lf 132504104607889)) (node (lf 114912724033677) (lf 13959913552) (lf 114912724033677) (lf 114912724033677)) (lf 16175194287))) (node (node (node (lf 7158066364012550996100) (lf 17248985309) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 86441664369572064459407374) (lf 95668451049518) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115288604825) (lf 8855446048566051340318) (lf 106115288604825) (lf 106115288604825)) (node (lf 118211594469526) (lf 107761535320076) (lf 118211594469526) (lf 118211594469526))) (node (node (lf 110512261177481) (lf 3408159) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168335525) (lf 711647911599128592) (lf 101716168335525) (lf 101716168335525)) (node (lf 141300197744825) (lf 8265105211006091182126) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892515) (lf 130852890460196) (lf 1892515) (lf 1892515))) (node (node (lf 96217938911371) (lf 3391829) (lf 96217938911371) (lf 96217938911371)) (node (lf 1433647) (lf 756688305919426584) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 738675560167014408) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080992018976014504) (lf 9076545771971115532324) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 47830836387863) (lf 83568521404440) (lf 47830836387863) (lf 47830836387863)) (node (lf 16308953267) (lf 963865988238589998) (lf 16308953267) (lf 16308953267)) (node (lf 16040730767) (lf 101166076878884) (lf 16040730767) (lf 16040730767)) (lf 1657386792527921232))) (node (node (node (lf 10000375941) (lf 17181884606) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414894044227608610) (lf 1008911880586788928) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1548459) (lf 918826688598081576) (lf 1548459) (lf 1548459)) (node (lf 794697) (lf 1044931879969292300) (lf 794697) (lf 794697))) (node (node (lf 7453250302387237781643) (lf 3375401) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128105521225897) (lf 8264952072126085890064) (lf 128105521225897) (lf 128105521225897)) (node (lf 1630403) (lf 864791189650931766) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 13960085584) (lf 15906709733) (lf 15906709733))) (node (node (lf 1225023080250834952) (lf 3178857) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 105015240155279) (lf 810731501447970840) (lf 105015240155279) (lf 105015240155279)) (node (lf 128106595131529) (lf 10403037198) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016382146554406048989228) (lf 8707745998485074772004) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118209782161559) (lf 10469670979) (lf 118209782161559) (lf 118209782161559)) (node (lf 103916265447589) (lf 1008911880117026880) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192777) (lf 130854233006190) (lf 62128917192777) (lf 62128917192777)) (lf 132507057660081))) (node (node (node (lf 4764917767) (lf 3227907) (lf 4764917767) (lf 4764917767)) (node (lf 8412526040113556504708) (lf 1080976073842098252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581245) (lf 864785692092792876) (lf 1581245) (lf 1581245)) (node (lf 1663131) (lf 9076536752677232869390) (lf 1663131) (lf 1663131))) (node (node (lf 95117487743109) (lf 3424567) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745452171) (lf 8855337954478412857360) (lf 11745452171) (lf 11745452171)) (node (lf 1026932878649893058) (lf 8265042170506912530496) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449927751) (lf 108864805060676) (lf 7449927751) (lf 7449927751))) (node (node (lf 10134659219) (lf 3359091) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 8855337958876459368472) (lf 132503030849709) (lf 132503030849709)) (node (lf 44535388921925) (lf 738675561106538518) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307497500845) (lf 17181376688) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1677910037) (lf 900806791725080606) (lf 1677910037) (lf 1677910037)) (node (lf 65424633159703) (lf 7379472335485979164702) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948497) (lf 90169080578056) (lf 16174948497) (lf 16174948497)) (lf 16577880275)))) (node (node (node (node (lf 1204357) (lf 16577781975) (lf 1204357) (lf 1204357)) (node (lf 121506572181645) (lf 864785697394393132) (lf 121506572181645) (lf 121506572181645)) (node (lf 9076626847213796245654) (lf 900806792530427934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5839151175) (lf 1153029265873731592) (lf 5839151175) (lf 5839151175))) (node (node (lf 79791760605869320014209028) (lf 3408145) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8486285992611741450374) (lf 783712106733486096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1564855) (lf 7379562416274619760686) (lf 1564855) (lf 1564855)) (node (lf 140752589652176) (lf 6125057705276382412822) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 9961376916589078724614) (lf 3342661) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 103915728511141) (lf 1008892088639291416) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453701) (lf 963882476215369804) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584161865) (lf 130857722298476) (lf 7584161865) (lf 7584161865))) (node (node (lf 99516071190661) (lf 918823943845543952) (lf 99516071190661) (lf 99516071190661)) (node (lf 8855301943827497320592) (lf 963862689703706664) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 130305886822541) (lf 15972810779) (lf 130305886822541) (lf 130305886822541)) (lf 1958119))) (node (node (node (lf 2483101701) (lf 16443613373) (lf 2483101701) (lf 2483101701)) (node (lf 104464276209814) (lf 1008901984982138926) (lf 104464276209814) (lf 104464276209814)) (node (lf 833265998702641304) (lf 783718699776720936) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510272597) (lf 129751768203276) (lf 6510272597) (lf 6510272597))) (node (node (lf 7379454313395251101828) (lf 3522847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824393) (lf 7379454313390888255504) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197695665) (lf 8855256909476329340980) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990851) (lf 11812519974) (lf 1990851) (lf 1990851))) (node (node (lf 10671480967) (lf 3539291) (lf 10671480967) (lf 10671480967)) (node (lf 61026049777679) (lf 7084324427007554584600) (lf 61026049777679) (lf 61026049777679)) (node (lf 7047094345) (lf 1098963530357309448) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133265261412394) (lf 1044931881579905060) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 47832447049751) (lf 89620802142238) (lf 47832447049751) (lf 47832447049751)) (node (lf 64324987412517) (lf 918833290499686452) (lf 64324987412517) (lf 64324987412517)) (node (lf 130855844004038) (lf 1071946881670430756) (lf 130855844004038) (lf 130855844004038)) (lf 132507192107185))) (node (node (node (lf 13221666949) (lf 2105569) (lf 13221666949) (lf 13221666949)) (node (lf 99517413531813) (lf 963880277192015939) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564827) (lf 1080956277062533160) (lf 1564827) (lf 1564827)) (node (lf 761931) (lf 91268994875406) (lf 761931) (lf 761931))) (node (node (lf 24740152582149) (lf 3391789) (lf 24740152582149) (lf 24740152582149)) (node (lf 8560118009301034123428) (lf 8264961079325340647440) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 46734412161093) (lf 900819986669961270) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 16376004724) (lf 16443613413) (lf 16443613413))) (node (node (lf 97316511015049) (lf 3359083) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403384971431) (lf 7527091320773662916632) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560226109437932765320) (lf 101165472792590) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057873069) (lf 8560181053094384680996) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615985488007) (lf 123155772080195) (lf 100615985488007) (lf 100615985488007)) (node (lf 134702859460757) (lf 1008916278163537992) (lf 134702859460757) (lf 134702859460757)) (node (lf 12396644407632368042000) (lf 936856485035114564) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 141303419117745))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 56628540203047) (lf 123158389325908) (lf 56628540203047) (lf 56628540203047)) (node (lf 12684992669) (lf 8265042159511796252716) (lf 12684992669) (lf 12684992669)) (node (lf 6510321741) (lf 12349243412) (lf 6510321741) (lf 6510321741))) (node (node (lf 112711552868493) (lf 3391803) (lf 112711552868493) (lf 112711552868493)) (node (lf 24741897609229) (lf 8855355968876922372112) (lf 24741897609229) (lf 24741897609229)) (node (lf 1026932878448541828) (lf 8265060184905422045248) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6912794663) (lf 135253084520516) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161207443) (lf 3252619) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783057) (lf 8855355973274968883224) (lf 106114751783057) (lf 106114751783057)) (node (lf 59928820162573) (lf 101165137092630) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856929839) (lf 1062977067757174888) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 101715094462613) (lf 107212987596830) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512780695877238806) (lf 8264916051025648255006) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 132505178579089) (lf 114358336749576) (lf 132505178579089) (lf 132505178579089)) (lf 2007157)))) (node (node (node (node (lf 1204359) (lf 7986913385) (lf 1204359) (lf 1204359)) (node (lf 990895282651873420) (lf 1008913530458210348) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 101717107974313) (lf 918821191039942686) (lf 101717107974313) (lf 101717107974313)) (node (lf 7986667543) (lf 1153049057083326472) (lf 7986667543) (lf 7986667543))) (node (node (lf 110511187370119) (lf 3195157) (lf 110511187370119) (lf 110511187370119)) (node (lf 22542605918217) (lf 918820095554846736) (lf 22542605918217) (lf 22542605918217)) (node (lf 1581121) (lf 7896107279136445759534) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 91270471270436) (lf 1892581) (lf 1892581))) (node (node (lf 96216999387275) (lf 3260743) (lf 96216999387275) (lf 96216999387275)) (node (lf 130304007577741) (lf 7379409281792660979736) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436416071) (lf 8855401037858544992332) (lf 5436416071) (lf 5436416071)) (node (lf 132506789388457) (lf 135255903092846) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 810733705035423890) (lf 1008885487811190800) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3691421747) (lf 918828892453175340) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 16509747227) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1974385))) (node (node (node (lf 4630618117) (lf 140753327849660) (lf 4630618117) (lf 4630618117)) (node (lf 319523) (lf 1008905283517022260) (lf 319523) (lf 319523)) (node (lf 499763) (lf 8264961092519480180776) (lf 499763) (lf 499763)) (node (lf 6510272537) (lf 17181016076) (lf 6510272537) (lf 6510272537))) (node (node (lf 1006739467) (lf 3260709) (lf 1006739467) (lf 1006739467)) (node (lf 128104447402121) (lf 6641602564839673528336) (lf 128104447402121) (lf 128104447402121)) (node (lf 1153027620231151792) (lf 8265042163909842763828) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315726437) (lf 127554489745446) (lf 7315726437) (lf 7315726437))) (node (node (lf 1187857) (lf 3473761) (lf 1187857) (lf 1187857)) (node (lf 11142328850567594852366) (lf 8264916047727113371672) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912455614661) (lf 10403020812) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943787) (lf 140749300858916) (lf 16040943787) (lf 16040943787))) (node (node (lf 87421443301523) (lf 98966986522676) (lf 87421443301523) (lf 87421443301523)) (node (lf 11363716799950764785684) (lf 900819991501799478) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 130855441318030) (lf 891803996086911014) (lf 130855441318030) (lf 130855441318030)) (lf 141303419363537))) (node (node (node (lf 1006706695) (lf 17248821441) (lf 1006706695) (lf 1006706695)) (node (lf 99517413499013) (lf 1080973874818842696) (lf 99517413499013) (lf 99517413499013)) (node (lf 855787295240175770) (lf 7895990184446622285868) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1007711) (lf 114358739402766) (lf 1007711) (lf 1007711))) (node (node (lf 81000834017446539126980612) (lf 3359023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 864770298930003984) (lf 1400875) (lf 1400875)) (node (lf 97926090784102505085681668) (lf 8855355989767643299894) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547813) (lf 13289062470) (lf 16443547813) (lf 16443547813))) (node (node (lf 114910844559501) (lf 3162479) (lf 114910844559501) (lf 114910844559501)) (node (lf 8781505959783715651750) (lf 864774696976515096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1663051) (lf 747682760227078164) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 1044931881714122790) (lf 16175177957) (lf 16175177957))) (node (node (lf 6715326495144419672198) (lf 774708756708950046) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002857885867424759956) (lf 1080976071224852556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206733) (lf 1044949473161969744) (lf 15101206733) (lf 15101206733)) (lf 9445818464106941382832))) (node (node (node (lf 13355835527) (lf 3178761) (lf 13355835527) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 1080987066810892384) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362592311) (lf 963864884029325356) (lf 4362592311) (lf 4362592311)) (node (lf 15101304989) (lf 130851816718356) (lf 15101304989) (lf 15101304989))) (node (node (lf 112711552966797) (lf 3375425) (lf 112711552966797) (lf 112711552966797)) (node (lf 59927477723173) (lf 8265105194513416765456) (lf 59927477723173) (lf 59927477723173)) (node (lf 12027736542807803314182) (lf 1080969471202066496) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257831) (lf 130855172161606) (lf 15638257831) (lf 15638257831))) (node (node (lf 46732801122323) (lf 3187075) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318390276241) (lf 8265105198911463276568) (lf 97318390276241) (lf 97318390276241)) (node (lf 100344827939109294114947084) (lf 1441819) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648379043718676526) (lf 8560181070686570725444) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 101165338640532) (lf 774711505823563816) (lf 101165338640532) (lf 101165338640532)) (node (lf 135802102669491) (lf 8264925058224903012382) (lf 135802102669491) (lf 135802102669491)) (node (lf 8855446076609772716176) (lf 135249057988616) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 7852564533)))) (node (node (node (node (lf 1335435) (lf 206716105818216) (lf 1335435) (lf 1335435)) (node (lf 10551816850382935736334) (lf 878301994572759086) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 101717107875993) (lf 1008893184392724510) (lf 101717107875993) (lf 101717107875993)) (node (lf 118211661586583) (lf 90169349013516) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 110511187370117) (lf 3277079) (lf 110511187370117) (lf 110511187370117)) (node (lf 1333122667058085924) (lf 1080949682140479504) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 175926223028284) (lf 7896125293534955274286) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876131) (lf 108862657576996) (lf 1876131) (lf 1876131))) (node (node (lf 9731956871) (lf 3457357) (lf 9731956871) (lf 9731956871)) (node (lf 8707655931444491223180) (lf 8264852997332330070040) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 4899528713) (lf 1080987063388209236) (lf 4899528713) (lf 4899528713)) (node (lf 1080992019110461608) (lf 17181884534) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1237015) (lf 774708756306296856) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 810743600907714606) (lf 12282405043) (lf 12282405043)) (node (lf 16040730827) (lf 2097307) (lf 16040730827) (lf 16040730827)) (lf 62129722695761))) (node (node (node (lf 9463472261) (lf 17248936127) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 1080963977066709046) (lf 1466531) (lf 1466531)) (node (lf 417835) (lf 900812290088566824) (lf 417835) (lf 417835)) (node (lf 794709) (lf 8707601870102859120652) (lf 794709) (lf 794709))) (node (node (lf 11476770955) (lf 3211559) (lf 11476770955) (lf 11476770955)) (node (lf 101716168319113) (lf 8264916043329066860560) (lf 101716168319113) (lf 101716168319113)) (node (lf 581699) (lf 1008905279020630068) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 17181229094) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361882121) (lf 3162467) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403519221931) (lf 8264925054926368129048) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912455614601) (lf 101165472776204) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722662989) (lf 1098979475154960420) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 100615985504407) (lf 107215269888064) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702591025331) (lf 900825489059938368) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535388905489) (lf 12349472891) (lf 44535388905489) (lf 44535388905489)) (lf 132507057856721))) (node (node (node (lf 1543626759) (lf 3162371) (lf 1543626759) (lf 1543626759)) (node (lf 6641602578041397330052) (lf 1008918477656555596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4094074925) (lf 8855247897879028072492) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 135249460641806) (lf 1810635) (lf 1810635))) (node (node (lf 95118293049483) (lf 3424565) (lf 95118293049483) (lf 95118293049483)) (node (lf 7181033515) (lf 7527172381168909221904) (lf 7181033515) (lf 7181033515)) (node (lf 125907840344261) (lf 8855401025763917086774) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 15973417070) (lf 7449944167) (lf 7449944167))) (node (node (lf 936845489248256140) (lf 3375473) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8781505959233624260750) (lf 7527172385566955733016) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 13758980235) (lf 101165002874900) (lf 13758980235) (lf 13758980235)) (node (lf 16175177901) (lf 127555698294888) (lf 16175177901) (lf 16175177901))) (node (node (lf 7896026205551489900678) (lf 819744752982736926) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 1008923974744932438) (lf 1499191) (lf 1499191)) (node (lf 16174948553) (lf 140753461272686) (lf 16174948553) (lf 16174948553)) (lf 111830139851395719213236274))) (node (node (node (lf 7305658333200028598407) (lf 3326217) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127005338443943) (lf 6641512492847125954576) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228309023) (lf 8855401020266358947884) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 8560027921910960783380) (lf 6510338135) (lf 6510338135))) (node (node (lf 7527046286980976582794) (lf 3506497) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11068532857727317475340) (lf 774704908015599640) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15503794375) (lf 8265060189303468556360) (lf 15503794375) (lf 15503794375)) (node (lf 16577781959) (lf 127557308317776) (lf 16577781959) (lf 16577781959))) (node (node (lf 10182981059645284720658) (lf 734170311808974864) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 132503030833297) (lf 810734804814692382) (lf 132503030833297) (lf 132503030833297)) (node (lf 112713566560397) (lf 1507483) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 1153049061915164752) (lf 16175194343) (lf 16175194343))) (node (node (lf 1269787) (lf 864783498371137576) (lf 1269787) (lf 1269787)) (node (lf 135802102669463) (lf 8264961087021922041886) (lf 135802102669463) (lf 135802102669463)) (node (lf 1089988771729391762) (lf 792724803009429512) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16443547829))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13798700558169410289718) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1269907) (lf 1080956280485314600) (lf 1269907) (lf 1269907)) (node (lf 7010591510958326464662) (lf 8265006123018195828766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135043605) (lf 7305793433487435923464) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 79791760605864921497911300) (lf 3211535) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875364007) (lf 8855121781696298680336) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581247) (lf 7379517380278345973806) (lf 1581247) (lf 1581247)) (node (lf 141302345474257) (lf 114359276273686) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 17043571204103) (lf 3227973) (lf 17043571204103) (lf 17043571204103)) (node (lf 130304007577771) (lf 918820096091717656) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430036103) (lf 8265105225299742343240) (lf 14430036103) (lf 14430036103)) (node (lf 7584161895) (lf 130857453863016) (lf 7584161895) (lf 7584161895))) (node (node (lf 99516339626131) (lf 819744752043212816) (lf 99516339626131) (lf 99516339626131)) (node (lf 7084346957107568115856) (lf 1008893188419354654) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 130306155323533) (lf 15570526312) (lf 130306155323533) (lf 130306155323533)) (lf 1958123))) (node (node (node (lf 1089541) (lf 17248985277) (lf 1089541) (lf 1089541)) (node (lf 105014031999119) (lf 95663149309998) (lf 105014031999119) (lf 105014031999119)) (node (lf 7084382990303170461848) (lf 774711500521963560) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 135254360342678) (lf 108861046964236) (lf 135254360342678) (lf 135254360342678))) (node (node (lf 110512261243017) (lf 3440927) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 7895918111459421437968) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197744817) (lf 8855401021365870575662) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990891) (lf 134151425392676) (lf 1990891) (lf 1990891))) (node (node (lf 10671480971) (lf 3490135) (lf 10671480971) (lf 10671480971)) (node (lf 25841409253391) (lf 8264898033328603856920) (lf 25841409253391) (lf 25841409253391)) (node (lf 7047028805) (lf 747682759421771784) (lf 7047028805) (lf 7047028805)) (node (lf 1925227) (lf 101166882258980) (lf 1925227) (lf 1925227))) (node (node (lf 47832447000599) (lf 107212584943640) (lf 47832447000599) (lf 47832447000599)) (node (lf 8929043885775664726162) (lf 1008901984512376878) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040681671) (lf 882795697320525860) (lf 16040681671) (lf 16040681671)) (lf 132507192107241))) (node (node (node (lf 11074117765) (lf 17181819070) (lf 11074117765) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 1008911876090257472) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1548443) (lf 8265060171711282511912) (lf 1548443) (lf 1548443)) (node (lf 794649) (lf 82472901722126) (lf 794649) (lf 794649))) (node (node (lf 1155085) (lf 3424553) (lf 1155085) (lf 1155085)) (node (lf 128104984289417) (lf 7084369458605781860368) (lf 128104984289417) (lf 128104984289417)) (node (lf 1663171) (lf 8265006136212335362102) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 15570698344) (lf 16443580645) (lf 16443580645))) (node (node (lf 79724190736521) (lf 3211625) (lf 79724190736521) (lf 79724190736521)) (node (lf 131404458762415) (lf 8264952076524132401176) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107132035209) (lf 9530466318) (lf 128107132035209) (lf 128107132035209)) (node (lf 13429720636300764741676) (lf 8781532974780047196196) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 100615985488019) (lf 13087506516) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973625493) (lf 1080969474155085888) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750363153) (lf 891820483057057819) (lf 53331750363153) (lf 53331750363153)) (lf 141303419314385))) (node (node (node (lf 4765048839) (lf 3293443) (lf 4765048839) (lf 4765048839)) (node (lf 1368103) (lf 117653516222531) (lf 1368103) (lf 1368103)) (node (lf 12685058221) (lf 7896071249239915102252) (lf 12685058221) (lf 12685058221)) (node (lf 120960373571738) (lf 90169885884436) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 112709673787525) (lf 3473719) (lf 112709673787525) (lf 112709673787525)) (node (lf 15772016811) (lf 918813494458548240) (lf 15772016811) (lf 15772016811)) (node (lf 918844288368394372) (lf 8855337980866691924032) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449927719) (lf 114362363281476) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013707411) (lf 3506547) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783081) (lf 918817892505059352) (lf 106114751783081) (lf 106114751783081)) (node (lf 51132727140421) (lf 738672810515529750) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906480301) (lf 936856486444400708) (lf 15906480301) (lf 15906480301))) (node (node (lf 1677910025) (lf 918823944785068062) (lf 1677910025) (lf 1677910025)) (node (lf 11437260579116744491030) (lf 7527046288075924013086) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 132505178579145) (lf 91268592222216) (lf 132505178579145) (lf 132505178579145)) (lf 16577880243)))) (node (node (node (node (lf 1335429) (lf 16577781943) (lf 1335429) (lf 1335429)) (node (lf 846763051944411276) (lf 918828892922937388) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9076653869361651826838) (lf 7896107270340352737310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376054855) (lf 8560181037701221892104) (lf 6376054855) (lf 6376054855))) (node (node (lf 84122371432583) (lf 3457297) (lf 84122371432583) (lf 84122371432583)) (node (lf 8486322021408760414342) (lf 810733704497758224) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12819226783) (lf 864786791604420654) (lf 12819226783) (lf 12819226783)) (node (lf 17181712592) (lf 792723704437309462) (lf 17181712592) (lf 17181712592))) (node (node (lf 9961448974183116652550) (lf 3162439) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318390243469) (lf 6346391613663047041048) (lf 97318390243469) (lf 97318390243469)) (node (lf 4899528773) (lf 1008918473160163404) (lf 4899528773) (lf 4899528773)) (node (lf 7584161833) (lf 135255768875116) (lf 7584161833) (lf 7584161833))) (node (node (lf 99516339626117) (lf 918841536031588368) (lf 99516339626117) (lf 99516339626117)) (node (lf 8855301943827497287824) (lf 1008898685977493544) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8707854109071898132676) (lf 15973179502) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040911023))) (node (node (node (lf 4630585349) (lf 140753864851676) (lf 4630585349) (lf 4630585349)) (node (lf 104464276209806) (lf 1080959579020197934) (lf 104464276209806) (lf 104464276209806)) (node (lf 864792845495894168) (lf 8264925063722461151272) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5839167561) (lf 130851279847436) (lf 5839167561) (lf 5839167561))) (node (node (lf 7379454317793297612932) (lf 3178789) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104984289447) (lf 756683907872915472) (lf 128104984289447) (lf 128104984289447)) (node (lf 869299194305118384) (lf 864790090139303988) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990819) (lf 12349390886) (lf 1990819) (lf 1990819))) (node (node (lf 11745222791) (lf 3318163) (lf 11745222791) (lf 11745222791)) (node (lf 11142112669538808283150) (lf 7527046284777389129752) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5436416009) (lf 1107970729612066824) (lf 5436416009) (lf 5436416009)) (node (lf 16040960235) (lf 1071953479344177188) (lf 16040960235) (lf 16040960235))) (node (node (lf 84023517438318590189256710) (lf 92369916756008) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 64324987297813) (lf 98966516170804) (lf 64324987297813) (lf 64324987297813)) (node (lf 114362766901390) (lf 140748495216676) (lf 114362766901390) (lf 114362766901390)) (lf 141303419363561))) (node (node (node (lf 13221798021) (lf 2105537) (lf 13221798021) (lf 13221798021)) (node (lf 125905692598437) (lf 963880284506996808) (lf 125905692598437) (lf 125905692598437)) (node (lf 1466539) (lf 8265105207707556298792) (lf 1466539) (lf 1466539)) (node (lf 1007709) (lf 11812323342) (lf 1007709) (lf 1007709))) (node (node (lf 42332338626565) (lf 3440941) (lf 42332338626565) (lf 42332338626565)) (node (lf 8560081976655523119240) (lf 8855256889685120040976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 55531042086981) (lf 8265042165009354391606) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676933) (lf 16510222454) (lf 15906676933) (lf 15906676933))) (node (node (lf 114910844559503) (lf 3195245) (lf 114910844559503) (lf 114910844559503)) (node (lf 131403384971407) (lf 8264961083723387158552) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044945627757707400) (lf 1044920335231418382) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726093) (lf 9076689887159191650340) (lf 15906726093) (lf 15906726093))) (node (node (lf 118208171532423) (lf 123158389817440) (lf 118208171532423) (lf 118208171532423)) (node (lf 134702322458773) (lf 112160655704140) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396716465226405969936) (lf 936856482887630916) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 9445818464107210014928))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (node (lf 88858040197222780681601030) (lf 1008923970718318627) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1548461) (lf 918828887621337132) (lf 1548461) (lf 1548461)) (node (lf 6241820749) (lf 107762072190996) (lf 6241820749) (lf 6241820749))) (node (node (lf 95118293049477) (lf 3440955) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403964965) (lf 963849490866536464) (lf 59926403964965) (lf 59926403964965)) (node (lf 1630279) (lf 8855355995265201438784) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 17181474884) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161436819) (lf 3375481) (lf 14161436819) (lf 14161436819)) (node (lf 132504104607919) (lf 963853888913047576) (lf 132504104607919) (lf 132504104607919)) (node (lf 59928551661581) (lf 1044920335768289302) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856897071) (lf 1099005864776204392) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 101715094462601) (lf 963859941058854942) (lf 101715094462601) (lf 101715094462601)) (node (lf 11437512784544503480342) (lf 8855211861385427648542) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709085524113) (lf 127552476479496) (lf 123709085524113) (lf 123709085524113)) (lf 7852679253)))) (node (node (node (node (lf 1335431) (lf 974965) (lf 1335431) (lf 1335431)) (node (lf 8117414155484147122316) (lf 1080958479508570156) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 101717107974297) (lf 7896125284738862252062) (lf 101717107974297) (lf 101717107974297)) (node (lf 65426780905495) (lf 78074720927756) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 110512261111943) (lf 3277077) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112241189) (lf 85771571331088) (lf 57727112241189) (lf 57727112241189)) (node (lf 175926223028284) (lf 8265042160611307880494) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925349) (lf 11812503588) (lf 1925349) (lf 1925349))) (node (node (lf 9731956875) (lf 3293511) (lf 9731956875) (lf 9731956875)) (node (lf 130303739076749) (lf 7526983234382605828120) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874311) (lf 8855446073854818779212) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108474212521) (lf 17181818990) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 810731505810817156) (lf 1080953530431176720) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3557187603) (lf 94568469659692) (lf 3557187603) (lf 3557187603)) (node (lf 8707854107422429315212) (lf 16510050422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856946281))) (node (node (node (lf 2483200005) (lf 134156258083004) (lf 2483200005) (lf 2483200005)) (node (lf 1351843) (lf 1008905279020490804) (lf 1351843) (lf 1351843)) (node (lf 499755) (lf 8855256902879259574312) (lf 499755) (lf 499755)) (node (lf 712777) (lf 792723703766220812) (lf 712777) (lf 712777))) (node (node (lf 2885787659) (lf 3309861) (lf 2885787659) (lf 2885787659)) (node (lf 101716705222821) (lf 7084324422609508073488) (lf 101716705222821) (lf 101716705222821)) (node (lf 1153027620231119024) (lf 8855337974269622157364) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047258181) (lf 129753513033766) (lf 7047258181) (lf 7047258181))) (node (node (lf 9346855575561) (lf 3490145) (lf 9346855575561) (lf 9346855575561)) (node (lf 11142328850567594819598) (lf 7527055291976643887128) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128106595147973) (lf 9396248588) (lf 128106595147973) (lf 128106595147973)) (node (lf 1071986469458493610) (lf 882806693040783396) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615582834835) (lf 100066498150454) (lf 100615582834835) (lf 100615582834835)) (node (lf 11363716799950764670996) (lf 100066027798582) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1712209) (lf 1044926383417786406) (lf 1712209) (lf 1712209)) (lf 141303419363505))) (node (node (node (lf 1543577607) (lf 17248952545) (lf 1543577607) (lf 1543577607)) (node (lf 125906229502117) (lf 112155823800387) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548349) (lf 8264925065921484406828) (lf 1548349) (lf 1548349)) (node (lf 1007699) (lf 127552879132686) (lf 1007699) (lf 1007699))) (node (node (lf 86321394720907) (lf 3457327) (lf 86321394720907) (lf 86321394720907)) (node (lf 3154485291) (lf 7896071233846752313360) (lf 3154485291) (lf 3154485291)) (node (lf 97926681079912863791333380) (lf 1008906378532257846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369543845) (lf 13960151120) (lf 15369543845) (lf 15369543845))) (node (node (lf 114910844559497) (lf 3211631) (lf 114910844559497) (lf 114910844559497)) (node (lf 8781442908838841073806) (lf 7896071238244798824472) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7181279307) (lf 96767426330644) (lf 7181279307) (lf 7181279307)) (node (lf 132507057823949) (lf 1044936279760633894) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7895918115861830975622) (lf 783715955963707422) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 117658213859412) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16174948557) (lf 1108013062084804712) (lf 16174948557) (lf 16174948557)) (lf 1990771))) (node (node (node (lf 11208417415) (lf 3211529) (lf 11208417415) (lf 11208417415)) (node (lf 88859811120685952352403462) (lf 1080987068958376032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592303) (lf 1008900880974118956) (lf 4362592303) (lf 4362592303)) (node (lf 1810637) (lf 135249863294996) (lf 1810637) (lf 1810637))) (node (node (lf 6346382602072256233604) (lf 3408193) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926403915789) (lf 8855401004873196158992) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217821732469624815622) (lf 8265105220901695832128) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 134153707094086) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801155093) (lf 3219847) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030833321) (lf 8855401009271242670104) (lf 132503030833321) (lf 132503030833321)) (node (lf 100344827939109294114897932) (lf 1441947) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648378493627318318) (lf 8560226106682844512324) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 828746454143238280) (lf 783718705078321192) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015777091751) (lf 7379508364282998194206) (lf 105015777091751) (lf 105015777091751)) (node (lf 7718215763) (lf 17180983304) (lf 7718215763) (lf 7718215763)) (lf 7852433461)))) (node (node (node (node (lf 1597579) (lf 1007731) (lf 1597579) (lf 1597579)) (node (lf 10551960965571011592206) (lf 864786796906020910) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115288703145) (lf 1080950779504394270) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804116164759) (lf 91268860657676) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 110512261111941) (lf 3293463) (lf 110512261111941) (lf 110512261111941)) (node (lf 1333122667058085896) (lf 6346391609265000529936) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 21475369022) (lf 8265060175009817395246) (lf 21475369022) (lf 21475369022)) (node (lf 1925351) (lf 114360215797796) (lf 1925351) (lf 1925351))) (node (node (lf 96217938927759) (lf 3539277) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707709976289488486540) (lf 8855148807692109463576) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259986953) (lf 8855446079352376918102) (lf 57729259986953) (lf 57729259986953)) (node (lf 8855486620552901755048) (lf 792724804888477732) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 17044108140563) (lf 878297595049787416) (lf 17044108140563) (lf 17044108140563)) (node (lf 12148170899) (lf 864786796436258862) (lf 12148170899) (lf 12148170899)) (node (lf 14027415695) (lf 2097275) (lf 14027415695) (lf 14027415695)) (lf 1657386792662171752))) (node (node (node (lf 10000343173) (lf 16577847487) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 918839888039215168) (lf 1351717) (lf 1351717)) (node (lf 94905178124558540946620442) (lf 7896107275837910876200) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510256153) (lf 8781388846397831544844) (lf 6510256153) (lf 6510256153))) (node (node (lf 13624254603) (lf 3227943) (lf 13624254603) (lf 13624254603)) (node (lf 128105521160357) (lf 7895990169053459496976) (lf 128105521160357) (lf 128105521160357)) (node (lf 614467) (lf 8265105214304626065460) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1507504) (lf 7852564549) (lf 7852564549))) (node (node (lf 1224988445433233416) (lf 3195235) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 105015240155303) (lf 8855220865286147522584) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595147913) (lf 882790748511567884) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722662957) (lf 1107986674409717796) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 118208171548823) (lf 109964250284104) (lf 118208171548823) (lf 118208171548823)) (node (lf 99517816152213) (lf 918839887569453120) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192781) (lf 108863463579718) (lf 62128917192781) (lf 62128917192781)) (lf 132507057856689))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (node (lf 8412526040113757855906) (lf 1008918473160097859) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953559221) (lf 7379517379178834346028) (lf 12953559221) (lf 12953559221)) (node (lf 1810587) (lf 17181032462) (lf 1810587) (lf 1810587))) (node (node (lf 112710479093899) (lf 3473717) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745468587) (lf 900799095949033488) (lf 11745468587) (lf 11745468587)) (node (lf 112713432342661) (lf 8855446061760190873654) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 16376070260) (lf 7047274567) (lf 7047274567))) (node (node (lf 936845489248256136) (lf 3457393) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 97318524526761) (lf 900803493995544600) (lf 97318524526761) (lf 97318524526761)) (node (lf 1925323) (lf 1044920335634071572) (lf 1925323) (lf 1925323)) (node (lf 132507057627309) (lf 129754721550444) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7896026205551422750854) (lf 864780749256523806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 30239992635415) (lf 1080987066341130336) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027399313) (lf 76974940848136) (lf 14027399313) (lf 14027399313)) (lf 16577896691))) (node (node (node (lf 1122313) (lf 3391755) (lf 1122313) (lf 1122313)) (node (lf 100616656707719) (lf 7526956208386795044880) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228243487) (lf 8855446056262632734764) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 90170020102166) (lf 6510338079) (lf 6510338079))) (node (node (lf 7527046286980775231620) (lf 3522881) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11068532865973856059404) (lf 783712107270357016) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 13490512007) (lf 8855355999663247949896) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 130855843250256) (lf 16577781927) (lf 16577781927))) (node (node (lf 83418980840614172431630340) (lf 89620667826192) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751733905) (lf 864778000343236638) (lf 106114751733905) (lf 106114751733905)) (node (lf 130305886871693) (lf 1507451) (lf 130305886871693) (lf 130305886871693)) (lf 16175194343)) (node (node (lf 253979) (lf 900812295390167080) (lf 253979) (lf 253979)) (node (lf 135801968418983) (lf 8855256897381701435422) (lf 135801968418983) (lf 135801968418983)) (node (lf 5704933397) (lf 828753600028393480) (lf 5704933397) (lf 5704933397)) (lf 134706416615604))))))
set_option maxRecDepth 524288 in
private def p30076 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25aa86cc6f30a6e1b2439050d7a0ae021286ac3cb0ffd434e4889066811b4304042408b8e5e1da2000c08b00020232868c5370e35433e1fd828ea19b12ec01784d8a02707b480950cb8dda243a864c7b30e45415e82b8904a18f00bc85650c58dea0abc3e4871c9ca708d4376827490ff1bd472940b990fe02e2861c917216a09ca860c87d217f23cc48c90668dd312f4374861109ed42f61a1901ea177124c11650b987ba10ba189c313060a115285bcfe3122142d649788c0a1670c542c680faa16341144a250af8626082c84450ad89761afc30084d8a093131429c9048a1571f7c36986b0a153180c26c4f9989863e62853c0570362000c04450a5897a13dc0d783db1229428e374861709ed42864a4808910f724bc43d440f8dfa01bc284440d881a1124207489d846a2272444c96d1111427e006800903a9427600481d692b74174044489d8dc2018c13a43db92b622721ebc3db08860f5a84dc4fb0c453f8603d8fe08bc3178434650998f0221027f5c4911fd5425e2a086c90e354256246884483bb00f4054801301f507660ee801503b1424e11b804704b942462ac85aea11f215c34648d192c22342061c5b30b5a030c09948d39202234a846c2d70669422e36b8264a11302ec07b422f888e11041175087824e0092842c489080d420e0b281d6a10318f4584507f973203445e9494b91e6252a42fc85f1289091e119803305ee091a83ec165032d41ee05d8132a0f302ec07d50779f8a11543f383a6a0eb1f7c3ff4fb1840a3ec433342918dfe0a42839c373096923964b988e4a0e3130c36984ec9fdb123c7f6421584060852837c0bb01f141b6104820301f141ae11d82e10049414e40b8d2c921f016c829485f90be243c27a5069802e1ac2833c6ed09eb12f427a44e589861392832c1f10861418e25e806709ed25a64ad8968a0c30e7422a505f84721bec358505d9f2a21d282dc2b10df601b4146505980d240ca458c8b120af25dc43b50559f2a2512490d0451241414e25e84f5010e4146487904f92ea21d2826c8151d9d412e3c981330b5d412602184eaa08f1bbc38e497188ee1262436c86d12e1135e25d84d689e312f4278504592ea243a821ce971d8e0a5c75650418466091a81fcd971032361a81ec4bb0d6e148c26b503b910222ca81cc5590b2140de1838454a06b1f84333503385be0304099503182ca064a118c1bf04610406249884681fb03f40058100a05f17040a04f9d89163e72816c811108940ae0ff847d03460882814c685093a193649b893911f908b6102822c8aef121c42a88450dee119433988350e5e066a2b9c5730c9a15da813c855204b121c42350238cee20d225cc55f0f0e211c2258736833720cc41a87df0d9a1ac20cac195001a066a25bc23700821b541e482bd04c502ce25c8441096d02c605980090161408603580b090c721dc430c00710c621822bcc0bf0af203ea758c4911091394e11c83f905660a3a723c05700b2016c02a80531c8e394c7428ec31d620d0411c8ed505560fe414450118d72091a723c13d00ae01548088e870b46391a808c13d00b2014c8088ec51d661c048108ed6a02304f402c805b00aa014c7f790110e0240842d18e50a04308e415583f9051d407e11c86f5055e0a3280ec6fd20371f7c1fe8812a0330e9422a5017809a065a80ac2eb0719404e0b281daa023168c726500d89864032807c4c3046e013c012500d89da174c275489592ee2252805c97512a940262cd861d0ccd242e497890a9f371f2c7cd500792ee22c2802c7df102522e60b3845490d721ac45c40c58412031219cc33f067211527fac5590baa1642439c8ad0d0a21cc49d48a39fea228a801c9310d09400614886fb0dfe21227ffc6ff051d3ff611c82909ff705940ea4ff985be0d7c1ac4ff78f2604c41ac4ff592f624c27f9c2df06b13fc62d285ab1de13fbe7628e4f0b463b0a7f6c205026208ba7efc2031fbd3fae3c988469fd308e438082909fcf118c25a488192da22027f2c46509693f761018fdc912f256c44b495192da25427f1c97712093f86380828e919b25e446649279272249a7e9c2031fa53f7e33c8fdd88c608527edc36709613f66485892f116d3f5e33b8596893f19e424f4fd38cf63f4a7eac90512ee251a7e9c47104293f4638782411e593f361b38fcc9f9f0b7c1aa495f8de21c6a392c81b1db11c8e39186950e4921be437895e9f9b109425744a1884212827e5c43507d53f26227835c9f8f03c410a4fc5847608f422a4fc385be0c7a7e0c26702060d727dfc46f0ece20da7dec70f0f453eee0f983bb03f13ee623a8f9e9f6f21bc4478140912323f40a0887190e222427dac42b1d7d3ece126846706313ec60b6822c9f5f23dc46dc97911b53eb626384c90ccd3eae1ce8fa985be119c22a4fa788d2062c1094fa5842a084423481969f470cd421e83ea9f4309a47564f9f872a0faa7cec205037a08b27cdc2c5071d3e6636984ea9f2f22bc7cac97511753e4e47a849891ff21cc47f493d90be24f434948d792c2235a46ac97b11a93e460b280249f1f08141174f8d83fe11e424e82231f1723d47c4c97b114522ae49c88aa8943117c257449f840603d423682148427080c1094433894210cc24f4f8783fe19fc23c82209f0b029c0fd4f8388ea127a7c0c73708a6199a7bfc55f0b59) (ReplayFast.packedGroup 6 0x3a847338e9b1c3a3a544808163006212ec05a823522e93d067a08f4380de40047a151879d3e45bc8bc80990b6625340ae8ae09c37184c70d518580be08d47338e1d1cfe058c01880b510c12b868c18ae0a187430c0ae51839d3a46063098e7ea2fb45f4021914121ee139c8bfc6cf226d45f6021916380de458a8bdc7c90e4545e60379000a2e7122c114516b929a16ca2aec55d018945862b584d6813345cc8bc806b22d640048b0803d01323a7a8bcc06b22d640048b0804322ef3d0474f517590ba240a8b5d16b22e701ac8b09171801a428a8b5d16b1d3e4584021803d1e86026604c916d22df392c09c8e1ca2db2b847e38ae30c5a2b7a8b5d161001a01ac851910f03de3cfa79bcfd522cd38e679b856b1c713d0e29685211e8545a68b386b70072251c7f184d8a0270f7480951678d6e1c4a8b2c6f90a11458e284869521ed458674b806b22be02bc0f78e98a2bf0b0c74c515d9d422064754515b8a5a3a8279fcf3f10323ce22c5c58b1ca545662b5903ca2a70b1c74b51478ad6135286ed0dd20cd450e33085aea257145474e50ef8f6e0e22870c0d70049409e0b290272105437648c88c304e5430e2d990af868642ae37d828c9e83148428a8f40a14b124c7c750a383ae409e0ed848b1f1d40463808508a0031bcc2844fc7a2821a227d2c6cd21b925ee0f290ee92f33eb4895428f85560a3a4bbc065214925d61018fa492e71b94861496d84724002392c7251dbd259e261915892cb00f48a9496180d2451a4a6c6ef12ed250e36290e0928305248574939898642aa49bc067214524be11990108aef15dc813421d83fe0872111c1ff044524b633c8fc6848b08cc122424b8466092a124c2330491134e25d84d289ab12ec26a44db8976136a112c1ff044908860ff8220843f07fc10f4277846a09da137c23504dd13de25e84f684e708d41394271846a09c227cc4bd09f124062939142915b240445648939202224a479c939126d21a6479886890fb23cc43e4867925e219a48bc92f122d227e497889e910724bc441491d92c22472464c9611191223e4b0888e91bb25cc46e48c792e6231a477c97911dd21964bc8864817325e405c491b92f2246a495c97b12551cb64bd872c91e325ec47848e192f62382491c96d124521764ba885c8fbb259c3ee492b92ca1f72396c94d0e591a4e4a18692925325043494659925a1962478c9290cb123be4958658887f23bc21f48ed91e210fa432c8ed087d001e432800690bb2174003486790ce001a434c869000d413e030904e9ca7019c729440f898a103a374c51d0dd1422e11b908aa0b708e482d42478d7a091a833c06720cd08c6102823082e3081c0b842e984760ba2146c23905190a2e11c828a841f080c10742118406084210bc203042d099611b826484c708dc131425f846e097a130c23704c10a2611c828889cf130c27344ed898613b2284c4c50a110e9e11e83a68bfb13242fe425d846e0972115c205045508a6102822889d3130c274440580ee1012887c6fd221d21fe03b887ea1c708ec871501f80e6407a816c48d20593fa603d8fe89f7f19dc7df51598b0a13a28abc44f089610228aac1b50049454e161915182a202a28a7c113004940860f782c3204145361e18454864701b411c82ad06820a3218ec31d088a0c8a8a5c65d0b6145263699048a28f0b0c0a680a8a28b053409950a98a4e42a28a1c0392151450632e85ae9f5712247d5513f8752065a89ec06d0562433a461c8f3118544ee2568430a2730fc422a51378ab2165282ad0550e253ffe3978f7e90bf1b7c42f4405847210147ff50b1a1621c4a89ac861122144ce330862aa26308e41fd86ff051544be2ac85ac851f08e4147828d07e20ce2867c239219d24964bc8924a15312ec35b90a8a25b0aac45d5119897a4462895d0350cce05b42fe512982d2199a7f0c23900f61c041558fe1051a0fc4413833889b312ec26c4275846a09d2871c73321c5449e2358454a24b405c2a6512385560fe421750c3846a413c19690c2a24304dc043429180ee08e42028290a23f1b7c27a48bb847222ea88ec02b03d2022288dc1290049446630984f691770fe47f0489d92ea22ec44e50cf8dfe433a4a5c87d12961c4a88bc94b10f944563c98eb0a227415c044511182c607940d8510783e2441a887c4c500f218842844977858e25da864c2c721914436002810e92ef1ecc38f494f92ee253a885c7b30b6544262ac8666910b25d4442495992da2562883c03f015d13ae261804909d523ae4bd88eb087d434637990d0a20b121c42984b4a2070c4c0ad50f3a1e6413a880d0fd0109228647988a0a1ff1b1439787a70ed143f643e88f3123213ce25e84f2a1f711ac1e850bf80ce42fc72950f984723f8285fd0bf118543de26184eaa1eb13d4879c10f1112244a878c6c721a71bc438e4905920a25dc03390d2a1df00e4301816309b206c4481889992ea2262876c6610c45430602d90c1011143ae2ac85b0a1d31f9c22a50e78d921c7280fc341203d42d635186a50049428e25e83e52146394c2c5d0b5122d15f62c5857d0ccd434636490d0a1cb186c333504f8dca13d24aad04f12a9438e19d830701820ba2374c05b0dd1438615787bf0e39100e1ff840308a9437e29b871e927f25dc49f8692a1bb1da44169036a1b708e4147496b92ea)) (q (ReplayFast.packedGroup 6 0x1b9c1394f4b822221d27a4c07b051d3d1e373805902763d16196808720ba09ca7a1c1550f960e4279fcf37051e1a54131826107720c0c19c845507ee0a2279bc30d078a097279ac70105193cce18184549e630d142518f9a9e5f00a409b8f2b80aa413c82880849e53135c7ea87129e4b1b541314f238d9614fc37987209d4f06e40b84e9b80d607bc0574e91858201040368e489d1f1b2c1304e8d8d92412273dc90d10d60922732c60309b1398e08888ae8f5f1bbc3d74e618d8641047ec84d89c931bd43658e3fa1b60a341318fab04c138f636b82629c771f2c38f4e39a0b616ca6b3c163016a00c46b34e1b80d607bc0544d67897a44d43d34d6380820972434c869123213e261fc06d055a02a2619d00704912ac6037853f015927860218545015925de33c821292e71b8414c8272924321dc43a90071f2a0924820827304ea11741d582d708f6219447183ea8b33016414c911c8b27164c32e859889ab00e426a435186a21bec7fe48c782ca453c84148c586a242aa44ecf3701311e9e03291188e670c2c307c7330995183637f828c8ba30b9c35845cd86b2113c172802502e2103e33085b0800b001474c913d1d52103c40b8ea71d561b1c8628e968acf19942d74565a16e413a269c735099702f4174440f9d423a6440c913d1d51043e323863316ed04162428f8e812f1bbc36287a70e39001674b8e4b1d2a159c002850b1d3e25cc83389111fc6132c2a28097020a0544087863d1d36387401a9146821f04d483389191186244c49188890dda017c2e685d10ac61e5471c810f0ad615a471e86c5208e1c7471f869f065a1da413b83792171043e02f8e3b016a15b40878f45065a1b148238f46820b159c002850b12e6419c4888fe30996151429f8097081e24842b28e9b1cfe460c0828e670c1e3aa4378910b1d3e1834321871d0d661b1426985691d45183e40b8ea71d560f2c89d460d96ee3f1c2e58b74820b1bb425e805f046a058c0f281048acb103c00285450a7e1c14285807f0aca3a6a2b3c00501460784285897320ce244437684bd00be08d426585450a7e1c1404b807f13c207bc0f88e9b0aca399c73f918302c6041601c8861020a25da2b2c5650c66227446345659d3e173455885670aca0a844628c330c26183c3068d631ace23c2619cfc715e9278600284cb0a7e025c490d10b13c2248475549e1902e3cf42d986c7208d25ce00284cb0a7e3a72443c56920791dd68c585ce8997025c4f088870eea3a54750805f1d3e0014265854900de06cc8b7850b1d3225cc70e47759d2a3a8474f86e110323a647548eab03e220e47338ea512020cb43cd890320161dd2558cab10c622aba4f0c4ef1d423aac40c892193c216ca443ce9b000a14e47a68819110e3d3a2e6d06712421732607c7b3208d135630184d497c30c540ee440f80d6103a5b0c48d08a929367d5842e93cb12b43db838e918f2ac456b82a1118e23e421949e190723aa24d0c6cf09d90fce1f981da92e702d404c80350ad6240c48388851102248c08780d50b9e0c941758795071222762568eaa881f45c405441b3807a454204bd1531d42457c7308e9f000a457c04b81b31e3e0014149805d0a163cac49b8973081d221e7a888390b6506ce28585391e3e0a4c40c881b110e1b847948f331e62459c37e9005128a0f7444e4097a2be398474f800522be0b3404b8f1f0a160a4c40c8f3300be3cac79a897310723cba04bc0970526142c29c89a10366392440c881b1cca407473149a19d1a206440d8f25203a3c8a0d9c6e100be206440d81b30d6e221c3898947128a3f8c7ca890104ea39ec8098e8e910f1e6c207cf2f1e6620e479a41b39d223d2c80e8f48834313d43cd90b0822341148334005800a01b42078111016202bc01e90112185044679f8004813300d48ac4005800a3a5a003c6bf09b1001600291791e850016725809920020014747840f22b6410c0d040059d2a02642079001000e456c0588135110e06840a88e9d134201748338913122a22241ed89e1021a044400280b504d2386c0d949e1a0023a7c833891312463a840d28e1d0b661c3c2e78d090ada1eb475149a18c262d82443c0991cfd001e800840f01323a7c037916522b602c40578135004e010c01e803f000d0686619917317c1001e1158e7f00ba221c4d08c0f13ca068400380b51c39268602e8ea11d2a067c0d28e1d1d3608d452680b513c1221e02e89a11d2a38747529185016a0cb4443810e97c32c8c61f81a517c130ce5918c3f034e30ca8adce9905863a5a895c0430d9213a2864c6f10e41400674f912b00de40048ad4f43a19216ca79fc2ad1d2d3256231821295c31214114440f9c9602647a1840f15c23cfc0a88e9695c33a7c2d98fc704562b848ae81092306325468387850b9634228aed183181d103e0379001081e45728b1c7850e453d0e74f91631e8645da3d7c7af0e3545d615a806d0159458e8b18f3f007a424427351639e7e00f48b1516d8cf208424f0d17522b1001e08689e11112001a79fcf3f1c953d0685b84f69e7f3a7c79f917922fa3d0404c91870d8e3a7474d8ea723021804680505b855a01b48574f3f9e7e07c474c4f3f813245f479f81f51d3e45bc7a080990b6645b48c4815d0686416a8c5c923120d3cfe8be809900de103c808918903e23cfa8c4ce7f00ba) (ReplayFast.packedGroup 6 0x111c101820901f203f4023831aa533144c27a5297808a03da0a9c153007a02b294ac6650412081409983490b594a4e33282030cbe082407e80f70092163a945c34100e642bc9455291852a021a65cc6e70f36148c14b889c8c0f0ebc3038cb8a51f01bc0218d3f0a721a74274495b92b625ca8a2c209040a01a48a28d76a51b35cc14c8d868d6b1ad414c8712a517199479a85aca51335dc3e18d9ca50f3e2c24d4f3580f63cd289dc5310d720a6c89d48d191a223ea3dec7bd0b594a16362871ea507079c309918a9b93372429392829b93372428d8dd0a507143c6e952818d361a74012526f8d9e010c2a1926e9fb33f6426b500f8f761c7269fc2070412130c02180249a73081c1048d39201e34fa93fc423059549f633280970b5949ee37a871ca19343243134d3f805200bc69f52798dea49e293bd2770b6949e6159871ca4ef082410285df026540ee81d80d49a7300b40148d38a4b3012c92c52738d9e49ca87ac06121e913de02d84f6a0bf1cbc82f5275840e080c0c952738b061392938c255063149be2c184e8a4db142c87b50b5840e082485a4001848e22dc43d8000a4d7135c82b8086a4d31bd41464dcd88f2126a6a0cd410ada15a469f4d419a8215bc6e65267834a087a71fc70100f638fa932c3c904bd1d5e31e8af28e971d2c3ab86b0a4c7126c930c8e511f1497e11d823906a549767e980452459496e0e481cf004949661e7923ea4af0b941ac52558eaa1d2435852538ff61ff4358525189160744116524f8d421a543ff524d891606f4114524b837e08b20e6c48b039a08a2924c6d3218643dc07882168603198431342fd860210dc17e5133820616d27bdd1330b693de62eb90ea8f5715642cb408b8f56022a70ac5250a463852706cf791c1a14c47bd5247823a141c2d9524584fe1032921c471106547d633d91f4a45b19ec916524188b647da91fc6d504c948f633d8fa6a477107413f82caa473141c2da435b8f260d5e1ad844b06ad483e234920ea46f09e420652338f0648ca90ac811242948d60e181f8a467124442352318cea3e9a917c0eb1fa51a36339884d0d1948b62388212a45711c47e98587204547a633991e8a45303ac108522786b20aac1ae520b8ce6482a912c6ff0515488e2fd8170a443120c1c5521f872611527e6c4831f991a262ea8688a43b119441a521b8cb6189a90cc45f084212ca90bc073051146de33991b6a42b07142055213890e484642784b29ec73d7c4118f62818b1584062520f8316083a906c6d104c1128624184a090b7216c419883522e31b348b88768a417216c41a520982d2481e3f285fc96bf18f45af520587f201dc7fd52038fce460a900c675236d47fe368825e8bc319d42f045e98bd219c484751fd887a0eca8fdc6d50da220da8fcc48306de12d2250c36d094147de16b82fea3eb11c441a51f38ab2163a8f8c7f723d7116c8f588f7093210ec21c82ff23df0ed48f6c8dd119d47ae46688db05fe10f41da51e990ae17828f3c80507d5476e2b091da850b0a14842475990ce24a23a6c7590e9a1ac28f2c37b2209478e24691e18f02211a8e6c46f2399477607291dca3bf0b7c1b181230f2612441ac51dd81b200928edc1170189476636790f6a3af20147dc51d5909a1a2a8e9c26707d1089623e8681035a201411283eb23a3239445351cd8ce647328e7c6fb05153d5614a8f54a39b215c8d751cb90ae17cc34751c98c7a2f2a8e3c70f0f4947162438461109e12d48e1cfd30cf60c5441a51c1849a46f48dfc823063546f612683d2a34f11841b091a6a37703a47e951b984d20fa28dbc5e30d1946d60398024a3671fdc3878f6ea363235c47351af8eba20d2476c39504d223b446b8330a35311948d451a1891e46828d6d0350ffd46ae227831aa3530db48d3c483096946960d383eaa3470e5447551a1823e3e3a8cfc6f50515467636a825ea33703a410a5199809609728cbc27906a54656365825ea32719d410a51918902106c259502f81a20424111902f231f223c454518d891244e41ae518b80b21474376808920a213da8c4c1eb2105461e8bc853f038a02ba8bcc53f22f1437e36490de841b01140cc8203041a199a7c8c0711f2146163768272a24f1ffc1ce9126a307059c1d35181a2a611521a8c07306a145f635c802d10ee21d48038f95125e09244b9845d05ae45f2000c0891c8e00028bec6e100b225cc13a839508f60cd446b88eca2c3170c8b047b18f621c7a8bbd113215942a6015911d20ae42a2003c607000d45ce09a890e918b01cc46251718d4e1ffa8b7c02b0a5239928b2c04704c1458648284d6a173012c85c515f8012098a8aec7e3074d38fe36b804f1c7d456e03b83f921b5456602586d5079e098a8a9c73505d145460178088a29f1a9c34b87fe9ea30d047a8512180520154890514782ca0f1c0cb513d856e0f24131513b80521b7409e91358f36252e4a58086a2331b5c02790f6a18b12b4862510b865a25ca862c2ab0721068636e81a092cf1b242a089668553013c15450c3809a3e624b3c04912cd392629b90f685530aa472445a98b52199a85cc2bf0d9642c61e38262a1571b1c38d505d8d86135a7a2c6e7005204dc7a2501d8d864582809c7cb0a821c7a800c7cb0e45156e2ad87369fab1bcc38f4fc7873a102a7a8c14f07153d3e28587229e9b))) (q (q (ReplayFast.packedGroup 6 0xcc80e492b80763982410c0391cc90fce0b583f2903f012485947dd903e24aa396c8210e59080640f87dc8173080405c4ddb86be376a6a7c6d51a9d417601d905c9a7f0abc69f50dd80ce461286bc6d524c9433e2329212a1931bcc86f50c78a52431a003c039000d42d60f69204a11701ac8c4506988da466a82ac67323a93cde15b8f36928301144a0492d840624b218bc6d1062d356e1e18d5a8e3f1b4c38f505388ca482a81ec67b248540462a2912aa01f013c8454fd5840611c441b87610e9e199c2fc86b09f9704046d38f9d0dee204a7a0c4852495376e248878f04fa3f3a6ecc66d0b7e1a126ebd1fd05f1375610a925d01f5374e13c90849ba3116c24b4dc589ca19e49244dc3891e04c41144dc18dfa186c2844dbfa2fe16426dcc681034a08826dbcfcb092d36d61bc84b49b63040c1114dad90b23f926d5c1211f1d36a624491969b4f124c4224da5837a122c2034d678f020402221c44f0886093418d4d6586aa0d6405d91b499c3119c8d583d29803170c0a04ad1890e2b446728673090e2b448ea8ce4977b359c2d84ad1890e2b4424984410d062ef46008d650b823384671c67904292ef62438bbc991b1d9c8114c018d06121c6728c010cd6338a600c48709262b446728c010cfe11cc2488c8d0212368643982229adf175c89b4d65890e30042398491191a2b440848ce50cfe088c454888f1ade35926c1c63d19c535be2438ad1092216dc2e585c119ce33843c08f790ab2359e83d80750b593596063848702822b426b0c4910f06210a6afc475092d181603682ad0159162602082b91b650c5e023831704c915ee2bd85890ccd0fbe01786b70dbe0fbc044887710ea3f8c82284d90c6213da1f7c6df005e1adc32186391e8213621f6c3ef08720fb20bfc605075e05fa6adc16722b925ce02c89728e3f013427645ed80761b0c26c42b58dea0ad48ba85ed0e3d355e69a81371a89353e15b92649a9b41541394d498ba642423decd771b1601143de4d439fc6401c81e8d3d0ac60bac07e4d2f80ce34ba69ec03b0d8641024fcc207041227dc4fc80249a771d7c07c4d31803241a2697c6ed21b929e6547817714f134b67cb892e9a57362c693c6cf0092349a694c8b1125d349e2c684ec9177113422886630fd6208c42248998d6e135a442c8110c55077e0ef8d768c0f011c30346e98d8a403a0efcd8b03be113444286e90ed62122442c7bf0d8a0a4c86946e98526025c44286e90d8a0a4c6b28ddb0622371493288171bb1221614986c50f7e49ea374c6e9000a208c69846e9800a1efc362829321a6414c69741df9b1600141498d2703be1b4418892650dd24a34695881b1a591ba66c581df0526349c6d98009089a433c857884883bf357c0028d251a521ba400480731a92077c09a81370f7a350a0efc2931a4e001469281df1ac234a4374807b1ba6184c28e8dab005a079c02b91008dd30a4c69380051a4a077c6b08d291b5600b40f380570cc6433c6eb862711761ba443a80850a1614748088dd28dd318540f380570526411444288990dd2374c79a90f9064a0d041ee8d49221a06c245dc0051a4a34a410181351a76352409b813b1a86375418a858701f9077e1038663040a01dc20283f91176188c0ef4d29853635c2693c0051a4e355c6944d27800a349c1498db30622012c0238027009e353c3e28f511a4635346e180550a66356c69e8dc103d2240409b90d69a9f349c1498009215e353a693cd271a511ef610182090f7935966dc82951b59354e1c4812302b5353e332928b0b6134966a98d251a5535266a7829b1a9135866b7829b1ac9357e0028d229aaf370c14d8da49aa7354c6db82951b55354e14c829b1b41349e6e182991b61349669382971a49352e36784e49a7f1efc37a92849a77082410283410265250e0f580a88f7b0c5407b46078da20c5c13040af8dea250a002cd7d052600140578607219e40fc0f78663219e189c33286c522f21bd438e80970f79181e00281ef0526198c69d86070d8a14fc86491789a77181c1498d3f1a7635da69fc2930a8e49f2057c29300d201b403780af0c0f0a4c6bb8d550c0e35c2057c665015d00160028d76815f025c2da40058526181c0028207040a358403581d703aa0ff41fc8d711aaa1efc0574607808236ca057c7230cc614fc3114005800a00f46bb803f0082010c14980af0cca197c2c8844708a234d46b88d811aa236142b58d9d10460f643038d92815f055c05780b09a771efc39146a98f7e1b147ea40af8a7a198c0ce86251a96360a002c19d0526199432f8d3b1aa635dc4b08d57015e06cc05490b50d524a2400285911a7e1da41b1871d052642d41468d551ae134fe10382092501001633185451a7e14e431282391aaa0012354c20704121aa435580249aaf01bc6bb89611a76159a6aacd73052e361a6a9c2931b6635da69dcd3b02ae35da6a5cd512546360269dd26f033a0a4c33180b10152142c2a3853d00a601a4036862524ea35546a986d11b66098418b8d3b1ba2357c9518dd29a7708d43708d4b1a7636fc6b38d569aa7198c0ce86251aa6369c9518dd3052e36a26d3cda7052e37426a9cd5f052e354a6d9c31124193556331819d0c4a36d46d98d552547184c30181e516dd4a8682b911ca27b1b5489e529f92060c947ca8272a53b3e5c820529b88a6) (ReplayFast.packedGroup 6 0x434c37487fd1d9220dc3a0867717a50a86211843311f221b447d886f11ea2384248846b05be2f7c5dc8b8f08ea1c3c88a8801103a1fb47df8bd30b86471c39c88370542197c03f8fa91f760e4c94643bf8db6407422183bf1fd5376e12883d0877f10cc47a88f7119a2f7c5dc8b9908ea116c3958ebf173204d46be846b09220e441df845505aa0b9419e8ddb0e72208c17d823f07a5376e6ed83d1031a03dc4adcedb1d320bdc711472b973204d407e8bd301a2388a1dfc39f0742113c4e7846b092235f47e281e10e56208c3a78761077e1ac41eb878f04fa063488d835c8e5719dc2b18d7b0e550efe1498325077e162415182bb1cda3abc6f58ed900b200ac386895a9bb70aec76d8edd0f2e3b62395c46b106e0a4c1d48393078235fc76d8e9911d61cac35e82ef2655110e36d901d0922273c4e58bb908ea10cc6be88f511f623e47d488e110da0e849938b8f06be376c22187510ec61ac2993c39310de2f7c16f84670e1e4c9c5e985c3238e1ce4150807f222a07e4400928ca64f3efc3f6881d233f200488a501d8db6407409a838d264e108c5ef8bb9174e467c5c75327826a4ae61c68ebea10f328c1348cd6a03b1b6c09a901d08460e3c23392b5086623d447d88d5111e23245ef8bb9174e2e3c134870f053e0a7411f9327210e4c147d092172571421e249908717a6170c90550878ece0c6c16a9087065d467e3878fa1233e3b1a993c0c7026e0c6416a832ea03b4074771520ba416050280ed2b5075204d45ef8bb9174e10cc47a88fb1f122354470888f264e0a4c126901d170e4c1474c821d033a47549968bd30b86050c998c07f03f14cb617585630ece3b6c35e932b848a4aac3a351d585ba1db419a501d849a119c1028493265611541c9839f265a2f4c2e1901d0642031c0a08103046208ac8ea8bdca03b272c4e7882320394cb624989cb139e1d9c9968320a657124c4e589cf26554c9e5d38bb917be0e3c9938b8ea5ff04247c6501d89264bfc80e932f873e4c1a996c0f3260d4cae22783d1030a06349835329871e3afa993c2690e1e3d4c8cf8f5c8db71b6c20b931c8db74c9498e8423026a1b6c1c3884b026a11ac98f877181fa41fc71046dba63a108c425846705d61e541d4875d10620f241e58d67139e272c5c78bb9174e4c1413492b9242e3adc74a8e690f0212e435e80371d72494c12587290db61dc445752b9a572467c726532590963faa991c1350f02211c220931f01fa41fc71153219ba22e6298fc75b20454c764258ee2a6371dac400927ca6333fac1c753178f022ef298acc9702123042989c06900e207ca988c2e508a94c3e27d85b28303070c281862882fb13342b940038302000c0be530d847a4b62985c783020116f62de8d0aa6130b8c22a52d583fe3e2446a92d511d54b469688142a2ab06ec8aa5307825a3e3a975d2eb19514b4e07a92d2a60b2e1c0848ba6a10f124c9054fb79f6e22a2096c12d210d4c0e2248848a60311fc111511b825e446a095c207073e3ea2092c12b02494bfe12a818d07ad48ee084847f24754bf672892171d5d4bee83d800920f14be60c3818f0049008e01181d6a5ef080c2ac867925eb1f942d652f39f160872978c479250e36e2977cd771f514bb67c58222a5d70424612496d92da01cc7c752e98bfa4422973c2691ea54b96227844508a61742971cb75035a2c72970c44f088a0f4a092c12500494b7e0c28024834b2d3c66d81a517f91fae1d087eaa5bb0f4c1ea804b04c128565098a150d6129de53a8a770d614b6e2af8736a5b30e7c01252d788ce3ea47e283a10d614b5619783df04394b4e33c8216a4cf203c93352d190e223f2967c6610b594b3637e85508fcb3ac433386fd0fca186c40952cb85ca0d72964c491101e202c2e852c79dfa3a7c14b8eb2a58b393472582971cad17467e285d108a94b0e23c847517f94b060238e8ea56b11dc95a52bf842a084c0229078a57b393c95dcc3b1926331c90b8fa0a573392c72b829b052e378c94c8e4ca56f388476281391c9d4ad623a8c88a56704f47104ff389223fca958c3a108a94abe0d6821ca55b1a6434a8812a35746ac1ec52ab92a222ca942c46725094aa603b896c8ee3402c3b84f3388ce0ee479952a78036076a952c6791e06161c10a4f979f2e0922951c679042a161c762529980da0a22150c88f1192051415080c7047e0c82906cfeb24194a360ce83eaa5170e34768528981820ba2942c31b25030ee422a527d8926212293ac78f0d6149be1dc8320a4cf202c358526585c6156a924c3fd0459490e1248f9704e948ee3408222a42b174c89b521388da03d418f520d871e3b42905c1031f1d481608481a3043947f63c4855aa3cf122c22a51d5833a479a8e1c1ad0d0208828dec76b066146d627f85b2a357113c190519b863a0c8416f838ea32f0cd48c4c8d511e946163bd877f0d6145fe12682d2a2c30b7c18d502f88fe40ba7e5c5c922c1217e286885e9e7f0a9479f45119e823f2a1f7c51107dd05fe01b817e856b151c15a46b58dc21ad2000c033000142a629390a89e931c047a450f380c243ca0d0c51703412276291889c9e8b017c7a24dc58da637126dfc5591b7d44ae02d9298a21b123490a510b812648ea86fc68124cd42ce23791c2a03b119c8de45998a661662809c6c92025399602c910a9cc3)) (q (ReplayFast.packedGroup 6 0x2ef23a3d2bb23ea19ec23482030e921d1c95d8469263e47d433d8245026a3f4c6ea80bf1d7e1f1498b539987a21b541ea538d8f0215642eb8bbc91a3234417f477b80f2076a371c5590bae16c43bd86e2a3cf0e748f3538982e648b29bcd2bb08d24d8a9b7c3d308aa08fc16a82faa5bb0f4c36892dc9ffb0b34169806d1ff94da63078454a31f463c09f53238cee1d6c41b426b84da09ac3ac531d80e20752252c48709494af689b858f0092422295dc245026a433c75f838d10964c8a526c55912f125a683d8009211122d62b4905c90c71c343d2485388fe23549b483348ff3213c6c790248fb3218c044477f890e214c258474b8d9a1b1c3e746e38bae16c43bf86b10e961b4c2c7461790a60e2a252c85323c10c2e6f58eaf05323b62122c467274219ec2528837207a185c37187631f7e080c126829305d60ea491693891fa629347668e97077613b418586c1048a3b0422a88b5107625a476787d90c021fe2371c4a52742119c9ce8ebe894b4e8424f93a120da1b8c252500ba1663b42371d3a10cf6080c30b8467091a3f147d692ba894b4e8425288230dc51d1e2498fc5095d1b8e8598ebe894b12949d091f5086623ec44782030c2e093414982eb075248b49c48fd320e23b4c75f8e991db60f0c06384bb0d7608cc1228313115e22cc249883b107a402c4a88ee11dba1b8c394893d0eee1d1c2b481410212200c5fe52bb873a119c140848d26111296252936f251b2d6493dc64319e5434e3779378a12b212c8fa506d879648b2140c48d073a1ff49299267050140363218bd89f5717d47814f55a26e40342cb4dfd85be0d7c18d4d8f8f0e4e62348c70505a1185e2528135263a185c52686910e721d741c7928d1f5625ac2174d51852a387a526c467245a0f2c9ce46918c2e4c74252846705d60ea46fe832505be0d94526842f07ba3eac32f8d8b106e0f2c3fe83c91aa20c846b886bd006e092c45788b31f2a25447aa85630e8e1a443948d8f0686411c6b98d5504e13d5609a906d007a2e3c9c68b0c9bfb185c2528467026a0e3c7aa8dfca0df19dc89b4f55894a4c7430b8135071e29343fe842f073a119c42588350cbe123484a8fc52612273c9334dfd909620c2526c4a512d70a845e24807a0f6002483746178c2e37f498e84a51aee293230bcdfd263a12942338d771eaa185c9168fd307760c2c22a848d085d185e7aa875d0ec612946bb8dfd263a119c17583a9026a4aec766842f073a123422a830906163a5c1ec8e210d8200cc12588af12d6185c8698b8e8c2f0f7479a913107f249ec7618ecf1d023b1c36f86170fb2201a869ce971d5a410c14a90d31bd2104401f8e1aa5773d544118ed09eab4c742338f551f4319ec91683cb106d3d569cf8dfda63a129415084171876380c6fe87630eba33e438793a51d8d37f625282a1263a105c6fe8e03998e30ec64992bb257a3e840848289180e06ec1154df99bf23cb47aa8e029e3f040c0a04df99bf20a6414d8f1e9bfb0b7c2488dfca74f13ec31253a58e3a4e8e3789114a63b3afc98e8d7d09223ea49d08467245a0f0c9ce53a1a6de4e7e5ec864316194e7633d8fd3062a20da9b7c4a505424d9e91e8bc4a63b04d42528ebf263a0e3a8e0c2971d5d1e463c890db06a50a160e08284895f369c08086f7077d129623384a506e6107c8e084aea50b1e5c7ae51c1883e0dcc23384490896470405944a5894a213c8d34dfd88ce4a1418d865f079220da252c84f1bfa12948598b8e9bfb433c2098dfd094612b49af90cf1bfa128c209936e9bfb213c252c4a526cd0c2623383b9061137e66fc82971bf9129686784a51da14e6e42388450f0e499a9ccc78d24a54e5e23387fd0ec620c29cac4fd0b654e4e3a692dba5b61ac29c8c79306b94e3e2d5862886130c2422a538d8102348a69dcd3b06314e2e11680711f1d4e26233818f01de083a9c3c0a9270600fc10753859d5a393c1968ecaa70700f405453818cba16d29bfc5590b694df603581d4a6f7411c38e93798de221229bbd03320f60c7a9bac4fb0b594dce0848e50a6e301a4099800b12c14dbe2568d9d095a0dec75e8f331d560a5c14a8f0b1bee1c8c2a385450a7e3c0c7778efb0d8600ec7e58ca904d2337a421c71d208e1bc4421536d80d202b40058132a13f427c03580a8a6d70b8c96d533d845a4cf47c753698ed6211a9b3c46709694d960ef8454a6c7121c259536180e240ca670c25719c14d7e8e7922510854d7603690daa6b70dcc05942818502102296bc49125ad4d6664f826919a54d5e39c8594a6ab068c1f553538ed60cd29a8c19d04594d3e246881126894d3603b8f7aa69719e489b5349a28618924b6c49312d93e8e0808da7045a3e3c3b58801033a040c7d15347902221229a2c78110914d0e47a8432a683116c5cc532f88924cba30cc4ef0c314cfe3c78eb0a5af1e3c3c492d6a67b06d409652158ab2165c90a9118854348f4150533b8b86344a99cc2e725b54cde27d92cfa59e189299ac44b10910a0e3c6828310921bc416853339ba22344920532d89f6152a995cf8902124c9e96a865504454a360ef8b8ea3130e4475f42a18db60a8280ec45b0d023e327ddd18909391b6e20b839d221a110e5ec863117b90efe7d6819a85431b6c80e83bf1fd611ac211813505420e445ef8b99171e1c3c76391150de2) (ReplayFast.packedGroup 6 0xeee425930a84fb0a8412293cf27aa09f47e98491077a19dc5c38bc508f24c8447a8f89077610bc5dc8b0d03461e4c2ac821d020616d491384530fc90eee122827d1fa60ea41508325279e4f541dd8b87178a11e499088f511ee23344709341077a19dc248846b1afa3b8c22888370e7213d49b78bb9161a0e4c0d1911510020faa27ac2451731114633b8fd3048a208c76d8b9905ee485474c43bb8776388a1dec24527aa4f3c13e8fd305420c941d4907f0e560eee710842f056e0aac16282c30526387470f8e2b1f2e377a13ec46b054209f433d922d077611441e583bc88a30eec9d982a104fa1244122922d0cf6080c9eb829308d63afc19e83bda5ee20da19ec56308d60c941d483c324b2208c19c84551d323b6c757833b067a1af47288edd00be1ca43738273117a253c803874304921e6401d8ed70b0a3b4a1ddc2a104fa497433d8203048a04d407d9079017e1e4c307427da7ae11ac1508245026a03f433b83bd106e1ce43b0874f0b0e15fc13e84f5056e0eec22887bd07b113d609a824501fa19dc23583bd106e15fc2c382a11aee0eee3c992f484fb12449dc83bb1afa13d49588fc521121d1c358827d06b90ef6122813501fa4f3c9dc93d708d60a843fd87fd27460ef46a188231e3e0b141618491222a2dc42e99293259a174278fc2a127aa031c09a824501fa4f2c6a1849110462f7c9eb93a3077a1ff43fd93b908d635dc5e28ec91f8a1744219874704fa23ec7658357111e1e6478f4d43826a091407e846b204616342c382a127ae4e8c1e483cb05260c9476882ab058a0b0c7558e791e063bbc75e8f0b1bee00dc6a188bd12e54e8e3fe87fb277203f423583bb1afa3b8c411849123fa3f1422a92530e8e0f0413e835d211200f49d182d0a7af4f549e7846b048a04d49eb842f23123afc42593d9a4ba04d48fa931f0f8a077483c8ed71bd604ec72853d7a79e4f54122846b026a03f4217931123114f5615093d3909e3faa9e8c48306de36b29e7d23d12d64f3621090cea79711ac988c84b263d4a5e9889296a793116c17d4ff7891e3fda9e3c5b509f617d29e2c45b05fd4f0e39885b49d27068c74952dd88d64b7441b53c1a0621e429dfc3d500960f4a94bd29722c94ef6009800901f54ee600f801101ed3d5633b85591ea94ede1dd80f704121152302c03d0c094eae09a80fd20fe4eaa7cbc9730d7200b47cb4b7196e219243218d0296e32dc43208b62a7673fac15052f78b0e1e4c97b53af8262370c2ac8793222a4eb62d8937f0ba6443a9a4c2e501be157293ac6cb0d8e0f5a826c4fb26913f660d381a31841380e353869f102537be37f88129bb70b94062490b847608e41aa479187a24e6413047478f1649d2164c2c900ee0d4a307c7e50b6913d6022804707ad0eee22782e501ee01146ed42c98f220d62150c245026a1d1c150839d082610541c38d7708d60b2433d922d1fa60f2c41b860f16c10b2623582450e8e04d41508413082a0e1c6bb8417073a123422a82c91c4241fc33b83bb106e1d3c94482e91c9e002c0098137015237a21ddc2450e8e04d41508413082a0e1c27a82c9848a1d1c09a82a1082610541c384171c064eb46f442a1848a1d1c1d4813508d637bc15093b3071a0eec7e98e2120fe19dc2178293059237a409b813d0052393c7628fd9106620dc766874f0b063b0435f9289209a3a5c12488b71216431a826cd7707720afc22a8ec7107641327ecc24507763f4c3a381351bde4ecc1c684f59c420f2474b8ed110463b2417b8b98859309143a381351bde4ecc1c682a1085e0b2476393b7026a37bc12293b3071a1d1c15083bb1fa6388483f842f057a3a5c1d482c91d8e1ae41498033049222dc48585630ffa2f7c3868ed11132208c7608ec9008643dc3ce85431d890eee1228747026a37bc9d9838d1aee11ac27a867b245a41b41e583bb106e3b3430784551076205c76744f58e8e37bc1508135048a10bc14993b3071a11ac1d480fd277237a49de93af1d2e13d401686770ac620dc766858d0b0e1b047608fd91d8913d61228747026a37bc9d9838d1bd23a5c01682a1085e0a4c1d4882307963b2473586bd049222bc45b904510f64efc1598fe91d8e3b0c36f805b0a3e13d29dfcde905263ab402c911d03d219045b853af826a03f433b846b0792094441b90890b0e4eba9dec6770ac611ac1d49023106616342c383c91d823b1474b802f0d863f662928fd904914ee609a824501fa1d1c6f782a1085e4ecc1c682c9007a3b1c84480f7214a004c00e801f017e02ac2e98bbd1b1e4ede40d8ecca76709143a3813510964ecc9db4def88d61d1c1228135083e213c24393b90969379e6f78de7052e37929ddc5611ba94ee68f0838aa76f3f4c2358245263e4ed683f8e34a76711ac836931f01f94ec633b875b1add4ebe727813b1d8941b6836903ca2a703048a953ad961a02045c753ab9c4212b471a4e03a70600f400980f685431d1c12281350542108c1c38e02a753190c68c53a5859e1c143d244af8cf6080c8fa84af0e5e04029d0c67720461d3c25751a5900a46929cfc5fb0ccd4c1e7d693068e8f04d49cf82450e8e212c95c539f909e1d1a9bccf8911aa0874197819d04ce101a8dec267237929860688c0094bb29745308024a2cb4e648b283d08e8f04d49bc82450e8e4ae295dc5590b0e)))) (q (q (q (ReplayFast.packedGroup 6 0x5d44e489cd17622e9c5e28b87260a2f7c23b84590fba2f4c2e185ff1772125c47a88fb1f124cac447821d240a0b6c600814300ae06a406787d90a1617d476b82c50e1a3bf22ffc0c906ee2f7c0ba8ba7260a1f745e985c300462ec48398bc508b211dc5c382eb07ba123424e8f8d11ea23ec3408f8911aa21bc5ee821d102217fc42485a51fe21dac78083330f461c3449b47dd80462ec48398bc508b211dc064837717be2e1c4e689c905d61d9c7df87ed093a3e3447a88f711f61a047c488d511b6223c5ee821d033a1f745dc839505424cac90281a903560ed411f82d505b600dc19080c70fc51f762ac867707ba123440888490bfe1dac2d585a5066a18ac2c782d50cc617e436991268dd706740f945ff9ca2397416182ab058a0adc6f18e4d1cae392c02c802d0dd634b413a426d82123512135c01d002e04ca118d1d1035f12348e18787109105d6064837720e6008c24989c9139a2ec45d38bc517be11dc22c849711ea23dc47d88e111b6223c9138bb9072a06bc5e985c304d6078411881031802050c06780cb1c8e2f643fb83b502ea19043ec426b88b211dc24b88f511c2124c01190a5045a06747dc842b10023b5c2d2927c835f2ec45dc8395178a11645d38477092e23e443688f711b623d447088d5139a27242498219040a3efc3f682a1076a00dc93181e10462040c8ea8bd902ea06bc400880324fa1dac199833505aa0b6c1358454835f05d4318839511c211dc7dc83e9103a018c0d7826d0bfe1c2c44f87dd1251498e5d892498e4e2c32913cbc500462ec422c8ba708ee125c47a88d5244e06f420e91531022110a913cb0d242b4944905c63917b925663b787070f451f8e09f8959028109ae3f1826b0d661ffa8e9c7510ec6499a8a9c22b0206454a526d251045a08147df86771499474641c926524cd454e93e9153081941ce24380c9109e2e3c2309072a34711ec8d151c38d62499c3c68848a2a7099c3b583328fd31fa42fd83a685031d741408830876305cc1d84fc1874a10227cbc395076536261af827909123f3a698c01b001a03e2530c5f50b5d25662e487d88fe3485419042a1872a0a82393c17717b10b3611b82390599102e2d2822885e300f407c421b8746102a066c461096903265cc87f1064a008c8a98f97171e27244e68bb1178a11746988b8703fe11e424e88f511ee23ec47088cd111e21bc248884b222a1e4c5ef88010e4e2ee41ca8fb907d206ac0d48267043603340648861117a09cc37086e70f3e3644178421b9f120fac5ee802317620e540ff845d14c2040c10d835d06ae362416a895894c329840a08bd30b6e17242ac937517991c9e8a98bc500462ec43f88b8f1a6211745c38479093a23d47c491151396273c13c881117ba36e4586841d0e4d08c61158231033a475c5ee4d8988fa3e2447088eb04460fa416a8fc092b30bfc6bf8d91058a1e5c6c448bf91ea23847dc8bb88e571e5c40e47278e563abc1ee8325222a1e4c76e86e704e222fc4ac87770e4e1ca493387611db5470640891149123224421942f185e223aa8a9c84f1f2d41fe39c87ed106d3e5e7f587f09f031f8c3ff4f1f8e724872698cfed0fe31fc45cc4853a63e11048f047f1974e1fc469882d700462e1c5d89305178a11fc22e8f8d093a1a0447a8bdd11aa4cac19a8bb90ed61fd624693468fe312943f844b18902106425847f188ca34c44e78b8713962e9c9828bdf05ae213c24388531116211c4228a610f1a1e1c5e9867703351a4e3f887f50d2534c66988b989c7b19dc3ad8559257934c66988d439096359a698cd31004604d41c68493171e2ec45d38bc505ae11dc6e88ebf11ea429446a88e102060cd43b5927d1002350c20e8bb926a23ee26a1d249085534c6232884f040a12147e293a127561214232921092d723d46e8494f87d62f723dec4791ba11dc61d18dd2869f0d3c8a9460f9002474a27ac31b008e0cde365826286670cdc21d833288a7498c7dc4451818e482a1f5c47d23850cf60278e3c867706b434083eb23a20882150c4971f5e0eca140c31f063609f60238f24848b007400780f8804704d412282a108d609f41ce84890046080c33d922d08aa0b946ea833b079620dc3b0828122290cee23580230cf60a8413e8489073a080c91e833d04f21024771833b07a6094c140433b89120e7413c84090676374a19ec135048a11ac011867b054209f4244839d040611541728dd51fa648f491692dd24b2433c75f8e9907224f643e48339067a0ef68e08ed880470a8413e8489073a11ac1228135077a008c2098415072235dc22886771da2114c76688370ec213d41408ece89eb20549bd8ec688a70e742358d770ffa208c1e48ec91d2e2e6417b8e2127724b2488a4451826a09f40118415048a0ef420983910ee1008e150827d09120e74235845309ea374c13c840900460cec1ea83d304a240c219dc39d08d61fec3fe8823104a204440788390502081433182070cca075c7c08d3085033eb496440239afa11ac22886771066408c3a78ebf054209f427a839d1ba6114c2448fc508aa0cec14090a5205a00640114451854209f409a824508d60e742448451276913d609a8245077a433c8c44453a19e25aa228c45101ee4edc104929688a3011c02283d0877b212c122846b263e41fc09a80fd1c6909f61508fed04f9) (ReplayFast.packedGroup 6 0x38161e292809bff0e745b04dfb9c0a37ec14b829b1bfd37ee6fd82991e41381679c8f57052a38128d5c467009201348d552b39d8a4acc6f453158c6633c631e8cf0a60f3e249a15305830a063488d52f7837e189297acf8920554b6623482031f8a4b6422a52eb8c7a191456f4b198c8e18f458c527f849a49fa642c47f08fa3212971c0eb19c54b4633f8222a59b18f459252c58cfe11e46d04aa58c7a2a9295ec64716a94a9e33f821e9b0719146c151b988f646e2924c63d1571466631e8c1482e3085c012865b02e12d5631e8b54a30319842da51458c7a2dba898d2d1086542ce00992a68d5b06fc99e86ad0d46204a7f3c375014205642d281609cfb11fc0ff90b290c716ec4314db589264af26d1c48b1b5529d609090a487eb121c81288450f0e1e341fa8a35228a2ec2421c4871b690fd681287870f1a121c42283f50406118c7e2908687eb121c81287870f1a46046da84651fd62e9c24391991fd640943c3878d23020fd43b59131171e48ec9af9153170e11fc5cc824108ba0b5c5dc82691b4623b2269c42d09650fd67f590250f0e1e348c08487108a210c10184631fce4644259837907ea354422a84d305d2083c0058196908740943c3878d2302121c6da8465233229d45c7902d2322454c421819524921c3c73e8241252f31ec3188c7694eb40943c3878d090e211453a914517bd36d62308db4a50b0b5c1984f1f8cbe3c7c0ef5199a3320dfc2438fe4a33340943c687872303020c4c98487108a2a6c8a2c463210d44c62428daaa1673e2447088eb043a0c9c1f34ee9872a3232041cee9010604d49065093a126466410743ff87fe0ce2041c08308c6121c1018fc5108a40943c3878d210f080c8594ee9a10e3b420d2cee9034942ce33d83bea10f421c041813521663fac1c65087810640f48fa8471090e12cc1b3837308e2080c20c922d1fa6356c9b4503788c64d8a80dc419083e0e9a7ecc40108a93c9697a931c9dd33f649714d5180360e8c8c044af8926080c2388fc5095d34960778189041d114e2158ee28803100494b426388ea114a041c0831da105ae7108de9026e393a066cf2504c61b4441840c9890e0332041c0c9052604d498c92851a4a0c0c18792cd06c2118424380c90526008c6a8842d108a0a4c24380231dd2406c6ce84550fce0e9c00682630d2a008c3f383a7102605ac2fd93a7002a00341498135015a37dc04193151cbd406e243813525ea4a4c81284550b4a34d48a28d85027a348a774c487040a43a42884d51a50a349418192cd08c2121c6ce845507ea2112692d2cd250a0d84230848701920a4c0118135019e210c692935f085a4094422901b1aa24b14975870f1d423ad414a93591bce170c84381f1258e39cc2fa85430c063ba26a8c13525ea16944039293258e354439c830726c9406e2438845204a1bdc2308205045a3d04288901b0fce40dc4184d25890e2114966841b01920a4c4219285019e0d842308487004644c41fa83fd204a08b469292c525d61c3c5d88195249239ca692c13526e216944038d25258e11541838d50a5eb006c00a81329aa304d419090591bce04f46a88e1ca0eb41d442252cd81920a4c09a92cd26314b4e2d585a50a9100160028320a59b4a14722c46126c5390622088329bc339046f082991c894af61028fc52741210e243846510861b1c3628830a52f05ac949c7e7074d0cee23e833aa50b3fac0648293026a0e2c768412f825e0d5a7d8d22d03063ec49265263884a4d6a91dc1ff170d3fc633c81891fe11dc60db8770a2cb10840c5920f243211248b252278212429c600522188da4b4a90fc18324594816628824118fd474691084b2a2a746748ff8830a14f031c7e9507388b20ed27fec19d1f713fde08188609fe303c41084fef88b2116c62d4fb1a4ba049272bc315071934b67e9925d1baa41e492b4c8d85ae11744324a4d8ebe484a49bc39526a924b634a86d11ff922fe859838c913f19548154861a78e16c23f1c00b0036065a3eed22d24ba065a3ecc36706e64da2228c481083212ca1f4c8cd10ca0eb417d423184063f1433c892d0ab23ec498340c981922e3a067c46f191903260679073019211443ec835f178a1e4c24882df1f9e099c88a802304624b0c24d88f511c211bc40087dd195635dc90f83e88fbb2004011823109f22ee23ecc7931b1113e61ca84751abe49841f444518192033c16f835f1fed08c622c8bb0833f11bc22a40cf971e032423780ce82eb169489b40cfa0e60324011813502ea27244e68bb1174e2f1423b84590fb2127447a88fb1f12223c4378231170e4c146bb923b1c9e08744258bdf08a22f4c2e18c0112b23b140a18fef019e032c2fa8e4709f2142c4888915123221841ed887d0352067c85344518ece3efc33b855926ee40d403980690ffe093c36382ce846341cc5e28ba700462ec422c84770fb212740ba80c90926212c5ef823117a6170c852822d1d7e3b140ce85a524fa20041fe88be8463008c2498ba7046229347da42319f7e1fb433b876710962f7c5e280231762124c102845908ee127447d888f11ea23544e589cf0ab240d41188bb9054208fc18e84510b6e163c2ffc6d30ffd08c67df8677040a156481a87ed0ece10740de823122a61b1c41c85fe8fb305d476845ff9ec64a147b04175a0e60324011813506ee)) (q (ReplayFast.packedGroup 6 0x16dc82a89cf098a131c261898b0b5e19dc2c88fad029235da287d055139e143c4428a4b0b6e41544e786a30d361314261854b0a921c740528019131e2662442c8850b4a267e82a89cf0a1e131426186331e0620e4a0289a9149e26464e3854a910b41544e788850c6618f453448858f2641544e78a59214a221426384c50b5e143c33f847f133e1a144988f89044604243198990933f1e4c852888508fe41544e7867f098a1324312819d1ca9221682a89cf098a13244ec86330c8e28ac4cf88850c4a28740ce94029323293c2ef8990938f1a8c34d84c509861524053871c931f16fc4c740198b6e00624ccca650b824ffc4cc401f8cd6271a00cc4c50032131c00f904b0b59262e4c589990b8e29524c5c5cb0b8a262a56ecaed0b7e2b72a0fc91d1269507642591e2910b131426481c511094fe642584c50032131c00f92330f0216d49fc8d670265269e323863d134d4fe62f293f8a8370a5474f54198eb647d29fcc4c5098e4fe24d4c6470c6626a2914d2e3237648a2a0bd03d0f8620da98fc67b08e247d498f9410a82b11bc3ae8830a35f11bc8d754139096033aa08c75d1ba9503e4278082939f29b44e7540d909e0fd2a05c75d24394fee42780b2a2c31d748b0524b8cf203ac10b52298ed247d27b9c49324953bce33c922887ab11ac1ea4ef1900a0cea6e4c385220929b6101867b1f59292e52585bf14a9263e2e5898e8d1337dc14a8ebc8d0f06747c346718ce21a2228ac4c709920814333450f9de6145428786871de23dca343d40b098a130c5368dc90d0d29b628593fb28151a1e34386450c8229b2779c4c30a1e1314772450f8a1e149c29084c51de23bcaa05c4c509863bec2878eee9eeb19d43454f73898a130ca058f750a5a3dcaa05c51b0a2a3dda9fdc6a30d364fea8f2c46123c9502628e85330a523dd2a03c50f0a36382aa02c4c50992188a707c5271c1d500e33f847d1ca950062478f8e8d0f131c26486870ccd3bc628586a30d361314a008ef127f63beaa00d4010a26500c7818df70d361a8c71d8ed0a807142c351869b0e361f1c3e48ec4a803142c351869b09863bbc77393fb8f8e1c6a534c4c5099227b453492f727f54ffe2ef84c5098e04842d753fd8c7a18cc53453fb8c8e269a9fcc7810b5940062a39000a2730fdc89c53f78d2a1a7c3b453f580da441a9f9c055027614c404351f98d721c4a742c0b5026e43ca30ac46323f100d635d80348c23184474286151df1184630986111d152416286890511691c463888c510e1a3102388c70f0e22342a26cc03b09b1250e03589429a9b0a6402c8d4c89af018488f4035806a135a9f8c6df225542c602590b08f63055c05846ef8dde1ec213bc8c304ed4fbe0178886a1fb43f404451478096451a866c6b70a5643329f6cf4b2239162e2c59062a7d7011c1879151829241e2889d113219900a6014813d010d135e2b784d6854f14ac8a8404180da010415380aca7d3064c90c8198a7cf118c10753e58d960aec188825e8e8b1e6439482f70e8943be25690ee9a9b1b846a653e39bce0a6c14c8e949cfb11e422c8395092e39f447a53e188c20dec25a53df893a10dc19a53dd88f219fc814427d879209f2960c2bb25814a460169290a5830c3c96053db8c16418a71dc5471c75418e376906285830b043034e3b858e38ea9ecce991d5e0a546f553d78076092a6f8c2f71be148169028cc099ff09047934aed99fe2b942dc8aec99ff171c2e08cfe95bb17142e58adca7ab119441853cf8cea085a937c3d908ce113c93753c78eb6212c41753b988ca216498f53b78f1a16b22adc74f0ab54ed622c849aa73b213c816515f85160a2434a915ea673097412f80090d2a436a957c46f27390fbe02d83eea4bf11f49574771883a1dc2302c1510c0947f617391fc9bb71b1c93c41298252376a3c5c78b267145f60168e9e924300dc49045cda4be17327eac29922f9359633d8fd491db11ec476485b8ce6216a485c90b1ac9375e22e8dd6918f01c4463497b897625ea9d9cbd10c5a2f3a670c6c719c14c1e9838f86970718f45c1439f830a0e7a980c4791b714b6e08493009cab395434251ab847a113c1d092da880b10143114c458cda19ac62244e7a356139a9c9c6b105c64e4a9d5cfed070d4e8e2358836a74343b42da464d8c9a10ca9b7c23726dd4dc633d88368e0713f438151e7840a479a9b7c23b06354da6336866b19d1326e336866b19354c360ce862882e311a497c930d02e10e7e2fd839e937f19144df53658cda19ac57353638b8e170431e8cfaa6bf19ec95f535b8b82171c67d863f16b94d66336866b179d46ae02791aa983718cc31e8c1aa6ab19ac5c54a598cda19ac52c535188d6494c41b53478cd62a5a9a1c6770b1d1e460c9879087a711a498683d507a608dc97c42918522188a356c4930d5a08b298ec44907b14c6611b93188d5b124c93e924b1f3a4c7435640e781ce0092995c39d1d4f12342034c2b88fe30aa1cfc39f1d4d0ef61de8e98a643002c0048132a63b1abc3528812a39319148e452df808a4b7a98cc239059535066a08d8aa5db3a6417b8edaa50312344058fc0a28b394476b81391c45378e6f19145250238a2790c6471e414a0609b8deca28b04e409d8dde9cab228c1104de39caa385c09e8de29eaf03445c04f3988f24bb2790c6332289) (ReplayFast.packedGroup 6 0x3c00b80ad19923f4c4e04cc98bce1d6c83749a381a20a4c09a800f002e02a46649387090212a44d180811a463f124d1c0c713363f7c4d14cd1847208dc6f38de50f7e37c2664c0c719a2104c6648cd51375484e1498135001e005c7e5921313aa4cf43c280a9133a020469193ab141a33249c353ab890212a47e25387852610c23c2c135047208ec20b841b14160e1c1c88a0d091211e422c849711ea3e243c2835d0206088c33f8feb10a2284a99ec0c719b33f4c66c5213852604d411c800f002e08f411b9069228b4f646d280a8a0d3122c1028293026a3f1425493aa9f9704d41ee8e079d7e337611c8ead046e3a5c11c90430526003c00b82951bd2386c05680a915622784740850b03e23b0c76080630c2639ac361897a99b30a4c06381350472003c00b8237003a0ef49ec8ab113c202b475f8ed30a8e451476b81330ad60d2489789c0999312546688293026a003c00b80a9199133561498135002e11a49079387199333246fb4cd1818e08e411b807f01024f6420b899b133a11a410a80d10cf2268a664c239046e37a46f387c907211cde3a488470882112c41a865d0e6d322e406884086a70d647e5835298c7501c7034c378026002407c4bff89f635225a8c1ad100a11f47cf4a3da50e0882515c7672425156e173855a8fcb176489b40e381c63f4a2eac48f023e08a2071c0e317fe28f424990a5045a4a4491640e3818e415466f8b510cfe1f940718acf02124b6c454888f11ae05042ea85c11456318a071cb511992415466f80e918c603ac66a87e50cf619b422d847101c611e406393dd266616dc2dc87390ad2334441b8cd920e2152c0a88ec08fcb19ec2388c8b186e1f9456780eb19aa2d446648c6308f2337478dc93b11fe374266ed05519be19b433f86850b6e16e46688793024616cc66cd05519be13ec66e862d19b11f966318b511992116c82a8cdf0cfe11e41018f1b19aa127447a8f890446040c3c985590fca4dfa78dcc6316a2332422d905519be32b62e0866d27b930de1098c8b16a2332482a8cdf040641a424f82df159e33542e0866d092211549628d5b02064abc99e4b51909e40dc23193f916a210842128cd9195a30dc3fb8f1b249e47d4916925d019a1b340f88eab0e3a37dc14d8f0aa7f3191c7ba8cdea75b496c4225079901a202435845d585ae11fc19a876b04320bac09a832519920e349d682230cfe337c7278e21264241e42ac85d517794eb67c4896aa73719fc96d4a2b893e3352261c2df14560d8c1a98fc309860c629c9c55927594d462d28100a67b1e4c7f9532f833a4c167c48f86a5f319cc34552e589f616ba96fc673108a496c42352d98f1a1e1c35852d787f24a6294ec02d052a016494e8274a593020c4c952a1813a0254012526b805e149402c926aa52302ec0228010a4cf3e3c2208214a32719cc2388213232649747c7822d0176004292dc6f7106a1cbc0cd516988623afa619c0370e2645a44a3817718651366361860309b11be639786f90d6149567808e5d027637d226fc4df01e21642929c55f0f0e16c2926c6fb068644e4145414b829641e28eecdff10253e460248d2709da1b4c41b401180223e421e9c01107a5474e0089392a3a300449a851ab802246aa0b8c01102e1470e0089304a30b004496c515580224b7a8a8c01125f1446e00891d2a1e700448aa50e18022470a0d7c011035d3ec60088fb08e8f00443a34d8f8022363a371c0110dc542760089184a0d7004499e505f80224cba3fcc0110ff1415e008939aa097004488d412d802204b2092c011024940fe00892d68ba300442e8501580224b927f2c01124cd3f6e00892c8921700444854fcb8022417a3a6c0110e9935960088d649f8f004492d4fbb802249527d6c01124a5395600891dc8b9b00442e648c78022231a71fc01120d515de0088576833700440cd46b180221ac2012c011004938de29288b48e431c6c39087cb0595385618a915095db01647ea8a1c94db1b848fc4a6988ee3eea487c13b121d0a8e1518e3e94cb4a848b7485f8dda019c7e5885f23f129660168057011129561af83630159293e73090570051287602c929093db0a5c02c802d12e64a444978325026a40524e7cc8d11ed26fe3fb8248934f08ac31085b28eb3172c81443d1889e11141e845ff816a43ca073c24105f9036e00880db01cd132600880e321c1131669385ff106d130e00886d120bd007e006909c80332e643a08bde802341544e78011003218f44f64019a0aa273c9fe9055139e19fc9fc89a7003213142648625033a3e1c7c4893114da1d6426185b7003e1a123acd055137e273a119c2330d8600ec3ac40118022269a4dec11f2499006653680191379269e4d38a1c949723d46e64a2b85be0d8c1ac4a1da0aa273a4ecc48d108d271e0819384932312044c849a99aee11524cfcebb1e2a0cb472e499981d20c624c8c4131f8d1a263448eaa931f0fcc22a46ada3a202ca00cc84f131d004600c80110d59263e00c90249317213c812488589063f6a00cc78100311a8e1208e368d37213c7f245158cee1da213bc2771231143e70a8e0c898713142618990898f3edc11140198d461a6c28780190e36131c33b8fac8033143c2e98018898f367441c903e8033143c4cf86a30d36131426185b7098e152c2a4871d014a006433b8514898f))) (q (q (ReplayFast.packedGroup 6 0x28a69c7927c944b21446b34a218be6423a50cc239046e0eaa505d06f1c5a3e7471049fba5c61da24d4c205135127be33589c293cf19dc9e349e3909a40f24d4c4931f89266e249878484e3266c13889c2934719ec108499d890e08ec11e84651351261634e86af0ffd1c8614987198d4a1a7438e45238a463ca2338cf271c020a547a9462f8ece11bc9b74407890a45b21e9c461001e08ec11b801d06f634ec9b743aba7c6379c75a82951d410d5680493a084e305dc4da426f936203444e0421f801e007407b80cf0489082e1c68239270a26120ebc36522c104fe09a800f002e00740eb826f0ce21fb409f83d301ee388a09fc23904de08f4246840706aa09c403f820b03ae04d400780171416087c10292511b4a02ac1d5862f143204fc44788fb0e421c641668381146225de22d89708e43003c00e87851f8a03dc232838d1c4118be1378355091a075c138807f14163fb410f43ab802e008408190a2843f08e411e8407033a102411d89db075645148c7821f0d02204451943ab93b608f450c83ab05ae11fc09f937911150d56138826f0416075c09a800f004200741d48355014e388c07b87850882065c4bb4355826a005c1378239047a09c400780ab1b4a1c840e2862f04de08e424482710ce21fb4105823b0f260d5416387248c5f04d41358e51133a04244f189ef0c5e27a24ceca21145218bc512472184e204d40078017015609bc3388239047a369409a908504d639443fb8a25021227a2138c26f047208f4753826f03ae388c09a820b04de08dc11c82d10596003c00e80f701f61c8438c820308e209c466a8fc48e4308dc11c82d1059604d4352869d047a1c6c390836b0f662674204848b04d643aa4ced10f225d19c6246867092ef003c00e80f712ee03ea338c67103ae04d434e800f04761abc00e878501ee34d48934785840608ec11e847108a919c67668135001e00740eb8e3101ee09c407d8d9308e23f149918cd48757276c0848a1884df04d4007801d07ba075c1058415083a09bc07b820308e212347e2426f9fa608dc70e869d001e008435781911c3200dc13783af0ffe38c2137c2391c3e08dc70e82931c420b141618e2b1bbe1ae437080592485082e0eb81350472003c00b8237003a082c4fa826f075603dc70e8e1f1f960a548348ddf13aa1e1405443ab826a075c105826f13ea003c11d8017003a0f741388cdd20d20e1c4ea84890f0a46149c3426f84de27d2105c1d704160eac711441990a228121d5c20b026a1a9434e800f0d5e08f400e80f704063afc1388387091211c42e8426f801e007471180f704063afc6648391047208dc1de87c91dc5082e0eb81350d4a1a7411c800f002e08dc1ee820b1c3a387c69a826f19ba0a5c14a93ab072238ac6ef8ab113c238ec3df8e271c4a38a44828e2c84df09bc105c135001e007407b8471026a003c00e80f704e2080c352869d0d5e08f41ee820b19ba0eac1c3420b8406082c352869d0d5e08f44fb83ab89121742138c2031991082e0eb8135001e08ec11e801d064a09c407b8203041612042318454841704d4007801d03ae0c9413880f704060b5c11d823d07ba0e1c66e8d751af227f422d84771ba223d44758b61046e3a5c10584691cd60eac4fd42719a6a38849d5838683af031c4d181d704df3f4c4d741d78ce209bc06880c700421abc11e8a4b03ae288c4d986790ab237c4333841d221a17f20ebc48d018e19c45258fc504de034409a823714b642940eb8419083a26740848270933b031c09a899d1c9e0b0c671838c83af429424680c70472005c010823d0812101c7288811026e04240eb8deb135a33444f34a5b891a08dc52d92ed1d7e29b4232838c94db1f0c8f04a5b891a005c00e8133045a08dc20c83fd108a49f43c0838d105641ba525c135040a09ac6bb8d7d1aae0b0c6914a11826e37da4cece4b05ee3962338c48904de03444d1823904763fac3c991c106ba0d54081867106ce12ac66c46719fda034401086af142219c44d6899d13cd19c6416867f0d0229c43388a5a9423008435789bb147e2676101867925d120b679c843284e326b46f889e684df268c4fa826f082a107420c8a0b133a283422c82711fda27545258f89260247045084271934627d41378419141a10545058459083a26745048477092e23d47c4827124a218e45084271941204d44ea826b0212437c7278a11269e0e32137c13504de2824138848b13aa09ac9b9427184de08e475782371d3235f44d189f5026a08f41ee8409080e3f1413888af200e3e544a38e531daa443c4168ebf071a12ac771482d8a161e5438c8a6d1db109c6019827084df08dc74c803304723abc6be89a313ea1a9434e86af047a0f7419284891ba61744204826f117a401c138c24720823b6c360882d1dbd09be729827104de3b543708e47221e3b6429f8deaa2db11947e2514582064e42837cec91f3b0bdc74b4e079ae20bdc6c54df1801e008433c897499c71f146f14cd9818e26bc6718a0099ab12241c64cd1847208f433c916d042a07ac2208406999312042318fc4934704d41ee8e07242604d46648cd11f3a268a668c2930472003c00b823d046e4512664d213018e33640688293018e04d411c82371346106c1c88cc919a204f466a87cb0f8a4f8c78282f71d41335611c823728363aca664c293026a) (ReplayFast.packedGroup 6 0x40c7ea808692fb08dc752820b02661aac34e8433141a0bd44dd89fb1e19256e4ae88f5086e12745248a0d05ae0bbc50f879f06d20a5c4fe48a384723af441e8eb88bdf08dc4d8842b12b50d1e22d89b084df19ec41b869d0d5e09ba166c5ef0e35075624981d484db1b0c93541d59da2082c09981d5109a08e47568473088220f42488ecb143e0cb4166826ba5c626ea0eaced103aa08e47568491091a20ec42689d714363b3c51683e5260d075611c8ead1da209b42398133091a20ec426883d1d9e271c765832903aa0d1c4e941d59aea35e411c8ead002e0084135843311ea0d1c4ee83e107ca23ac740845903aa108c4ed4347886623d47c4882d043a19fc1f28a38859b29244ef8a45147e19fc11188a31bb109be7d087fe84db08dc11c82930e32410a135c6a50d3a0b3498c80a50e35091623c928707d5087e09986ab0d3a48a2099c13f026625fa105c465090e213c6ce8fc482671e14243813f043e266c3c2849104d6091441e81330415087e09f899b13023f4c3c28017004221344f18491091a36945388e57130e0754749897c827f09bc4c2826d027e4154522821f247a4af2137c21f08e219ec09a801d106e09bc991941084df087c82a826d027e29147e980c70f0a29242e58493092234ea09fc21f245a05cc3c2847320aa0d1c0118a3508b2127447b88db027e09bc66e87ed117e123451c48bf872a41ca137c84b1da104fe10f878508e641541a38023146a116424e88fb10de223c47b8fd3018e11c435586a50d3a1abc53b826f13e207fc4c68d79027e127c52e88bf028904fe0118a3508e604fc5098a39072a32342488a2c931b415413781352592087c3c2826d132612441c648bf80fe08e411b8e971d5a4dbc14a8739274a281222bc75d26dd0d1e1a3821f08e219ec09a801d08ae37542f3c84b2015115e1a3821f080f11c49884347843e1e1482a813504de0d1c8058993080e124411c826b13ae20f49c24407843e1e14248821f068e127c5118fd3018e04d44cb434784de087c7e980c70f0a0d1c4ea8a170b9633242488a08868f087c3c2847104da04d42038ed113f209141a2834714c5101e10f878508e6374447a8f89092204fc137821f0f0a09b482a8135047209ac1c6883d10763ab49c28ecf131a286c1f28f8684df266c10f4245917e3b4210fc26f1fda179c122821f13a226b42e58457080e26a2317c23b046e27a222bc2450cfe087c4e88cd11381101e2f3845b1362115c1379055043e1a9434e8239046e033c3b3862f132637f42038fc4935327bc9ee45e784da26ea137c26d04de26ea1c3c67f2736172c439426f848a09bc82a826d043e26cc4d6813504d608ec11e867f02124bfc6a28e4f1cbe115c22a8993071909be4d4826d1376087c4d98477026a115c237846b093a0e3409f89b1136a23dc6ba8d791dd226da122d0551395087e1368135001e08ec11e8237003a087c0eb80f7070e09bc69a8e2106d6091423583d3892211521c3c21f046e075c09a800f003a03dc9d84245826a003c00e80f7027e10a471141d788de075a10fc135048a212c10f42459aae091482a93b104de270471089cb0b8238a43e68d66848b04d41c382451aae0f4c9d8826e87a704d41c3824504d6385c1e989ac848b003c00e80f7048a0ddc3174387826a003c00e838701ee504c1224387826a09ac136800f002e2d846ab838704de4adc0b585e70159355e11d823708de1d741904b61826a09ac70b83d3046e38741358e170472387c4eb89d3065a0a5c7108e2f0f6638aa1e9c109136509b609a800f047608f400e846504da4ee45b083d301f226741378d3508aa128c7114d55847208dc70e8e1f1c2e38ac717832d052e27da5b0c8592772119433d940b1ba909b65b0826c93f33f4c09a86ab0d3a369480592a50ed109b6136899d06ce11942418fc50d4a1a7411c8237080f35c44d7871d1aa909b6243884f08ca3f1409a840704d6003c00b821f1e3e12d42598d571a460b0c4fc826d13a536968fa821e9a8f19842d386229a77287c66489de94bb003c00b8021003a288c2e18a5c99c7116c97f4cdd88e219eca0b4cd9847a08dc87d4cd5879610aa5b0c4870f0929c634e86af24621ffa203c205080d27a63b383209327142441e84a70265262622c8cac8267110411c8017003a124441d848d026626345388989148a28b451c8993133e04240118d471c9a28d41f28e7c931319fc4f4898894e3127c5b049e98cfe08ec11b8a6313d2287c524939b19923e240638931064237643b38a3e94c716dc8758a2293d329c44d9849f1fa6031c4cb498d93e218f44f44989931a2622511c5c10b96298a4cbc67f131a33245178cd1144526364cb898d19a319346ec4cc9a73632e60848fb696c326ec4d989ad139625fc538c67f14b7042441645098d4a110434e8239047608dc1ba8509064203a40a889af0e3a0eaa525cf0d1dfe1e747834725847208dc75c8ea5052e3c1a284c3750a12055c5254509862a296c1ba883d094e46ec41186a50d3a16cc0ad840f1076123438e8509085e1c92284c6a50d3a1c7400b80a30a1229c476c8edd1dae1e6c4e84a6d847208dc7348e7514da399a538c1ef0c4d29b67398e191ce232e47374a5b86ea11040a68149047608dc1908a4ba37626bc3528239046e1ba41d54a339f124b42518c6870c4d)) (q (ReplayFast.packedGroup 6 0x16ac2d18f151e0200a40a48e3313e23c3c0ed86a886933b3c17a8df5006e07a428e8295218108c63768ecf05ea37d414a80290a3245ca113cecf05ea37d414a802d00e201d474592831df100a676782ef1e1200a40edc2c51dc100a676782ef1e120bd46fa8295005a0164364852f069214dc77c92831d1610fc73b804d02ca076c305858b20c6462c1ee891903c23fec43e8227005238cc4a084ed0462064a0edcecf05de3c2417a8df5052a00b41a485371df24a0c745852f087e39dc0b280591b2e13ac43a8029011238cc0f08a171282420c0ed848b1f8913ae76782ef1e120bd46fa83490a6e3be42978110887f3b3c1778f0905ea37d414a805927d90d261778f091d9e0bd46fa82950a5e1b24556813d09d638ca17ac069029a0b1c4f042ef9d9e0d2471980490176052440f8f0f0f3a0bbc6fa806905ea142c51642f580d23b3c0a48049052e1b8435c8713128a044429c8ef885df0d247198ecf029202ec40f8f0f0f3a0a5c37086b91b2a366402c802d0a621ad46a68947128a25248038f9510f624bc124827501120bd4177839508f610fc47281e71f3d0d260818d951b320d246fa80590a6204f4517d13b15d90d2614b86b91d9e01a40a68043145e3be403381a11e2a0d2451a8a3912c23b8251cc2971df2019c35c81a11e2a3b3c0538ee113ca3c7251ac043145a3b3a517c0431d9e053403485398a7228b650f80ac938f3c542d08f009203168478a47018526365c40d8f1d1dc23c6425b8ea9052e3aec7f083238e0a12b41918e5d20b63c54776850b1df2152482781570f9a24448628fe3200e0bac48089c71cee0ea48324323829a0c8c1a08701071e1f342a44a23925634f475d8631115e41148314a1f85863b8250dc07100ea184250bc1e903ce39dc9488e8a94270d947e14a0d88e24dc2504c02f222527ee017852922ed27e6006800903b527c62b686bd048e4aac3a244c3a032130a26dcc4509b619ac5c5922f155d13e622c84f88543116415044df8cf2137a4f7c45925e127a628e940693bf19fc817462f88de18ba39bc84b0e6d250e01f894293bb1e148c942b185624fd24edc1ed228d145e163900089af145c26b49c78d864f5a4dbc44b2029038e0718bba93631d4c93249a988f63e8a1f4c45d07d1266623d92d490b7119442d4997840e3542150c4750541264e23b933289cf352c273498da13a474a131c45904c5261e24690e0925b1b1449649858d8a338249bc47d126d260611e905e92b7123482b455b9d62156c83c48cb8ab217642d84635a0f2211226dcc4512b604d4336866b0cd2260446589850f2a172c26d86351719136e0f08471093e3f4c91683911d8a4a8c7648585106e3b048ac86bb1d2e00ec26d890d10d609241d49168930b3114335935508e24c4462648cb930219ac4658c38930304fc334897d88ca121c4aec84f275a262a4adc633027e19ac3348b25188a2e2c6258407189a172c4658c39192a3f747f88183018e037c0128cc9185a1564283904b0f2616d2465c66b0c9631145c58407026a125407a8c2708b63e34081864517fe30f207ac4711f7e1d9c07a922122b2466a459c471254a47d2451c2df14991c9623c8c2a8be7213496f445788ae35dc2f9445788de115a2f9c23b047a07540cf451f847608f4239c48708a90f860ce92a6864f11b44cc42cd8d4a1a742f982cc85e708e475e82371d560cb47688e5f06fa0e0c0a68149029e37dc71a8f03052a016489d89f51e160bdc3df8f1084d72114420876b01a70754069883d107e3c7413588191e1509ae38c82c51dc5034e06982930e321c92069c13303aa3c5c28483e11be6054471781571dfe232c0a68e5b016a08dc75280331146147c1358d911b1a04fc239832712ba0bcc475895b11662204069495d80662572465c6ab0d3a26021f0cf17046e3a9428f813303aa1424451813f08821aac352869d001e007414a897d1196082c0638fd31376031c7e9813303aa228c11b8ea51e2e14244be8295064e09ac6c88d8d08e60f824bec2371d4a00b40ea88a3052a3c5c28f81330a1204fc355869d1cb6053c0a48eff1c5e25f405b89818ac615b43b48f0c92fb04cc0ea8e5b02923f4c1a2826b11aa3c5c2848d911b1a082c2398335143e0f861f0834711d502de17680b712bb40ec82043e1846e3a9401681d511460a5478b851f04d62354099850908e6110421e8435093a23ec43783e11cb60cd41a28149145e282471782f712b61e7c4578f9512e50f8611b8ea5052a3c5c28f8133027e1aac352869d001e00741f088cb9c5e055477f88cb0ed203fc786867b245a20dc38f8eeb0ad249aa465c1551dfe00b414a851f0ac619dc465926b106e3c34775895d1e0e292c29893f3222e1ad24aed0ab21a2142c8658ef487c3040c03f8f17046e3a9428f8133018e3f4c0ad85b707c1147e35e86c10a3e3c32193c2ed064e27d41b48a0887c308dc752802d052a3c5c4ad83e10f4627424adc24704923c341d6851f90463c4a1f0c6e100be22bc45b8f9510f609d489083e107be142c28f8f151d12443c77a48cb8ac605442c68df31dd60a54935426b82663c5c28482371d4a228c10584730882232c47a895d12b625f424e8a49141a26043a0826b147d26066c88d8d046e3a9409f879f05fe1e8414b80c7006616dc4fe8edd058637cc0ad80590a62) (q (ReplayFast.packedGroup 6 0x3bb477090b91d5200ec43f8e8b0dea00c46fa82b103e2142c29f8ef900ca13cc4888fe3116a42b47878f190dd2376c1e584310c2a0652018cee121723aa40188f011d9e04ee09d80011dda14941a18f15036602bc78741b38ad222d43cc877482f70aa4767403186923972014cf0f015e3b3a000c02900623c240008df50a8a091c76782f503b60aec3d8406b9bea0b1c767403180623be40008df5005205ec28582271d52091c151891311123b3c1778e5d00c20d0403581eb128606cc09a8e33016a043410c908b1ff6182c1ee83cf1d760a5c2c543cf80623be436f817b0a160bbc72e80011bea091c0148341128604d40358ecf03d606cc71980b521ea0c9496b8ee0868300046fa817b0a8600c41778ecf068238e475d4341806200046fa817b0c22091c1138ea90a163be401482970b16206c77083dd1e3207c41e5842c85df00046fa8ecf048e00a40268069029a02a415dc1f11dc10a8e12380011bea05ec2a18f010a1600c477c86df00521e9c26b8e8b1cba250c0a68ece848f00046fa8a1f1d9d089e0bd80011bea00a440d8f190e3e49641e79159093e029c0ca4031800237d47468226800300a40008f09006208c6754808da1723b82018c02900023c24364804d0062392477c4031805a0004784807f0a3a00c414982951d9e3aec770901f0dea21fc72e90131d1649540f382bb011900c628e805b09de00b40188e8b0c22079c87e403180623aec0008f0903cb21fc77040318052000478486c9009a00c4780854121ed00c601680011e124a0c3768e8b006239740388230800300a415182471d7605ec01484dd00023c040f28ea907f23b820f2c2471d76079477c86df053600b40188e5d00e60d02000c17b0a1600a42c285831c663c3c1778ea9053600040f081e70a323a2a177c5810b0a05ec26e82471d7601fc014804d06820fe400a807703f225d40c9424782f6142c01486e105323b84275887710ea401c82284f705de14d42c285831df238cc78787a7048e3a2c4ed8ea885df05ec27b84dd1dc200a4177848b1d510bbe78084f709d621d47ca8973064a21ec4a48877200e3b8414c86e102f6142c03f802d125e47e41778ecf05d61e543ce8f1d1e1e12b42c6815b071913de151802889d7016414c817b0a1601fc01484eb1d5200b450e808903c213dc0f38e8b054614660b2804d0b0a16044ba903089ef3c04177925489d73b8401486d7091742c421fc2b71d9d079603d81e486830d0476743f9854a42c21a0c029009a365c1a0829b1dc23cfc754434186823c5419b8ee08683079477c86df00fe05ec2858705005201346cb85511dc20aac79f8ea9068238cc1fc8e8b03ce1e9c8288a5887f308e4014804d02ca42d41fc8289064a04947428e5c868300a42c282a38e3e01e20f2c17b0a16365c29a8f0103ca3c5436e879b1d9e0a8c754829b005a47e44a4887b27e639741a08f3505563b820f2cee1066e3b3a0bdc029218601e201bc6df07b63be2015c8231e3900a676780291e123b840f280291e123b3c0bd8ef91dc20f6c01b8df51cee00ac6ca8d990d720a6c21f8ebb00b21664490887710ea06748038f9503e6092413a83a907ba10ac2568f1c887f00a478480371bea0a6c35c8ecf02f63be477083db1cee07a4299802b225a01ec1558e8b03e642bc5918f3500ae3c5429a83411e02495489a43db8dc21b7475d8f1500f60cde15590ae82f73b840148f091cee00dc6fa8ecf02f60796754804f227a01e20bdc05b0dbe13bc0f48533005636546cc86b90536022443b88751e3a401c82284ad049213dc3d383a90c22248475d82ab07f210a201bcecf00523c2473b83371d5210fc2458ef91dc23c7416184eb095a244448a8919112a0f6c46180371d1607bc891842f1d760f7414b8e52806f00dc0b1806503ca184c88883dd08520ea40bd44eb80523c2436f80431d9e1e9c7458e9b1c36150c0a68f0109ae3972245c029044f089c784443f80863b3c0148f090a16146c2968ef91e0201bc0ab8a2c866f00a415acf091dc212dc03c4227a29201e640d8f18805300a476740318a32243a014c0291cba1b2473b80791bea3a340218545058e40444a68ef91e2a12f403086e503b6259c15a81571c663aec0568031016a08d40358e8b0c22058c43441db9d1a1b242a2916a80f300a473b802b03d201e40ed8e5d0d92089c3e589670a821bbc8648e331e2a3be428e8f2e844f397403f8f0124aa14bc0468ef921921f2478e408d80aa021443a904520ce3cac75d90bd1e2901e673b81e9005600a472e805500fe089c745807900ee3be475d851d03b60cdc92a808c866f1b244b385410dde38cc7978f14844f39dc0f4802b005201fc0ce81f303b601fc1138ea905763aec03e82950de614dc59190130a5e3c0215dce5d00aa01fc37a807b20263be430892550a3a4402113c07f1cba4b047198137091601f431486110dea2a0c809815a805339dc014800900e201a403a80731d1637d477c8ebb03c600ac1138ea91d9e0aec747833714361474275905120c50aa68bd8f1c8053365c0148ea909163be41548ebb009e39dc21f8df5005607a428e8ecf05763a3c19b8f4b09d74b0471980591b2e02147708135027a3ccc7988f00891714dc88c443f8a8a4462014ce7700523aec1a4d01f1d9d00a676782f51bea0a541a48ef90a6e) (ReplayFast.packedGroup 6 0x3c647708f1d07b612b402b82a714ca07840f38e771d160f2c896842b1d760f7413a405780b2015c75d912d1d1501968958ef880bf000c7848325068625cc75d4037800600dc78440299d9e00a475d82ad20b63b844248eb107ee4a62014c0291d52000c15a40538b123b3a014c0031e121b840008eed052e00a477c8053128e459c02e8f0f0f3a1e5c4e3405d80ba00ae0158f1880bb000c40d8f0880a700a477c806f1d9e0004776803b00063c2414b86b71fc6401c44c85ed125e092402e89451f2a014c78080991c6600f40a88a2c80a7099c2d085a31cba017c029405d87520bac2b180031e121b840008eed22ce1e543a087f71e1e45c478c40318d4e1da2014cecf143e019c76780011dda000c78480291e02055c88f803b052e1b844888919122e401c4618949125e43748b382eb064a1e541c540299d9e0004776803b00063c2414b86b710be2ab40a8814d1c66397404c90b709ad000e0008eed00523aec0018df500d600c40328ea91d9e017473b8ee103e2023488380b10f6201bc0a88f011df238cc83390b71cc102360148ebb00ca3aa476780031bea017473b8ee103e200c403580011dda151c29f8f011df2419c48889051fc63c3c82e8e610ac638cc0a88be080bb00a475d80651d5200c40018df500023bb426c8903208a023429f805c811b3b3c03582a880db159478a406580ca023473b4065800637d403680651e0101b60018df500d63c8c77c803100523aec0008eed20ce24447f184d50ad215ac78782c11c6500c6018806b800601aa018c50b02f5000e0008eed0a523b840148ebb00023bb400180311cee01b475486cb057e303c767406d80b21b0c14a8a648063000c77080291d7642e47548ecf058a01b401880971e1d01b616286c7181d00c614a80011dda1b0c02c802f1e32180486389fb125624340f081e705ee21ac7458e3304920594022913e80073b840148ebb00b2000477680031e1e3b3c018806d21721a743638ea91e320a5430090c713f624ac48181e705ee3e547458e332522014a036cf1500063c3c39480011dda1aec0148ebb0dce3b8402c802f046a12ec6ca8d99006242e4754829500da3c6430090c713f624ac481890d03ce3e5449e886b04e609d43ed8249065632344718f9e80db00a475d8ee1006242e475482c51e2a000c787872900023bb435d86e7046a12ec86a86a10fae1c7449e87cb120638dc780403180523aec0008eed00063c3c35d8e7722de240c822805914ca0a5475492c11c6600bc0f4890d10fa021409b8e5d027a01b478040039dc200a475d80011dda00c414a8ea91d9e42e49f28e7707520f2430181e91e32001c4848897000500c677080291d7601640008eed00623aa485c8e7714ca1afc78c83c927ca3b3a018c0291d763c543738ee100b20004776802f1b2e1b0c7678a65058a1efc73b80311e0204e47198f451cba168c871814f1df24a0c74581ed02760bac7319040827701c41c58391064a0d14254827308aa23041f9891727b504e63df8315008a3d0c0aa85870716052c24192cb01f500c60148ebb00b2000477686c314ca39dc76787bf1dc20b14373802f149e3d1c7198e5d062a0524018929f0715035648389510e8502a64118f1880db168c02ed0671df1014e75d8f15133e3d32018c0011dda41742b180291d763b3c02c802f149e38dc7198f0f008a43fc70a8f151e8e3972014c029055e3b3a014cee100523b3c3e580531d5201b402e8df5006239dc43f81db1bb63a2c4848f1902c6225c0bf40539d9e014c02e8df5203e4b0472e81371c65014e014806d00ba37d40008eed006239dc01c8ecf203e1f2c72e8055015221dc7f180531dc102a63e58f4f010900a602e8f01015200a477040a986924952014c05d1bea21fc745805700023bb4292806d006239dc01c808510ee3f8c0038f191bb602a4719827d1d5238dc01440a980023bb473080351d523c3c3ae90d680db01746fa80311cee078c770887f1d1501760008eed006239dc01c8d971d2201b47549269064a017471983491cba02d40328f010ad604e4767905b1e2a02a406a82f71e1e34fc285853f0bfe3be2054c56b0d86220c4408953120e1d147308f0f0a1634fa032c5171d9d01760008eed1b2e3a4475486c300da49a437a935d09120f740188e77007a04ec02e901f118a0d2c0a3890b156245d40548ef90a1606dc745806503c904ee2a3815280bb397401e806d24d21bd49ae848900623c0409d805d1df214fc30291630b990176745805d00023bb46cb8e911d521b0c37a935d07ba00c473b84ef0a1a0796308897a827700f40008eed1b2e3a4475486c30dea4d7403680311cee461c77c850d1042240c8228ecf209e02be82d8f1480631bd411c80310c1602bc6fa806d26ba00fc8bc9269091218440f589432116231c7c740af8462000477681e51e02149403f86f51b2e3b84767901f1cba495409d828b07ee0fc40578f0f03663c5478e90ef220627920f2c03102f614ec0f2861080633b8485c8ea90062089c6fa85470561089e0008eed007621fc745805703b6243443e852903ce021409a8ecf1e3a12b488a8f9a83b7014c3e38f1c80a700047768ddb218e3c62018c0011dda3b8485c8ea91e0200c49348f3500a601b477c8df50a2613cc4888fe31d9e38dc78786c50f7e49e2018cf010002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8e411b8721075500e61498035047208dc38c8eab1e160a5c75e4035806e08e411b806d006a00e40a8868880733f4c01b8371136600d40368037047208dc75e8eab05e60a5c78b87b31e1500d60368035006e17941c18371047208dc3db87c30f92452c03981510fca355496380790071021e23b847913ad00e601b8371138226cc2b6803880f3003c010821112ea08e411b81f1077901ce3e48a1900db212c01b838306e21e040394035806e0df41c18371046e0524036803513ea01cc7558e350f5a0bdc788407393ee0bcc78b406d80da00dc0908103070a0df41c18371006a27d44e987251ba223d47c482230cfe1062036c037070a0e0c4fe8035806e053411c8237006901ae11c823b09224e42032cf8303464bca02fc20308da3f1202ec7811ef1015e33f92fe80a721442f040459b16147a01cc239046e3a8c75b8e59052e0cb478287b31e1900de00e813f0266212c98f897e806b0eac3e48688805f093c6fe402b9cbe284471a402984f604ba003d0f90809000e33b88368003000c78480011dda149c7708003000e000401a80390a9a3c047678eed1bea00bc0158f09006e015c022894712923f8c43d889927de026404385631e1e38cc2e1802924a9011601a8df50006001c00080390a9a3b3c02b80371e023bb4017802b1e12459c3ca879b0f3a3c547878f1d095a011443b88751fc6401c7ca90cd029e017c0548389056e3aa2022c003000e000401a80390a9a3bb46fa802f0056021c2d5925480733b3c01a8df50056001c0008eed00063c242ed803910ee21d47f18f95208a43349f88ef90b42168c27d8f151cba399475d863d0c623b841558c4e807300d46fa802b000e000c78480011dda00e42d184fb09fe397402a90a9054e39dc0f081e7204e3a2a01cc0011dda00d46fa802b00063c241f78ef8806b3b3c01580011dda000c78486b700ba3c3c01a8f010f3a15a40228523113a00e401d8e331cee3aa418782b91ac60f1c770404580063c2437086dd015e3aea01ac02b000e000c78480011dda055c29e8ef9143e206c7708f191e3a12b425b87cd07223aa41758323144500ae01a8f0f0056014c6fa402b808a3aec14980031e12365c14d8ecf1dc200ac7544053800e000c78480010e023b3a022c0031e120a6414b8df500a63aa201acecf000e00040018f09006a3aec14c8044806b001c00080031e1200d4754829b008b1c046fa40359dc20a4c0008eed00063c2435b8d97008a42bc78a87970e523cfc0238e33006a15bc06a4045852600047768d9700260024039807b1cba3be47708f37008a0c3c1818e33249a01b401a40459e6e097413083b90d2a1a5c19c828b05d244e2015c6d1062236cc12f800b00120f141dc828f06721a7c1749139051100a60008eed00063c2435b805727d638541538ea9008a30cc73b40079dc2023477c800700d6000477680031e121adc03c80291bea04e478c80651fc600ac78780351c6604f4389894910f625147ca813b188600bc44c8563200e051c7548d3d04923b3c17583a902aa0aac2fa8ebb10b627b20a3c0011dda01e40148df502723c640328fe300563c3c01a8e33027a04ec21f8c42827b000c784829305363b8413e8ea88277001c09e8ece805700ac09cc0291bea000477680651fc6431a035c0031e121b7448040079e3a00a46fa80011dda000c784802f00ca3f8c44c8f010ad638cc4438f0f00d601e42b190cd0d6e001c78a86dd0e26252443d93f31cba02a475493eb1d9d02a680380011dda000c78486b704921fdc054406b80063c24149806a800f000477680291bea00bc0328fe300063c2478088871e1e01e40468ef9219a1adc6cb85ab0f52208c72e92551e32015457280070fee057c7708e77196e00dc41583c712963d241d5407980063c240008eed005237d401780651fc622642b190cd200e1adc3ca870f00f23c042b5879b110e3b3c7198f151e1e3c7418a872f10461da478c86d10fee0924754407980063c240468ef91e3a168478a87971e1e208c03c408d80063c240008eed005237d4767808d1d760a641f7408d9dc200a46fa805b00063c240008eed005e01947f188990d6e0aac09c8f1502763c040d0856b110e023209dc1391e2a0aac0018f090dbe000477680291bea00bc0328fe31132158c803813b0f8a051c719814f27ee3d448ad8e5d1fa63a2c7428f2f064a078c14683891cee005400484ad09464fa20a7c0031e12000477682eb06223aa414d8d3c828f1f141558155062a17d49fb8391277a436c209885a8277000c78480011dda01947f18f0f0f2e1ca401a8e33027604f63e68f1c8277000c78480291bea000477680651fc6433435b84bb1886294c14d893f1d521fbc13e8f1882730aac0148df500b6000c78480011dda00bc0328fe31132158c86690071b2e1bec462833706860a2c72e801300120fc41fb911f123221f409c8f010f7204ec78780351c66055418980fa82770004776802f00063c2435b8d970e5e36cc7d28ea91e320a6c4df413980023bb401780031e1215ac44393f3011b38cc787806b8536181c7544065805237d40018f0900023bb448889571d9e01ac149829905361c3c3848ee11d763aa40328d971e6a3d241928343061a0f1478a91ff0ee61ca4787406b9d9e22f443b80291bea000477680031e121adc1f7881b1df2) (ReplayFast.packedGroup 6 0x84215cc10317fd0ad64259098856300ec08c8a6b0cde297a08cc66b0cda295a089c119022600920e6c11903990abe3f68fbe855311c433d8f911346013438f84ed0d9e2832151c02313290a6e0ce90ba853309a41f64297a1760a567e9922d03d2429212fc84d1fd500ee12f84bb0d1a213401d8eee851f1a34426922a851b21444f191f50d9a1d24145c1db213102ae021806f015509f642691b684c7429442693510d1906ce24881b2834f069c131427b873a105c886427789262772139c471036509c699686c90aa108860ff84c1097e1964456822084df20e484d426d8bf2078a135c8110c510986051815a84bf176c346425d891a06ca127ccb925b509261ce83d4848f44a480b424588e219ec696423d830606ba11dc35f1b5100ee3399273106a20bc220846b0da641d2007c03b001d08e6238935e846f1e042f2837d0eba1f4a002c48708ca19dc002423588da0852118c4491f91089e033827720cd05de5d58b0502ee2f2a10fc72f27850016002895c842300144be420b800a18d20fec0050ab507a6002929083cf001495041e5800a1be20f1c00525b1076e002907883ab001492d41b3800a17ca0d7c0050991036e00280da8023001400841a1800a26320cdc00523a105c60028170832700148e14191800a45520bfc00522a105ee002908682c7001488d4161800a43ca0abc005130d054e00281ae82a300147d8414f800a1d1a0a6c0051b1d051e00286e2827f001484e413d800a41aa09dc0050ff104e6002895a82670014825412d800a04b2092c005024904be0028fe481ff00141df40f7800a1d3206ac0051ac9034e0028fc6816f00147dd40af800a3eb2054c0051ca90236002893880f300142bb4073800a066a036c0050d6100960028024801f17b43618e7a800b003c149800500e6212c38c4005800a003c11c8237208500861208dd6803b19d4510400f801e01e400281d50f09003e00e80051aee003c010806d1f8a11ac0c88ed108d626d40028237104e3a5c73583af1d9901b6002807903a90076036808d003a02a4099885700e502a60028239046e028416782cd02c100760028457001e007407f80f70bd61a3204cc1091c2d02364e5863d1385021e05381f280f3212c039406d80da266c4d7406d800a01b44e98479027e260c03c849d11ea3e24039884d10962814503867f09b64f742df82230c661914500810314062ffc4ff4079800a08ec11b845b13ea0c9c4d74073800a3b42036c99d13f901ae3e487bf23e9011623492e28073116412240378a2a20ca01ac44d108d005e706850f1efa14ac7094005802e00d41058005019e00dc7f58388806f005c01a80050cee156401b85d900421abc6ce803904d616bc33390e50bf900e600b8037000a17647818d9b1b3e08dc75582391d7a04d4081814d029237dc71a80591dc60b147858531145d001600b820b000a00d401b804514ea00e401b80791b3a3f140698039046e3aac35586a50d3a003c357801d0ed203fc78888351c6a19a433989bb05ee27c450a834727ba2752022c017006a00e411b8eab041600dc355869d001e0074220846f1b561da407f8f111c6a0bdc507808d0ada272c2f18f02807311c410f4017841601142ac80370bb2005c0a48039107a16c201cc045006e005c0a485590bb200e400281350d3a003c0358fc510564d0c87b80210d5e2ffc2fe857c80d7158c34e8239001e08dc2b38d731ae23614691806b04da43dc6c0406b8a1608e411b8d731ae236146918a1d10ee21e47f1892320ba173c6c08d2b0a6e1e746c34017802e3f4c4dd4017802e20f42268037008a19dc3f285d92072156434e800f00421abc87b93750bfa15ea00bc03700da0da402286770fca208c41585d9207201ac2b18039000a1e147e28347040a348c04380171a7207f401b81350d3a08e40078237093a34d46c98d731ae2348447a86c1016e23ac1d68249116e21ec9368a1c80db00dc022806b0bb200e401a8d5280d703b4317405f8bb203ac9a54045800a00d401b807300be0dfc1bc84ab00da011202fc037109a00d4002805f00d629d44e589c1011b19b44dd834713a216fc9ee89ac80d71e143528471006e00d40028073141a017c0358389007204d411c800f046e3f4c838826f02aa0b44855850b046e034c76d8e991da606cc76b406b824601aa02fc05f006d01ce01b86ab0d3a1da402fc50906ea017c4d74039800a00d401b86ab0d3a00e40398769237601e61ba89ae80e700dc0a8814d02ae42440398677207101ce34e9048807300dc0a8814d02ae1a7401c91370b2641248a04039806e05440a68157047608dc01c84470ace4a3c1908d411a6a381c5074039806e00d411d823d007214240cf4039806e05440a681570d3a003c0108fd300723f1441e85b3209201e416180a100e6064c66c4079800a26ba039c03702a23f4c0ab800f00420b1c0508072807300dc0a88fd30416055c00280350d3a08e4007823d088211ac01c806d014a0b0c16380a109d201e441c84090bdd01e6007802100e706441388a6c80db281c500874113e900e61058035006e0534035838905863b6a002c20b006e01b40a88039000a023201cc035007201b401b814d052601cc03c408d806e01b40a68293006a01e6035838880e700dc284823b047a067a002c23b046e111c002406d806a)) (q (ReplayFast.packedGroup 6 0x137e31e8d1a87070e0c678829709be31f4611845b27ba19ac68d44df89da1e4c88a8263070633c433d820309be11e433f84e90ab2199c1ea80151fa6031c26d8103098d136e26d90ea89d3137c2748c7108b64f743358d0c89db0e0c2768cf080af116c02b44ed84c6137c33f84bd0cd631d422d92ff194112f696293dd0212116c62a438389da1244101847105be1154678829704c644543c984bd08063f4c1d1835d018e0e0c081814109be28cc44544ed99e2098c14b849f09da308c68a8ca70cda13be08492c489db127c26f84e909d718f468644e98cfe334226fc2971835136e9bf85d31b8113667f58c90897b1244101847105be115488a879308060d7409980ef1fa508ee11d84bba7522dd211dc4bb097a098c11d8297096e191c58d8b3308f219fc22d87590cd62dba26bc45b0b9619b4068874109b237643298575123e23fc46984d689b3116c499893b119a23fc26bc4c90876374226ac16d0ef51326068874105fd08ee11d8bdd047612ea260c66d17a108ee13184c105be03d47908b7519ee347c1f9843311f6223c14b8fd3018e05040a281030102313c1af823b03b2069474044c58ec61d4403644c184c63c8467b8d1f194a008c65f8477276a23ec447849f1a260a5c1319227184112fe1d187dc890b121424e44bd8c8e2d5a25dc64716150a5614a822c896f191c5bb448b8e161cf43d2443185be12443c184551f9e4d14201c4030fce37ba1bcc48f08620de2242cfaf20e5115e3d1931b103910fe16b810908ee26644b5413d892604f4218c46d1a49106660b939b19391026212838a880b0dbc231910487ef19e464a818307ab156488a92070ccd0f2e1e583d4878f11841e3430ba7b20fdc18543f98cfe21cc9cd43f78d964dea1f9c5cb26750fc61f8821d100222a47c4884111ae23d43b593de87e311e40d1821d114e3e2447288f51b6d019623c806487df1d044c9438388f20e0a119c739132500ee01d823287db00ec34943db807621721eac03b12510f3e01d893e879700ec43343c786f61dfa1e2c85123c10efe1b288a2824b04949a443b988ee0b5c8cb8dd0875f0e548dc4385a56247721c1c47517f50df6249820508ca262c4278511069e43a46d34077a42e0a2403b8ae086f3500411681b5024907a691681e91fa50d16243869a84c70d14553826315320d14553849306f22a0c92e813c86f3191c57a4371909612ba1a5c47720510d1e3ae82051f7e19dc9d885590bae4d0c81a86d301e604fc0d090f709fa44ba1a2c34715ea19fc1a38af50696213c56b83451532179c57b849f19a22ba21a3ca99068e0d121a5c3451532033c57485e715ee376449d88ff153219ec108843315ad0d1654c847106962b5c55d834515ea21340d991f5157e1ce4853899286970aec54c434991ea3e246d8805c81eb0b7c07a835f14550d1e426900a868b18f45774341909646ba19bc6c903c50c8e16b88ec861b1e1c10542b1909639048f042a38bf21faa07fc847006a110407f86670e6220d203dc7790e6d01c627d85590ba616b201dc03b00e229ac3188a73139a19ec1088a470c8626ac1518a3708b21fdc7b989f308f212ec2608fd3245a05cc0c1830d093623dc46d8925117e41cc3048a3b07260ac424681c50822046403d8628861b00ec0388a6b0c8626ac4e6922d030649747e9863114e619ec15184710c82294410184bb097a20242628ee50a06439405f8024854700ec03889cd061a0a8a15cc2b910590c5610185d30ab22ffc33384df0bf604b204dc09b0ee2024c01243139f5e22fa17bca29045501c6038863d13890bce37882ef864e1c72166c5850551088623882ef1b8a0b344d140bb838602ea078c095017704647e9407188e219ec10182f3062602ec2ac86670bf217ec17a80f10ba601c49ba81d50c5103c6179831301760bd4101867b0ab2199c2fd821108e20c547b9832308f219fc7e980c701d603c408c92eb038618a440681d501aa16b48c08dc50b6e04cc1108cc90cd6289a17ac2030cf6156433385fb0bf211c427d85050a0e03546e2811913463f5c0c586cd0ffd046606f80f1004902ee17983131ee60c8c0ff867b04220c5423c867f08e2080c01d8119055202ec17b8661044213ec8728507066e4bac17a93631082212c7fb92c485eb12ec26084bf0f02168456e8dcf05e90cde0d78fd2844312ec26084bd097e371c6e588ef114a088c081918103aa4c3411041d59072075217bc0bb05520c4c179867b0406199c2b0855f05ee13ec84d81e70657076c2a783278d8e1b1450642f785e60c4c05d82030cf6199c2b08fd30552084425d82f7222a189c3118d470386166c4208025035e212c0778add071a3d9a17bc3130176080c33d86671fa6157c238880d00e6212c41c82030cf6199c18982f300760c9c2cd85f505ee1892193c313064e491c0d74327855212ec56e8ee68177487c17940718cf215642e98bff09be4dd4038802503c602ec6df42f38c8e0bca191c63d13d50c5631e8a40862718cc31e8a66861f02ec0f99313007a0092186c18b073e483c0d781c3011e07ca17bc1c3035d0bd6478900285e718f44d242ef809a430c8ec8a0c859b349c50642c190220b043fa428b909647d43a4875505150b1e08284851fa648b40f4822c8583169c31540d38cf60484115926724ba035c06942bb8cf6) (ReplayFast.packedGroup 6 0x4af427d8ebf08660e3c47a8f8900ce4e9c85d86290cc22c6441c867f226620b2033c293257a13ec76a850b033a3e1c58c90a512da07240968eaf013e019c0888deb10ea44720c4c0dd032a10ac73681778c8a05da0b2ca79152d037629a8165038a20447e9867b01ba14fc0c485070c5109c616f83d283ef11e49da41658bce05920c4c46d004a032c0c441658a6a059427d82710316127c29e93a70c52196c2fc880d098202540fb8423055213142a790f114190cde27d9375265a0cdc2a8427182ca13ec29a8f7308da080c341853d274e18a432d85fb252609c42e982a90a6207547e981db01ba0c9c1f941898312085a138d3a70bf213ec314904d259e20fc0f1845520b209c20b2c16525d514fe10185fb03064e7c31592230b4e4c0a29ec51f0a6914ee08183c28a7313149b5819a862b19e418a453582ca14621e1c67f1b4105960b2851f1fa614d43418165078614c47e980ef01ba127c154851f0bce19ec23681d503b60c9c1f98507243e009229ac6270c5217ec28380ca87e74b3c31285f50bf60fca28fc1c30372147a1e1d23d02cb19ec10183c3093e48b43ee823502ca199c160842b0c4a4e9c2cd935b1dad14c63a8914f14190f0e2f3867b052e127c9168fd3030e031c06583c30a0e14d495e8b190a62172c2e085378c7a3442298c4790cfe33242638c9b02061a14298932f126114d633d846d029a1e3450684c503aa0a8a298cf7b0b6a2024406855f098a066a1e1d22d030e49747e9820305be12447d483c3141a4abc3b1903f12150f462ee84fb07a114ae21f85230cfe1a144988f8927360dde31e8c8e8343074c0e5802481ef0ddc3c090991916202407b81a10e2a1f42292d02d08a5148e2e585c119dd147e0658fd28a3b18f457344c188da062c1cf84c08a3718f456a45198c7a191c54045178eca1d4c03645118a22009228ac12d0bf616a43124513864e01b2288ce3f0ab9143e876854f14c114362628a0c877f460431240f5877e03d2284c5f9213513fe22c8d5e89b324ec47f93b48833070c20c44c1842e032e06e80ca897b1d8c3ff44bb8eba284a239c459205111461d1819e846b11b432d85fb046a084c0778196887f18f460144318c7a2a5a20cc1b90049101e281854a87e7079c2a743d5804a079c91a43d18186070c96743b7811613b21cbc3d1237e0f5a18bc24d1f660c7441192e0811700ec23282030cf6022c7ee922d0732487481e91911ab60c5c9e88396862f00ec131808b073201e481e867b243a1b347d3924f245a11948c88d5b1fba349c1018083238a45c4915839709063f34259871d03e2154c18b88b2872f1ccc239410f9baa02f422a80319ab6460c50686990061022e33d8203007611947ee922d0116216498f921d207a02f43aa810f0902406486a84b2821f19ec01d808b245a216481e8fdd263e02f410184651ab611ca045c67b00763f742328263072e0e6490e903d0d9a0edc356906d085a120425a838b0116020c087922b0d1d043e33d8203047237543b480bd0e5e4632045c3b7072e0e6401d84650d5a41b42168481096a0e2c33d921d207a1b347ee820304c6043c2e588b31e0608e46ea808b017a46321dbc03b0cf60e6490e903d1fba48b4101846508a2356c2328345090e1f621ccc84f00750e5e8e2803a870704bc6b0432f802a00240cb43178b96171c68442a7a47e0c5c50642459e4212ea11dcf8908b23e4a02bc7310b6100ee82a803b00ae08ec992875b0cee4e346b7405780ae2f7402b8d1319ee098c01d83711842179c63d80d1048a4c9465242458bce31ec23c8dd111ee23349208739212905be66e903d141a1ea412241478ab240d40a34143a83e15ca02bc03b00ae050c0b7805d8eb619dc2eb8d6f23e60124844805c8477350c01d416f80ae101c01d41438076504c02bc1430076015c99282631a8608ea02bc16f04c64c9402b85c118e2327422d837108ee12747c5841880af0a5c1538c71182e015c64e42a78cda12f45f58bf310960344119c23323e905be2f382631a8605bc11dc4c10b822f420b7c75d08de05ba0d8c17b0dfa3f4c95f8dd5017e16d20b7c36514264a6c218414380762f0c203826319d6179c633884b06e230144ef84d880770e0c01d8bdc819703bc012403b8cf611c4101838304c6008c65f8d1f19ee08ec0f0843311ee23ec47c88cd111e21bc436803b194a124488a87931002032c63d81430ab2199c68c83d502de1fdc00a8fd308aa207426d80c705aa040c9e2879d0281050e0118cbf086623e443688fb10de223c47b891b119a19ec23884591a260fcc0688741099213a40a281410f4a1e842b982d900aa1c1c3bb8955054d032e40083830cf611c410182631a3e03d416f83f3033e13a42018c4f06be3f3a01dc297184211e40118cbf086623d47c488f910da235447b81ff08b229bc0f092ff0212192c328865523aa08740ce803b093e31ec16b8c8d211a10fc197839307320e5c3b78cdb04ce018c0d8848d0822226c4508801079e0fb4385881c8077008c65f843311f621bc44788f7124a236c22c8d1307e630044ac8143018e032c72389a302e634643fb9073076e18241cc83970075090e39f824305f913f633f84f78c9a1a12277c63d18e90e0e1c184ec898313045d284ef170913b631e8bd689d31c3c8e3907f10390e0e13183830b96))) (q (q (ReplayFast.packedGroup 6 0xb842278136841707bc0f68051083104de1f9800b06f611842598e3500ce397c09b8df703e207bc91181e6811b143c1d48303060a0b8c225800b06f60fcc816820b0d6600ce175860b1c6a3aac03380330a1613ec1258efb115e41140464515a05a0d52288d24f1061143e225800b06e60fcc230902d09a509be27d865b04de4e02280c4c5063d13d632392cc89e31404378862889cf15442a586c9208d006e2fc801a89cb13ec20544e389f6154499690d321cd13069b68f41016112f683e922c872f1fd4408938e857f13ec31482bf274d0936126839680fb140c03e440b8b66450c205444d8b6616bc41c90ec881720e4315412d845a072409643f3909e002a1f2d3851d5a34bc76143e189ea0c7a1e0c3c108a90f4e331830e874f081c45c43559fd2485c8e78289244a4d321a8d1d920710cbe18f86d106310c3e3f484548333172c2e08c48831301ec0ed806d0efa2102088c5330a4e382206ec78d191503061978ffa8017066428d80dd001648cc06e800b031203042ac85d70ebe03dc98b8110831306640c485c103eb18f4674418981ba002c0cc8f030bba360a06ec0dd00163faa06ec1990a36002c06780dc809318f467a400b8332146c0c4800b092204ac0cc84670d063fb488a8793109607d4404880d0a4613143c5819b015e076c32d865d04ae00bc430919b020604cc06380490db20504391888b087e4e9c7c483e08313212c0cc81890a350afe41c918083130afc7b9800b0312037615f8f73033203749ac852a857f066495e40438a92010c2a841899f7e1ff40c48fbf0ffa1d9c2ac814d136209b428286290b6a070c990907b1ea906660cc80dd08610af627286d309cd062641c818882231e0442585d70222164c86c87ce854b1bcc31441f58f2607f43fe8fbe833319340cc41cb8b9617045ea4199801603740cc81cb03ea4d62136c6770335072e0e58199001607d6038814d1f7d072e06e80c1039617040e9c63d179d072e342867f170503060cc863d001613ec06e8647161206fc97b80c105ee196c2fc880d107214e20ccc0dd239106264d881da82ef053c0fe41758cd62f020b6c46f0cb617e441984bd106904462ac85d70b59002e005934f109603dc2148ee281f3212c29240f38b820fe2055cc0d0c7e2c52033c68300cd0236279906709e2018475e86e51cbe0d4478b407f88ee4ed2033cadd1f55016e33f8685280624c49828ac68017002c067800b0ab2019c06e805b0ece3efc33b924f229e0384055807f0c52066441c808d26fe0c3c3d540ab8ab213ec28380ab1f3204442d1858e81c3081c9cf40ab81e6165c021804d03e5016e005855900ce06e40e1846f0ece19dc02d807f083238fc07087f080ff3efc8a7924f0ece03cc7eb84e3011a1ffc3f0862280b7156430e86210cce08242268419109203cc2d09136803715642d68dbf03c5002e005902d0016006c27d806701ba182c05593a70bf63bec02d842900fd03069d385f90cc6198432d8101214a124c2058515013a0cda055c4fb0c1606e477d920d00b7142c0f08293014e37dc02d84f3123221f4044911d004e066473c407f83f207d404e81988017006c27d80670016018e0e2826a8017006c27d80670d0611bc00593a70c52196c33086630bf217ec406883b252620e42da9309098a067c0ed883701821b1c04683f2801711bc27d80670372002c24891150f262034404840100fe1314104865f0f16079c20c883703b61384031400b80ce06fc0e184fb001620ec2008839018601fc332927680ff202440684c5037e070c0dc846f09f6067c984903305c238fc0ed938103ce138441b80638d8e153a005c68301ba019c0df81c3037213ec84d865b0cc617e41d38063001621241aa844b2642201c0cc807f08524ca203fd32108de029c7c2807f26ee0c6426282bf054a1c0a03fcf9b056e153c4d083208017426c2fc86630cb611bc2d2878d107a078c262819f106e38fc363800a80c7198c8a180c326c220f40cf401b8d062b742fa8f030d0617d456e806708de006c0e287f510221e3490d86270bf2000426288372156206477e401b8d0611bc2fa8add01ba019c6c280ab00c644543c98271101a2024967929324061314283801b001a07d40f98a5501f210a415e831c80c73a1c03381e105d63b141c7816d10724b3c7f48eb300c619141498ed705860adc1628ded1d3e45f403f8efc82db3a1c00086291fd23acc1f286450c7a3332055cd8508de0bac32280ab222a100413840ab9dae3b141c780ab05563aca055c29303c23b5c0f782b7058a37b474f917d1dfa016403fcd290111019e341806701ba02ac23784fb0fea1e3440892512382426c314865b0bf205b40ce81d303c6131441b86c70daa1b4c969854f0a922ffc005807f0b6e38fc19080c70a32051444592bd260a2c62005c4fb0016138412c850f05e2027c1c7831c8157019c40880dd0fea351c0bb87670cee4bac05586290c4e141c2d085ab0bf64d0c2ca8049022102ae33b876724a21fd48e081d3015641ec0ba40ab8396074c3b388110fea351c3c6848d022202ac07985a11fae188c271826c82ef1a0c0ca8add0bea05dc73840ab822242440798de3256e02c405582ad2042164c7e0851682231444070802480cf03740ca842b1cda14942378d7d0312019c88a8271252610042fd93a680cf) (ReplayFast.packedGroup 6 0x27c01482a716a6002c583820323422c5c33f8479258a1a14081893b11fe3744597836301d20f947f98b4d207e13fc5a14007800e2c5a04fc02900160f5c06140079b86470488a8793026207bc43081c9039e188430f85f50abe158401281db013e001c1ad81050721027e270809f0e2e153a055c45b08b22ad2014c00b1fda191c01482a71626002c055803314f62c3c26b9325163d02ae01480ab00150246048815e8053191c1e48029052200cc005867f0cda1a0c34282a707e649747e9823901f602fc3c98860854f4f4c00540298c8e0f24153847b0cfe19b40058685126a24ec43788ff06420f048e0802906d210cc5ad8b2d07162c82014c4a30cda12ec96281030f2619ec2488eb106b200a4406844f05ce10bc260c0af25b912ee251866d0cfe1a1449a886f16b62d2c596847d0e82471c1e18b2102061e4c014c471092200a475843c1801611ec153866d0cfe1a1449d88ff126a21bc49888e109762d6c5a08b2d0e82471c1e08b4b072a2c8423e83690786040c3c98eb10c1e0d5a25dc4790f7a4ed459544a38cda19fc1f9868488f7002c2dc85bf07ae2d92230c0e10fb9107e22d8cac87e724ec47f8afd0f7a2c0a1d8c41f11090cbe13c82d082ff122483040e988da0b7c074832e822b0ec44d1408d822a046c012402986b2495c404880d0052113c17389b702fe02bc04643e58912080c23682df01d2130a09bc67b23ea4fdc09b40ab82461e4c01380aa87af1e4c1b943cb8f7a2e421e4d32500150f068e0800a876f16fc1c5c741238d0dce09180268643477c005422d890e08b40e48105040a11944278345219e262c422834f1012203422a8401203606241c5431f88f609a4942413fa35a40d43338137027e14148c0431188ca37220b8c01102e10c3e3b585750aaa2182186c6470c7a2cc2185c0d116f509be323826e8613177c82642e3883e24b2055c6450155096605484c5063e0c741718e3f04b201b2167d3bb10c10b06323864516bd0afe42788428017191c00582a7842219ec84042918b7e1704543426f8c7a2ce202dc84b00b50316062902484cb1984160425b808e0a9a05dc1b90175089e3768226846f212c11b425588de12ea129c033076d094624989a8841f11e451e41ef934e49f20bdc47102f504365ea85c51791030e5ae85c516d9002e323810d0c8e002c2df80c30c7a2dca0c4c84b00f611ac09b80af0cb620c43aa80b703b61faa09bc46b015e20ca096c4d1099e0f2a005c00b0c8e043631e8b6680174af4005866d09f9030e3c0807b10962104645880903b602dc061400b80162c62064c2c10ccd009e2ef930e801f19ac5b3400b8016350c53a9251214a009c00793508017124c6d5800a818703e405ac46b0ffa20c2046c25307b101a63a087a080cf02bc41840618bbe4dd202dd09910120622028c469031e083a021c2a90a99009e1c68ec4801f003c0138103006608e49ac80430b6e2c641e192c51909010e0f7800f004e3c9401992fb09f602340218069018620e43144043a5661462013c00f03de13ec285808d0066009c07e804300a20afc137909f26fa0a4c2fd80e100ce16741f240518b6e13ec285860b02d64d1c7618e4f1c42018427980b512262224086805b033a0afa021c1ef09f61132013c00f03de00cc09b82be801f212c852820504aa07bc0468033092625b423580c901fa42ec096800f004e16942cf927d101a187c3338829104a4efc8d5825b09c20f5c36c803f0e2e4f6427a4027825a009c27d850b0086434c028809f007e49d438e4051a5660994149830a808713ec021400f804e0ea427d850b085e0a4c04f8251059e434c13292b3212e014466a8e971d82003c76642659d5a3b0c8658de8801f1804007404b84ca012c02389a283df212c0f742558856023475f41ef95ba1a0c2fa808d1d8905b68698198826f3f4c91693bd1ff503260198238811b00cc425838c8067002c01983f3234d019e7f482550c4900ce00591e500160fcc243884510122034148808d0a2a0324019830900ce486423084b31e3e13140b6813710624e9c87881ef0755019e067806686134714545429187e6023400584870522433a181c309079220c2148d02d108e10b49cb80c484ab3fa4148420b9f82455c2804199864e1c6a019c00b07e6469c1f980cf006502360058373011904de1b9846106220c0c09b883108aa096412a8f808067002c01983f3204904de1888303026e033204bc4f10e3900ce0058033011b0fcc0644033811a16ac2d283f3001611841b980331e82025c260806920b24a54722841b0842128c0f7830e826f0f04418409780160dec1b9808d0b4a16ac2738096806700cc00583f31c89025e1f980668067002c251808d06e623141bd85a507e611848168845018a10b435982570066025c878813700d225844b2803f24dd04de344813680670fcc005837306f604dc21683a9075601a44b28032826f066478140c5890e0c32046c08d07e60324005408d801604dc04683f308c2121c81688450f1a1e1c0ed84d3018a34c490c8d9d20ed031606283f3205a002c243837b08c2082c12c8257083236741878066841703141f9902d0016121c1bd846106421b3c25992191b3a019c105830f861e4e9a269c46102f504de005837307e61184243902d108a1e1c0ed939709a50236225808d060a)) (q (ReplayFast.packedGroup 6 0x426422884f51bba200419684f88017002c0858a751831042e005810b23762f4a085c00b023e31cc0858cd319da11e46e888f51f120fac08d8d12823f002c08f8cd3193e33b4639845b07e625c447b88db17a648b491e817302ab343c2708cba823f002c1f9827f17a5046e0918793004e33f43208d0e8217470468986311a1d00a61b182df0051036608e8024815332a463f8cc108a2337a042c46f05be0c6c7e184910256095c485878f0f1240fc32f819a801702141f9800b23762f12005c00b19f231a40548bc5198e468460387411fa648b491e80c702e633cc65887f708ba0e541da88d911be238448e8b5102fa33dc1eb8ce48153470467b80a18c6233ca005c00b18d233e46498741178a331c7e9922d247a031c0b98cf319621fdc22e839523de47da005c48d014230ec1c48bc518d233e47e9922d247a096c11e8cb11fa2002c0b640a1978a3f4c916923d04b608f40aa910a805317544de848f023e06d40dd802901520562042c11b010a46ec5ef40858236477c8dd83f304162ee45d382eb026a29d45c381b9176202845c7870f04d202145ee835501b2177c05184fb265a154427386c907c903665ec8bcd057a1c8c2668f58810b09a40d688050532239c47488e1119222ac4b7829d053e497c40e802d021618dc360824b11620212050c46f06ea028421184c3049a45fc18b927f130a1bd406c81910e36002e2ef800a837346ec5dc8ba708ee11bc1d48459072a25c447a88f711f6238446d88c903722ee45d38b8f08521c3c13483e7053e067499841b997b202841ba8a75170e2d445ee839508b21fdc45f83b302e608fc116880103e606e40e180a91fce4cd418c422d8dd63ee2105d1bb041640b4221420ba376082c36d8bb0841746ec5d3845912e223ec437822d0ed61e345ec863117ba07141058b8f1f7a19042db8bcd072e1392116c7f50885046e1f98261045a2f7c7e9922d047a347408d86411a1508b65ef8c7f195219ec9168fa702e6330468e87f706ba337c45f88db04590d767e9922d047a0474047867b1f4e096c246815502be442c2ef920502da1c44796415981420da40ac426184c20fcc1ae8b991fa648b411e8c7702361904636435da22a1e4c24884330e82048c47b88fb119a21bc1ae8863179a177c987844286bb080c33d8fd3245a3e9c23880c703064f1416a835908aa0d741ff929284c329d41f984e904c22e1a274c3f31fa6031c1308bed07de2fd20bec5bb02f9063692091ed117d06160c2818d00490a0e7e98741018e264a130c28309d22e9c5cc82d708b62ee400c84790f7a264c47a88fb018e21bc27a810304c213f64318bcc89eb3e2499344e98cf63f4c9168fa7018e05cc2748c571906328c279c74123e113a621988f711b60fbc62d8c7718c213863fb88be896319ec7d391f522e240f2141c27f097600645cc80c70f7a23ec4378863179a098408184b1038a0e5a130c5df04c109fe7e9922d047a023c33d8fa704b604740aa815f2216177c38887231d8d055608e808f0cf63e9c12d848d0712055420e827f24a60a0c940851305a1134e3c3814d03c6076c15144d184b230c2267c6551cf90f969ba8f7f03b643b2105c811038a1074886840d074609fc054820a84b31c3c1f2420b902212342378375083a082c886827f074a0962261c37508463d9216ec5570eda1cec16e872c897b2e1c5ee8bb90d0206b4402833b086a083a1e4d0d307921c7225dcbc500322e644c98ba689632f145c38bdd203a2e62128c97111ea2354470825089470e24052815a88f71bd40cc422d91ee25da08ac22d022910be949884887e710bc8f483f288a311dc1ca89cf12ed10be58683f3109606c21f9d055161a0aec82a8b6b07e62a140118b4716b22de42e1843311ee23ec47c891b111e21bc436848b161a11c433d8297245a3f4c58e8173018e051444880550206042459e8491222a1e4c40084e9164e3fe459a874123d6218c2b987f714110fce53a905516b22c7423c8b7916d62c34238922d1fa646ec0638b350e8237444c988f711f62cf4466886f09224f1443182d516c606be1d381af0237046c3c985df2369015e41988350d9a1da4397805687cb1e7c2b68fbc82cb059473643c988de1d8c363883687833ddc2948e10805f11bc3b1802e87170b7c244845087075024631431f88563d920e6c8551ee90726101846d04e1071e6d381c91025044e14c91b1063d014685d81cd214a071c0d78051022502d62468849237a1042057c46b23ce213c4c584131b4e1cd4407812f015e02d436892e08643003c2ea41b188e219ec2f3807b0f0202dc0d8909885f7235484641c982021de49858da7092608143ef87e7282a1154174928903910b262158e82856318cc01d42a788b607be2df93dc816f11c433d884b0f020ac42f2883521321f7c05b86f10dfa1f542d9814982923f4a0e7c07b10960e0c3aa8834839342cc115401f88be076400f839d082603ec9e041058246041208ac493271642ec852820508ca262c867834f131d04161b4827906b503ee1bf84b081d3001c79040c38dee0e1204fc2e502fd024622e824101ce0bec063843d022900a608f82c90ba9003e92e84bc8017047404840078052191c0078029054e191c5a9809f00662cbc22d8a7f00161a0c1e48b6d0b964f74003409f8052191c00786470792) (q (ReplayFast.packedGroup 6 0x36fc06981e505860ab47e04051840a156409082290bb2199c26a9142809f013c0488050809f12540058043009d0296052874f0ec205dc0ed87fb0545029633b93a323fa09b43fe878f03f9013e0828495001602449a080a50169013623586770ab2176409180e1022e047406d8025226e16446df804d0e9e013c26981db10822124411931c826f2d3c59e8451168d048e33b85590bb243ac84880e124a6141c06d85951b7e078c0ed85f91176199a05ac4790cee2e9c5dc82d70ab21764070849711ea23ec27a886f020643ac5ff90910ed62f34283870d01b64d5c3cf40a5820a11e424a800b0cee02446e888f511aa1fd43b58811161a2e9c0e282d7211a02d408183a50746176405290910a0e036a021c12300850416048844281c7253c5dc40d38e9e1d84097409188e24b8c04840c188aa0d3420840a58bb236fc0a94091812200043218d0e812311c424a92e3001501863b0826c80871e4c465401988f22ec40be8bdc800300640008042803300640008bed052e2e6200cc0010032014653a8b86803300043a0845b003211c414b92c3093223dc47d88cd10de218c608922d1fa6031c4c982ff17ea0b5424881ae8033000400c8043984a0a5c5ef4019800200646d18bec8033000424a8563001600640219215170d010e02886431839006600c8a7517f1006624a8563001610cc47b8741003204148e0920b11b623340f0832101222f8a00cc741092a158c005843311f621bc431848d03c200643fa876b0f421e7c2db87050e1e010c9288b868087034c2388bf518222f8c4cb83ef09f60294063854d202e268a00cc4950ac6002c53a86391841000600084950ac600640054001892a158c005800100c244543c98801008631840608c7b06e6192463640c1a5e210d419d404380c21e4c24a85630016000402184790432116c3a08dd125e223ec43780c1097a0dcc27e40c18cf644543c981230ac6002c0f088630182038c1b98b7081c7341c70192ad0bbe1da49ca819a818332fc1b98cb480c312542b1800b031a000423c84950ac6002c3a08dd111f621bc0308bb90976218c03280c7179a040c2ef84a302b9018623c84950ac6002c6e888fb10de0784000845b25e21d0443180c10292038c8fa903d026e0534398806116e1038e2b184950016038c3218ca281c7158c24a800b0432078422d92f108f237440a482a911ea23541f780c716e2268c0c3818f0bbe038c9879247022e05c2071c4fb0ed6134c8468327020615349be84e4818311c433d84950ac6002c0f0800108b64bc40218219190632fc6558cb507de01942ef80c70206015c4d180c109c9000624a85630016000400cc6431a39000623c84950ac6002c0f08001238210cc47a8f891b720912000c043092a158c00580e3092a12ec9a083dd08f22e6400c8ba7176237449788bdd05ae23d447d87f510222354437876b029a000443183310f3e096440a8bcd217e13ec77b40e3892a158c00580e3031b190c63b40e388e219ec101804308f212542b1800b03c21d046e888f511ee23ec7c488cd10de36e40718dff05aa4f2411f81490fea1dac0a68787069e1e7c3d092e105d216dc20a856125ca1c420a4c1e10489038e3a0848d190632fc1f788630fea031c65a876b132e085c27d85df0f3e134438280a5224902a60ea88448087010c05484950ac6002c23c8459093623ec43788f511c227bc09191150f26200449b8cdf18c2336c3a08863004e333a054c4950ac6002c23c8459093623d47c48043075205240ff80e3113e02a20a4c3a9092a158c00581e103fe010c215847908b2126c47a8f89032206b40258149092a158c00581e1043207fc02183a9085627bc0c4847908b2126c47b874119fe06347af831f1b7a13ec2ef8fff0ed23d8c49683e905ae30ba0a4c4950ac6002c0f0821903fe010c1d4842b13de062423c8459093623ec43788f51f120e240c88741035a05240c641ad974e2ee46bf84508293177c05284fb0cf611c40258149004e015c205876b107a4aa4348879e8323315c630902b0346133a0c6c47908b2126c47d886f11ea3e240ff874110c6325c667902b0caa11420c4cca519b631ec0ec81a51ada11420bec23b1b71010e0be8042809711c433d91fb009505f622c84950ac6002c23c81052382126c4f788f7189e347c5ee8c7b119a236c3a08090808711e424a8563001605f46548c57174e1d046e889ef11ee23ec65288cd11b621bc3fa809110c61dac6178c970f3e13ec05285df0e0a010a0bec479092a158c00593b511ea3e246dc83a902fa190c3fa848d17b211c44cb8563001607843ee8bd882fb347c5ee828318f505b6224844f07420d4a085c00b264a002c08583f282b3090461a411f9096179484c840f229616cc37e80fe80b7116c16b8bb9023e2f7442591e10882212c2f2878100b61d2c3aa8830823f07fc1ca81ad100a1a045a8822511c623a408185e50f02219449385b30cae1862085c10b023e2fd41b88ba68187081485284931b4e040494480c2823f212ca0e810b023e4d045c382511771047e33d8297247a11c48fa8213207a3f4c5f68bfd17f21ce40b987ed018e0632085c10b016e2e9a085d41d016e042c08f8bb08237212c08d410ba83a4ad405b810a823f086442584bd023703740c4410b90962e649a081ff05ae25dc5dc88f50f02) (ReplayFast.packedGroup 6 0xf0c08184d3004d015e008801b17060116022923d1e41011691e8045000d006e0088117007600cc02b8b83003601a409d843080d34d6433f80690231006e019838d1aee19dc09b85b702764bac2ac8bff09f6199c4b4801a826f19fc0198069268e046627b8a9080d319fc96d83f91f1219ac0ba88f50f7a2e5a02bc011022e04e401d81370232062c23480330cf6268c06392fb00ae19fc019868319924d943428933126a246c43784f715b62adc5698741061e01a208cc03b08d2062c33c8217018e00cc08c813b0a3618f455c8af31326171439c8adf00e20534506413b8cfe4b6c2e58f8911ea01243de863d18f10466234818b0cf2085c063847f0cfe07fc0198cc904f6046427b864f0cd62ae456582d712ee116c4c988f511f223ac39c820f11aa21b41ef83e3141a0cc43f6872b15e504661cf8469031619e410b811908fe2b5433583c30ab20bd40819239212205342c38a0c826f004408b8139007604dc0c589a3018e04ea02bc5b715ba13ec22680568277051c019843f0c7a2fa41f78c14826f004408b8139007611a40c58679042e031c09d85b702922aac2e28aa305ea04da0a4c5b70066172c6048bef0ab20bd45de847712ee42443b588f502060bea09dc13b1549051e31e8c1e827711a40c58679042e031c21f863d0c8a224417a8c0d0206352209cc11f00762c6409c80330276191c543413b88fe19fc96d8f89257a25ac18641399fa6031c58c81391992146209cc5cb0a3104de01985cb15422a7c4c9855900e24edc39c878704d9045e08b863d1901049e3358758822f045c13740c58c163c82057c67f0571004653a810b015e0044062829700122ea2057c011015e044208ac64714f902be06280110c8e0b1c5a04011892636ac00893cd00223dcc158401194ea04dc08a80af214a049c24990bb0066117c10289f913020044867884f1316053418183d8822b045409bc0c52579048631e8bc0818b29d4062411f8c8e420208ec63309d9034e33b81472645031606280d3052e2e72069c0c501a6047491e8a8c823b1464069c0c50216034c08bd23d0c7a2e8a069cd43023a045c3238b3f09ae034c59b411d8c8e2ca208bc64715fd03160628297022718f45d741118c8e2c02062c0c5022248f421841118a320316062810b8c66094a082c5cb0b822db207dcfbf0ab225e485d40c5818a03ec91e8d430c7a2f3c5cb84d717b503ee062923d08d636d424a8633007606fc17b883901db01c48e440d98c7a2f6a069cf21062a0b02062c495018a001c15840c59e4210cc10286770ab2199c23b88f511aa42ec852861f020649f4186876b2119024610284930202369c85280912175030e0db821a815317648ed80d902b502461a78fd880b7016c08883c080b71484296852f1c1501465f680d317f100d632f80a90069007e1ca84848003000400f900c809f0784048400b811e17c42034001809e014400082bf0015006607687670031014611b8000809f19dc00080ed0ece1f9200fd1bb0003000402d846b2622007c000805b02364a5a00fc0010622030c0f0805b009e0144000801f08d6040408d877d038d030e027805100b600041f9846b00f64c2c7b980c280a3014406240e38f02047a05ac5f102bd014602d8001003e014407193250169038e4bb88f51f122e1c08d80e2816b046c652806d8c62328a02dc05b0622000202dc05b016a0784036922f173101b60858c6880b700041888051176201445e280b500b6007c0f08001109601ec7b98da702024ab43be806d0fbe279c085405b80b601440009325174d016e028801f00022f14961805b170d02d6000831100a22e640288bb1016a03160288bc4816b02d4028801f000210ac58681950e4e35646ae8bb908a20eec5d340b580a22f1400f8051085635fc91d8001016a06543938e6c816b4c9409b4051800211c442593110361013e4258000803f507400040198cee1f92004c37d2149000653a801900124f34000936680330024a0681e10002002c9178bc4801300040048c6905762e62004c04f05762e1c00c804f0012007c0288487109e211440090250ed60aec235813b1fd6031441880b517722e9c5c781a3022502d61bf82e280a3013c002804f0012014400c40918c720912028c487109e11ac812813b108a1e1c41892ad0ed1007e00283f280130064235839d009e104c15d884f273a03ec9fd801f06da4cac4c8860d002a00243c8404f80024a3200cd40d0002006433b8bc5040611c4075924b0ab21764123859080330fcc0008019281a2f1200cc2bb24f5000600c80011a2e48bc5ef4019803202445cc4019820a19dc05a8019009e0144090812280a307842498050820b02440008bd2816b368c00cc0190122000405a40d384822f8a05ac04317a5006602780910002034c00c8bd3009a12f200ccbd30cee4ad40f0849524764d042ac85d90856125c00c8d7f1c4623d42c8900f1d320bb447580b517f20e545fe40b5a56a4d040f0849711ea3e2491d8db9016a12542158189197d034e02780910002034c082804d17a504169a08b8725e22f72069c0010122013c5e981e1092a0064069838922d100662ac86770032036e0708123023a036a069c5d90cee12343f28dbf020a1d3c069813902ae4a2441588bb2031006600c8b86820b176487590910cee12343f2815b02ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2c026805f0012078401593691b0610fc285867f03ea18f456a8caf0b8203cc3428377126624d4466888f10de01049928048808317040688741076e019c0a2814104860154504400b8082013402f93150016360a033c5bf02863762030c45d04823e5a026c06700ea013433f80610cda023c08e86850b824922047c66d00ea013433f806100562ad42e084f680cf018402f806680eb0104030805f014a002c04f40678c7a31ba026c06100120132030c067011e107c336845b03de01d4030804105161d5a047c07500ce0184020800905162a9426b814680fb0ecc21c8dd080eb0104033866d00c2116c02f802b00ea07bc005807d0c7a023c2dc80b71a09023e23c867f08e501f631e8645196501d6020922d1fa60184063817300ce017c004802b001601d43228c0c80eb18ec5fb84f318264c94425823317e1002e9168fd3047a023c92e80d70832060c154818100160f54281854b0a9e052c17982b300f9019e03a80610082019c015847908b601ec42591f5207a1d5424e87ff03b623d43f08f891461019e05480750cfe018422d805f01564d9497f8f8d041e326c0818067033a1e4c27d83be8157046428e40a980ea0104030805f245a49747e980d7047a106404780b7055211e433f845b03f2373447a8f890446040c03381810a0601f42a7880d05660bba03ac05f00124662038c3131abd0186038845b00be010415480750cda07bc319803b00c2137a03ac05f0c6613aa038c00918350186030863d0c8a3402030cfd3245a08f404785f10a96154c03a806b0169017e030805f008219e423880bb05ea360c31481d500e1018698a805f80be010400480ab009a19fc23c806106920382030c67f00c2116423c80a911ea3e247c38223033a040c05780a481c307dc03040a988f24ed423c867f005631740938c5880bf02a433f84790f7a23d47c4822302063e1c0ce805f008218cc01d80af8cf211c417a862903aa0efa055c0a900be0ac405792ea8153017c02080090c7a080c33c91090ab218cc01d864501c217e460680f10ba60cda02fc04125c6111477981831fe203ac2ec91db0152079c02f40898bae38f2020c04102410186015863d18b10106092867f0082040c23c82231f1223d401593b50795010603080090d06038c0f0802b15222ea45c98b7f0cfe04dc07e8bbf0cda170407980d11c521a145cf8e171c6a24cc49a8107119a246c447886f01121f343e087b50bba0d5c0b58041141502265488bbf01a238d4714845d13722f1c2fa87410992090c285814501ce38b43d287a105fa15cc16c802d0112208c36e8a0910ee38c43f983ce80c30024071802b026e03f40558061029a04e433f845b25fe32b49928ba0829b072c0a6845b26b24f720a6c02b02732e444c48b9480c32e045bd80610b8238d47108e2909ae1f345c440ab826e0024071802b268e02ac5448a9503de2a743c086330c8a4c9401d83d1152504de071863300762ffc8e4410d89b23762071c12101c6043208ec47909b10436092811d26b204e422c810d172a07bc5cd410d826e03649ac867f0d0a1ef46ec88f5276604347c48687061104e60158bb3175a0a9c5c8411d8246047209bc4791e3504960048b82816b028c05a4101891a1042076c4b3081212d2004c297001100c6076848f040a48b433d815108e2060c6ea82e508aa45740b7803081db3fc46e181b5024a0582004c63d01da00245e040ed9fda18f453a8137214a040c54b8b9717460ee43b5810110962f6c26b80ed179d04de53a8633026d04a64088128826f002401d4129883a48da015c3a90056006c305813702a5046622d84790cfe1d6465685368057054c91e802b0231029631984ee80573fb45c19325005502763b585b7266d00ae33f802b08f218f45ed8dd111fa23cc6ec8bcf014a0472015c12102a6213c250813902a648f40a9802b023a0e7c04e91c8823318f45cb409f8c7a046204ec09d03ce04a40998bff01f901861858f5717cd00ae0a9809f0842053428d817f02a6027c210841702fa05340af847d1b0648f427d806102ea03f4015810307864c94291402b805605ac0bb8de2829b054c91e843102a605f491e814d014a4d620a6c15302fa48f48e484fb02e2018603093cb00e2411c0a6417182a648f407e809f084205f40bf84790922046c1c881710a7605aa0bfc153247a3fb45c1417d82a6027c21082b082ef1f341c841718b6e138c56e415f8c7a331204fc153013e4c94867839109221e4c88a81fb03260d5c1ac90f90dfe113c17393810981027e9928153073a0a14235809f030a09243fd90cf073a054c142809f030a4e6424483911aee05fc2e88287101e455a04fc209013d05761e6914c82b718f4632415382a603a2030c6950d2e01820a9c3a900ae3c84160879300e105362e98550829319b4583413b870650244f48e0e820b0a440828a7e8273117c1d840c586c60b7c233927080af031400dc01b00ae4f3432382bb161504663228c6a80af006c9e6801b000a001a00dc0570036046409bd23d023904663238b0b016e00ea034c64716d1019e31e864519f5017e33c805f01d60d4202bc11b0035013631e8be8808b11ac25c8066804f1fbc2fb88030736080200dc01b008a047402b801b008a036408b804d000e472427d85df014615442a586c90c7a4d6423f8bcf0b7e) (ReplayFast.packedGroup 6 0xa44484069800e05546694057800e330466f8d1d006b11643fb80708053001c60085bc804f001c6768cf90b86324c23f81091486031c0148c010ca6192c445888d112621c46798f8905ba246c4b18027043a15c44ac81a9035604b416d80b8806313ec19586288047001c01592310046015a015c04300564c940038031158a00d4020c007281d00d60038031158a00ac305820319620a5c2488bf90d0200d462d82df033e02141c98ef1195500d6003849108e219ec660820308b61ef47c688f70206233488a87930082115416a84c919764424903801509b500c6018802b080a00ac018860b04060fdc01a4067848201f2018c02b00ce0de4018406780ae0224046802b0922182c916932500ce01a2046c04b013e026c01584710cf6073c3059115011a001c5f68c25072202445f1409b800e00ac238867b039e026c3188d1c8137001c015911508f21a0422c84710cf6073c04184910c16080c7c6849d020623d40208fdb08aa0c9c16a82e50142107404d832e81431e4c88a847903fe11641c8835b07f63d847ae8dbd1e4e1e5c47583ad1ec5027e01584710cf6073c3059115011a001c6348cf9072230ec048c2f31fa1023688a880b0cf6080c3b8841d0bfa199c2b0855f0136055c193832e8113022401581c9016e4452044c02b0c1602169928084805700ac9188042805700ac3188007247a32f203ac007004501b60038af080d33f4c238867b0406043a015c2970055014e003805280bf1a0497f402b8056017c003806c805700ac02fc3a900872134021402b800e00ac02f86311839017e22c868125fe015e003863115e1014e0ac8c60805700ac029849f08c6121c9dc805e80a700ac003828f0141012600383f4808740f48fa86cd0cf6080c346924f229e1ffc0bd90350b3a210201ad1c5008500ae01584a500a6001c050402b805600d4021c84f096100d60158631000e33cc42684b0805718c48e2800720aa33ca014c00719da33e464985c3049d006e42c807508420f1a00cc0c5002308141a38089045e034a004c38d1cd5001e0048007005200641dd80108033006c00c8007006a03e4046401b80364c94003401b8052045c003884b0036214c32380908037001c01485e710960d0406793250cd2012408b4007800e002601581530032042a003c0070086006c08580090052044200dc00700d200a401a80f50012006c3238b48803700d4003806901ea002400d802900ae172c04f93af0c8e2c4204fc471040619dc33f84791fa6084c06384c7020644543c9855900ce43949c983be80cf080c33b91152412442202bc00900520452020d1150f26019a00dc0070086191c014803500362d02003c647000e006402b80290c7a2d12003c6470052001c020801b82160022003c029022e001c085867f005600245958ce314f9001e0148035000e006402b86471681001e3238007005200d400d825300122d02003c0070052045c0088035013e2f1c5bf8a9102ea0e1a04fc029006a18b4657849f0055001e01a80072629021688a880b101e1e4c23882030a6209c404f81631b121434097806702661b54077919a805300a453a80850c66094c004811e810b0a5c014c6470051011605287dc8067124440880c10fe900a60198019008a18cc0548afb08b200a4081863d010a00640918b6e815302a401940458066006401a8b54806700d40198044816b4064017814f1b1102be20e80c301960704922403380660ea424f867b040600243ee922d014b05a48844045800e0ac2019c045006600248404069808a001e0038033001101161588035a7a6036c3238069022e004401a8005238a024201ac069022e00442528005006a015c05780a516220fe453e403580d2004408b8005012200cc10886690092213c2438845204a1e3401a8465084201141c2830727f50246015800916562d0c58889df14f901a64278487006a11941d480910c8e036c252863304a6002400280690cda02d2048c98b000a369c04286f7219e0d1485d90a501220ff42008033200a067c87193d481b7001404240b5800e02d406d8263070e2cea033c067046103860d1822680eb4f84931837b089601d206dc00716350366a0a875d0fbe144440940d786ca3f3a062c6772762156406d40b7a40648b2021c043010902a69178084811b00647904085803203a2020c05700222c42014c67f1f190066004823700120afc00491bb024203640148085003201049ac401988f219fc22c800923be0064046834b0b7e074a046c10d1741021653a8b82805300a40428bb2805300a433f8cd1001200645d68085810a18cc00d4029801200a45c48b7d016e006c33e8009003233445c0408580120d8c24880a902560214046876302da4bba05bd1df001102d600384b6815f04141f94069800e01a2055c2c116e102a607280c4814b191c0a44035888e00d204fc2070715023e08b8c8280af0ea402b401b8752006a03ac46f0501019e2278402809b03fc420404180320022014c0290021002600482bb0c7a2e5c0268009008211949e9848700bf213c0764055909e408a026c4a5001101265478b7d01e62eb2020c00905760024232863d024a07fc020845d0056433c20d8425176e2e2c120884f131646a48a98daf0ed60c8c5d140418056044a005c2410e1e3cf48ca8f6e80130024026815a8013)) (q (ReplayFast.packedGroup 6 0xdb41b784ad010641b4057400386de0db41b08483000612b42548d4f0106029400581df27aa47fc3688e0505ce00da005c7390101000e1b7836100de02c404184ab212600fc04691ff233a029c8ca800301e646cc06a4003a3fe46740538741000603c409087f70015029e05380cb0e82000c05440b186c201bc8ce91ff06de0db401f808180461194001403f80de0d848ff803f1ee101be22f8483242100f60008025027a0524041837b0136118c01e91650136052481b809b0292009409e808306f6005a01ec09b058e04e409e814901060dec09d812d08c600940698137010201d404790930482387474c8de5270602c401e8e1b187e01bc2858e7f1d2a038474e41498136052409d84ab094e080c7e9922d24ba4abc182815d074e00340cb4149804a0bac30b412d818e03447ef809e804b0e0403c837f06ce010409e4023a0a604b407187410265005e42c8f75245a4ee4231867b10b220cc38f8023106a1d240a4804b04063f4c26581dd085a120489c8dad00d61f142a980168047118c33d8859106a1d2441986cd02924ee410180231fa600940454149a396000201fcedb095a3b2201ec03f007a4f9a028c0511765001e0038726828f001c1f94145800e0692041c0070105050e00392c28283001c95a413f800e2b3209ec007158104ee0038c568273001c5fa4137800e2cf2099c00715f104be0038ad8825b001c575412b800e3222094c0071771049e0038caa824b001c6694123800e333a090c0071a1d047e0038cd6823b001c5ee4119800e344a08bc0071a3d04560038b868227001c60c4111800e2ff2087c00717f104360038c068217001c6124107800e2aa2082c00716b103fe0038cec81f3001c67240f5800e33e2079c00718b503c60038cba81df001c56240ed800e2d1a075c007196103a60038b4e81cf001c5bc40e5800e2c32071c0071579037e0038bec81b7001c63940d5800e31da069c007185d032e0038c28818b001c5cc40c3800e2f12060c007179902f600389c88177001c5e940b9800e2ec205bc00717b102be0038a9a815b001c5c740a9800e311a053c00718a102960038ab28143001c542409f800e327a04dc007174d025e0038ca4812b001c6544093800e324a048c0071a2d02360038bde8113001c66f4085800e2b8a02dc007192d015e0d1847902120fc2028c007198219d43458007109a3302021c6751f4e005201ac80d267d00c60ca81648003001c000402fa176009e4028ffc8043001c13e8000802f016c01040158086005400b8023011648b40f58057064e009c3dd80311419009e193802f0069005e00a800d0046022c101867b1fa60c9c00b8027207a493c8a780890331009e00b8015064e3f4c006802301161ebc0138a0d0f7606644af8f7327ee3ac495d4027802a0c9c011808b0ffe17e43ef80270176189a013c015064e005c92781990f8e1ebc0068fd308e219ec11c8dd5017e16c200bc015064e11c433d80230116005c81e924f229e021200bc023011648b400a83271fa600344258017141a009c0f684f100a201a6506857f01a9014650684710cf608e487f82ce804f008c045922d030649747e981f907aa02ec0f480bf21fe218200bd14f0ffe076c28440158046022c101867b08e248b400a81ed002e40f48fa924f229e1b340284021800e0eac6204017800e48b400a81f100d208847e980c702e60034011808b1ee6212c00b808d19ca31b465a8c111a06009c3de87f700e223dc66788cd11b61074010408d8046022c17a813a802f001c2fa805b19ca31b465a8d031a1613cc67e4015a45a008c0458015207a47d4366801703d600c200bc0230116003400a903d23ea1b348a780691fa619ec101801701135064012d31f047202fc09f4017800e088425880832456005a00ad22d002a07ac0c1925d001a3f4c238867b0046022c101884b2312024c01280bf017a199c95c849102520f4a00ac069245a060c006804b08e2080c425918905a200541c68339067e09e41a1842e80d311c433d8023011601a481e91f5249e453c366808580e614243ff40698046022c9168fd3109601a40f884fb0aa20b342a740698046022c916818324ba00347e983d5017e037c10682a92312029c0fc861d0a9d015e193903d08e219ec011808b0406493c8a7805180e60c048d64017802e2b8a010c00718da32d40108c40806b06644af82a480631ffc2fc87df0c4d00be05380968053001c0284027800e3fba00ac2cb08f60b4a006c2bb0086001c01380f50046022c28f82df08da080c24885e704e2470488a83d3101a202494993a70552143426287ff001a00542fa90ab005e1b54056842921b61c446fd8f691ed63db42b48c46804f001c09e8027010a48b40c18fd30196031c298849f0552008c045851f0bce00d45fa8c9f005202540184035800e021401385e7027a3f4c063922d02e6127c0448057086623dc47d88db111e01a4600810917f2307401a8bfc8113001c2f3922d03063f4c065867b0046022c408848d030202bc1e48711071e3b1a013c007027a301c011808b245a060c7e980cb0a0e127c042851f0bce001c013826b198d02160038ac515e21fdc56c922d03063f4c06581730046022c283800708b2008c045851f00e209ac566407d88b201c2014c007086623ec44780291946190464b40298212) (ReplayFast.packedGroup 6 0x17c009843726a6276201ec28d0095006e01b804d003600f201bc053092a012c00f8037051a023456f405380a61a3402540538bc6012a026c25f00971254000808500ea007c00a80aa808f080c06a402d807e034c333401b803e006c016884d00a100b600f801b0b86213402d8109214e224200dc479092a04d404186750086051c00d8c990b8610cc47a88fb08e247d47c4886f04ba1ce46dc87a10026022c3b5806501ba2104081817b009a186c10f401b892a04d452d801b0d0200ea014d1cd18a5007e82a80c0803740b402b80138246213400991b70245004e091801300f2330a009c123109a004c62f900b1769004e00d80131769006e4268122802710cc47b88cd159247d439c903d08b611c409186730366321c8fb80c701a24f3c66590c31fe9002604180010109001e09482690135000e02880070012000c03a81472772041407680e90eb6039450687ed271201f2001c00900a200b402c80030036004a00cc0b908b2030a00bc0ff08b203c2009c009005a01640288075026a000c00680b900a200240168059000601d409a800d015a004c1b2809b018604a403788010569004e01680510012016403a8135000600343ae8017063a0954009833d22be10a47af8f5b0ade020200bc75d08de30dc00b81d706360a2417082f1085219c200bc46f008e212c06640138852390a001c075026a000c00b8013002a00a407e801900461a8c6b1919526723782009c0750006004c09a8054802f000c03a80cb0152019c056801390b2185400b80b2800701d400180cb0152019c15d80ac800701d400980030852007a014c0f100ce03ca001c0750026006409a80fd10b211941b7800322a6387401480531c3d00a603b9217013200a2009c135002a012c035885906de4c7c00b801305120ef2029c26900a6049a02cc009026a01449dc809100a2002409a8058805b01440168009026a4ee403a801500b3212c067805c805b01442528009026a1e04149800700ea005403980fd003e00647178055058a0adc16182ab1c5638746ef8e1f0dba0164299802c80e7212c8f08441213203dc06c402d805a42848fc4019826a006200fc13501fa0064711400980120004008c2bb015d00260008007014200040488001015d001e02880730002001c6a18106800f01ec0398051000e179c0f0805100ea002400f87ed0856337475f400986e20142003c07b00e6014403a8007017204a402880c30002008c08a801103c201d407e80550012388c69b8d33084e0dac03f4007818601d405c807501120d940a093b511ee236c42594150fda04a400388be811307847da407f88a2026a00fc0df021a04440a1845b245a01d40b9801f021d015607e8e210033015400c80da80f71294028407380a21294000807f011201440d181e1264a01cc04a812e80e701ec10c807505920764792909923c21e0406e862108824e040394095827a025400580ee812b046c036808d8c6200ea044c07f03c204fc03a845280ff212c028c0b1014a025402880f500fe022423a808d01ce4ed447a88e1013e042c8cf8936814b03d4052809f02150296028807f0112023400580e6813f03d4002805100fe022404680e7022e20140d34051818a0142017c8f511c200ba046c0a7010604d44278075014901fe0588001018a0294000809f021602c407a80c500a201fc07389ef007635f404680d5a45a4974069867b007e199a069c56103420992062c075004200da03fc07f01ea02c602080a7800200da03fc495000200dc03f80a701ce01d402884590162042c6e689ef11ea00ec46a88110fea1dac3c9809502120ccc1338101097e0232058c07f2175029e0008495082e029600a808c80ff000424a819d00fe039c0e28417037a00ec028810b08b21a04107407f833a000401b807500a2116405281d10fea042c23c8dcd11ea3e2410e879300fd029601b849500ea014401d89ef0216027e14b808c80ff042404a40718e1e2072033c135002a02e40338135002a0122033c135002a00c4056845d00e2233c46688dd11ee019a038c135002a00c4056824108ba034417c843b276a23dc46d8dd700931fdc05b4031826a00540614019815e002606880ba800b0a5c04f8f73009202e407280bb00320654003800524a2030c094845900e20abc00440058092001405d4009806204d47f6800880ab034401140499a86012492890a5014a3dcc01881310252027c2158d7f00aa25b4046809b0b8601fc2d28ed6814b01040184049813e02e2018c031109e0122018c09f00023dcc14b9251085600c2024c09f1ace012204fc001092601d414a80ae812348f400a4081813e4b9c092407f88b213fc6bd8eaf1dba23d419491a280df0ebc930807e80ab0a5c061403da0aa024201bc037155604cc42684af153900de0998055006e2a1c01e83a9002a2a7202ac1cd153900fe2fd8196806f2a74238803d006e2b6c09981b304ba2b0c0058ace807b04cc028803d150e48c454e403d8c862bca01bc0790265009621e843514d20cd2011c0c5109a4be4062400b834613fc73e88f50caa4bd2001c03d06de0104012803d06de00dc00184ab0091000e011800b00060db41b080e3014a00dc07782411e76120c25980e3014a09044118f3d0fee01b201bc00b00dd008e1b6836106de1ce4011846500a9002e1b784ad0092))) (q (q (ReplayFast.packedGroup 5 0x10c8464021809e030c00d80b909fe23d447080550042467c7dc4021803602e402483dd0006013c02a80c3003602e427f829b222a200401080e5033a23e443688f711b601f4030881d02e602b4043803480ab0f740018795009e000400580c3003602e427f88f511c20e5423a845b05d6026c1c682d700a6045402b91a31b7610ac14d91d700aa35a202bc04f018602e427f88f511c20f746de842b0536013c06191d71ad601560df811c80a707fc97f865511d5013e00084a5009b010400540438ed61fd408e4015807e4422006c00d093e051c101808f0126116403e8015025608d40d080c8807b1e5400580830036043c238867b04060444427842b021a39b403e821524ba00fc75f87ed0cce283495780bf0afe3752010c1290346045200ec70f08ad005e00b80fe8023004409340178176008400d80f10066051c21988f511ee238446d8017024a11d41ca91a50232001408993890039005e010801b0066051c00b8005009d005e010801b0066051c33d8495002e044c978925d0232034c230403b806e00d43d2401582724bc404b4009a0aa00f420b841b0012028c00a80430076012e31880b6808713ec0314009807a105c20d8001002a002405b403d807a006c214403d8002002c0018795008100263208008806f172400440358e1a0022019c495002900ae1d4802a805b04d400a402980420e3a00fc0830015006e000801080270004005401180ea002e00580af0cf600447d380a08023190c036400b802603bc00880af025e0054050801b0406041c4f7803b046a19ec00787dd245a059c33381c9027a002c132813e803b24dc40b88be80370044097801b003a041c07780af002a02844f7803b08b200d423c82030cf611c47e9922d24ba05cc01f8667017e375403487ed090a01f40078393006604fa00ecfed0037004409780ef015e0054050813d040619ec009810713de002c916925d007600b409f4013852e02ba004c01f0052004c00d800919ce00740098ad10789007601480130012339c00e801a8053073400dc00900a2004c25280f88013006c00980f90f2a213c004401b909a48040098ad104e5004e025884d236e012c42680132016007a009c04b109a004c0268795092a4a2a009c04d0096006c01b84950096014c00f804300522b945b28273109a1234249801300ae304a01bc5e9193100a600d85e90095006e00d801f009600a413b8c128053012c00f801b006e28944288c0b009a2fc402591cd23ea2f9439c845b05ae03444688976803700dc24a804b00a6007c0218147009a11e400d803d007621449808f8911ea374401493011152235c23c810900ae) (ReplayFast.packedGroup 4 0x2ec005802100ea013c00390a5003a350c02885c30526040c00c80b9018602f423b897111ea23dc47d88d511b6223c43782dd180244c44ac848b1c8e00bc93e876b0666009494e82750766230c1f6402f800e04a44088042804f081401080230cee001407d401d80160084011802700a2007401780350b6e00dc3b284dd0ab24d0a00ec02700a2013c061800b00ea02e4056843311f221b447d886f0176170c024801c806b002c03a82050042008c2ac8fbf0cee46b2017c02700a2013c06180ad086623e443688fb10de008401182af0039009e425800723c604a2003c0070136124402780c3001601d405c84ff11f221b40108023222a1e4c40084f904ce035c7e7805106be02b405b87f700e1001e027800b00ea0f741928027005e02b4003842925f9009e02780c3001601d405c84ff11ea23840818109022a00141158027023900be149804f0186002c03a80b909fe23ec43788f51f120e5423a83dd0032008405e802f022a00e4029821d023a0b6c0ce81ab0352000c05b87f700fa0a840bc83db115e410449786bd0f4a1e7c04e803a805f013c061800b00ea02e427f8005005e0472010c0010042001402140218016013c0618021025204543de88f511aa00d404d804ba382010e025811c806b013c0618479004204a422d805f0212)) (q (ReplayFast.packedGroup 3 0x35f4916925d00290026916867b04060112003c001001601d40168fd3245a05cc92e81470cf611c410180510856005c2e18ed70bea003c7418145007e00f427d8667034618ac3f185790b3e004408f920304e239443fb81090019000e3ca941d00050006000804f001601d400c80b90042008c06180070252123400e811508f2009c04d810908de017c24b811d11ea23dc40887f5205a3e2446a88db0ed6212c10e802506660cd43c6819d04ce0b5405b8643082210343fb80e5074a0ecc20e84c5047e02b401483e1001237e2013c007009604a200ec007025212340108023040a0074237802701360b7c05a4027804e) (q (ReplayFast.packedGroup 2 0x400283a9000e00c408240058002020c03a884f01d5000609a8007010600340028399001200ac0004009828e006c0048000800b125400281350036002a006c1350036001c076800b80660002003c135003e001c31c8398800f04d402681e1000b0014000800700ea011a003c13500ea001c21580010cf2) (ReplayFast.packedGroup 0 0x415400980030082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30076 : (runProg 6 (evenMask 217) (s30076,get4 s30076 0) p30076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [12, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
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
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h28 h44 h60 h64 h80 h103 h106 h124 h126 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s30076 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2999,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4278,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1402,Z5258,Z1402,Z1402⟩,⟨(R u44 Z2150 44),(R (R Z6818 u24 24) u28 28),(R u44 Z2150 44),(R u44 Z2150 44)⟩⟩,⟨⟨Z158,Z3375,Z158,Z158⟩,⟨Z971,(R Z4744 u106 106),Z971,Z971⟩,⟨(R u93 Z1580 93),(R Z5514 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z299,Z3620,Z299,Z299⟩,⟨(R Z1121 u24 24),(R Z4908 u14 14),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1799,(R Z5768 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2617 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z485 u14 14),Z3982,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1245,(R Z5064 u14 14),Z1245,Z1245⟩,⟨Z1961,(R (R Z6310 u16 16) u80 80),Z1961,Z1961⟩,(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u45 (R u29 Z3125 29) 45),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z747 u16 16),Z4382,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1451,Z5298,Z1451,Z1451⟩,⟨Z2235,(R (R (R Z6934 u16 16) u24 24) u80 80),Z2235,Z2235⟩⟩,⟨⟨Z184,Z3430,Z184,Z184⟩,⟨(R (R Z1015 u24 24) u28 28),Z4773,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z5566 u106 106),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3689,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1146,Z4941,Z1146,Z1146⟩,⟨(R u44 Z1829 44),(R (R Z5895 u16 16) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2678 u124 124),(R Z7490 u28 28),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z516,Z4083,Z516,Z516⟩,⟨(R u93 Z1287 93),(R Z5106 u14 14),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2009 103),Z6350,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z894,(R Z4527 u106 106),Z894,Z894⟩,⟨(R u93 Z1484 93),Z5377,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z6959 u24 24),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3505,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1031,Z4821,Z1031,Z1031⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5643,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3773,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1180,Z4980,Z1180,Z1180⟩,⟨Z1856,Z6070,Z1856,Z1856⟩,⟨Z2750,Z7522,Z2750,Z2750⟩⟩,⟨⟨Z546,(R Z4154 u14 14),Z546,Z546⟩,⟨Z1342,(R (R Z5141 u14 14) u106 106),Z1342,Z1342⟩,⟨Z2045,(R Z6494 u28 28),Z2045,Z2045⟩,Z2880⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3319,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z932,Z4604,Z932,Z932⟩,⟨(R u93 Z1528 93),Z5449,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2322 109),(R Z7083 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z283,Z3572,Z283,Z283⟩,⟨(R u93 Z1076 93),Z4862,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1754,Z5708,Z1754,Z1754⟩,⟨(R u49 Z2579 49),(R (R (R Z7442 u16 16) u28 28) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z405 u80 80),Z3830,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1229,Z5015,Z1229,Z1229⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6234 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u126 Z2777 126),(R (R Z7639 u24 24) u28 28),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z565,Z4213,Z565,Z565⟩,⟨Z1375,Z5198,Z1375,Z1375⟩,⟨(R u103 Z2064 103),(R Z6719 u24 24),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3037 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4314,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1408,Z5264,Z1408,Z1408⟩,⟨Z2161,Z6840,Z2161,Z2161⟩⟩,⟨⟨Z165,Z3385,Z165,Z165⟩,⟨Z983,(R Z4751 u14 14),Z983,Z983⟩,⟨(R u93 Z1590 93),Z5527,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2483 u80 80) u108 108) u111 111),(R (R Z7303 u16 16) u80 80),(R (R (R Z2483 u80 80) u108 108) u111 111),(R (R (R Z2483 u80 80) u108 108) u111 111)⟩⟩,⟨⟨Z308,Z3637,Z308,Z308⟩,⟨Z1128,(R (R Z4914 u14 14) u106 106),Z1128,Z1128⟩,⟨Z1815,Z5775,Z1815,Z1815⟩,⟨(R u60 Z2637 60),(R (R Z7477 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z496,Z4006,Z496,Z496⟩,⟨Z1249,(R Z5069 u14 14),Z1249,Z1249⟩,⟨Z1967,(R (R Z6327 u16 16) u80 80),Z1967,Z1967⟩,(R u127 Z2828 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 Z3198 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z771 u80 80),Z4398,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1461 u124 124),Z5322,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z6938 u16 16) u80 80),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩⟩,⟨⟨Z188,Z3464,Z188,Z188⟩,⟨Z1019,Z4779,Z1019,Z1019⟩,⟨Z1643,Z5577,Z1643,Z1643⟩,⟨(R u113 Z2516 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3733,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1161,Z4952,Z1161,Z1161⟩,⟨(R u44 Z1833 44),(R Z5986 u28 28),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2682 49),(R Z7502 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z524,Z4100,Z524,Z524⟩,⟨Z1307,(R Z5116 u14 14),Z1307,Z1307⟩,⟨(R u103 Z2016 103),Z6366,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z907,Z4538,Z907,Z907⟩,⟨(R u93 Z1489 93),Z5386,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 (R u44 Z2262 44) 60),Z7054,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩⟩,⟨⟨Z250,Z3512,Z250,Z250⟩,⟨Z1035,Z4839,Z1035,Z1035⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5659,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z382,Z3799,Z382,Z382⟩,⟨Z1184,Z4987,Z1184,Z1184⟩,⟨(R Z1865 u108 108),Z6114,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u126 Z2762 126),Z7528,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z551,(R Z4169 u14 14),Z551,Z551⟩,⟨Z1348,(R Z5148 u14 14),Z1348,Z1348⟩,⟨Z2049,Z6534,Z2049,Z2049⟩,Z2884⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3327,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z941,(R Z4652 u106 106),Z941,Z941⟩,⟨(R u93 Z1532 93),Z5459,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2329,(R (R Z7189 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z287,Z3578,Z287,Z287⟩,⟨Z1091,Z4870,Z1091,Z1091⟩,⟨Z1761,(R Z5718 u106 106),Z1761,Z1761⟩,⟨(R u49 Z2589 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3847,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1233,Z5023,Z1233,Z1233⟩,⟨Z1936,(R Z6245 u24 24),Z1936,Z1936⟩,⟨Z2783,(R Z7691 u28 28),Z2783,Z2783⟩⟩,⟨⟨(R u44 Z580 44),(R Z4226 u106 106),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1382 u28 28),(R Z5215 u106 106),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2070,(R (R (R Z6781 u16 16) u24 24) u80 80),Z2070,Z2070⟩,(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3044 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z719 u80 80),Z4346,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1412,Z5272,Z1412,Z1412⟩,⟨(R u44 Z2197 44),Z6857,(R u44 Z2197 44),(R u44 Z2197 44)⟩⟩,⟨⟨Z174,Z3397,Z174,Z174⟩,⟨Z988,(R Z4757 u14 14),Z988,Z988⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5536,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2495 49),Z7310,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3644,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1134,Z4924,Z1134,Z1134⟩,⟨Z1821,(R Z5798 u106 106),Z1821,Z1821⟩,⟨(R u60 Z2648 60),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z506,Z4028,Z506,Z506⟩,⟨Z1253,(R Z5089 u14 14),Z1253,Z1253⟩,⟨Z1972,(R (R Z6335 u16 16) u80 80),Z1972,Z1972⟩,(R u103 Z2832 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u126 (R Z3206 u125 125) 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z776 u111 111),Z4426,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1465 u124 124),Z5347,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u60 (R u44 Z2245 44) 60),(R (R Z6943 u16 16) u80 80),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩⟩,⟨⟨Z192,Z3489,Z192,Z192⟩,⟨Z1023,Z4793,Z1023,Z1023⟩,⟨Z1654,Z5603,Z1654,Z1654⟩,⟨(R u113 Z2521 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3758,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1170 u24 24),(R Z4959 u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1837,(R Z6026 u64 64),Z1837,Z1837⟩,⟨(R u113 Z2713 113),(R Z7509 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z536,(R Z4130 u14 14),Z536,Z536⟩,⟨(R Z1328 u28 28),(R Z5122 u14 14),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z6406 u28 28),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,Z2872⟩⟩,⟨⟨⟨Z87,(R u127 Z3298 127),Z87,Z87⟩,⟨Z923,Z4571,Z923,Z923⟩,⟨(R u93 Z1494 93),Z5408,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2302 45),(R (R (R Z7071 u16 16) u28 28) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z263,Z3531,Z263,Z263⟩,⟨Z1039,Z4849,Z1039,Z1039⟩,⟨Z1730,Z5668,Z1730,Z1730⟩,⟨(R u113 Z2555 113),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z391,Z3813,Z391,Z391⟩,⟨Z1193,Z4998,Z1193,Z1193⟩,⟨(R Z1869 u108 108),(R (R Z6174 u16 16) u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u126 Z2769 126),(R Z7538 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z557,(R Z4174 u14 14),Z557,Z557⟩,⟨Z1354,(R Z5159 u14 14),Z1354,Z1354⟩,⟨(R Z2055 u39 39),Z6546,(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z2888⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3337,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z958,Z4674,Z958,Z958⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5475,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u109 Z2357 109),(R (R Z7194 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z291,Z3594,Z291,Z291⟩,⟨Z1105,(R Z4884 u106 106),Z1105,Z1105⟩,⟨(R Z1786 u39 39),(R Z5732 u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2603 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z455,Z3860,Z455,Z455⟩,⟨Z1237,(R Z5037 u106 106),Z1237,Z1237⟩,⟨Z1946,(R (R Z6294 u16 16) u80 80),Z1946,Z1946⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R Z7726 u28 28) u64 64),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z605,Z4234,Z605,Z605⟩,⟨Z1388,Z5225,Z1388,Z1388⟩,⟨Z2075,(R (R Z6788 u16 16) u80 80),Z2075,Z2075⟩,(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u60 (R u44 Z3060 44) 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z724,Z4370,Z724,Z724⟩,⟨Z1444,Z5280,Z1444,Z1444⟩,⟨Z2215,(R (R Z6902 u16 16) u80 80),Z2215,Z2215⟩⟩,⟨⟨Z178,Z3422,Z178,Z178⟩,⟨Z999,(R Z4762 u14 14),Z999,Z999⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5547,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2508 113),(R (R (R Z7400 u16 16) u28 28) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z331,Z3651,Z331,Z331⟩,⟨Z1142,(R Z4930 u106 106),Z1142,Z1142⟩,⟨Z1825,(R Z5838 u106 106),Z1825,Z1825⟩,⟨Z2673,(R (R Z7486 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R Z510 u106 106),Z4036,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1261 29),(R Z5097 u14 14),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1976,(R (R Z6343 u16 16) u80 80),Z1976,Z1976⟩,Z2843⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3242 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4494,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1473 29),(R Z5366 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 (R u44 Z2252 44) 60),(R Z6948 u28 28),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩⟩,⟨⟨Z218,Z3496,Z218,Z218⟩,⟨Z1027,(R Z4806 u106 106),Z1027,Z1027⟩,⟨(R Z1658 u80 80),(R Z5618 u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2526 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z357,Z3763,Z357,Z357⟩,⟨Z1175,(R Z4972 u106 106),Z1175,Z1175⟩,⟨Z1848,Z6046,Z1848,Z1848⟩,⟨Z2734,(R Z7516 u28 28),Z2734,Z2734⟩⟩,⟨⟨Z542,(R Z4145 u14 14),Z542,Z542⟩,⟨Z1335,(R Z5133 u14 14),Z1335,Z1335⟩,⟨Z2041,Z6434,Z2041,Z2041⟩,Z2876⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u126 Z3305 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z928,(R Z4596 u106 106),Z928,Z928⟩,⟨(R u29 Z1501 29),(R Z5436 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2312 45),(R (R Z7077 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z276,Z3563,Z276,Z276⟩,⟨(R u29 Z1051 29),Z4854,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1736,(R Z5689 u106 106),Z1736,Z1736⟩,⟨Z2574,(R (R (R Z7438 u16 16) u28 28) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R Z400 u80 80),Z3821,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1198,Z5007,Z1198,Z1198⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6189 u28 28),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2773,Z7591,Z2773,Z2773⟩⟩,⟨⟨Z561,Z4200,Z561,Z561⟩,⟨Z1358,(R (R Z5173 u14 14) u106 106),Z1358,Z1358⟩,⟨(R u103 Z2060 103),Z6690,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3353,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z967,(R Z4733 u14 14),Z967,Z967⟩,⟨(R u29 Z1556 29),(R Z5490 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2364 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z295,Z3616,Z295,Z295⟩,⟨(R Z1116 u24 24),Z4894,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1791 u39 39),Z5743,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2613 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z479,Z3875,Z479,Z479⟩,⟨Z1241,Z5047,Z1241,Z1241⟩,⟨Z1954,(R (R (R Z6303 u16 16) u24 24) u80 80),Z1954,Z1954⟩,⟨(R u127 Z2815 127),(R Z7747 u64 64),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4260,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1394,Z5242,Z1394,Z1394⟩,⟨(R u109 Z2121 109),(R Z6794 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2971 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u60 Z3003 60),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4290,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1404,(R Z5261 u106 106),Z1404,Z1404⟩,⟨(R u44 Z2151 44),(R Z6823 u24 24),(R u44 Z2151 44),(R u44 Z2151 44)⟩⟩,⟨⟨Z160,Z3378,Z160,Z160⟩,⟨Z972,Z4745,Z972,Z972⟩,⟨(R u93 Z1581 93),Z5516,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,(R (R (R Z7296 u16 16) u28 28) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z300,Z3632,Z300,Z300⟩,⟨Z1122,(R Z4910 u14 14),Z1122,Z1122⟩,⟨Z1800,(R Z5769 u106 106),Z1800,Z1800⟩,⟨Z2626,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z486,Z3986,Z486,Z486⟩,⟨Z1246,(R (R Z5066 u14 14) u106 106),Z1246,Z1246⟩,⟨Z1962,(R (R Z6314 u16 16) u80 80),Z1962,Z1962⟩,(R u127 Z2822 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z3195 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z748 u16 16),Z4386,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1453,Z5299,Z1453,Z1453⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R (R Z6935 u16 16) u28 28) u80 80),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩⟩,⟨⟨Z185,Z3460,Z185,Z185⟩,⟨Z1016,Z4774,Z1016,Z1016⟩,⟨Z1637,(R Z5567 u106 106),Z1637,Z1637⟩,⟨(R u113 Z2513 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3691,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1147,Z4942,Z1147,Z1147⟩,⟨Z1830,(R (R Z5970 u16 16) u80 80),Z1830,Z1830⟩,⟨(R Z2679 u124 124),Z7498,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z518,Z4086,Z518,Z518⟩,⟨(R u93 Z1292 93),(R (R Z5108 u14 14) u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2010 103),Z6351,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 (R Z3259 u125 125) 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z901,Z4533,Z901,Z901⟩,⟨(R u93 Z1485 93),Z5378,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 (R u44 Z2258 44) 60),(R (R Z6971 u24 24) u28 28),(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3506,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1032,Z4822,Z1032,Z1032⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5653,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3774,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1181,Z4982,Z1181,Z1181⟩,⟨Z1857,Z6078,Z1857,Z1857⟩,⟨(R Z2755 u62 62),Z7525,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z547,(R (R Z4162 u14 14) u106 106),Z547,Z547⟩,⟨Z1343,(R Z5142 u14 14),Z1343,Z1343⟩,⟨Z2046,(R Z6510 u28 28),Z2046,Z2046⟩,Z2881⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3320,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z933,Z4606,Z933,Z933⟩,⟨(R u93 Z1529 93),Z5450,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2324 109),Z7092,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z284,Z3574,Z284,Z284⟩,⟨(R u93 Z1077 93),Z4863,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1757,(R Z5710 u106 106),Z1757,Z1757⟩,⟨(R u49 Z2586 49),(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3832,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1230,Z5016,Z1230,Z1230⟩,⟨Z1924,Z6237,Z1924,Z1924⟩,⟨(R u126 Z2778 126),(R (R Z7640 u24 24) u28 28),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z567,Z4214,Z567,Z567⟩,⟨Z1376,Z5203,Z1376,Z1376⟩,⟨(R u103 Z2065 103),(R (R Z6733 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3038 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z714,Z4318,Z714,Z714⟩,⟨Z1409,Z5268,Z1409,Z1409⟩,⟨Z2189,Z6842,Z2189,Z2189⟩⟩,⟨⟨Z166,Z3392,Z166,Z166⟩,⟨Z984,(R Z4752 u14 14),Z984,Z984⟩,⟨(R u93 Z1591 93),Z5528,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u111 111),(R (R Z7305 u16 16) u80 80),(R (R (R Z2484 u80 80) u108 108) u111 111),(R (R (R Z2484 u80 80) u108 108) u111 111)⟩⟩,⟨⟨Z317,Z3639,Z317,Z317⟩,⟨Z1131,(R Z4915 u14 14),Z1131,Z1131⟩,⟨Z1818,Z5779,Z1818,Z1818⟩,⟨(R u60 Z2639 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z497,Z4012,Z497,Z497⟩,⟨Z1250,(R (R Z5081 u14 14) u106 106),Z1250,Z1250⟩,⟨Z1968,(R (R Z6330 u16 16) u80 80),Z1968,Z1968⟩,(R u103 Z2829 103)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 Z3199 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z772 u80 80) u111 111),Z4400,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1462 u124 124),Z5329,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2241 u111 111),(R (R Z6940 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z189,Z3465,Z189,Z189⟩,⟨Z1020,Z4780,Z1020,Z1020⟩,⟨Z1647,Z5593,Z1647,Z1647⟩,⟨(R u113 Z2517 113),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z343,Z3735,Z343,Z343⟩,⟨Z1166,Z4953,Z1166,Z1166⟩,⟨Z1834,Z6006,Z1834,Z1834⟩,⟨(R u49 Z2688 49),(R Z7503 u24 24),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z529,Z4103,Z529,Z529⟩,⟨Z1315,(R Z5117 u14 14),Z1315,Z1315⟩,⟨(R u103 Z2022 103),Z6378,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2869⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 (R u126 Z3292 126) 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z908,Z4556,Z908,Z908⟩,⟨(R u93 Z1490 93),(R Z5397 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2297 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z251,Z3527,Z251,Z251⟩,⟨Z1036,(R Z4842 u106 106),Z1036,Z1036⟩,⟨Z1712,Z5663,Z1712,Z1712⟩,⟨(R u113 Z2552 113),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z383,Z3800,Z383,Z383⟩,⟨Z1186,Z4991,Z1186,Z1186⟩,⟨(R Z1866 u108 108),(R Z6122 u24 24),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2763,Z7529,Z2763,Z2763⟩⟩,⟨⟨Z554,(R Z4170 u14 14),Z554,Z554⟩,⟨Z1349,(R (R Z5150 u14 14) u106 106),Z1349,Z1349⟩,⟨Z2050,Z6535,Z2050,Z2050⟩,Z2885⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3328,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z953,(R Z4655 u106 106),Z953,Z953⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5466 u106 106),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2330 45),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z288,Z3589,Z288,Z288⟩,⟨Z1095,Z4871,Z1095,Z1095⟩,⟨(R Z1762 u106 106),Z5719,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2590 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3850,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1234,Z5024,Z1234,Z1234⟩,⟨Z1937,(R Z6247 u24 24),Z1937,Z1937⟩,⟨Z2787,(R Z7706 u28 28),Z2787,Z2787⟩⟩,⟨⟨Z593,(R Z4227 u106 106),Z593,Z593⟩,⟨(R Z1383 u28 28),Z5216,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2071,(R (R (R Z6782 u16 16) u28 28) u80 80),Z2071,Z2071⟩,(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3049 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z720 u80 80),Z4350,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1440,Z5273,Z1440,Z1440⟩,⟨(R u44 Z2198 44),(R Z6862 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩⟩,⟨⟨Z175,Z3399,Z175,Z175⟩,⟨Z989,(R Z4758 u14 14),Z989,Z989⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5537,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2505 49),(R (R Z7342 u24 24) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z328,Z3645,Z328,Z328⟩,⟨Z1135,Z4926,Z1135,Z1135⟩,⟨Z1822,Z5802,Z1822,Z1822⟩,⟨Z2651,(R (R Z7483 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R Z507 u106 106),Z4030,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1254,(R Z5091 u14 14),Z1254,Z1254⟩,⟨Z1973,(R (R Z6338 u16 16) u80 80),Z1973,Z1973⟩,(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u126 (R Z3207 u125 125) 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4446,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1468 29),Z5353,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 (R u44 Z2248 44) 60),(R (R Z6944 u16 16) u80 80),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩⟩,⟨⟨Z193,Z3491,Z193,Z193⟩,⟨Z1024,Z4794,Z1024,Z1024⟩,⟨(R Z1655 u80 80),(R Z5610 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2522,(R (R Z7415 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z347,Z3759,Z347,Z347⟩,⟨(R Z1171 u24 24),Z4960,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u44 Z1838 44),(R (R Z6041 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2714 113),(R Z7510 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z538,(R Z4134 u14 14),Z538,Z538⟩,⟨(R Z1329 u28 28),(R Z5123 u14 14),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R (R u103 Z2028 103) u111 111),Z6410,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,Z2873⟩⟩,⟨⟨⟨Z88,(R u127 Z3299 127),Z88,Z88⟩,⟨Z924,Z4573,Z924,Z924⟩,⟨(R u93 Z1496 93),Z5421,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2303 45),(R (R Z7073 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z269 u14 14),Z3534,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1041,Z4850,Z1041,Z1041⟩,⟨Z1733,Z5675,Z1733,Z1733⟩,⟨(R u113 Z2556 113),(R (R (R Z7434 u16 16) u28 28) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z392,Z3816,Z392,Z392⟩,⟨Z1195,Z5003,Z1195,Z1195⟩,⟨(R Z1870 u108 108),Z6178,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2770,(R (R Z7567 u24 24) u28 28),Z2770,Z2770⟩⟩,⟨⟨Z558,Z4190,Z558,Z558⟩,⟨Z1355,(R Z5160 u14 14),Z1355,Z1355⟩,⟨(R u103 Z2057 103),Z6578,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2890⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3339,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z959,Z4675,Z959,Z959⟩,⟨Z1553,Z5476,Z1553,Z1553⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7196 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z292,Z3613,Z292,Z292⟩,⟨Z1112,(R Z4885 u106 106),Z1112,Z1112⟩,⟨(R Z1787 u39 39),(R Z5733 u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2604 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,⟨Z1238,(R Z5038 u106 106),Z1238,Z1238⟩,⟨Z1947,(R (R Z6298 u16 16) u80 80),Z1947,Z1947⟩,⟨(R Z2810 u39 39),Z7733,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4235,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1389,Z5229,Z1389,Z1389⟩,⟨Z2076,(R (R Z6789 u16 16) u80 80),Z2076,Z2076⟩,Z2956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u60 (R u44 Z3066 44) 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z742,Z4374,Z742,Z742⟩,⟨Z1445,(R Z5292 u106 106),Z1445,Z1445⟩,⟨Z2229,Z6918,Z2229,Z2229⟩⟩,⟨⟨Z181,Z3424,Z181,Z181⟩,⟨Z1005,(R Z4763 u14 14),Z1005,Z1005⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5552 u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z332,Z3672,Z332,Z332⟩,⟨Z1143,Z4931,Z1143,Z1143⟩,⟨(R u44 Z1826 44),(R Z5839 u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2675 u124 124),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4050 u14 14),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u29 Z1267 29),(R Z5098 u14 14),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2004 103),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2846⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3244 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4495,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1474 29),Z5368,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2253 44),Z6949,(R u44 Z2253 44),(R u44 Z2253 44)⟩⟩,⟨⟨(R u65 Z221 65),Z3498,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1028,Z4807,Z1028,Z1028⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5620,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z360,Z3764,Z360,Z360⟩,⟨Z1177,Z4973,Z1177,Z1177⟩,⟨Z1850,(R Z6054 u24 24),Z1850,Z1850⟩,⟨Z2737,(R Z7517 u28 28),Z2737,Z2737⟩⟩,⟨⟨Z543,(R Z4146 u14 14),Z543,Z543⟩,⟨Z1336,(R Z5134 u14 14),Z1336,Z1336⟩,⟨Z2042,(R (R Z6449 u24 24) u28 28),Z2042,Z2042⟩,Z2877⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u126 Z3306 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z929,Z4598,Z929,Z929⟩,⟨(R u29 Z1502 29),Z5438,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z277,Z3564,Z277,Z277⟩,⟨(R u29 Z1056 29),Z4855,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1737,Z5693,Z1737,Z1737⟩,⟨Z2575,(R (R (R Z7439 u16 16) u28 28) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z401 u80 80),Z3823,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1199,Z5008,Z1199,Z1199⟩,⟨(R u109 Z1905 109),(R Z6190 u28 28),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u126 Z2774 126),(R (R Z7633 u24 24) u28 28),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z562,Z4202,Z562,Z562⟩,⟨Z1359,(R (R Z5174 u14 14) u106 106),Z1359,Z1359⟩,⟨(R u103 Z2061 103),Z6694,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3357,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z968,Z4734,Z968,Z968⟩,⟨(R u29 Z1564 29),Z5494,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z7203 u24 24),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z296,Z3617,Z296,Z296⟩,⟨(R Z1117 u24 24),(R Z4904 u14 14),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z1796 103),(R Z5754 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2614 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3881,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1242,(R Z5058 u14 14),Z1242,Z1242⟩,⟨Z1956,(R (R (R Z6305 u16 16) u28 28) u80 80),Z1956,Z1956⟩,⟨(R u103 Z2816 103),(R Z7758 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4262,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1395,Z5252,Z1395,Z1395⟩,⟨(R u109 Z2122 109),(R Z6795 u28 28),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u126 Z2979 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u60 Z3009 60),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4294,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1406,Z5262,Z1406,Z1406⟩,⟨(R u44 Z2152 44),(R Z6833 u28 28),(R u44 Z2152 44),(R u44 Z2152 44)⟩⟩,⟨⟨Z163,Z3382,Z163,Z163⟩,⟨Z979,Z4746,Z979,Z979⟩,⟨(R u93 Z1582 93),Z5521,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7298 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z302,Z3633,Z302,Z302⟩,⟨Z1124,(R Z4911 u14 14),Z1124,Z1124⟩,⟨(R u103 Z1808 103),(R Z5770 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2628,(R (R Z7474 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z488,Z3994,Z488,Z488⟩,⟨Z1247,(R Z5067 u14 14),Z1247,Z1247⟩,⟨Z1963,(R (R Z6318 u16 16) u80 80),Z1963,Z1963⟩,(R u103 Z2823 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 Z3196 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z750,(R Z4394 u106 106),Z750,Z750⟩,⟨Z1456,Z5303,Z1456,Z1456⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z6936 u16 16) u80 80),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩⟩,⟨⟨Z186,Z3462,Z186,Z186⟩,⟨Z1017,(R Z4777 u106 106),Z1017,Z1017⟩,⟨Z1639,Z5572,Z1639,Z1639⟩,⟨(R u113 Z2514 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z340,Z3708,Z340,Z340⟩,⟨Z1148,(R Z4945 u106 106),Z1148,Z1148⟩,⟨Z1831,Z5974,Z1831,Z1831⟩,⟨(R Z2680 u124 124),Z7499,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z519,(R Z4095 u106 106),Z519,Z519⟩,⟨(R u93 Z1293 93),(R Z5109 u14 14),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2013 103),(R Z6358 u28 28),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z905,Z4534,Z905,Z905⟩,⟨(R u93 Z1486 93),(R Z5383 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z6976 u24 24),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩⟩,⟨⟨Z244,Z3508,Z244,Z244⟩,⟨Z1033,Z4833,Z1033,Z1033⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5656 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3793,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1182,(R Z4984 u106 106),Z1182,Z1182⟩,⟨Z1860,(R (R Z6110 u16 16) u80 80),Z1860,Z1860⟩,⟨Z2757,Z7526,Z2757,Z2757⟩⟩,⟨⟨Z548,(R (R Z4163 u14 14) u106 106),Z548,Z548⟩,⟨Z1344,(R Z5143 u14 14),Z1344,Z1344⟩,⟨Z2047,(R Z6518 u28 28),Z2047,Z2047⟩,Z2882⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3321,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z934,Z4608,Z934,Z934⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5457 u106 106),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2326 109),Z7093,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z285,Z3575,Z285,Z285⟩,⟨(R u93 Z1082 93),Z4864,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1759 u106 106),Z5712,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2587 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3833,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1231,Z5017,Z1231,Z1231⟩,⟨Z1925,Z6238,Z1925,Z1925⟩,⟨Z2779,(R (R (R Z7642 u24 24) u28 28) u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u44 Z569 44),Z4215,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1380,Z5212,Z1380,Z1380⟩,⟨(R u103 Z2066 103),(R (R Z6779 u16 16) u80 80),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3042 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z715,Z4326,Z715,Z715⟩,⟨Z1410,(R Z5270 u106 106),Z1410,Z1410⟩,⟨(R u44 Z2191 44),(R Z6847 u64 64),(R u44 Z2191 44),(R u44 Z2191 44)⟩⟩,⟨⟨Z167,Z3393,Z167,Z167⟩,⟨Z985,(R Z4754 u14 14),Z985,Z985⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5532,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R Z2485 u80 80) u111 111),Z7307,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨(R Z322 u39 39),Z3641,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1132,(R Z4916 u14 14),Z1132,Z1132⟩,⟨Z1819,(R Z5796 u106 106),Z1819,Z1819⟩,⟨(R u60 Z2645 60),(R (R Z7479 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z499,Z4014,Z499,Z499⟩,⟨Z1251,(R Z5082 u14 14),Z1251,Z1251⟩,⟨Z1969,(R (R Z6333 u16 16) u80 80),Z1969,Z1969⟩,(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u126 Z3202 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z773 u80 80) u111 111),Z4402,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1463 u124 124),(R Z5333 u106 106),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u44 Z2243 44),(R (R Z6941 u16 16) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩⟩,⟨⟨Z190,Z3467,Z190,Z190⟩,⟨Z1021,Z4789,Z1021,Z1021⟩,⟨Z1650,Z5594,Z1650,Z1650⟩,⟨(R u113 Z2518 113),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3741,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1167,Z4955,Z1167,Z1167⟩,⟨(R u44 Z1835 44),Z6018,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2705,(R Z7506 u24 24),Z2705,Z2705⟩⟩,⟨⟨Z531,(R Z4122 u14 14),Z531,Z531⟩,⟨Z1316,(R Z5118 u14 14),Z1316,Z1316⟩,⟨(R (R u103 Z2024 103) u111 111),Z6386,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,Z2870⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 (R u126 Z3293 126) 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z920,Z4567,Z920,Z920⟩,⟨(R u93 Z1491 93),(R Z5399 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2299 45),(R (R Z7069 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z259,Z3528,Z259,Z259⟩,⟨Z1037,Z4844,Z1037,Z1037⟩,⟨Z1723,(R Z5665 u106 106),Z1723,Z1723⟩,⟨(R u113 Z2553 113),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z385,Z3801,Z385,Z385⟩,⟨Z1187,Z4993,Z1187,Z1187⟩,⟨Z1867,(R Z6126 u28 28),Z1867,Z1867⟩,⟨Z2764,Z7533,Z2764,Z2764⟩⟩,⟨⟨Z555,(R Z4171 u14 14),Z555,Z555⟩,⟨Z1352,(R Z5152 u14 14),Z1352,Z1352⟩,⟨(R Z2052 u39 39),Z6538,(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z2886⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3333,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z954,(R Z4656 u106 106),Z954,Z954⟩,⟨(R u93 Z1534 93),Z5468,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2331 45),(R (R (R Z7191 u16 16) u28 28) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z289,Z3591,Z289,Z289⟩,⟨Z1101,Z4872,Z1101,Z1101⟩,⟨(R Z1763 u106 106),Z5720,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2591 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3854,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1235,Z5025,Z1235,Z1235⟩,⟨Z1940,(R Z6251 u28 28),Z1940,Z1940⟩,⟨Z2791,(R Z7718 u28 28),Z2791,Z2791⟩⟩,⟨⟨Z594,(R Z4228 u106 106),Z594,Z594⟩,⟨(R Z1384 u28 28),Z5217,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2072,(R (R Z6785 u16 16) u80 80),Z2072,Z2072⟩,Z2946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u60 Z3054 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z721 u80 80),Z4352,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1441,(R Z5278 u106 106),Z1441,Z1441⟩,⟨(R u44 Z2199 44),(R Z6873 u64 64),(R u44 Z2199 44),(R u44 Z2199 44)⟩⟩,⟨⟨Z176,Z3413,Z176,Z176⟩,⟨Z992,(R Z4759 u14 14),Z992,Z992⟩,⟨Z1606,Z5545,Z1606,Z1606⟩,⟨(R u113 Z2506 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z329,Z3647,Z329,Z329⟩,⟨Z1137,Z4927,Z1137,Z1137⟩,⟨(R u44 Z1823 44),Z5803,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2667,(R (R Z7484 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R Z508 u106 106),Z4031,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u29 Z1255 29),(R Z5093 u14 14),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,(R (R Z6341 u16 16) u80 80),Z1974,Z1974⟩,Z2840⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u126 (R Z3208 u125 125) 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4450,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1469 29),Z5358,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 Z2249 44),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩⟩,⟨⟨(R u1 Z195 1),Z3493,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1025,Z4800,Z1025,Z1025⟩,⟨(R Z1656 u80 80),Z5612,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2523 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z353,Z3761,Z353,Z353⟩,⟨(R Z1172 u24 24),Z4961,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1845,(R (R Z6042 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u113 Z2720 113),(R (R Z7511 u24 24) u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z539,(R Z4138 u14 14),Z539,Z539⟩,⟨(R Z1330 u28 28),(R Z5128 u14 14),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R u103 Z2029 103) u111 111),Z6414,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z2874⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 Z3300 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z926,Z4576,Z926,Z926⟩,⟨(R (R u93 Z1499 93) u125 125),Z5425,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2304 45),(R (R Z7074 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z270,Z3536,Z270,Z270⟩,⟨Z1042,(R Z4852 u106 106),Z1042,Z1042⟩,⟨Z1734,Z5676,Z1734,Z1734⟩,⟨(R u113 Z2557 113),(R (R (R Z7435 u16 16) u28 28) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z395,Z3818,Z395,Z395⟩,⟨Z1196,(R Z5005 u106 106),Z1196,Z1196⟩,⟨Z1871,Z6182,Z1871,Z1871⟩,⟨(R u126 Z2771 126),(R Z7572 u24 24),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z559,Z4194,Z559,Z559⟩,⟨Z1356,(R Z5161 u14 14),Z1356,Z1356⟩,⟨(R u103 Z2058 103),Z6606,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2891⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3351,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z960,Z4694,Z960,Z960⟩,⟨(R u29 Z1554 29),(R Z5488 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2359 109),(R (R Z7198 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z293,Z3614,Z293,Z293⟩,⟨Z1113,Z4889,Z1113,Z1113⟩,⟨(R Z1788 u39 39),(R Z5734 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2605 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z469,Z3866,Z469,Z469⟩,⟨Z1239,Z5042,Z1239,Z1239⟩,⟨Z1948,(R (R (R Z6301 u16 16) u24 24) u80 80),Z1948,Z1948⟩,⟨(R (R Z2812 u39 39) u63 63),Z7735,(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4254,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1390,Z5230,Z1390,Z1390⟩,⟨Z2082,(R (R Z6791 u16 16) u80 80),Z2082,Z2082⟩,(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z745 u16 16),Z4376,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1447,(R Z5293 u106 106),Z1447,Z1447⟩,⟨Z2230,(R (R Z6932 u16 16) u80 80),Z2230,Z2230⟩⟩,⟨⟨Z182,Z3427,Z182,Z182⟩,⟨(R (R Z1011 u24 24) u28 28),(R Z4764 u14 14),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5553,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2510 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3675,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1144,Z4932,Z1144,Z1144⟩,⟨(R u44 Z1827 44),(R Z5843 u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2676 u124 124),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z512,Z4062,Z512,Z512⟩,⟨(R u93 Z1281 93),(R Z5102 u14 14),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2006 103),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2852⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3246 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4498,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1477 29),(R Z5375 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 (R u44 Z2254 44) 60),Z6954,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3500,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1029,Z4808,Z1029,Z1029⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5633 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z366,Z3765,Z366,Z366⟩,⟨Z1178,Z4974,Z1178,Z1178⟩,⟨Z1851,(R Z6058 u28 28),Z1851,Z1851⟩,⟨Z2746,(R Z7519 u28 28),Z2746,Z2746⟩⟩,⟨⟨Z544,(R Z4148 u14 14),Z544,Z544⟩,⟨Z1337,(R Z5138 u14 14),Z1337,Z1337⟩,⟨Z2043,(R (R Z6451 u24 24) u28 28),Z2043,Z2043⟩,Z2878⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3317,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z930,Z4602,Z930,Z930⟩,⟨(R u29 Z1505 29),Z5439,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z281,Z3566,Z281,Z281⟩,⟨(R u29 Z1057 29),Z4859,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1750,Z5694,Z1750,Z1750⟩,⟨(R u49 Z2576 49),(R (R (R Z7440 u16 16) u28 28) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z403 u80 80),Z3826,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1200,Z5012,Z1200,Z1200⟩,⟨(R u109 Z1906 109),(R Z6191 u28 28),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u126 Z2775 126),(R (R Z7637 u24 24) u28 28),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z563,Z4206,Z563,Z563⟩,⟨Z1360,(R Z5178 u14 14),Z1360,Z1360⟩,⟨(R u103 Z2062 103),(R Z6699 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2916⟩⟩,⟨⟨⟨Z139,Z3359,Z139,Z139⟩,⟨Z969,Z4738,Z969,Z969⟩,⟨(R u29 Z1565 29),Z5495,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),Z7209,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z297,Z3618,Z297,Z297⟩,⟨(R Z1118 u24 24),(R Z4906 u14 14),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z1797 103),Z5756,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2615 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z482 u14 14),Z3974,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1243,(R Z5060 u14 14),Z1243,Z1243⟩,⟨Z1957,(R (R (R Z6306 u16 16) u28 28) u80 80),Z1957,Z1957⟩,⟨(R u127 Z2818 127),(R Z7807 u64 64),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z618,Z4270,Z618,Z618⟩,⟨Z1396,Z5253,Z1396,Z1396⟩,⟨(R Z2133 u106 106),(R Z6806 u24 24),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u126 Z2990 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3025 u63 63),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4298,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1407,Z5263,Z1407,Z1407⟩,⟨Z2156,Z6839,Z2156,Z2156⟩⟩,⟨⟨Z164,Z3384,Z164,Z164⟩,⟨Z980,Z4747,Z980,Z980⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5522,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2475,(R (R Z7299 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z305,Z3635,Z305,Z305⟩,⟨Z1125,(R Z4912 u14 14),Z1125,Z1125⟩,⟨(R u103 Z1809 103),Z5774,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u60 Z2633 60),(R (R Z7475 u16 16) u80 80),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z491,Z4002,Z491,Z491⟩,⟨Z1248,(R Z5068 u14 14),Z1248,Z1248⟩,⟨Z1966,(R (R Z6326 u16 16) u80 80),Z1966,Z1966⟩,(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨⟨Z35,(R u126 Z3197 126),Z35,Z35⟩,⟨Z767,(R Z4395 u106 106),Z767,Z767⟩,⟨Z1460,(R Z5320 u106 106),Z1460,Z1460⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z6937 u16 16) u80 80),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩⟩,⟨⟨Z187,Z3463,Z187,Z187⟩,⟨Z1018,Z4778,Z1018,Z1018⟩,⟨Z1641,Z5573,Z1641,Z1641⟩,⟨(R u113 Z2515 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3722,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1160,Z4947,Z1160,Z1160⟩,⟨(R u44 Z1832 44),Z5978,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2681,(R (R Z7501 u24 24) u28 28),Z2681,Z2681⟩⟩,⟨⟨Z522,(R Z4096 u106 106),Z522,Z522⟩,⟨Z1304,(R Z5110 u14 14),Z1304,Z1304⟩,⟨(R u103 Z2015 103),Z6362,(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2867⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z906,Z4535,Z906,Z906⟩,⟨(R u93 Z1487 93),Z5385,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 (R u44 Z2261 44) 60),(R (R Z7053 u16 16) u80 80),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩⟩,⟨⟨Z247,Z3510,Z247,Z247⟩,⟨Z1034,Z4838,Z1034,Z1034⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5658,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z380,Z3794,Z380,Z380⟩,⟨Z1183,Z4986,Z1183,Z1183⟩,⟨Z1863,(R (R Z6111 u16 16) u80 80),Z1863,Z1863⟩,⟨(R Z2759 u62 62),Z7527,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z550,(R (R Z4164 u14 14) u106 106),Z550,Z550⟩,⟨Z1347,(R Z5144 u14 14),Z1347,Z1347⟩,⟨Z2048,Z6533,Z2048,Z2048⟩,Z2883⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3325,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z936,(R Z4651 u106 106),Z936,Z936⟩,⟨(R u93 Z1531 93),Z5458,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z7188 u16 16) u80 80),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z286,Z3577,Z286,Z286⟩,⟨(R u93 Z1083 93),(R Z4869 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1760 u106 106),Z5713,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2588 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3840,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1232,(R Z5022 u106 106),Z1232,Z1232⟩,⟨Z1935,Z6239,Z1935,Z1935⟩,⟨(R u126 Z2780 126),(R Z7644 u24 24),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u44 Z574 44),Z4218,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1381 u28 28),Z5213,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2068,(R (R Z6780 u16 16) u80 80),Z2068,Z2068⟩,(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3043 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z718 u80 80),Z4334,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1411,Z5271,Z1411,Z1411⟩,⟨(R u44 Z2194 44),Z6850,(R u44 Z2194 44),(R u44 Z2194 44)⟩⟩,⟨⟨Z172,Z3395,Z172,Z172⟩,⟨Z986,(R Z4755 u14 14),Z986,Z986⟩,⟨(R u93 Z1593 93),(R Z5535 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u111 111),(R Z7308 u24 24),(R (R (R Z2486 u80 80) u108 108) u111 111),(R (R (R Z2486 u80 80) u108 108) u111 111)⟩⟩,⟨⟨(R Z323 u39 39),Z3642,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1133,Z4922,Z1133,Z1133⟩,⟨(R u44 Z1820 44),(R Z5797 u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u60 Z2646 60),(R (R Z7481 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z502,Z4016,Z502,Z502⟩,⟨Z1252,(R Z5083 u14 14),Z1252,Z1252⟩,⟨Z1971,(R (R Z6334 u16 16) u80 80),Z1971,Z1971⟩,(R u127 Z2831 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u126 (R Z3205 u125 125) 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4406,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1464 u124 124),Z5335,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u44 Z2244 44),(R (R Z6942 u16 16) u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩⟩,⟨⟨Z191,Z3488,Z191,Z191⟩,⟨Z1022,(R Z4792 u106 106),Z1022,Z1022⟩,⟨(R Z1653 u80 80),(R Z5601 u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2519 113),(R (R (R Z7412 u16 16) u28 28) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3756,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1169 u24 24),Z4957,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u44 Z1836 44),Z6022,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2708 113),(R Z7508 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z534,(R Z4126 u14 14),Z534,Z534⟩,⟨Z1327,(R (R Z5120 u14 14) u106 106),Z1327,Z1327⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z6399 u64 64),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,Z2871⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 (R u126 Z3294 126) 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z922,Z4568,Z922,Z922⟩,⟨(R u93 Z1493 93),Z5403,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2300 45),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z260,Z3530,Z260,Z260⟩,⟨Z1038,Z4845,Z1038,Z1038⟩,⟨Z1729,Z5667,Z1729,Z1729⟩,⟨(R u113 Z2554 113),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z389,Z3811,Z389,Z389⟩,⟨Z1190,Z4997,Z1190,Z1190⟩,⟨(R Z1868 u108 108),Z6146,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u126 Z2768 126),Z7537,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z556,(R Z4172 u14 14),Z556,Z556⟩,⟨Z1353,(R (R Z5158 u14 14) u106 106),Z1353,Z1353⟩,⟨(R Z2053 u39 39),Z6539,(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2887⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3335,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z957,Z4673,Z957,Z957⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5474 u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2334 45),(R (R Z7192 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z290,Z3593,Z290,Z290⟩,⟨Z1102,(R Z4883 u106 106),Z1102,Z1102⟩,⟨Z1765,Z5721,Z1765,Z1765⟩,⟨(R u113 Z2602 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3858,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1236,(R Z5036 u106 106),Z1236,Z1236⟩,⟨Z1943,Z6270,Z1943,Z1943⟩,⟨Z2794,(R Z7720 u28 28),Z2794,Z2794⟩⟩,⟨⟨Z599,Z4230,Z599,Z599⟩,⟨(R Z1385 u28 28),Z5218,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2074,(R (R Z6787 u16 16) u80 80),Z2074,Z2074⟩,(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u60 (R u44 Z3055 44) 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z722,Z4354,Z722,Z722⟩,⟨Z1442,Z5279,Z1442,Z1442⟩,⟨Z2209,(R (R Z6886 u16 16) u80 80),Z2209,Z2209⟩⟩,⟨⟨Z177,Z3417,Z177,Z177⟩,⟨Z993,(R (R Z4761 u14 14) u106 106),Z993,Z993⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),Z5546,(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2507 113),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3649,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1140,Z4928,Z1140,Z1140⟩,⟨Z1824,Z5807,Z1824,Z1824⟩,⟨Z2670,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2670,Z2670⟩⟩,⟨⟨(R Z509 u106 106),Z4034,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1260 29),(R (R Z5095 u14 14) u106 106),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1975,(R (R Z6342 u16 16) u80 80),Z1975,Z1975⟩,Z2841⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 (R Z3209 u125 125) 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4451,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1470 29),Z5359,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z6947 u24 24),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3495,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1026,Z4802,Z1026,Z1026⟩,⟨(R Z1657 u80 80),Z5613,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2525 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z354,Z3762,Z354,Z354⟩,⟨(R Z1173 u24 24),Z4970,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1847,(R (R Z6043 u16 16) u80 80),Z1847,Z1847⟩,⟨(R Z2731 u125 125),(R Z7512 u28 28),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z541,(R Z4142 u14 14),Z541,Z541⟩,⟨(R Z1333 u28 28),(R (R Z5131 u14 14) u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2030,Z6426,Z2030,Z2030⟩,Z2875⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u126 Z3304 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z927,(R Z4595 u106 106),Z927,Z927⟩,⟨Z1500,Z5426,Z1500,Z1500⟩,⟨(R u45 Z2307 45),(R (R Z7076 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z275,Z3540,Z275,Z275⟩,⟨(R u29 Z1044 29),Z4853,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1735,(R Z5688 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2558 113),(R (R (R Z7436 u16 16) u28 28) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z398,Z3820,Z398,Z398⟩,⟨Z1197,Z5006,Z1197,Z1197⟩,⟨(R u45 Z1879 45),(R Z6186 u24 24),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2772,(R Z7582 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z560,Z4198,Z560,Z560⟩,⟨Z1357,(R (R Z5172 u14 14) u106 106),Z1357,Z1357⟩,⟨(R u103 Z2059 103),Z6666,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2893⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3352,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z962,Z4696,Z962,Z962⟩,⟨(R u29 Z1555 29),(R Z5489 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7200 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z294,Z3615,Z294,Z294⟩,⟨Z1114,Z4890,Z1114,Z1114⟩,⟨Z1789,Z5738,Z1789,Z1789⟩,⟨(R u113 Z2612 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z475,Z3868,Z475,Z475⟩,⟨Z1240,Z5043,Z1240,Z1240⟩,⟨Z1950,(R (R (R Z6302 u16 16) u24 24) u80 80),Z1950,Z1950⟩,⟨(R (R Z2813 u39 39) u63 63),Z7742,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩,⟨⟨(R Z615 u108 108),Z4258,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1391,Z5237,Z1391,Z1391⟩,⟨(R u45 Z2089 45),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u45 (R u29 Z3124 29) 45),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z746 u16 16),Z4378,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1450,(R Z5294 u106 106),Z1450,Z1450⟩,⟨Z2231,(R (R Z6933 u16 16) u80 80),Z2231,Z2231⟩⟩,⟨⟨Z183,Z3428,Z183,Z183⟩,⟨(R (R Z1014 u24 24) u28 28),Z4769,(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5554,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2511 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z334,Z3679,Z334,Z334⟩,⟨Z1145,Z4933,Z1145,Z1145⟩,⟨Z1828,Z5853,Z1828,Z1828⟩,⟨Z2677,(R Z7489 u24 24),Z2677,Z2677⟩⟩,⟨⟨Z513,Z4068,Z513,Z513⟩,⟨(R u93 Z1286 93),(R Z5104 u14 14),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2007 103),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3255 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,Z4518,Z883,Z883⟩,⟨(R u29 Z1483 29),Z5376,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u44 Z2255 44),Z6955,(R u44 Z2255 44),(R u44 Z2255 44)⟩⟩,⟨⟨(R u65 Z227 65),Z3501,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1030,Z4820,Z1030,Z1030⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5638,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),(R (R (R (R Z7423 u16 16) u24 24) u28 28) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3767,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1179,Z4975,Z1179,Z1179⟩,⟨Z1854,Z6062,Z1854,Z1854⟩,⟨Z2747,(R Z7520 u28 28),Z2747,Z2747⟩⟩,⟨⟨Z545,(R Z4152 u14 14),Z545,Z545⟩,⟨Z1341,(R Z5139 u14 14),Z1341,Z1341⟩,⟨Z2044,(R Z6458 u24 24),Z2044,Z2044⟩,Z2879⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3318,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z931,Z4603,Z931,Z931⟩,⟨(R u93 Z1527 93),Z5444,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2317 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z282,Z3568,Z282,Z282⟩,⟨(R u93 Z1070 93),(R Z4861 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1751,Z5698,Z1751,Z1751⟩,⟨(R u49 Z2578 49),(R (R (R Z7441 u16 16) u28 28) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3829,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1228,(R Z5014 u106 106),Z1228,Z1228⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6210,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2776,(R (R Z7638 u24 24) u28 28),Z2776,Z2776⟩⟩,⟨⟨Z564,Z4210,Z564,Z564⟩,⟨Z1374,(R Z5183 u14 14),Z1374,Z1374⟩,⟨(R u103 Z2063 103),(R (R Z6716 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨Z141,Z3363,Z141,Z141⟩,⟨Z970,Z4742,Z970,Z970⟩,⟨(R u29 Z1567 29),Z5499,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),(R (R Z7293 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z298,Z3619,Z298,Z298⟩,⟨(R Z1119 u24 24),(R Z4907 u14 14),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z1798 103),Z5757,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2616 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z483,(R Z3978 u14 14),Z483,Z483⟩,⟨Z1244,(R Z5062 u14 14),Z1244,Z1244⟩,⟨Z1960,(R (R (R Z6307 u16 16) u28 28) u80 80),Z1960,Z1960⟩,(R u103 Z2819 103)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4274,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1401,Z5254,Z1401,Z1401⟩,⟨(R u44 Z2140 44),(R Z6807 u28 28),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R (R Z2996 u106 106) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30076 ok30076)
