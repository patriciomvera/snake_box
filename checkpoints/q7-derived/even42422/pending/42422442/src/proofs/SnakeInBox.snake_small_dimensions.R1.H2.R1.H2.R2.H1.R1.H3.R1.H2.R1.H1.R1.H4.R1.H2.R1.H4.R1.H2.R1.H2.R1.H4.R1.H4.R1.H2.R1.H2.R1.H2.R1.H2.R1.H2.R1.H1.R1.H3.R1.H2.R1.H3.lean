import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s39041 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 1135014320024813612) (lf 99517145063557) (lf 99517145063557)) (node (lf 14430052551) (lf 7895963155152276619294) (lf 14430052551) (lf 14430052551)) (node (lf 1876069) (lf 81373255860236) (lf 1876069) (lf 1876069))) (node (node (lf 79791760605869319544422404) (lf 3260771) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926403915789) (lf 963880277192015939) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 8855247895680004816936) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071986469458493610) (lf 135249997512726) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1543675923) (lf 89620398833688) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 8855148807692109463576) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832672917) (lf 9298023799943902789678) (lf 14832672917) (lf 14832672917)) (node (lf 1085498367919587536) (lf 134151425392676) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 48929945329673) (lf 810737553727979550) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575917) (lf 7895918118056491204636) (lf 4362575917) (lf 4362575917)) (node (lf 778315) (lf 1135030259721961548) (lf 778315) (lf 778315)) (node (lf 16913400000) (lf 9076843027138708570180) (lf 16913400000) (lf 16913400000)))) (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 1080971124630487086) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535120453641) (lf 783713201681711134) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 101164465455116) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 123151745384515) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040681671) (lf 9298122875837170237480) (lf 16040681671) (lf 16040681671)) (node (lf 110016382146554406048989228) (lf 1507384) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10268876947) (lf 734173611149213724) (lf 10268876947) (lf 10268876947)) (node (lf 16577405079) (lf 774702703892070424) (lf 16577405079) (lf 16577405079)) (node (lf 103366625961301253300994070) (lf 864790089602433076) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664461493) (lf 129754720993336) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119309428007049) (lf 1008913529518686238) (lf 119309428007049) (lf 119309428007049)) (node (lf 12684992669) (lf 7379472334386467536924) (lf 12684992669) (lf 12684992669)) (node (lf 1843421) (lf 91268592222216) (lf 1843421) (lf 1843421)) (node (lf 3547567) (lf 9076897081329353392216) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3539273) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999369) (lf 963877534721294388) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527523827993837576) (lf 8855301933377975222302) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577847527) (lf 1163278) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293049483) (lf 3383707) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 1135024762163740739) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192781) (lf 8855247897879028072492) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929839) (lf 108864805060676) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 17044108140563) (lf 864780749122306076) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339638497305) (lf 7896017195049270280216) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804116066455) (lf 9298122882434240004148) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986815033) (lf 129756868477016) (lf 7986815033) (lf 7986815033))) (node (node (lf 120958896808076) (lf 963862685005930536) (lf 120958896808076) (lf 120958896808076)) (node (lf 1581121) (lf 810733699934355484) (lf 1581121) (lf 1581121)) (node (lf 1827031) (lf 107761266884616) (lf 1827031) (lf 1827031)) (lf 3408153))) (node (node (node (lf 13355786375) (lf 3359067) (lf 13355786375) (lf 13355786375)) (node (lf 1044928033423917192) (lf 963875879145439267) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035209) (lf 9298239963929923944478) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807456308923179341512744) (lf 127553281785876) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671480971) (lf 878294296514854936) (lf 10671480971) (lf 10671480971)) (node (lf 31339638464533) (lf 7084252369413516525592) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990867) (lf 8855401020266358947884) (lf 1990867) (lf 1990867)) (node (lf 62129856946281) (lf 134154378182736) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546515) (lf 1008892084880957468) (lf 10671546515) (lf 10671546515)) (node (lf 864792845361676440) (lf 1008889885857775640) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 5973286937) (lf 9298167925027583557696) (lf 5973286937) (lf 5973286937)) (node (lf 14020088509751603462204) (lf 9076770962947600744504) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1351843) (lf 900827139401121836) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 963856087936237596) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 9076680864566774104072) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195173)))) (node (node (node (node (lf 1335429) (lf 3277107) (lf 1335429) (lf 1335429)) (node (lf 8412526040113757855906) (lf 95662612267043) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503909063) (lf 6420241643651337650206) (lf 15503909063) (lf 15503909063)) (node (lf 7852630117) (lf 91268860657676) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187370117) (lf 3211625) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068532865973856059404) (lf 1080973869248479267) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344237589254090412032012) (lf 8265006128515753967656) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478797) (lf 1343524) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12013707411) (lf 963853888912908312) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 6641584554839210524696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 990910679371776148) (lf 8855337970971087274030) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16577896691) (lf 108862791794726) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573011789929414664) (lf 864777994370547742) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4094074909) (lf 6346436651858344083484) (lf 4094074909) (lf 4094074909)) (node (lf 1810635) (lf 9298239994716249522262) (lf 1810635) (lf 1810635)) (node (lf 138554573062336) (lf 8560262136579375169606) (lf 138554573062336) (lf 138554573062336)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 864790095440904244) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852101) (lf 9297942726354516951070) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 134149814779916) (lf 1892455) (lf 1892455))) (node (node (lf 909820592747806859) (lf 3449251) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 61026049777679) (lf 131948912148547) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040648847) (lf 6641611587432091074604) (lf 16040648847) (lf 16040648847)) (node (lf 139104396091621) (lf 1769560) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 86321931657349) (lf 878294296783290396) (lf 86321931657349) (lf 86321931657349)) (node (lf 16577454247) (lf 9297933715856727310360) (lf 16577454247) (lf 16577454247)) (node (lf 103367511432038389123694614) (lf 9298023803242437673012) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 118760409858116) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850667656) (lf 1134996726899245086) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362592303) (lf 8855211860285916020764) (lf 4362592303) (lf 4362592303)) (node (lf 1810589) (lf 108860778528776) (lf 1810589) (lf 1810589)) (lf 3358987))) (node (node (node (lf 1006706695) (lf 3391821) (lf 1006706695) (lf 1006706695)) (node (lf 10920940896786378424328) (lf 1080962874132037667) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 119310502125765) (lf 8265042151815214858270) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781927) (lf 118756785979406) (lf 16577781927) (lf 16577781927))) (node (node (lf 94567463469188) (lf 3506559) (lf 94567463469188) (lf 94567463469188)) (node (lf 3557187603) (lf 1135030259721961507) (lf 3557187603) (lf 3557187603)) (node (lf 6510223433) (lf 7896071249239915102252) (lf 6510223433) (lf 6510223433)) (node (lf 7449960495) (lf 129755526299716) (lf 7449960495) (lf 7449960495))) (node (node (lf 47830433718279) (lf 900809546141335580) (lf 47830433718279) (lf 47830433718279)) (node (lf 4362543145) (lf 7379562404179991855128) (lf 4362543145) (lf 4362543145)) (node (lf 9076770979996205891734) (lf 900825483691229248) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852466233) (lf 129757942218856) (lf 7852466233) (lf 7852466233))) (node (node (lf 1288081172555022350) (lf 1008913530189774888) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 175926223028284) (lf 9297969746852769595420) (lf 175926223028284) (lf 175926223028284)) (node (lf 12986944728738600517712) (lf 127552476479496) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391773))) (node (node (node (lf 11208417415) (lf 3490139) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 1008911876090257472) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 8264916056523206393896) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108474212521) (lf 127553281785876) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11745222791) (lf 783715955561054232) (lf 11745222791) (lf 11745222791)) (node (lf 93089501971846011145191444) (lf 8264843990133075312664) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564352197) (lf 7084360467899201519662) (lf 14564352197) (lf 14564352197)) (node (lf 1657386792662171752) (lf 134154915053656) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 118208171532423) (lf 1080971123422527516) (lf 118208171532423) (lf 118208171532423)) (node (lf 516139) (lf 8855401009271242670104) (lf 516139) (lf 516139)) (node (lf 123709622509769) (lf 1080973869248512072) (lf 123709622509769) (lf 123709622509769)) (node (lf 1139544861982818492) (lf 9076897063737167347768) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1351717) (lf 963864889196724268) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 8265105201110486532124) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876163) (lf 8707754990291166740488) (lf 1876163) (lf 1876163)) (lf 3211559)))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 963865988708352046) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 774706002426953758) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 108861046964236) (lf 7852564517) (lf 7852564517))) (node (node (lf 900812293645844612) (lf 3285391) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130303739125925) (lf 1135017065582231619) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114897932) (lf 8855337967672552390696) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722662957) (lf 114360215797796) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 29139004465171) (lf 1080947480969109528) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416606375) (lf 7895963151853741735960) (lf 12416606375) (lf 12416606375)) (node (lf 1098999269854576788) (lf 1080959575597350958) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2007157) (lf 134151559610406) (lf 2007157) (lf 2007157))) (node (node (lf 84122774184073) (lf 89620801486878) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107741) (lf 756690504405811228) (lf 8389107741) (lf 8389107741)) (node (lf 122060556353738) (lf 7969624018563054534664) (lf 122060556353738) (lf 122060556353738)) (node (lf 3260675) (lf 8560262142076933308496) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 900818892459933748) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166948361) (lf 7896017198347805163550) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 8560172032700990390284) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143932939) (lf 3375485) (lf 42333143932939) (lf 42333143932939)) (node (lf 11142328850567594852366) (lf 138551552344140) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071971074081079438) (lf 7895990184446622285868) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1135039063399416036) (lf 1998964) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10268876933) (lf 783715955829489692) (lf 10268876933) (lf 10268876933)) (node (lf 1107989974287270038) (lf 783709903146827800) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 135804653084887) (lf 8855337974269622157364) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986896983) (lf 129755660517446) (lf 7986896983) (lf 7986896983))) (node (node (lf 1279072873654419468) (lf 783718705078321192) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 516143) (lf 7379481341585722294300) (lf 516143) (lf 516143)) (node (lf 794719) (lf 129751499767816) (lf 794719) (lf 794719)) (lf 3490065))) (node (node (node (lf 1543626759) (lf 3162451) (lf 1543626759) (lf 1543626759)) (node (lf 128105521160359) (lf 1135006070465912884) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906183) (lf 1008893184392658974) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584161895) (lf 129751902421006) (lf 7584161895) (lf 7584161895))) (node (node (lf 1171471) (lf 13086851107) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 1135039058432458864) (lf 12148170899) (lf 12148170899)) (node (lf 16174948553) (lf 8265042159511796252716) (lf 16174948553) (lf 16174948553)) (node (lf 132507192090799) (lf 127556637229126) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 87421443301523) (lf 89620667269148) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416622761) (lf 8855301930079440338968) (lf 12416622761) (lf 12416622761)) (node (lf 6510288983) (lf 9298059838636526469184) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338862694456) (lf 7674737348549831868472) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 122056462221454) (lf 783720904101576748) (lf 122056462221454) (lf 122056462221454)) (node (lf 12953559225) (lf 8265006121918684200988) (lf 12953559225) (lf 12953559225)) (node (lf 1585320401457315920) (lf 7674674271766769500168) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522845))) (node (node (node (lf 1677795335) (lf 3408225) (lf 1677795335) (lf 1677795335)) (node (lf 11745468587) (lf 1135012667535654947) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 7895990182247599030312) (lf 1663051) (lf 1663051)) (node (lf 1049465172316979368) (lf 1228822) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5435940877) (lf 810731500307120152) (lf 5435940877) (lf 5435940877)) (node (lf 101716973740197) (lf 6346391613663047041048) (lf 101716973740197) (lf 101716973740197)) (node (lf 14161584277) (lf 8264952088618760306734) (lf 14161584277) (lf 14161584277)) (node (lf 132507192107241) (lf 134155988795496) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1253401) (lf 756694358199435294) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 9298239960631389061144) (lf 1548467) (lf 1548467)) (node (lf 15101272217) (lf 9298122893429356281928) (lf 15101272217) (lf 15101272217)) (node (lf 210014640521278) (lf 8707755023276515573828) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 29140078338053) (lf 1008900880973979692) (lf 29140078338053) (lf 29140078338053)) (node (lf 15369576645) (lf 9298167905236374257692) (lf 15369576645) (lf 15369576645)) (node (lf 1892547) (lf 9002947931467330224136) (lf 1892547) (lf 1892547)) (lf 3457321)))) (node (node (node (node (lf 1597579) (lf 3506491) (lf 1597579) (lf 1597579)) (node (lf 10847144904496058220550) (lf 1008901980485607470) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259987013) (lf 9297933719155262193694) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 129751768203276) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3457393) (lf 1006739467) (lf 1006739467)) (node (lf 846771849111306380) (lf 117653516156995) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966988999) (lf 1080956277062467624) (lf 14966988999) (lf 14966988999)) (node (lf 68726792429645) (lf 101166210285606) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10182836929063844724740) (lf 1134990677302861848) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819308695) (lf 6420241640352802766872) (lf 12819308695) (lf 12819308695)) (node (lf 65426915254295) (lf 9298122879135705120814) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329300533) (lf 107764488110136) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 119309428007063) (lf 963859941058854942) (lf 119309428007063) (lf 119309428007063)) (node (lf 16980123837) (lf 9297915703657241051164) (lf 16980123837) (lf 16980123837)) (node (lf 6510321693) (lf 82472499068936) (lf 6510321693) (lf 6510321693)) (node (lf 3416479) (lf 8707908156658962727000) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 107214463926324) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 7379562407478526738462) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 7969930265536739541004) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167620109) (lf 3473789) (lf 5167620109) (lf 5167620109)) (node (lf 131403384938639) (lf 1080981565829988387) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 7379508371979579588652) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598572) (lf 114361557975096) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12147990677) (lf 810737553593761820) (lf 12147990677) (lf 12147990677)) (node (lf 1515577) (lf 9297942723055982067736) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 1080962874132234292) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913385) (lf 127557308317776) (lf 7986913385) (lf 7986913385))) (node (node (lf 103914386137229) (lf 900827139132686376) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575583) (lf 8855220867485170778140) (lf 12953575583) (lf 12953575583)) (node (lf 778271) (lf 7231871349203642138632) (lf 778271) (lf 778271)) (lf 3211543))) (node (node (node (lf 4765048839) (lf 3408215) (lf 4765048839) (lf 4765048839)) (node (lf 128104447385737) (lf 900827140743299136) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 8855401012569777553438) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584161865) (lf 107762072190996) (lf 7584161865) (lf 7584161865))) (node (node (lf 3154370575) (lf 734173610880778264) (lf 3154370575) (lf 3154370575)) (node (lf 1482805) (lf 6198808653873847435288) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 1008900880974053420) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 118761215164496) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171548823) (lf 963859940924637212) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416524441) (lf 8265042148516679974936) (lf 12416524441) (lf 12416524441)) (node (lf 5973401625) (lf 1135012667535753280) (lf 5973401625) (lf 5973401625)) (node (lf 1711436585663037532) (lf 9076734934150581715000) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 303139) (lf 864785697394393132) (lf 303139) (lf 303139)) (node (lf 581699) (lf 7896107269240841109532) (lf 581699) (lf 581699)) (node (lf 15101305049) (lf 7969876220142187741192) (lf 15101305049) (lf 15101305049)) (lf 3473695))) (node (node (node (lf 2751668233) (lf 3514795) (lf 2751668233) (lf 2751668233)) (node (lf 15772016811) (lf 109956263641123) (lf 15772016811) (lf 15772016811)) (node (lf 15772246155) (lf 7379508369780556333096) (lf 15772246155) (lf 15772246155)) (node (lf 7449960491) (lf 114359276273686) (lf 7449960491) (lf 7449960491))) (node (node (lf 1225023080049508360) (lf 878307490654584856) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 103916265447589) (lf 7379409281792660979736) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443449541) (lf 864786791067549742) (lf 16443449541) (lf 16443449541)) (node (lf 16175177961) (lf 135255768875116) (lf 16175177961) (lf 16175177961))) (node (node (lf 31337759301641) (lf 878296495940796446) (lf 31337759301641) (lf 31337759301641)) (node (lf 1466539) (lf 6641539521041959993372) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 1008923970718318668) (lf 778333) (lf 778333)) (node (lf 16980517057) (lf 9002947964452679057476) (lf 16980517057) (lf 16980517057))) (node (node (lf 88255274414891845003001860) (lf 1080971124496269356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736550504451858498) (lf 6641584558137745408030) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925283) (lf 9076770936559321677832) (lf 1925283) (lf 1925283)) (lf 3391789))))) (node (node (node (node (node (lf 1106053) (lf 3359023) (lf 1106053) (lf 1106053)) (node (lf 125905424130181) (lf 810743601377476654) (lf 125905424130181) (lf 125905424130181)) (node (lf 15503794375) (lf 8264898036627138740254) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 81373255860236) (lf 7852597349) (lf 7852597349))) (node (node (lf 92919001325703) (lf 3309923) (lf 92919001325703) (lf 92919001325703)) (node (lf 11068316684945203691532) (lf 963880284506996808) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928820162573) (lf 7379562412976084877352) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 7305658333195195957270) (lf 1941613) (lf 1941613))) (node (node (lf 5570207763) (lf 83567984533528) (lf 5570207763) (lf 5570207763)) (node (lf 134702322458773) (lf 9297870665461944008728) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443482261) (lf 900815588086579246) (lf 16443482261) (lf 16443482261)) (node (lf 7986913395) (lf 7969822192339821985828) (lf 7986913395) (lf 7986913395))) (node (node (lf 48932092846101) (lf 810734798842003486) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575901) (lf 8264852999531353325596) (lf 4362575901) (lf 4362575901)) (node (lf 1558297154291384394) (lf 1135039055815114828) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 16913268928) (lf 7969930297422576746566) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 1409359877) (lf 3473729) (lf 1409359877) (lf 1409359877)) (node (lf 11342766215) (lf 1135002774548742190) (lf 11342766215) (lf 11342766215)) (node (lf 57730333745223) (lf 7895990176750040891422) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 114358605185036) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763625100) (lf 123158389325900) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13624729743) (lf 8855446054063609479208) (lf 13624729743) (lf 13624729743)) (node (lf 139104396091627) (lf 1605700) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 99516339626131) (lf 711654507528044572) (lf 99516339626131) (lf 99516339626131)) (node (lf 12013854871) (lf 7895981166252251250712) (lf 12013854871) (lf 12013854871)) (node (lf 103367511432038939215151126) (lf 7896071253637961613364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549813) (lf 130854232637496) (lf 16980549813) (lf 16980549813))) (node (node (lf 828746454143238280) (lf 1080953531370700830) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980091053) (lf 774704902915325980) (lf 16980091053) (lf 16980091053)) (node (lf 16980386013) (lf 1114120) (lf 16980386013) (lf 16980386013)) (node (lf 3383707) (lf 9076897090125446414440) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 11074183301) (lf 11074183301)) (node (lf 10920724715757726105608) (lf 1008905283517022260) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 99135754527527676485877768) (lf 9298023791147809767454) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 101164599672846) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 3408255) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 1135024766928781398) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223437) (lf 9297969755648862617644) (lf 6510223437) (lf 6510223437)) (node (lf 7584211047) (lf 114362363281476) (lf 7584211047) (lf 7584211047))) (node (node (lf 47830433718291) (lf 864776894858919964) (lf 47830433718291) (lf 47830433718291)) (node (lf 3825639465) (lf 8264952076524132401176) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061571270) (lf 8855446060660679245876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986683961) (lf 130856380121176) (lf 7986683961) (lf 7986683961))) (node (node (lf 990895282651824268) (lf 963877533915988008) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1441187619047702584) (lf 7896017197248293535772) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14967038111) (lf 108860778528776) (lf 14967038111) (lf 14967038111)) (lf 3424537))) (node (node (node (lf 10134610055) (lf 3391835) (lf 10134610055) (lf 10134610055)) (node (lf 8560118005452542083208) (lf 963875879145463872) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906121) (lf 6641602578033813061672) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789404873) (lf 90169885884436) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11745222795) (lf 774708756306296856) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864357) (lf 7379400274593406222360) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728659) (lf 9298122878036193493036) (lf 1728659) (lf 1728659)) (node (lf 62129856946257) (lf 127557845188696) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118208171532435) (lf 1008913529384468508) (lf 118208171532435) (lf 118208171532435)) (node (lf 516157) (lf 1080947480969445400) (lf 516157) (lf 516157)) (node (lf 15101272279) (lf 9298239982621621616704) (lf 15101272279) (lf 15101272279)) (node (lf 16980549869) (lf 9003056044246666379320) (lf 16980549869) (lf 16980549869))) (node (node (lf 1368227) (lf 94568939356204) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 1008892084881031196) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 7674737322161552801800) (lf 1892581) (lf 1892581)) (lf 3309861)))) (node (node (node (node (lf 1597573) (lf 3309875) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 95668450983982) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430036103) (lf 6641602572536254922782) (lf 14430036103) (lf 14430036103)) (node (lf 7315693637) (lf 1146892) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261243017) (lf 3178861) (lf 110512261243017) (lf 110512261243017)) (node (lf 90673421238057828838834188) (lf 1080973869248479299) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827885064449117683724) (lf 900812289551695912) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792478765) (lf 101166076067876) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 945853788350218387) (lf 963877532842246168) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9002839869819446395028) (lf 7084306412609045069848) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098999269854691476) (lf 9298059828740921819182) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16443662515) (lf 114360350015526) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560988180) (lf 878307491057238046) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8389107765) (lf 6420223628153316507676) (lf 8389107765) (lf 8389107765)) (node (lf 1827027) (lf 9298240000213807661152) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 8707836089169320017990) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 2483134469) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 864790088998453300) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874309) (lf 7084360459103108497438) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 7674674273965792755724) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 11142112669538808283150) (lf 131954482479180) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040845455) (lf 7084333445201925619756) (lf 16040845455) (lf 16040845455)) (node (lf 132507057823917) (lf 1900648) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516339658901) (lf 774708756574732316) (lf 99516339658901) (lf 99516339658901)) (node (lf 16577257623) (lf 6641611576436974796824) (lf 16577257623) (lf 16577257623)) (node (lf 119311441748167) (lf 900818886621462580) (lf 119311441748167) (lf 119311441748167)) (node (lf 974963) (lf 127556503011396) (lf 974963) (lf 974963))) (node (node (lf 972878684850651272) (lf 1134993975838007326) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592287) (lf 9297933718055750565916) (lf 4362592287) (lf 4362592287)) (node (lf 16980353181) (lf 114358336749576) (lf 16980353181) (lf 16980353181)) (lf 3375377))) (node (node (node (lf 1543577607) (lf 3457357) (lf 1543577607) (lf 1543577607)) (node (lf 92919941079177) (lf 1080962877555081268) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 8855337962174994251806) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 127552879132686) (lf 15503777959) (lf 15503777959))) (node (node (lf 94568470126730) (lf 3539327) (lf 94568470126730) (lf 94568470126730)) (node (lf 7717953587) (lf 1135030262339436640) (lf 7717953587) (lf 7717953587)) (node (lf 7583965257) (lf 8265006130714777223212) (lf 7583965257) (lf 7583965257)) (node (lf 7449927727) (lf 134153572876356) (lf 7449927727) (lf 7449927727))) (node (node (lf 47830836371475) (lf 900805692213452828) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362543129) (lf 864774696439644184) (lf 4362543129) (lf 4362543129)) (node (lf 9076798002144061472918) (lf 7896107289032050409536) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7047159865) (lf 130857453863016) (lf 7047159865) (lf 7047159865))) (node (node (lf 1288081174635470870) (lf 1080956280485314600) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 175926223028280) (lf 7379562406379015110684) (lf 175926223028280) (lf 175926223028280)) (node (lf 12986944728738600517712) (lf 129751499767816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440925))) (node (node (node (lf 13355901063) (lf 3539291) (lf 13355901063) (lf 13355901063)) (node (lf 3154485291) (lf 1008913531800387648) (lf 3154485291) (lf 3154485291)) (node (lf 8560262138234951729288) (lf 6641611585233067819048) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789159081) (lf 134150351650836) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11745353871) (lf 783709902542848024) (lf 11745353871) (lf 11745353871)) (node (lf 93091568025198314593337380) (lf 8855139800492854706200) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449555) (lf 7379508373079091216430) (lf 16443449555) (lf 16443449555)) (node (lf 1657386792662171728) (lf 135254426697816) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14429708439) (lf 1134996726765027356) (lf 14429708439) (lf 14429708439)) (node (lf 417835) (lf 9298122867041077215256) (lf 417835) (lf 417835)) (node (lf 123709622509721) (lf 1135017065582264392) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986864223) (lf 7674737355146901635140) (lf 7986864223) (lf 7986864223))) (node (node (lf 29140078370853) (lf 963864884029186092) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681079912863791333380) (lf 8855401011470265925660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 9002902895471056437256) (lf 1876131) (lf 1876131)) (lf 3309863)))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 1597575) (lf 1597575)) (node (lf 56627600613383) (lf 963865983540813870) (lf 56627600613383) (lf 56627600613383)) (node (lf 1646665) (lf 7895981169550786134046) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 114358605185036) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454317793297612932) (lf 3375473) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739125901) (lf 1135017070347386952) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027415751) (lf 9298059825442386935848) (lf 14027415751) (lf 14027415751)) (node (lf 68727060930637) (lf 118758262374436) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 29139004497941) (lf 1080953530968047640) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416606359) (lf 8264898033328603856920) (lf 12416606359) (lf 12416606359)) (node (lf 1761367) (lf 1135002771931103278) (lf 1761367) (lf 1761367)) (node (lf 7852679221) (lf 7674674288259443916838) (lf 7852679221) (lf 7852679221))) (node (node (lf 101715094462613) (lf 86866519416862) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953559221) (lf 7895963154052764991516) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 8559919828922833928200) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 8707836094666878156880) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 900827139937992756) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 8264952079822667284510) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 9002893890470824935436) (lf 7986798663) (lf 7986798663))) (node (node (lf 1946263557) (lf 3391869) (lf 1946263557) (lf 1946263557)) (node (lf 11142328850567594819598) (lf 1008923970718318627) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978771065159822) (lf 8264925065921484406828) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9298240007368016167084) (lf 2015350) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12147957909) (lf 783712101566103580) (lf 12147957909) (lf 12147957909)) (node (lf 1107986675349635222) (lf 7895990173451506008088) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610110881943) (lf 9298059832039456702516) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577880279) (lf 134153707094086) (lf 16577880279) (lf 16577880279))) (node (node (lf 1279072875734867988) (lf 810740302842593320) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 516127) (lf 783712102170083356) (lf 516127) (lf 516127)) (node (lf 6510338079) (lf 134149546344456) (lf 6510338079) (lf 6510338079)) (lf 3522833))) (node (node (node (lf 2617368583) (lf 3277139) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402121) (lf 1135014320561684532) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 1080950779504328734) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584161893) (lf 82473304375316) (lf 7584161893) (lf 7584161893))) (node (node (lf 2080497675) (lf 734172511369134104) (lf 2080497675) (lf 2080497675)) (node (lf 16308936883) (lf 1135039055815114819) (lf 16308936883) (lf 16308936883)) (node (lf 16175079633) (lf 8855337969871575646252) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 129755660517446) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268893331) (lf 85767007789084) (lf 10268893331) (lf 10268893331)) (node (lf 12416622745) (lf 9298023787849274884120) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348761) (lf 963875879145537600) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693418338057388088) (lf 7969930289725995352120) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 122058542669974) (lf 878297596391964716) (lf 122058542669974) (lf 122058542669974)) (node (lf 106115624304824) (lf 8855301932278463594524) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585320401323098192) (lf 8560117987306438590472) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3359007))) (node (node (node (lf 22541666164743) (lf 3440993) (lf 22541666164743) (lf 22541666164743)) (node (lf 11611234443) (lf 1135012670153392192) (lf 11611234443) (lf 11611234443)) (node (lf 12175328511995280900106) (lf 8264925063722461151272) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1080992019110232232) (lf 101165136543766) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5435940873) (lf 878300893584719896) (lf 5435940873) (lf 5435940873)) (node (lf 101716973740181) (lf 6420178589958019465240) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443400341) (lf 8855247898978539700270) (lf 16443400341) (lf 16443400341)) (node (lf 16175194349) (lf 135255500439656) (lf 16175194349) (lf 16175194349))) (node (node (lf 13745439023113) (lf 878294296917508126) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548459) (lf 6198817663272125448220) (lf 1548459) (lf 1548459)) (node (lf 14564270233) (lf 8855446071655795523656) (lf 14564270233) (lf 14564270233)) (node (lf 210014103650366) (lf 9002902928456405270596) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 55528894341157) (lf 1008913530458210348) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490495621) (lf 9298239962830412316700) (lf 13490495621) (lf 13490495621)) (node (lf 1892515) (lf 9076734907762302648328) (lf 1892515) (lf 1892515)) (lf 3244331)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 1008913530592428078) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 40136939708425) (lf 6641611579735509680158) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 130851279847436) (lf 15638241445) (lf 15638241445))) (node (node (lf 5033287691) (lf 3482023) (lf 5033287691) (lf 5033287691)) (node (lf 1062952877763674276) (lf 117660831105100) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040730823) (lf 1134999473396219944) (lf 16040730823) (lf 16040730823)) (node (lf 68726792429613) (lf 114360350015526) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10182836931262867980292) (lf 1134996726496591896) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16577454265) (lf 6641602569237720039448) (lf 16577454265) (lf 16577454265)) (node (lf 65426781003799) (lf 8855446057362144362542) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980549875) (lf 114361557975096) (lf 16980549875) (lf 16980549875))) (node (node (lf 101715094446217) (lf 963857187447791646) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 6420241642551826022428) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 6124994647185017716744) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 9003056061838852423768) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 3424585) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 963869282075574307) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745161) (lf 864777994974527518) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 9002947933666353479692) (lf 16577798375) (lf 16577798375))) (node (node (lf 5167751181) (lf 3506557) (lf 5167751181) (lf 5167751181)) (node (lf 855780147877691534) (lf 1080981565829988419) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750395977) (lf 810742496027377708) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135039063399366828) (lf 118759604551736) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 12147925125) (lf 810733699330375708) (lf 12147925125) (lf 12147925125)) (node (lf 35737953542185) (lf 7084360455804573614104) (lf 35737953542185) (lf 35737953542185)) (node (lf 118211661586583) (lf 1135006070465986612) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913369) (lf 129756331606096) (lf 7986913369) (lf 7986913369))) (node (node (lf 103364630315148) (lf 92369916100648) (lf 103364630315148) (lf 103364630315148)) (node (lf 1564847) (lf 9297942725255005323292) (lf 1564847) (lf 1564847)) (node (lf 15101321431) (lf 7305658325498614562824) (lf 15101321431) (lf 15101321431)) (lf 3277079))) (node (node (node (lf 9597689991) (lf 3424599) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160329) (lf 105564055633984) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595131529) (lf 9298122870339612098590) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161833) (lf 108861583835156) (lf 7584161833) (lf 7584161833))) (node (node (lf 25840603750411) (lf 711652308504789016) (lf 25840603750411) (lf 25840603750411)) (node (lf 31339638579237) (lf 6346382606463792283672) (lf 31339638579237) (lf 31339638579237)) (node (lf 7718232147) (lf 1080958476085723180) (lf 7718232147) (lf 7718232147)) (node (lf 16040911023) (lf 127557308317776) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268893319) (lf 963856087936163868) (lf 10268893319) (lf 10268893319)) (node (lf 106115288703145) (lf 8855337958876459368472) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510288969) (lf 8265105220901695832128) (lf 6510288969) (lf 6510288969)) (node (lf 1711436585663037500) (lf 8560262128882793775160) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 319523) (lf 864785690951942188) (lf 319523) (lf 319523)) (node (lf 614467) (lf 8265042150715703230492) (lf 614467) (lf 614467)) (node (lf 15101305041) (lf 8560172030501967134728) (lf 15101305041) (lf 15101305041)) (lf 3490079))) (node (node (node (lf 4899151881) (lf 3539297) (lf 4899151881) (lf 4899151881)) (node (lf 15771984011) (lf 109956263641155) (lf 15771984011) (lf 15771984011)) (node (lf 59928820162635) (lf 810740297004122152) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040960235) (lf 118757322850326) (lf 16040960235) (lf 16040960235))) (node (node (lf 149538950201356) (lf 900803493190197272) (lf 149538950201356) (lf 149538950201356)) (node (lf 103916265447573) (lf 711652309108768792) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564237461) (lf 7896071250339426730030) (lf 14564237461) (lf 14564237461)) (node (lf 132507057856721) (lf 91270471270436) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 48929945346057) (lf 783715955963707422) (lf 48929945346057) (lf 48929945346057)) (node (lf 104466222563498) (lf 7084261378811794538524) (lf 104466222563498) (lf 104466222563498)) (node (lf 761939) (lf 1080981565829988428) (lf 761939) (lf 761939)) (node (lf 16980385985) (lf 9076734940747651481668) (lf 16980385985) (lf 16980385985))) (node (node (lf 99517413531813) (lf 1135001672419213347) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736542807803314182) (lf 7084306415907579953182) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990851) (lf 8707908112678497615880) (lf 1990851) (lf 1990851)) (lf 3440941))))) (node (node (node (node (node (lf 1138821) (lf 3457327) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 878300895061114926) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512007) (lf 8855193846986918133790) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 7969660049559096819724) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261111943) (lf 3342691) (lf 110512261111943) (lf 110512261111943)) (node (lf 11068532865973856059428) (lf 1008916274136809539) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928551661581) (lf 864783492532666408) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930667) (lf 118757322850326) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3422740499) (lf 107212584878104) (lf 3422740499) (lf 3422740499)) (node (lf 6936804533563976614036) (lf 6346436649659320827928) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443285653) (lf 7896107279136445759534) (lf 16443285653) (lf 16443285653)) (node (lf 7852679251) (lf 8560118002699601379364) (lf 7852679251) (lf 7852679251))) (node (node (lf 48932092846089) (lf 878300893987373086) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389140541) (lf 8855148809891132719132) (lf 8389140541) (lf 8389140541)) (node (lf 1827037) (lf 8855446079352376918102) (lf 1827037) (lf 1827037)) (node (lf 138554573062336) (lf 8560226107782356140102) (lf 138554573062336) (lf 138554573062336)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 2483101701) (lf 2483101701)) (node (lf 15503532199) (lf 1135002771931029550) (lf 15503532199) (lf 15503532199)) (node (lf 48933166964745) (lf 8264925058224903012382) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 118756651761676) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 3408249) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 131948912148515) (lf 1433647) (lf 1433647)) (node (lf 16040681615) (lf 9298167911833444024360) (lf 16040681615) (lf 16040681615)) (node (lf 132507057873069) (lf 1622086) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10537312403) (lf 878288799225069596) (lf 10537312403) (lf 10537312403)) (node (lf 16577355943) (lf 8264916047727113371672) (lf 16577355943) (lf 16577355943)) (node (lf 103367511405016791359471638) (lf 8265006135112823734324) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16443547829) (lf 108864805060676) (lf 16443547829) (lf 16443547829))) (node (node (lf 972861642219094152) (lf 1080950779504255006) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16980091037) (lf 7895981168451274506268) (lf 16980091037) (lf 16980091037)) (node (lf 15101304989) (lf 101164197019656) (lf 15101304989) (lf 15101304989)) (lf 3211529))) (node (node (node (lf 13221666949) (lf 3244363) (lf 13221666949) (lf 13221666949)) (node (lf 10920940896786378440740) (lf 1008905279020490804) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 99135754527527676485861384) (lf 900806791993557022) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 107761669537806) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907278172292) (lf 3441023) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8781505959233624260750) (lf 1080987066810892384) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965261) (lf 7379562415175108132908) (lf 7583965261) (lf 7583965261)) (node (lf 62129856897071) (lf 118760409858116) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 17044108140551) (lf 878307490923020316) (lf 17044108140551) (lf 17044108140551)) (node (lf 3825639449) (lf 8855247886883911794712) (lf 3825639449) (lf 3825639449)) (node (lf 8191327264458147414166) (lf 9298167918430513791028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852597337) (lf 134154915053656) (lf 7852597337) (lf 7852597337))) (node (node (lf 1302559) (lf 1008898686447255592) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 8264952078723155656732) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826975) (lf 114358336749576) (lf 1826975) (lf 1826975)) (lf 3490073))) (node (node (node (lf 11208351879) (lf 3440987) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468488) (lf 963877535526600768) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8560262142083443769540) (lf 7379472340983537303592) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404841) (lf 107762072190996) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 96217938911367) (lf 878296495538143256) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864341) (lf 702645109854011416) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 8855446056262632734764) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 129756868477016) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14429642899) (lf 1080953531236483100) (lf 14429642899) (lf 14429642899)) (node (lf 499755) (lf 1134990677303197720) (lf 499755) (lf 499755)) (node (lf 14564384969) (lf 963880277192048712) (lf 14564384969) (lf 14564384969)) (node (lf 16980484317) (lf 9076843020541638803512) (lf 16980484317) (lf 16980484317))) (node (node (lf 1400995) (lf 107213927055404) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 1080949679992700956) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 7969885227341442498568) (lf 1925349) (lf 1925349)) (lf 3326245)))) (node (node (node (node (lf 1138823) (lf 3326259) (lf 1138823) (lf 1138823)) (node (lf 8412526037914533249156) (lf 107214061273134) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503777927) (lf 7084324430306089467934) (lf 15503777927) (lf 15503777927)) (node (lf 7315693605) (lf 101164465455116) (lf 7315693605) (lf 7315693605))) (node (node (lf 756688309476966532) (lf 3211631) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11068532865973856010252) (lf 1080973874818842696) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114947084) (lf 7896107275837910876200) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930661) (lf 107763145932836) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1220629) (lf 1008889885857701912) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 7379454317788934766616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098997070428668052) (lf 963865983540887598) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16577880275) (lf 118758396592166) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330573028832560988168) (lf 900806791725080606) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4094009373) (lf 6641584557038233780252) (lf 4094009373) (lf 4094009373)) (node (lf 1827019) (lf 76974940848136) (lf 1827019) (lf 1827019)) (node (lf 3195139) (lf 9076770970644182138950) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 878307492533633076) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 7379508364282998194206) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 7305793435686459179020) (lf 7047274535) (lf 7047274535))) (node (node (lf 1946263563) (lf 3187075) (lf 1946263563) (lf 1946263563)) (node (lf 11142328850567594852390) (lf 138549404860492) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1071978771065159878) (lf 7379481350381815316524) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 139104396091565) (lf 1933420) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10537345173) (lf 878296495806578716) (lf 10537345173) (lf 10537345173)) (node (lf 855785096216887446) (lf 7084333434206809341976) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 119311441748119) (lf 7896107282434980642868) (lf 119311441748119) (lf 119311441748119)) (node (lf 974951) (lf 114362497499206) (lf 974951) (lf 974951))) (node (node (lf 1286173) (lf 1135014319085289502) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 6641611578635998052380) (lf 532543) (lf 532543)) (node (lf 1826911) (lf 118756383326216) (lf 1826911) (lf 1826911)) (lf 3408145))) (node (node (node (lf 2617319431) (lf 3490125) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402149) (lf 1080971125033140276) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035271) (lf 9298059819944828796958) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 101164599672846) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774704907278172292) (lf 95668450910254) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11289920812058490978322) (lf 1135030259721961539) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 7584096337) (lf 9298023798844391161900) (lf 7584096337) (lf 7584096337)) (node (lf 13503521126143666995246) (lf 114362497499206) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47830836371463) (lf 900827138327379996) (lf 47830836371463) (lf 47830836371463)) (node (lf 3825541145) (lf 7896071238244798824472) (lf 3825541145) (lf 3825541145)) (node (lf 9076798001593970114710) (lf 8265042170506912530496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693418338862825560) (lf 130857722298476) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1288081174635470862) (lf 1134999476013858856) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 175926223011896) (lf 864776895462899740) (lf 175926223011896) (lf 175926223011896)) (node (lf 1585320401457348696) (lf 134149546344456) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473693))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 7181017131) (lf 1080969474624847936) (lf 7181017131) (lf 7181017131)) (node (lf 8560262142083443769480) (lf 7379481348182792060968) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080992019110461640) (lf 8781478922788425629716) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 783713206178758790) (lf 878297595049787416) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 9297861658262689251352) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564352149) (lf 810743595539005486) (lf 14564352149) (lf 14564352149)) (node (lf 1657386792662138960) (lf 129757942218856) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14429642887) (lf 1134992876326379548) (lf 14429642887) (lf 14429642887)) (node (lf 1414164371881738282) (lf 8855446045267516456984) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 119311441666201) (lf 8265105225299742343240) (lf 119311441666201) (lf 119311441666201)) (node (lf 210014640652382) (lf 7969885260326791331908) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 24741763391493) (lf 963877534184423468) (lf 24741763391493) (lf 24741763391493)) (node (lf 11953940559313576148996) (lf 9298122869240100470812) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925351) (lf 7969930263337716285448) (lf 1925351) (lf 1925351)) (lf 3326247)))) (node (node (node (node (lf 1204363) (lf 3359035) (lf 1204363) (lf 1204363)) (node (lf 10847144907794660253730) (lf 963877534318641198) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 44535120453701) (lf 8264916051025648255006) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906709733) (lf 118756651761676) (lf 15906709733) (lf 15906709733))) (node (node (lf 900812294652502150) (lf 3408241) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130304812884133) (lf 117653516156963) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040730827) (lf 963862685006004264) (lf 16040730827) (lf 16040730827)) (node (lf 68727060930605) (lf 127554355527716) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 29138736029701) (lf 1080947480969371672) (lf 29138736029701) (lf 29138736029701)) (node (lf 16577405107) (lf 8855193843688383250456) (lf 16577405107) (lf 16577405107)) (node (lf 65426915254343) (lf 8265105211006091182126) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389566517) (lf 7674728331454972461094) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715094462601) (lf 107212987531294) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559213) (lf 8264898035527627112476) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 78074452492296) (lf 6510321741) (lf 6510321741)) (node (lf 3326211) (lf 9076770976141740277840) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 98966985867316) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333810761) (lf 8855247890182446678046) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798631) (lf 7969885229540465754124) (lf 7986798631) (lf 7986798631))) (node (node (lf 5167489029) (lf 3416479) (lf 5167489029) (lf 5167489029)) (node (lf 96218744414351) (lf 1008923970718318659) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978771065127054) (lf 9297942734051098345516) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1080994218402152620) (lf 107764488110136) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 99516339626117) (lf 878297595318222876) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107989974287171734) (lf 8264925054926368129048) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 119311441649815) (lf 963869282075770932) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 135253218738246) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279072875734867980) (lf 878300894658461736) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1581247) (lf 7895990175650529263644) (lf 1581247) (lf 1581247)) (node (lf 778327) (lf 90169080578056) (lf 778327) (lf 778327)) (lf 3277077))) (node (node (node (lf 2617434119) (lf 3342675) (lf 2617434119) (lf 2617434119)) (node (lf 101716168319113) (lf 900825489529700416) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311039013061) (lf 1134993975838081054) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047258185) (lf 1212436) (lf 7047258185) (lf 7047258185))) (node (node (lf 2080497671) (lf 702645109250031640) (lf 2080497671) (lf 2080497671)) (node (lf 1466515) (lf 1135039060579942512) (lf 1466515) (lf 1466515)) (node (lf 132506252353737) (lf 9298059827641410191404) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192058031) (lf 134153707094086) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87421443301511) (lf 107212853313564) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526441) (lf 900803493458673688) (lf 12953526441) (lf 12953526441)) (node (lf 5973401673) (lf 1008911876090331200) (lf 5973401673) (lf 5973401673)) (node (lf 1693417238545760312) (lf 8560226100085774745656) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 122058542669966) (lf 810742501865848876) (lf 122058542669966) (lf 122058542669966)) (node (lf 1597507) (lf 9298023790048298139676) (lf 1597507) (lf 1597507)) (node (lf 15101321433) (lf 7305793433487435923464) (lf 15101321433) (lf 15101321433)) (lf 3408159))) (node (node (node (lf 1677795333) (lf 3473761) (lf 1677795333) (lf 1677795333)) (node (lf 15772000427) (lf 1135012667535679552) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 9297942731852075089960) (lf 1925323) (lf 1925323)) (node (lf 1080992018976014504) (lf 107762206408726) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 5435924489) (lf 864774695634100248) (lf 5435924489) (lf 5435924489)) (node (lf 99517816152213) (lf 6641539518842936737816) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443482329) (lf 9297969756748374245422) (lf 16443482329) (lf 16443482329)) (node (lf 16175194345) (lf 130857722298476) (lf 16175194345) (lf 16175194345))) (node (node (lf 31337759301653) (lf 774708756708950046) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564851) (lf 6346391615862070296604) (lf 1564851) (lf 1564851)) (node (lf 123709622395033) (lf 9298167929425630068808) (lf 123709622395033) (lf 123709622395033)) (node (lf 1720439936224313406) (lf 7969930296323065118788) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 88255274414894044227608610) (lf 1080958479508570156) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1026930679425286276) (lf 6346436652957855711262) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990891) (lf 8560262102494514708488) (lf 1990891) (lf 1990891)) (lf 3309867)))) (node (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 1080959579020197934) (lf 11745435815) (lf 11745435815)) (node (lf 48933703852103) (lf 7084333437505344225310) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443613413) (lf 134149814779916) (lf 16443613413) (lf 16443613413))) (node (node (lf 9814001136676590682123) (lf 3506545) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 1062944631225090188) (lf 123151745384483) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027382927) (lf 8265105207707556298792) (lf 14027382927) (lf 14027382927)) (node (lf 59930162339885) (lf 118758396592166) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 86321931657363) (lf 1134990677303123992) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416508055) (lf 7084324427007554584600) (lf 12416508055) (lf 12416508055)) (node (lf 65426780905495) (lf 9298167915131978907694) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 118759604551736) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 119307280490633) (lf 963877533244899358) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058205) (lf 6641602571436743295004) (lf 12685058205) (lf 12685058205)) (node (lf 6241755165) (lf 7305586267904576503816) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 9076843038133824847960) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 3457353) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999397) (lf 963869287243235380) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485877828) (lf 7896071241543333707806) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 8560262104693537964044) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143932933) (lf 3539325) (lf 42333143932933) (lf 42333143932933)) (node (lf 1071961176664260774) (lf 1135024762163740707) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843418185) (lf 7896017206044386557996) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 127555697705016) (lf 1957999) (lf 1957999))) (node (node (lf 6641530511650192507012) (lf 878300893853155356) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542169) (lf 7379508360984463310872) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804116164759) (lf 8265105214304626065460) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913337) (lf 130855843250256) (lf 7986913337) (lf 7986913337))) (node (node (lf 120956816359564) (lf 107213658619944) (lf 120956816359564) (lf 120956816359564)) (node (lf 1564831) (lf 7084360458003596869660) (lf 1564831) (lf 1564831)) (node (lf 1843423) (lf 7674593206973476683784) (lf 1843423) (lf 1843423)) (lf 3293463))) (node (node (node (lf 10134560903) (lf 3490135) (lf 10134560903) (lf 10134560903)) (node (lf 828755251310133384) (lf 105558217089088) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668971721) (lf 8855446048566051340318) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129453998121) (lf 114359142055956) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 25840603750407) (lf 878288798956634136) (lf 25840603750407) (lf 25840603750407)) (node (lf 29140480991253) (lf 6420169582758764707864) (lf 29140480991253) (lf 29140480991253)) (node (lf 12470512451469747699730) (lf 1135001672419475500) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1080995317913796782) (lf 129756331606096) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118207768879239) (lf 963877533110681628) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703129) (lf 9298059816646293913624) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287234073) (lf 8855401031261475225664) (lf 53332287234073) (lf 53332287234073)) (node (lf 1711436585662906428) (lf 8707836081472738623544) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 352291) (lf 878307491996762156) (lf 352291) (lf 352291)) (node (lf 680003) (lf 8855337961075482624028) (lf 680003) (lf 680003)) (node (lf 15101272273) (lf 8707745983091911983112) (lf 15101272273) (lf 15101272273)) (lf 3522847))) (node (node (node (lf 4899282953) (lf 3195235) (lf 4899282953) (lf 4899282953)) (node (lf 8633859947400709554314) (lf 109964249628744) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551710733) (lf 7896017203845363302440) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 127553416003606) (lf 15906726091) (lf 15906726091))) (node (node (lf 149538950201352) (lf 900827138058944536) (lf 149538950201352) (lf 149538950201352)) (node (lf 134702859493557) (lf 7895918115857467949080) (lf 134702859493557) (lf 134702859493557)) (node (lf 16443449493) (lf 8265006131814288850990) (lf 16443449493) (lf 16443449493)) (node (lf 16175177937) (lf 101166076067876) (lf 16175177937) (lf 16175177937))) (node (node (lf 48932092846103) (lf 783713201077731358) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548349) (lf 7379409283991684235292) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 1135024762163740748) (lf 761931) (lf 761931)) (node (lf 16175079617) (lf 8560262135479863541828) (lf 16175079617) (lf 16175079617))) (node (node (lf 95119098552453) (lf 1135001675037114412) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821732469624815622) (lf 7379454321087469649950) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 9076842994153359736840) (lf 1990819) (lf 1990819)) (lf 3457325))))) (node (node (node (node (node (lf 1204357) (lf 3506479) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 864786796906020910) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118210990497927) (lf 9297915704756752678942) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 90169349013516) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001325701) (lf 3178857) (lf 92919001325701) (lf 92919001325701)) (node (lf 11068532857727317475340) (lf 1008916280780783688) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947140) (lf 7896071247040891846696) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129722712141) (lf 91270471270436) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10134659219) (lf 963853888912646168) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 6420223625954293252120) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269854691524) (lf 8265042160611307880494) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7986896979) (lf 101166210285606) (lf 7986896979) (lf 7986896979))) (node (node (lf 10330428896601853558792) (lf 864780749256523806) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094074925) (lf 9297870667660967264284) (lf 4094074925) (lf 4094074925)) (node (lf 1810643) (lf 9298167937122211463254) (lf 1810643) (lf 1810643)) (node (lf 16107962560) (lf 9002947965552190685254) (lf 16107962560) (lf 16107962560)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 4630585349) (lf 4630585349)) (node (lf 11745419399) (lf 1135014320159031342) (lf 11745419399) (lf 11745419399)) (node (lf 57729259986953) (lf 8855220868584682405918) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 129751768203276) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 3424633) (lf 13624270987) (lf 13624270987)) (node (lf 61026049810447) (lf 131952334995532) (lf 61026049810447) (lf 61026049810447)) (node (lf 14966907023) (lf 9298239969427482083368) (lf 14966907023) (lf 14966907023)) (node (lf 139104127639725) (lf 1704016) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12147925139) (lf 756694358065217564) (lf 12147925139) (lf 12147925139)) (node (lf 16577355927) (lf 8855211858086892765208) (lf 16577355927) (lf 16577355927)) (node (lf 103367511432038939215052822) (lf 8855301945472603127860) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135041812513980596) (lf 114362363281476) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 972878684850667668) (lf 1080971123556745246) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564735) (lf 8264916049926136627228) (lf 1564735) (lf 1564735)) (node (lf 2072797) (lf 107761266884616) (lf 2072797) (lf 2072797)) (lf 3293449))) (node (node (node (lf 13221798021) (lf 3375437) (lf 13221798021) (lf 13221798021)) (node (lf 10920940896786378440712) (lf 1008913530995081268) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 114912455614661) (lf 7896107270340352737310) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 114358739402766) (lf 16577781959) (lf 16577781959))) (node (node (lf 85771370446980) (lf 3473791) (lf 85771370446980) (lf 85771370446980)) (node (lf 1466419) (lf 1080987068958376032) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 864785691555921964) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584210991) (lf 127556503011396) (lf 7584210991) (lf 7584210991))) (node (node (lf 47830836387863) (lf 900805692213190684) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953443865) (lf 9297969744653746339864) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798002144061571222) (lf 9298239976024551850036) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852597305) (lf 135254426697816) (lf 7852597305) (lf 7852597305))) (node (node (lf 1288063580368977934) (lf 1008898681950724136) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1441187619047702584) (lf 8855247889082935050268) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1843297) (lf 118756383326216) (lf 1843297) (lf 1843297)) (lf 3375389))) (node (node (node (lf 13355835527) (lf 3473755) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279962452104) (lf 1008911876090232867) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7969930299079227113608) (lf 7895981175048344272936) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388457) (lf 118757188632596) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671480967) (lf 783709901133471768) (lf 10671480967) (lf 10671480967)) (node (lf 64324987297813) (lf 7895909108658213191704) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 9298167914032467279916) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695761) (lf 130856380121176) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671546503) (lf 1080949679992627228) (lf 10671546503) (lf 10671546503)) (node (lf 516147) (lf 8265105198911463276568) (lf 516147) (lf 516147)) (node (lf 14564384921) (lf 1008916274136842312) (lf 14564384921) (lf 14564384921)) (node (lf 16980484285) (lf 9003074058645175894072) (lf 16980484285) (lf 16980484285))) (node (node (lf 1466531) (lf 963864884028997667) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 1134992876326453276) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 8560181037701221892104) (lf 1990885) (lf 1990885)) (lf 3162407)))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 963865983540641827) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044231) (lf 7379472335485979164702) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564549) (lf 107761535320076) (lf 7852564549) (lf 7852564549))) (node (node (lf 900803497552822404) (lf 3244399) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 95119232770189) (lf 1135017068199903304) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 8265042157312772997160) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722662989) (lf 108862657576996) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 15944596496403) (lf 1008913529116033048) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424645268) (lf 756688305382555672) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098999269451923604) (lf 1008901980485681198) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1108019665060905138) (lf 127554489745446) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10330573028832560971784) (lf 900827138461597726) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8389107757) (lf 7379454319987958022172) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 76974940848136) (lf 1728715) (lf 1728715)) (node (lf 3219847) (lf 8707908146763358076998) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174565) (lf 900818886352863267) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745221) (lf 810734799445983262) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 7969876222341210996748) (lf 7986864231) (lf 7986864231))) (node (node (lf 5167489035) (lf 3219847) (lf 5167489035) (lf 5167489035)) (node (lf 11142328842320922066958) (lf 138546787221571) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 999913480043151502) (lf 783720898263105580) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 139104127590573) (lf 1949806) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516071190661) (lf 783712100156727324) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989974287270054) (lf 7379481339386699038744) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 122610110881991) (lf 8265042163909842763828) (lf 122610110881991) (lf 122610110881991)) (node (lf 974935) (lf 118760544075846) (lf 974935) (lf 974935))) (node (node (lf 1279055281468375052) (lf 774711505823563816) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4228243487) (lf 7084333436405832597532) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 127552476479496) (lf 6510338135) (lf 6510338135)) (lf 3457297))) (node (node (node (lf 4764803079) (lf 3539277) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335497) (lf 1135006073083625524) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614601) (lf 963857187447865374) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 118756785979406) (lf 1908841) (lf 1908841))) (node (node (lf 94568470126724) (lf 109964249595939) (lf 94568470126724) (lf 94568470126724)) (node (lf 1482931) (lf 1135030264486920288) (lf 1482931) (lf 1482931)) (node (lf 15101206729) (lf 900814488574951468) (lf 15101206729) (lf 15101206729)) (node (lf 16175194347) (lf 118760544075846) (lf 16175194347) (lf 16175194347))) (node (node (lf 10256777027746147745798) (lf 85767007526940) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12953526453) (lf 8265006119719660945432) (lf 12953526453) (lf 12953526453)) (node (lf 1777753) (lf 8855337980866691924032) (lf 1777753) (lf 1777753)) (node (lf 1693418338862825528) (lf 7674728341350577111096) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 104464276177038) (lf 1135014319756378152) (lf 104464276177038) (lf 104464276177038)) (node (lf 12953575609) (lf 7896071240443822080028) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457348688) (lf 135249057988616) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490077))) (node (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 1080969471201927232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443753096) (lf 783718699239850024) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080992019110461608) (lf 9002893894868871446548) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1006739465) (lf 810737553325326360) (lf 1006739465) (lf 1006739465)) (node (lf 93091568025198314593222676) (lf 6198817661073102192664) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16443400389) (lf 7896017207143898185774) (lf 16443400389) (lf 16443400389)) (node (lf 1657386792527921232) (lf 130857453863016) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 7895918115861830975622) (lf 1135014318951071772) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564861) (lf 9298167903037351002136) (lf 1564861) (lf 1564861)) (node (lf 15101272265) (lf 8855401035659521736776) (lf 15101272265) (lf 15101272265)) (node (lf 210014640652350) (lf 8560181070686570725444) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 55528894308389) (lf 1008900885470511148) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940561512599404548) (lf 8855446047466539712540) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990887) (lf 8560226073697495678984) (lf 1990887) (lf 1990887)) (lf 3424553)))) (node (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1008901980485435427) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964805) (lf 8855211861385427648542) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443580645) (lf 127552744914956) (lf 16443580645) (lf 16443580645))) (node (node (lf 900812294652502148) (lf 3441009) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130303739076749) (lf 117658683621452) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027415695) (lf 1008898681950797864) (lf 14027415695) (lf 14027415695)) (node (lf 62129722466349) (lf 1359910) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 29139004465157) (lf 1080971123154092056) (lf 29139004465157) (lf 29139004465157)) (node (lf 12819308711) (lf 9297915701458217795608) (lf 12819308711) (lf 12819308711)) (node (lf 48934106488855) (lf 8855401021365870575662) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 7674737338654227218470) (lf 7852564533) (lf 7852564533))) (node (node (lf 119307280507017) (lf 963857187447529502) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559197) (lf 8855193845887406506012) (lf 12953559197) (lf 12953559197)) (node (lf 8389402717) (lf 81372987424776) (lf 8389402717) (lf 8389402717)) (node (lf 3350935) (lf 9076843033735778336848) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999399) (lf 98961147322420) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933703852041) (lf 9297969747952281223198) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 8560181039900245147660) (lf 6912794663) (lf 6912794663))) (node (node (lf 3020136461) (lf 3441021) (lf 3020136461) (lf 3020136461)) (node (lf 131403384971407) (lf 1008923977362178134) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770662473870) (lf 7084360466799689891884) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1135039063399415980) (lf 108863999754296) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10537312389) (lf 810733698323603484) (lf 10537312389) (lf 10537312389)) (node (lf 1107989973884518550) (lf 8855220865286147522584) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 135804250415255) (lf 1008905279020564532) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805928259798) (lf 118761215164496) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10478164998020038557708) (lf 864783498371137576) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12953575599) (lf 8264925057125391384604) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 91268592222216) (lf 6376054815) (lf 6376054815)) (lf 3162391))) (node (node (node (lf 4764917767) (lf 3359063) (lf 4764917767) (lf 4764917767)) (node (lf 128105521160357) (lf 900825483422752832) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035269) (lf 8265105202209998159902) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258153) (lf 101165002326036) (lf 7047258153) (lf 7047258153))) (node (node (lf 3154239495) (lf 878287699444989976) (lf 3154239495) (lf 3154239495)) (node (lf 1990835) (lf 5829873772398985314328) (lf 1990835) (lf 1990835)) (node (lf 131956429430984) (lf 963864884029259820) (lf 131956429430984) (lf 131956429430984)) (node (lf 16175194287) (lf 135253218738246) (lf 16175194287) (lf 16175194287))) (node (node (lf 10671562903) (lf 963856087935901724) (lf 10671562903) (lf 10671562903)) (node (lf 12953526425) (lf 7896107267041817853976) (lf 12953526425) (lf 12953526425)) (node (lf 48934106505241) (lf 1080969471202000960) (lf 48934106505241) (lf 48934106505241)) (node (lf 2072701) (lf 8781587028970692018232) (lf 2072701) (lf 2072701))) (node (node (lf 999903581552427150) (lf 878300894926897196) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 565315) (lf 900805692481929244) (lf 565315) (lf 565315)) (node (lf 15101321425) (lf 7674728314962298044424) (lf 15101321425) (lf 15101321425)) (lf 3440927))) (node (node (node (lf 2751537157) (lf 3490145) (lf 2751537157) (lf 2751537157)) (node (lf 11745452171) (lf 1135014321366990912) (lf 11745452171) (lf 11745452171)) (node (lf 1663115) (lf 7084360464600666636328) (lf 1663115) (lf 1663115)) (node (lf 7449976939) (lf 108861718052886) (lf 7449976939) (lf 7449976939))) (node (node (lf 149534520999944) (lf 864774695835664408) (lf 149534520999944) (lf 149534520999944)) (node (lf 134702322573477) (lf 7084261376612771282968) (lf 134702322573477) (lf 134702322573477)) (node (lf 14832836757) (lf 7379562416274619760686) (lf 14832836757) (lf 14832836757)) (node (lf 16175194321) (lf 134156257230956) (lf 16175194321) (lf 16175194321))) (node (node (lf 48929945346069) (lf 774706001822973982) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564843) (lf 6420178592157042720796) (lf 1564843) (lf 1564843)) (node (lf 1008925627905540248) (lf 9298239987019668127816) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16980517089) (lf 8560226106682844512324) (lf 16980517089) (lf 16980517089))) (node (node (lf 88255274378863047984037892) (lf 1080958476085649452) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 6420223629252828135454) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 8707836055084459556872) (lf 1925315) (lf 1925315)) (lf 3375405)))) (node (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218610196615) (lf 1080959575597277230) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874311) (lf 7379481342685233922078) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 90169349013516) (lf 15906676933) (lf 15906676933))) (node (node (lf 9597722763) (lf 3539313) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763674252) (lf 123156241842252) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040730767) (lf 8855401018067335692328) (lf 16040730767) (lf 16040730767)) (node (lf 68726792233005) (lf 134151559610406) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516071190675) (lf 1135014318682636312) (lf 99516071190675) (lf 99516071190675)) (node (lf 16577405095) (lf 7379472332187444281368) (lf 16577405095) (lf 16577405095)) (node (lf 103367511432038939215151174) (lf 7379562419573154644020) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549861) (lf 127555697705016) (lf 16980549861) (lf 16980549861))) (node (node (lf 119309428007061) (lf 1008893184392585246) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980091061) (lf 7084324429206577840156) (lf 16980091061) (lf 16980091061)) (node (lf 8389369885) (lf 90169080578056) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 9003074076237361938520) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3490121) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 963869282075697204) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135164195684672269221896) (lf 8265006123018195828766) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 90169483231246) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 3359103) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071952929991475342) (lf 1135024764781297750) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5436448841) (lf 8264952087519248678956) (lf 5436448841) (lf 5436448841)) (node (lf 7584211051) (lf 134152767569976) (lf 7584211051) (lf 7584211051))) (node (node (lf 1237015) (lf 864776894657355804) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 810731500911099928) (lf 4362543157) (lf 4362543157)) (node (lf 135804653068487) (lf 8855401024664405458996) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986815065) (lf 127557845188696) (lf 7986815065) (lf 7986815065))) (node (node (lf 120958896808084) (lf 963862690173468712) (lf 120958896808084) (lf 120958896808084)) (node (lf 12819226783) (lf 7379508363183486566428) (lf 12819226783) (lf 12819226783)) (node (lf 15101321375) (lf 101164197019656) (lf 15101321375) (lf 15101321375)) (lf 3375385))) (node (node (node (lf 11208302727) (lf 3539287) (lf 11208302727) (lf 11208302727)) (node (lf 1044936279962468516) (lf 107215269232704) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119311039013001) (lf 9298167906335885885470) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047028777) (lf 118757188632596) (lf 7047028777) (lf 7047028777))) (node (node (lf 96217938911371) (lf 756694357796782104) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987412517) (lf 6641530511643681980440) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761491) (lf 8265105209906579554348) (lf 1761491) (lf 1761491)) (node (lf 1974385) (lf 130855843250256) (lf 1974385) (lf 1974385))) (node (node (lf 14429659287) (lf 1008895937198424092) (lf 14429659287) (lf 14429659287)) (node (lf 106115288604825) (lf 963853888912982040) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288921) (lf 9298122889031309770816) (lf 6510288921) (lf 6510288921)) (node (lf 1711436585126035516) (lf 9002983986652628320312) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 417827) (lf 900814488306286627) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 9298059818845317169180) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 9002893888271801679880) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178789))) (node (node (node (lf 40134926082057) (lf 3228003) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 963880277192015907) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 8264952085320225423400) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 134150485868566) (lf 15906726059) (lf 15906726059))) (node (node (lf 149538950184968) (lf 83567984271384) (lf 149538950184968) (lf 149538950184968)) (node (lf 134702591025301) (lf 8264852997332330070040) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443482309) (lf 8855301942174068244526) (lf 16443482309) (lf 16443482309)) (node (lf 16175145169) (lf 127554355527716) (lf 16175145169) (lf 16175145169))) (node (node (lf 31337759285257) (lf 878297595452440606) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575925) (lf 711654508132024348) (lf 4362575925) (lf 4362575925)) (node (lf 778323) (lf 1080987063388209228) (lf 778323) (lf 778323)) (node (lf 16913400032) (lf 8707836088069808390212) (lf 16913400032) (lf 16913400032))) (node (node (lf 125905692598437) (lf 1135001672419401772) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504384708614) (lf 756691603917439006) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8929278100447367282850) (lf 78074720927756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506477))))))
set_option maxRecDepth 524288 in
private def p39041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x114631e83e108a24422890c31306f514ce2998836a233186488c511f8a721642194c15f03510c96192832906f5447618c837aa23722bc43e85e0889718f422586190ce14466225866ca2270f5c88951178f921f5288ac27906f5444e01383eca223076c31a8218a21f076c31b82188c67206c41c83fa87fb0f64319851507f9152e26f854c8a6721b43f5452d8a6614b42c845498a92162c2a5510d8ace13fa3d3c86d0f4d0cd6323806108210cce19983750669442e01a90bca20b076c88251098a6a1042883c00302dd4416316805504311eee44887ba861f096c231809486170c3c1b8830aa20716c41d991018ee243fe7e381caa1fb17042008542a1f7168487cc5bb0bbd43de0ac85c30a8d43d609685a90a1543ce22b86190cd943c68778d29071e32da877c38506fe0e0466150ed806a023400680c8a1d743ac72b81811d7543ae0bf81851cbd3a5619d90e4848343ac1208e9504763af2120c23f04823a2a875cdaf1b4a08f46cf50e983c200fc10350e7875616cc84150e5869a0d2459d46bb820e04f235bc5a10ade177a2f2c6bb0bca1ada871c59b017641f434f828921c322e43fec89b0ff9437e25a84ad014e03b2400c82910014376313820ea1b716a40de44f189e2164286cc7090e4d435e38486230e4d43561b790d38b7e0752868c0e1003d433e18d831506f543362d085dea1970eec19650c98bc6431e2f286dc83ef02ec5f1402b83b200ac14081f6a18b16a40e050c382720c22860c09f01d942fe2e08590a17b027c06450bb9e763cf43708f38a173049485650b7876e414a85ac5850b1212b2859c5a1210d42c62e281d2a15f16a428281bea15b16a40df50ab85360a8c13980c6a0970efc82550a98e6e0cac2a250a78b7e177a852c09f018d3e860f28273003d3da61db83d29ec300442ff43fb8c6e0f641fd47459ed21d1c3a28f609ed33da43a58fa0a1470f6402c83fca1430b3c1bd4f5b8e7a1cec7ad509f83c619142ff509d8b7a12ba84dc05b019d426613882baa12f0e5429d50958ec61ac2849c6390cdd22ce1d483c48f3322cc3cc88710b99424645b88a78ea21e6e3cd88a687d70f5c1f543f987b20fe2419c8ad1065423e7448eab04663a5a846c1d903ed422e02e808e89d713ac2c8475b87161d6a844c2ff0a11421e2de85de819f09c405280ec8197032c00280cea10b130c07d4fe7877a3f9a841c57d0b993d561d48f54a1031c7c38d85fea0ff1cbc3b6507d871e1a7c3af507b8b9e15f61e4849190ee21e4412448b891615f424850798b361a4c7ea50778a46025e82187d6812b025c0018094a0eb12742a2478f8f4a1e36000878f0f1941ce05180c8a0e314f42c8506f8b9e41b63b9906b9f8a21ba3e1c8a90f8541a630381f6a09b03d40278049209913fe26f854689df13bc27f85909f2b0b5c1bd4f59859e0cba7aac38507913d4e7ca8f531eaa1cfc7ac4f959f2a3e443a18f969f2b1d2c3a08f948a7709c414c44998926126429d8590a0cf189c02383f4906321b441847e1915e1f823f2c10906f51e5e3cb87e4a08b02e405d8ba88fa741143e950658c86192c15e506383fa007a3d0c7dd0b9e1e8443d5057a0ae1f4a830c6bd0581417e31086b4a0bb16947db505b81d60b0282cc3a10799415e460886e826304dc092801e82430484098801ea0ab17d4393505384e20b021e6c5a90799414624f84a91d99413e82385cea09b3a9c720849d1d49412e2e280eb03a920be08c882f0f6b22443da482d915e20b242bc8c110ad41263e488708ff322d43fc50479fa221c2822c8c11161217643c885ca0871e6c42d5041872e070281fc83110da1f8a81ec395202d40ee2d583a5038140e61d683b119ed40de38a838b0eb940d645f86eaa06709c415e50318c7619b233ac6750e8a1d1c75d46759d7a1d2477146738ce6178c33a502f9d7e3ba43a58ef0a05b1f3c45d502b81561a0c80b50298dda22fe45f88c11125226603c8da28f3b1e7444c4ffd871a3ff2813cfc51161409646190239fa2403a810c39507a5403e1c4900ea03f0d7c1e9501d86ba3ef280dc33706f20b1280cc1e503ce0dea80bc271053d40560af81a4a027196c37650118e761ce4771500f8b3e1c543ae500d8f3a1ebc07d500b903e1f2645a87c8a0133fc41e247b1904a03ec3cfc79f0f61401e0fd839b053140161c2838119a9400e176881f102322d4408500187c60f942c84fd39fa61bba7ffc10d0e22142a7fec59f0d2a1d7a7fdc2cf1fed3fe61c2838317bd3fde138839b06f53fd62cf81b29fe70cfc38a83c50eb63fc67e8881e9fdf0d2c19f8b3c9fdb0e7409581be8f471e8c42b85229fd70d640d44fe98b3e1d727f3c15703a53f963ef87e7915a1f9a7f1cfb907953f8606c8e409fbf232c7eec3c5104f1e844134805913620127edc2b11126200e46088029fb3041c00f4fd789be142a7eac6eb0ebe3f4e44a8fd1916a22ca7e7c3ab07923f360e68fcb903a3f2646087d29f8f23243edc8790fb53f1646088be9f870f4c7e0c371065d3efe1ad8fbd87260f4a7ddc3c91f7322fc460881c9f6f0e840e04fb587523ece1c183c9016e20947d8c1b50f9f1e7c3e74faf816e06d47d6c0fb1f571f2445a87ac9f530e942d583cd825a06fa1e5c3cd06c60f2a7d3c599070606ca2e9c5b30756072a2e8c5d30af217427d2c4750959) (ReplayFast.packedGroup 6 0x487e1188f0ea43b1cbc3b8521b916240da90cc6210419485e1768813116e1d7290ac65b0ddd484e0fd8306a423137c2a2520f881217fa906c7110611482e2b885dea41315ac843520782660c22902c065003d480e36390348beb179c2fa5201898a41e28ffc8bb23fb21342e45035a06a1dca8fdc849091947e62df8fe6a3ef15442e851f587661dc48f9cfc7039947c67e28770a3df044c0d951ed9fa240da8f5c3d306ee0a6a8f4c5810919479e09c81bea3cb409c3ae51e38ea247863cd88c4a3bf206446451dd876e0b028edc5a522ad47662c5850685170b7c14551d7a32e121a8eac48910961f3242ec85d119120fe41f88baa3a7189410451d1916e1e6c3aa51cf9172212c24651cd8c3e472e14c91c984ea1ac28e3c50b0a0e471602288a08beb17d43584fbd876a0d3c7de51c38086081a842c13f0e520cc2741c21d057536ee30d82089b3b16948204d9b8b4a070202bc0bb01b20734842804f8f5e1f62025c04b009e016402b8d9a809f012c6dd80551b39012e025804d009e3a0a8e0c61b0072082a7adc4531eb53f660318fd88f4b009c3d242b980ca0ae28dfc03f041546f640e83c8a377170c0ea452f876a4072295c52f0a5616428dcc61908ae0bea8dbc48d232f212c422424d849a465a253c4a3094d46d630b866ca3670b3c198482d820e074a3d2c081105a1e928d8c64b045546be02f8092a35b065c84551ab876a3efa8d4c6250419469e16783bb066146961cd9016a34704cc7eb51a18c36082a8cfc3b71f7d42fe26f90bea33b162c2ef519b8066184c416519989c6042a83fc63920fd40fe01c829c87db184c846903f07d9465e31f861b045608347fd820aa32b170c27f5193872a0f4c1bb829ea32300ec22c80908c4f189c105518f80ba0654046518d8072081a8c5c7e103f1462603084530121461e01d845b012122162e3878685730ae4442488d89ee22328c2c35707a5460e14991818cfe45c28bfc5cd22fb205c438517b859e0c128bcc649045545de13c85fea2eb162c2c784b2a2e717b43585171814209f28b7c55f0aa22da28b6d04b166945ae1dc887ea2d318e430a86f10cdd459e3e48fa6a2cb16f435b51638b4214228b0c7e70431457e093810a8e131c2489d515d8dae12c28adc03b07e9456631d8670a2af0e5c0df51558772073a871c4b32153028c063507f8dea19b2834c63b226508de11b8efca05f16342ef501b87ea188c285478d81321e327d7c5e307e93d6e03088769d2b00ec45a48c18776406a444c5c503a11816454860500622224416c82d07d922d630c83f4915b11dc25948a98c0a1982321c643082114ce299910e9143187c1fa489b8b16163c25741bd8b4a06f2448c6f50ce508de77f82371df52216322822a91071ed4000488182de0ef443fc5c503a921e6325841090ef18f420847b782ee1eda436c649215121ae1c68fae90d30e3c87146758cea40ba433c3c11d29218e39c8f5a90c3076483448298b6a41fa0fac1d903e907e60ec81f887df0f5c1f7421b83b6086a10ac1db04290ffe1ec83fe8fbb20a43ee47d190521f423d9c8290f65206643c8818909b21e443b483f90f2213240dc879107d1f1643c87c48fe7206c3f9479590361e523c9c86d0f2520de43688368f7b21b43de484b9136212a41ec89b10791fc644d87f08f5f226c3d7483b915220ea409c8a910251fbe45487ee902f22d440b47f5916a1fd2424c8b51091210e4608842813b230404e480b9122202a3d4c8910f5111ce45084728f2322843c8480d915a2032404c8ad10111e2e456878a8bc322142f0485591061782429c8810bc1214643f85e08b0721ac2c1484590ce160a421c8610b0520664348582902f218c2c144dd90aa1372406c85109b9202e42984dc88e721142394809908611ca1b6c81906d91fd640b836c859b202c16647f3901a0b323d4c809059909be3fa826e8f231fcc137409d8f520272000c79100011e2e3c580008f271e4c00047958f2a00028a9c5a5214d43ee2b190fa861f0684187510f80b2443a19ac3e1066943760f090dc8057183401543fb80b20fea8a8c3b7204109f60f2827c8457078c115420f83c2083a106c1e1041908260f0820884170784105441187c21042103c1e1040d3fa61c88fe887eb0f7c1fa487d8c8e21f2833c3df20cd453e1bc8377065d453600f85f10455452e26f85428547054400f429d853a0dcc15151498b1212ca8a3c6d70e01451609e80150189450e33d86b0a28316142c484aea27f187c17d4ffb87763fea3f6c81b0fd944f6188837aa277190439b4fa58cf63e92837c5b120dd44e62c7854c8a03402c1e144f18a0213c210bc1db0552085a1f6c3d707d908660ed8218a26f038c00f48658a3e216e2c1885b1152219289ac0a30b21447e33e85908a7f14fc88f48af8fda178440d888488a301ac228488d89da1642253c4a70b2121f61f0806b0a82104225ac6cd0bc22234457887c896312c42c684b4911f22844474815918220541b651198c7a4462899c7090e6d44c630a867b0de21ad2897c19d0c6700dc047451180b218cc887450d8a1a161c28846338c661fb2896c395053144ae30b91298c7619ba893c58f0b1a150a892c3b5065a0dc41e947b7806204041f6814f105622b43db51238b1e150a17dc3df00820fd2179c2fb05e60dea884d0b12181)) (q (ReplayFast.packedGroup 6 0x4e5e80583caa72b382c75380f11c814e4e07a8e0aa72303640e65367a6ce0c329c7c37b203209d42ff52f587c64bd29c5c39b27154e3609c936c84fb04fc0e740a5814a09f29c5c29b27130bc41bd53878d2a3ab29c2c13903854e0e8898f18a68b16a49a25381843a022c132537f89c2141a9b1c69f26c54df605d80faa6f70434388850ca51715cc9455379875607329bbc81f26eb1f249895373870a492443488bd06d2209c1e45371877a0dea98ec1fb263a0c129b7c34b078d479e1ce91e6a6db0e6c0fd931d06193f4e34984c51fa6497e349925ea6d7167c94f4ffd9ffa167c816929ea6d30d1c1e5536786f20a829b2c07903194d8e05d8288a6c31b3c36985fea6bf0e740df535d8b8212ca9adc27105354d6605d92c2a6af10042a446d18da21b542ff4057875e015a919c3b124650b0e04182c2a54f137c95341c98b6e07228f7c38923dd484e1cd921287db00cc1f6480d87ba2032405c3dd101513761ee84dc859b077c16647f383be1fca3d4c1df0f5109be0ee826e8f2307743c8447387b611ca404c3db10114d561c692d8a68316e49a0531b87224c6a97fc06125fd4c1e3209306a4970e3c92551e78b52479a7f9c3b921a53d7e1c28ff28e8b1d1439c87410e7e3d7a99bc5c5266d4c3e310930e8c4f011c31351c184b2470274ac45b1d2921e60368878a1bb011c86e535387663f247e29352a5770ee495d53538b724d040e58729027e151a9a8c22120654d3e2ca84c10b9d0bae1758282a5b3167496c534d8b3a0f1c80592d8a69716641c4855f0b9a41249685349a0ce44fc14c534783824b3c0645345837e070404f8130a68704dc0e1534187661dc2906c3910b3e1f247e881b3241a3fa299fc39f02661c8c184533d843a432a99dc5b5075a1cbc93e9330a6730e041e153138b3a4c4a99bc3bf01d6075a29cc6470a72104299ac5b10b99489e1d09226a66716bc2cc85cca6630d2c1e5532f82d6222283bd07703954cb60e6804f01f94cae1ce83cc910702640148882a65316dc0a381caa64f16cc2e7906f10de1af47e490b701a20732992c5cd264741ac3b84e8387763a0a990c3ad240548ee2bd8579075a1cbc91d8770a63f055c1de832ca63b0de41b881fb0535481615e82c1013e481298dc59f03694c665e580b91a914c5e26280faa62b1e840e65313817206d2988c5950b9d4c3e01f8297041d4bfe22792fea61b15842af85591ad94c2e04780910342097a984c0330c2642327b0c0131ec1115e22b88a0a60f19ec37986dca09f413c3af420b807e082a982c0430a194c0e0af81a6a6030644046420b8c420a5c1054fe59fca423297fc03501214bf62dc81cca5f7167c1c8875ea5f33f2c1e351b180da46c297bc7fd1045220e4418118a5eb0f8425652f38c7e19ba8fac5b923e9415682a86b2a5bf185435a85ed0cd91f8e96f87e2a5e3011435d509f8cf6427a977c7630a0d4bb62f686b8a5d7153c28447978f2e1782974c6150df6117433652e78fd620dc1ff52e5974202e466752e3807600dc28452e18b664aa296fc83107dd4b761d583c6a5b702e44f141c9828e072296cc0bf03694b5e10e835904c94b5630f861d0a0d4576268840101d64572969c5a9014e1642968c59923dd4b3e81d803d24fd4b360b18169003d4b2e2d88599102d4b2626f85650a114b1e13b82c08d471aa435185fea58b1c7439085fea58701e407f52c1877a170c0b581d2a57f0ef40ab81cea57b170c0ac81d0a577170c0ac81d2a573166494f52b78b324a7c82485cca56b166494f92b3a092173a958c5d101f64abe3d9887aa55b01f407f52ab8b1e16342a352a9839a0a3682b85cc850f0a341b28286a54f159c94552a59f8a3f241d9926b039a1af4951c0d1096d44e62e09139096d4a8626f85c10802159487e854522071ca409f9102a53f0e3405b81b4a53b0ee43c3529b9eee37bc20d8f84a533087415f43c5903e0f1293fc5ab24fd4a5e1c0924ca52b189410752818b564a02161c3590446097215fc2c306ee0afa949c0ab24c704b486d51ff873a498a83ec59523fe41f2948c4d30f014a3e10e8332a51b1ca4197528b825a1422944c21d250f453c15e5285904e160a941c5a51fd94a06095927f874a06fa93ecfb90ee149ee2cb9036a4f309ac434501f876e407a93bc037012149d632d8c92a4e70e5c1e652718e2a1d42937c87d10f20cba936c6c724d70ecc2dc8772a4d31e743775267870e07ac1a182eea4cb11dc0545263825606ea92ac59f0d2a49543af520d821a4832930c3b72039497e2cd875ea4bb1d448f08770a0c3034483042098c420822403c7db100d496e925902d036d0dae1cb90ac85d70dac17552598d8e1dba92bc21d0579495613588b11172200c3fe879d055a0a1411986e8a4a71c543ad52518412493e31286210ed149361358288a4971a7c2cd8760a493166c83e524786ce0bb2922c2272195490e3c988548d4b1aac35285fea4830eb490ec5b5243948fe397923d875a1dc28c2c3b5230948ee42e8522a3f740d4375858123f6225291cc35507a548de3639078a46b07ec18252338d8e1dca918c2cf061148be40c88baa01340243ae522d8e5204fc199522b9fe21d7a914c83f090d489e2d2905d037e00f4060811d003d485e1c59216a44b188c1fa52238b7a134c2ef52218dae0af28ccc2d52331) (q (ReplayFast.packedGroup 6 0x4f46a48926928aa33943cb944d182a0e7ca215269a8aa32cca488d1b100e02dca50838d0196343c9e88e1d1c1a13143e6874724d152ce46487db2651528634b8d0ea9231de43cb5481a7aa0a223cbc7970f054f9e108832e8f2f0e4ca218797176e51545d3826b27ce0ed4a40541d8cd609923cbc79707824cfca0e943d16dd50763cb94550b3e0e0c9f1881f0f925072a0fc7c9103e4f8e1d683c88f2f201ca2a82d927c6358467e8ccb072202dc135936b059e52ac1b794a101a2036443f8c3e83eb1e5c0fa53e3a7c60e4c4039455283e339ca48826b059e52aa9fbc38d0f8e1fdc0d793f7050552ae1c68307061207a408694aaa83f4f8c1c988070722507c05b826b26d61f1c3e687fd050607a418394b1858e0ec440a541fa7c60e4c40382cf076a0c1c1848043283d52be1a68079031d507e1c8810d1fea1f1c7e28fc928aa27bc4f983b1283e487466f91bb024e4342a56c127061152aea4981aea7ef04349fb54a980b602329f1d4551a3a32cc9f187d1117a492468754a78b86075a403c723100d4ef6a2a80cb1996336499f80b9277952962da8522a9473fc41e44807900e1e0aa50c3b104d61f1c3e688030f5e1ff415882ab01ee0a2414186cb009a08c4306802503f245868b087dea93f3fc47f4549d87621b1c158549b87720752a4cc4cb01fd525e32c86eea6c70d340c650e1871e492c8709362900f1c8c40353e58b8a3f9a9e5c0d110fd201e1c99443100d3c3e3e788c88f1f1e3c040480787261c44a2a8f0f07624f9416783b5279609aca409495100e317aa40c3b11706201ea4093910422201aa4ad3d726d54f2ea2a8ce7174e4f2ca0f5493a7aa0a0a787c71128aa524a11ec23d1e1d51963e89464a92734745db93d727c54f969f380d918be4f5c9f24807900e0aaaa48cce7016e2fc2a47c7c7291b0ec47e49390a91704fc0c554559f7a515477fceff29131ab43c352a390921ebc24680fb08e24a8aa43d413290b00f485550778b6e41da8fdc4c507621b1c8fd521f8c9e098a77fd45507361c8ca0b415582aa222277dcefb1dfe487c6e44efb9b6a08e411f8efaa907198c3805463a09630fa791c15b24890bde1bc82f705350bc61cd82f128c536d66da82331b6d191632286dc85533c1c1548f22a90316e41d982cf065e51ac880c729027e4402a3fc0b9036116362c680c1015151f61c89312a8f71b5c15f5467a8ce1f5aa3cc729221951de8688888a8eb1cbc8fa547387223fd2a38c403096151563c183b528a94e9e35293a70bfd51be2cd8d54a1ff0ecc2dc90ff24d551b620c8de2a87f0ecca1f546b859e0cb2a34c07b0ac20632a33c7c303195156a2a8782a8cb22f43b0546385220deaa2ac34f28a951860e9806303a9517e1cd8135018606eaa2ece971c820aa47575109a212073aa2dc0350119516686881ce819f033c860829ea8af10042e084aca8ab0e6c1e98782a8a700d4047539d8b824e72a28c05b1b420232743c05b0122368600280ec846b368411d82351d0d36866d0822f1b3d513e1d8921c85eb0bd41bd54118b8a074ca0881d4a89b0ebca20544b806a0a62a24c0fd0dda1ece3d9889ea88f1ca43ba543f84e20aec81980d10d7a50fc97e544584520af2a21c3b907a551063639391287f3f1c935543d86963a82a1dc5b5246550e6138905a9fef0efc7fb5437812a368a82dc3bf20b550d60618298a86704fc0e9543181564e12a17c07b0ac2063aa16c351073607ec9e6c2cf27994e162d49384a8571ca409f8336a853166c241875ea84f226c2a253a3821a4e8aa12d2c116cd508e03c8da4a8430e143ae541f982a4e44659541da6264a7c66c505b8dae416aa0dc37505a2506686881d4a67f0d4c99f54178b4e1da299fd33f0f055056268846ea82707ec14e541182a24342a07c4c51af1503613c93a6a55b12fc956539da73a151297bd2f7252d502e2008466a8134f14989540786a64cfe167933ea80b1c443a7540384020c129fdc5a7073e4feaa00c65b1d554ffe05c8faca7fb0e0c98953fb8e461da20ccc19903a54fe620084b0a10b4d0484281caa7ef07a418553f586920f2a9d2c1e727494186935906125f94fce0ac9336a7e340b498d53ef91761f3c98953ed84ea0dea9c8c5b927214fae35e87008547055415153e980b602429f3cb8301b22eda0d1c10d00de068a806d00d0fb14f9660a936b17054f8e659936b176d434607390d0a1eb159c26f90f4a7c301f432f8248a7bf167c3af53dd858e20529edc3af039944de0749136a7b3167c1c893d703654ec607293b0a7af40b47f453d58ffa1f329e9c13306094f465db93131a1d4f3e860800321794f3609c8304a79748343ea406980d208aa9e4c123026a007a9e3c37905794f1680583c8a787055c99b53c19f960f229dfc3ab06964be499453818cd64e029decb2506963832861c39d218536c603c8db0a7774b340e953b98cf60a6a9dbc34b16694ed61bc837322ed4ece1bc8373060d4ec606f801e85a70b4c38753af93de27cc2ff47c58f8a2092562cac5158e17fa9d6c69519b14eae2cd859f17c54ea61cd81390b52070c14b830aa74f11d434053a585a2007a105c20b06194e8e388830ca743087c07282bea73f1e7c412539d8b1e12b29cdc1bf273607028bbd01922ee0dea8d0c03f23414e6e01e80c8a73307040df803d2179) (ReplayFast.packedGroup 6 0x431c92652d9817e1a5c96c55778e2a492aa69d4d3206d4956363838d24a954ae11486db057d431ea9587f6a127424c31c90c6a7bf0e443e48fd126364f7c0559576ab7f15640a394a1265156f626f9352ab7743a48e181baab730dec18882baa54f16a495355ad8d8a56b42ff4da180b63684047543583fa50d2adbc5a90a1156d60618129037556ce7058da301de3902ad8c039011956be00a800f01d956b67b0801901d956ae17182e11cd556a607482beab4f07ac64455a58b4e141aad1c36f079954860a99520ab4347843a954338b8a50caacfd4bd217d4eee2e193baab3b0eb481153438b520e840619342ab370ee4858559981b24cb29c8c3b12721339665181eb19c9565e055903aa76f4edc0e5559583d63a22ac9c0d1220156462e09352ab1f0dfc1c08cbeab1b05ac99b48af83b622bc10a558b870a1d7a846c6112119562681d92cf268e42f496355878b5242faac2d4df28a505568688155003d560e25f80fea9cb09ac1c387f4a9ab166c81b54b388be44ba3b0c38b0ec14f9e1d994b3243944062e094e526b90b7e1dd821d076616e499e9101065d0a163fc87f505be0a129d6c7d50fb21fd440282c727ce0aaa6c5d3ad1b02339c34b8d8aa75b535434993aca9ab53546725581867a4e5c8f7557f87460deaabec21d06b24c7a811c389204555ee0ff825eaa1b0e24a869312aaf30a6433d86210d611b1600b801101d9194636286510dd955de341829ca9fb0e2408994fd23dd540e1c89502aaeb00f409e5573827e5422ab8c3bb2ac50ace1db8395056555be16b832eaadb08741dd943ea29316148a4556b843a0eec81954cd875a5332ab4c44f011d559e2cf9554aacb005400380c6aac73f247e29060aac304fc99b555f8d7a1db2aaec37f2a85556e1c183c8aab30ed491c537787124ddcaa1540987065022aabc38b24bd555619e850123dd554e7fa8fdcaaa307840f1825eaa9f00d4063554d8d2647eaaa5c5e30db955262cf94f4aa8f1a0c3755545aa262072aa1c3ad2a45522e2a7948aaa8320747e2921caa7f4d0497e926b03961ca406886bd027e549a886c5c3221954f67e48fc525fa49ac068953c8f631ec41e5521f80de07a490f529584be4a54132553d8d7a0b12a9dc6830e221da2a9cc39907a554de1db9238aa6b1af415e553384522302a98c0cb1c1554be28b81caaa5b1c4c38b85e0aa573f1491953d581a24cba96cd24d27aa4b62a21c399288554a616e8282aa4f08744605287877608741aa95270fb623249a0926b0e521af4943552786aa0ecc2dc92fd0396034409f95259d060de499e551187765442a48d4910f95408e811881f2a470cfc1e35145807a45127fac3911fe9548616a933c9f8708741dc8fc2a52b00e494a551f82ae44923cac111022e1e52a8ec6bd0e521db282acead1d62187482a432386460aeaa8dc6bd1051546613890170536545e01f95158c360832a89cfc925f954467e48fc5210a0de483042b384e240ac46187d520c10abe1598369055d543e807902724391f4e3e99036aa1b1f4445e900eaa17057ca84c5c1221953d6a7a900e9feb1f247e88ff505ca3fa2a83c4df2a0d40ae1c8859f0f923f44815506187664182a83c7290a8d541601b813caa0751f4816925eaa031c54a4a54ff8bc61c9a815d31b20561d7aa7ec7cb10260ba2a7dc037001e04f2a7cc6170e4d53de05c9464a9eb22ec3e791eea9e7001c007808ca9e351346a154658b3e0e44a32931aa9d30a7c14d803f23515156227854485ff005c00480c683ef515417f94d9073e0b3c1dd81f70b5653a2a77c3e507be141aa76c03f007a0c12a75c0f31b4553a61bd8277268d539e2e29000a9cb12dc20084d6a9c70e04144467d8cfa12daa70c30900860c1aa6fc00d00060322a6ec01900160312a6dc5b90766072a97ec3b325f953667de8782907f122c41f9248a9af0e4c7b454d58d3e35faa69c57b0a45534605594d091070e447fa88832635509e2e09426a8f703aca3d54d1821a070aa67c6bd01a20afa922c167248953367ef8772a997087412f54c983ca078c15e5181a26e4602a63c475217d3c867908efd050238828dfc39d270a04e48df51f3a4d60ecc2dc91f2a98b088415f54c39002227aa60c6d90db617faa5fc6bd24d54f5e0b38161003d460615f92c7044e007a3cbd3d726350bfea2a8797059e0d3ca5f839f03ee16ac93f903b05fe1da4758918106f60c6c3c38eb329771be439c8eaa83ef5154a5d81f6a97f1e5c1a787829b6b36d46d754bd88ee4e6aa5dd455019507de70581f7174e02e466c545ba8b600d400680c4a9734bdca5841f7816e07daa18c39d286152de26f850f0a16159489f485d90ba147aa5ac4e70b21500e1ce8135280550662e29001283152c61c083c8a9571c8c86154a18fae52463e1818aa41f12cc2588475241d2a7e54f8aa3003d46fea1e91bf060942162dc83b31f923f14842543d860a1894184541b8e5215329fbc3bd065d4f462e2941aa6e30b3c9b853bda77a4e423cbd1e70f2d4ef63ed836ca76f1f5c3e18186a67f0844132526981b247d2403c04f01ed1e5e403879717a24cfca1e8ae88f2f201c5db8797073e1de45f7944d28862e0a403d269100e1e5c9db839f27ee4ef29dbd26919fa4cfc9db8ea0a4d31e5c1cf880724d24f449fbc38d016e09ac9fb94b12955)))) (q (q (ReplayFast.packedGroup 6 0x1dca039c80b150e01cc2cf83e11b7217442e785ad0b6616bc4c78a83242205642af88fc9b7301cc1ef8a3390e226e63e48fd11e8d233e240847f2279202e039847d87be0f942d0847d0a121c16388810d27b111f61ef83e52d3501ce1c8854f14fa01cc98987c910e24ccc54382138bb21754800410387be0f943e48fd128e63fa408680938e22143a039c54f14fa4dec467859f07aa0074009800b07be00645418563150e173443887c91fa251cc98d93551fd24bec0868029015611f405889e10e221a0c24286990d12205c38281031016214c000856711fa47bc5199367234a26e48a6809300e6084c6dc537b8b6a2a0c2b185b1150d44f69f892fa9e8f3fa49bd94729d0b3d1c28e8e84862f0c5c89e56c58cf619fc16056c38bc617b435a46618c0e1982903c723240d5b061c786950b2e1d7a305c39726890fae30583eaad7b5af47718ed9083e3b3a740ce811cee146476b4e818a2e1454740501ba0361422b5fc7471da95af6b5e8edb08463b32b5ec435083a3b42b5dc3d307321dfab5cc4b90961552e33d954b0d615ade2af9688a603017498043eb805a0faab5ac1db0e061784851c7ed043514ce29990a287d712141f556b380be00e41258090ad63188c7eb504f89821a4c82756af90f2124c85f432386f20c8ab44c3ad0b2e5a22b56c3a92d570f241b282b0ad531b1c83756a7875616cc83d56a5871e1a5482756a38b7e0ee40e956a180b6023a851c637214520ce41983fead3f3a2c74c82311b495a769e28fa6a4fb0eb42da927d2c45576eaed923c99cb33946a1569b8b42141ab4cc5b30b9e41ac9a04efd83d60d0477e5697872e4312b4ac5bb24215a4e26484c31ad15a462d89322ad1f157c2e853bb87724eea7ebc5a10ac63f5a9b3c39b03f64d9a88fd2d5223e1ac2b46c4cf210d5a2eaa283caad130e1499a932510e221ec7e8882728421cf41e35207859e0d4c9035091a1225082b43c39523095a16375879d10e95726ae483c6ad07196c79c55c9ab922092332c6650e015a062e884912a8559fe1d9921caa470dfca91567d8cb63af2b3dc1eb06860912b3cc5af0aa21732b3bc389036558fe1d89324aa3f0d5ca8f4fc386aa3f0aa3fc59d28fd4a2e2d4928aa7030d649c05521870658faa06c3592a414eae2cb93aaa5a30e2496846d98db25032b3ac0251d214c9e1d99326a40b532490242eb870e0baa952c5b925491ede1eb87b6a09f165c827526f80d649bab31c3832cc541b62d8906d0b9959ce29a9652ace337642158df4ab9b157cae6566f8abe2bc2b36c38f0eb959ae2cb859912dd59a61c681b4accf0e9c1bd5665a4922e7ab1fc38d2c7d45360f1914cacc714040da56619f8a513ab2fc0d92ba959768169248acb71d7c45d884d266959661d59328acaf1bf49fd53db81b24f6ab2ac6ff0dea12c2ae5c5c10a89162e2c595caaca701ac208565189a253aa392c50b0a121c9417d43038b5649fc181964a8d0311dc9ae427b84f61a029d3c5ff04ea4e9ab13d6252c4d593e2d883ad070641eab13cdd92c4e37d2b04d6090a1d59361c681b2ac970e7c3b455dbabb62322991d3230b9d59262d8923cac8f0dd41b78306a247448c25b56458b620eb41c0907aac8716c41d6907aac831744b1dc491079558a62428e12a9b30784b1453d18b561da29d2d3a50b8e58c4a6c517980ca45e29d2d3d10dfa4e92a56c5970b2a326a9d2c5c727494f468f3963aa74b4feca6c40e187360384183830b03ce04ec9e840e18736039c07081e1040a43449d294acac7f0e44666563d898613245eb5385873a4e12168c4e305a158ee0659392ac7301ec0c642399b463aac11c8e96ac6f100c326563588663dd2b19c7832c631ab49fd562fa79206fab16c5b10b9d58ae1c181b4ac4b58947be841b1f1158a60f2829aac4f10646f25625884e10cc7b65623870a4f8ab10c38127c5587e2ad894cac3b156c5eb5179a2f246cab0dc15f28d5573e26495ceac3316ac81d809f268d585e26184c90abe2d52b0acfcb2961584e1d694a2abdb411c3ae4047808e57b2b08c79b0ea50bde1cd82f6a69b0e349a6560f873e4b143b4560d86ee074a992c5b12649582e1d992e0abf70784afd5609a0ce0c2ab03c0b916e958161fa80090bfd580e606935516f5457e6098c5b0d3e313a168c2d122bd4bb62f192ecabff419caff54eda9da031ab00c5970b3216545f355ff8a120c0c28340ed800a000c07644eb89ea13aaafec4c31a914e3e1cd938eabf7078c12e55f98f924d52afbcf831f22109c6f655f587060e041c28baa9b2b3654af98e1301de36aaaf9c0f101e63632723c061007202426cace471bfe03d46ca54eb9c8253ac753428d8b660a340e555f1817602dc5bf538987563f3217cc2f9271157be2af855b161957b61cd8041008a4d9a9c9cea72726368aaf5c1590ada1512af4c22f1d11579e05c8b9eabcb165c2ca8c54abc7165ca1055e189be42fc2498544abbf165c2ca8d58abbb13246b555db909a173aa51c38529465082aecc5b307564c5282bd0570399575e2ad8c38abab0ebc97055d3a4f23032ae8c4c90986340aae7c4c3191557362a88b22a55316cc1d592a8ab97163c25b55c9909a1742ae3c55f0ea510fe2ae807b099210faae2cfc51f9209c41dd9060ab8712f4a4b500ba6aa402ca5855c1875a49367ef921ca18f) (q (ReplayFast.packedGroup 6 0xeac4d055eb85b217a42fd8acf0e4e1c5475f55a58b822adca97c37f2a82550a779cef3159e46141cb952ea04b1cbc81293409de71de42fd85e90be217dc562951b0ae6159c543866d156e1cdc32c872f1de554be0168962a0130e14804551d8b8657aaa8dc10d0bd217ec1ef81f728db143439393ef87be0f942d38508a75f16ac800537b859e0d3c18452f5a0921742975c65b2b8d48d67748ebb05c63a4a8f5c13f0e52152211ac2352d3d46ee26185ce85cb41ac2e4409389a21192039c07323761354172809280e746ec719877700e546ee04985f10bd219b426790b2a1331a5c70c504d81763862049d04d0b46024a826ce3300e60f841ef84cf08c928864d380d9144127964f28aab0d3e27e24f2c6930d2a2792039c07315253a167428f2e9feb16ec2a24eed8ab615844874eeb877246ea76bc39523d539661db90989c6738cc775841d1dae3bb491a8e589ddb38cc77584231dae104c2f885e907be41347634eeb87be3b5c1f08ec09daf38cc20b842f08520f8491a8ed09cdf00b45674e5987c20f7c72c8f6f086a3daa72cc423083a3dda719c3df1cb238cc73784130be217a48264e6f9cde3b8a4dec28113793b262c281be9cdf396420c83df1d8939661f08ece9c673cdc20a8f28937b12144f2482fac4a109421d84311edd1d1e20b84231bb51d062fb85f10bd217ec5628aa30d262b3a307c3df07ca5692298c42f1bcd13d67628ecf083636b21f7c4cd15a901ce01687570bee17a403983ef09ea1694358895512d21a4c2628edc89eb00b403984f50ade01cc84344f5833a25342d28213210d0fbe039802d0efa14c41f784f48a6301cc10983e107be1194172c6f505c913d6109819d07c20f8c1f2894d14b216948a983ad0b22263c2d685bb24d62a0c71988c90e5e1f6c775952f1dad0fbe35e82e58b7a4bd2039c4cf033a00b44a685a5012500b6039802d033b06741f183e526f60b942ea85d90b210b961f08e6f246a5af20cecec907c20f7c760841d04263b12016c07308260f841ef89bd246a00b47608ec7084e108c6d38ec5033a17444388fd11fd20b940d087471d690b96009800b011d0676519802d07be0f847608073137a48d476384231d8a109c6d381ad0eae0b640ce8e5902260b9448781a11d69067600e800b033a04f2172c2d90bd217ec1ef82e50e4e3b2a016c073137a48d420980130a62106c20b84191dc636bc3a08ebd005a02ac98d912f0f921f447308871117a17447f482e5146500b60398531083226f491a84131db6105c771841b1b5e1d0475e8757003a004c00580191c2e00b427a912f235a023c7308e7d02e204043078ff5105e0fba307c8710ba22a7a1f7cfd11fd2183c1f744f58bee17a424284f51dd91d06009800b0e8114c603989bd246a104c1f0801300163b44219842f1b523b3c2988eb70e830684047453180e60f844de92351da210bc76783e325d613ac3a08ed70a6238ca975c07307c226f491a96bf1da148d620985f10bd219b437f8ea6a09b1bfc3364e6f8852105476749bd80e60f844de84151d4926f61ef8ea293730f841ef89b91d82107c76349b9882a10ac76848d18be217a4336482b886651b23c5c2cf073648d227bd65d26a911f62d685ce87d7202ca3e43d583ba077c3fa41038b3e48a497d40938b7a4002039c073012615bc23e4093806239bc049800b003a00640098031153e0f5446180730ae615944878ab7289e286c2cf85f70be217a42fd83eb11761f3c9aa91ef02050fae2fb85f10bd217ec924903702074ebc7fd8a46806300c4049810310e20f563e48fd12636121497d41038206167cb164031820601cc2cf84f7012601cc2cf83df10e221cc3e48fd10f8651cc98d8fe925f600c41f587110d0626e4415854f0ae6159481b8905153628e4a39810f263602ac08688d107aa4dac05689e50f164d9c826814926c626f28eac5810b9d202e05c91d48127040c1ef8ec30126040c764880b00e6167c98d87cd0f92212c43885cf0b02122427bc5cf0b5a4baa049c0ab09ee02e405b809289ef1d5c2fb85e909eb1bf4358409382063b2440580930b0a01cc2cf83df13ca4bac43889b908be15cc2b284f7120a2a6c2d793ef09ea4d2c4de936714714fbe03c8da6a5d70f841f285d10b9e47dc2af85b315362414af589948127024c08694730f921f4443888bd0ba23fa42a7871129dd024e1ef83e5012622ec42692eb0ba1024e1ef83e501263fa2764cec926f7175c2ed90009017202c737c59f0eae17a42fd83df146607dc81b8727117614343e7810d28e5202e08180730eae17a42fd880b146607dc38a87270ae606b400e800b07be243c089813d1cdd3b261ef8ec29c6717c42fd873690170f7c2ee8ec2820701cc71981031546202c08183910ade4fbc2cf90371465040e405854f0b3e040c9bd88712669040e405859f020621c47644103901612e42cf83e11d9221bc2b281031f8a2a6ca8d90b49d93153c99a4e338ade202e23e880a919f0eb41e3480b87be202c0d687570bd20074009800b0bf6006454f88cf1466031c05c81f70e2a1c9c7194a3383ee291a241c4831d91202e1ef85b11466202c2cf85cd27e315442618a9aa6f70e443e48fd128524c6a405c4b907be26e4461880a9e8f130c4ca480b87c60f9487e951d28ad01ce4058a8700e6130c53e4db98762) (ReplayFast.packedGroup 6 0x6dc23183df07c2119c8e08e910bee17a435a800b00325a4c0648f371c465b24b71c2811e75118e23196e2adcb16c495b56e3801600640649392ad93157c47249bd8ef2002c00c96c9019a3d1cb71960b23823a442fb85e90d720f7c79d8e23137a3c9ab71d6c9001600640669392ad9300641cb84ab07c242d49cd560b895617dc2f4870127e31de435c4f479e8e084c0db87792d913d1e1f08213036e12ac1f18ac5095a515c25885c501a23d1c9f8960aadc329f44f0869f15255b7e20f84391ba95b769359027a04e4922b6cc5bf077a074a78fc1b70ae201ca783cf0704663c7ab6bc3ad0696598a255c4ab2d5706dc109c21300e512ae25596d71d4d28361ab9150895716c4b6b84ab0d7a0f841f184c30dae28341d88773118e232446588050fb6209c9c88f470b8a12bc06896d92d56297ab6cc4c309561b5c50686bd0b620ec43b988c90fb64e447a385c511863f44b6d96d707c2002c1ef96d90ef22b1455883b903a65afc37a8469231e40dc1ad8a38adb3130c2558955005a1de4b6c56db8986132453e56d989862ac2485c3e107ca242c2e1816b0a995b5e37b84aaad3f0f7c1f2812d2d3d5b562d8876ca5eb4bd496856cd83d6387a240c7c92cd111fe240847f1c312b561d594b093cb279456a8a010d2e2ac24a6c4fd24fd00c64a6803115255b2e1d483c8ac533b0cb148edcad0b5a142e8537586d20d8c14450a381a24bf2255d6cd042612ac3bf4839a14620e2734c5f70bd21ad49fd8e68895717c42fb86dd2d9616142de81b7095600649ba83a5273609c43c396d3876e56e48a856cba75e40042d196caada34ebc3bf52d9871a4b62b67c3e107c64a944bc56cd8d7a17dc2f886dd2d9a5b3c8258073036e16c4b6888c90fb62134b6985952d92173ab69c073036e16c41f083df07ca26541d981cb027e572c54d932925162412b68c073036e0f942d8876d24d61ca487e882913395b3e8258073036e38cc546898f0b6249ac464884d269e29f2b66c0732d9706dc9bad6c90bee17c436e904b0d7a2a7c2d8906f0b9e0d8c1d98871124a4dd44ca56c9899a130c55554ef8b5253bab5fc39707a55a4e2f885e907c20f7c232808b0cdd58961d5955aabf30e1484155a5acb23f2c96e49b993720f841ef8ec31d9a106476d5599923e00b446b53478b26400290bc59907065a9a8f6c597212f0e14b534a27926a00b45135057933a28542d983af20ae172a848c4cd2d2541862138dd69fbb212c43a4efb867e1c5439490909def04e42874e6f89220f1a736d2b9140139aeafc88709cd328e44eb93551279398e0f5892d25a22392502c93525a22812567c59514bd2b1e8f68870958b165c2ca8ab0956f172c82492d09547044c0c54a9f8b3216544aa4a87875e5662535c55f0aa2242a519c5e90bf6479c3934963877a055c8d9422b8b4e40020dbc01d0026002c00c822b036e28cc3bc8a6b06fe550c40f87c9150e4ebc4b19313153d2a1e519822b036e1de4ad28a6a948f06cc3e4881f119d286e3e4881f2a8527ce099965c93931ab49a341b7836e2b3c01696be93430cfc38a8385134106de56781b714d60e14737801d0026002c00c8715067e2a7c2cd89a1a06e485c45e83671fb9243e39387151d6106de4d0890f036e49cc4b1490f9392004c005890f011a22624d0c355036e258c1cb875b876a0f4a115c22b148e29aa115ca33045627cc16c800b0bd2083c16c8e8903d62724b648ac70bee17c450d86dd0e831b1c757422b94661d6c115955d14d508ae3a0822b12c64ebc1d085c50b82268455b93e7230a243a3a0ca3305b217dc2f485fb0e4e2b3c38a86b10e823bda3adca33103a207c7e48fc51fa2291c5358a87159e1c543a0875a950f08ac4b18ac7275e16b49198a1b04e20edc830904b1341291e1e08786845706dc535838314660cfc1e5881f0f9239bc0d9859d154506de5238e6d036e3ef40d6822b06aa17ec2f485f10bee2b1473789c90cde196c734422b8bd217c400e8013001604f40cd835f13920834115866f1df5291e73183951cda3ef40d685e907c2007400583df148e04f40cd819f06be38cc1068a8708d6119c37d90aa948f3ef45238e6f212e39ac2f485fb0ef21c9a731ce6d1f7a06b41aa8e62a12f0f7c1f287110e2a58945674e638bd2002c10789f3148e39bc00e89c903d6398c1ab813c9cdb00b456787790bf617a42f885f7158a00b45678399036e286c7de8a47035a39bc00e800b0dba1b1c8c2890f027a0d147364f058d5a4d6a0dbc5e900163ef4b65820d1392291c1c481ad1cde3c14567859f0e2a403c45b88bb10261f3c93381b713e602ac84b4f05948e27241a185e9001608342fb85f10bf61de4562866f0cb65b348a88f0503d627cab66c65b1cde00740058357027a39a2b65cfbd2d930edc2f4800b06aa08741e9915106e6083c15e825f0dea5aeab63cff125b93bce1d287269cdf3bcc487810d1cde04341f283df0b52143c2f485fb23ce5b1aa97c3ad2a5d5b1e93f8726ad7f258c8f38a46ab6f0f7c1f295b69cdf258c0898e6f148d5af61d281c2ad3f16a42874e6facba39ba9bdc39326f55a6e3949138acbb0f7c1f287232c4b169c287551b883636ba779cef306b2546c77981a10ae627242f885e9150e19c403e95eb8cbe36ba779ca331de629ac19f95eb0b4e4004ad2c5c52b4a))) (q (ReplayFast.packedGroup 6 0x2c11593e5131508ae00989450b62166411585cf10de3f147e484ab07c20f8c1d992fd01a212dc2e0921d14c908ae00984c314bd002eb55800b04560fbc2af88d687df08ac2a794ef0456153c1f781392b6d0fbe11585c70bd217ec535872711c24ebc2d685c311a20fba256c81d25b90fbe1f7822b0a9e0f8447988dd06fe4b7448b881c87df274c115c0130456002c4a283ef1466004c115800b128a0fbc53b859712e621c47e89037145a0f7c1f285a91ded0fbe009822b0b620fbc56785cc87df002c009822b128a23e49d7422b801608ac46b834b2c762a7c99a422bad1208ac48f834b2c8212ac1f083e3097213241f78a93095a23942e089ad27ce2b0a115d3af12522384b1d85d1097217141154905904e0f2a115d03b01564ebc25583e10b8212c406892b1098608aa47cc86f1f9217042e28904803b165cafc400b8b32004c0d6800b134e21c43e4929f003a25fc47c84911f4e25e4470497f8b8e004c968897f13ba3bfc516401d835a004c005802d2b3225fc53b400b8a9e002c2af95988017007400593ef0c1e1c8c09e49d38026157c47c49a78b3225ce25583e107c625ca4cac55f12ff0d2c248c599266a124446749738b9a17442d684b9095925a626685d0925b459c43849298272597247ec37f11f9245e7e48fc50ba647ac91e4905802623e44c58aab14c923f619e83c691db0e1487348cf8706233a470c8e100260d2c1a28a2c91c3004c47c833f11e517de068945c88c7170450a423790de17420e4c363036900661d892028027004c9398213036e00642ca81c9268e1704115c995120a4f9c54d41c98b8a4d1a00cc0130032238410985c52da100664708463042606dc2558019216e03442d8822b10de21d47e487af039223744d384cd2ad625cc03c80fc8457084c49481b6839312ac23190a3216d00664708213036e12ac2fb85f10bd20f841f185fb2b5a12dc25885ad0b8212e44768a6b266a21bc7e48fc50032072406c93e7142907260e490568033238410981b713a625fa009c2370032084c0db892d00263bb4535855f11fa4a8446e4013842606dc00c85b1125a23840099325076623744d389251f7a133455b89848033084c0db8013125a12ac1f083e30b8a12dc075822b2b3259ac513855f2c7d004e2f885f713ca17ec2f480192b5a1ca449688e109560f8400e801307c623b44b484b70b8205bc485c3b51cd923b648b88dd289a23b200cc92d121624b44f280190e520ee44b48a05869e3d6200cc3b908c60e5400e80130016006491c914c92d3084c0db8969099a5a3c43788711f8a1f245028a398b6248ca485c7290e5e242a4fcc55f25e925a610981b711c2245c4b48a4d13db16c49a549e58956118c4aa8271076e0e5418b83d2939f13344dac3b12d5125561db903291c32384496d68708c524a625583e30b9a173c53584b928ae5b6a470c779042606dc5628463072a0ed41e98355042606dc49488bb109a255449688e092ab084c0db892911762134009800b08c60e541da83d306aa02346d18079120a24d62d891ba925b16c423349298026002c2318395076a0f4c1aa808d1f7a1de44948da300f2247c81b88f29253273c81b89b491cb12ac1f083e30b8a1344256447d89a2515a231c9550ef22a3411b8213036e118c25c89e5151a11f476988710f9221bc7e288e512d216c4919893513da24f400585e9041e24b4a6e85f10026157c1a289f9011a24a403c8e631b3d27e61aa821d1e423c74974825e93db3b4c16c88710f922a34734895492f30434b2e48e5842606dc23184b913ca2a3423e85991da621c43e4886f1f924a7c47285c10b8a27b4555897891cb084c0db859908c612e476988710f924a7c43789f909560f841f196cf01d612da23ec4ab07c20f8c47288d70b324a7c43587c901a221c423e84b692ab084c0db8a8d08c612e42d88a39125a25bc2cb85cf10e23f4492489549da7118c25c82132c5a06da736c34f23652ac62e0854c95570ecc9944a8d8b520e5c00c939a847b1cbcb4c423784262a7c0db422f846e3c1c117823c944317a42fd83df28d927969f289e49403384474782811da5279693989e508c612e410981b709560f8450089250b660ecc3bc896f0b2e173c4378fc91f8a4bf40e5921d2682034409f969b12b9280610981b708c612e450085b1147128063bc89e588c612e410981b724e627941db83572d75274e1d89233134e2884970493593a64a7c49a49e59402279253ec3b3277928e62cc802d256639b24f2c9e513f316c42e7886f10e23f143e492b913f248cc4e94a018b32279649a8969289a24924f0c3992309275e1f083df0cd6022c23449bd8e2226e6167834f218523462af81b688cf157c2e64463842606dc23196db08ce3b742fb85e927e21ad2233c8d108c626f43bc89b908cd26f6468960b13c923462318213036e17c42f488d10ef22b1433896e11c66153c4de8a010b6217244388fd1206e46ac4eb49bd842606dc468877908c65b84719854f0bd217c43388ac5137a2ac42d885c910e23f4481b91ab147126f62f484630be22344338869f0ef20d541da800b00325afc066896f017e388a468c46311a1119e4f08a7d0d2e2a32231c5f70bd23d1c4de86b508c63cec55584671e712aae2558f3c88cf002c00c80c90dc22aac4fc80bb1c45118e4de8f470426) (q (ReplayFast.packedGroup 6 0x4f649fd89fc9293238c1a589d8810302040f082e19d5a0b6e1408e8881031edc16d80ab05c2368c4a493930672078c0f086fb04ba3a5c7448eab11be01ec04049498bf217ac35a42e18bf217ac0048011011e023435a83390cd6554216dc0b70672078c0f3931f2526248416d82e121960ccc498872924d10b8605b81e303ce4c7c49081e1027e057c4ac85b727a602dc1c98941075658540e542db8f6e4a4c8d980b70672078c0f3931f03c224e48c3808b12920b6c0c8815f032e25642aa8e9305c2397a16dc38712420ce40f181e703c2432c362893101b209ac71f82db14f9461e3db929323660ce4afd47b7a3d63a84187c1e31d2e078474481e3211e08b400480110462368c8c7830f012202348c491871ce23aa4209819b1d4a3a8c02a85171caa184c3db51eb83c60784af48e96a3830eec16251b3935e02dc4934073877609c416083a106f60b5416b80730182030c00f51a3810e07f412e4f9f8e46468a7b3c21d1eb13d767cf8f5d0e763d9a7cfc73d0e863e7a8d5c7471ba9469e3e3947ea303558c437517784be08bc4d75167801a000c063514da5f2072a89bc2cf06a60c22883c59d0172598a873c3ab27824f6a868c3ab07063eea861c72327524fea851c4c90ba1427e2ca83ab21031a7c769507b89864c42831c4c30b2a5a9a82bc3bf156140062dd95bc9fff4d4c40e4fe5a84e12c409f86bd21fd3f660478da49f97154c0a383b305193e8643784669e8f154c2e64ef3872e16946cd8ef3037d3cee2e28f1f83aa51844bc4f078aa64cca77fc3ad06963bde90e8fb9119d3bceb518a8d1fe53bb62d993da9da70e1491583c89cdb1004ae54e69875a23f2039c2710576405c039829881c709c406080e324c9398e34193fa948f0e0c5234e339fae207c63bc10d0f9251ca584c50b25e2141a567c18f0f8a0f1a562cfc90ba52b0e26f90fc956f0eb41bf9566956316fc869800b03a52a7e35e90b6953752840e54a938f923f44a398fff0eb901361d69324804b0094118804d1fca086214ac291052a0dea546c09f007a002a541c1d506de070253bc723296e4fea535d397253d29962d185bf074a06fc6cd92cf21a6074c04f800a94bf0d847504a5982260cf49cb81ae94a716ec8a54a4d972649fc6504a418dfe19ca005c00b1fb128ce00593ba945b002cb024a27801658ba510c00b271d286e00593a6942b002cb0740e180160382508c00b279127ce00593d682ab002c0aa42a380160a8a4f2c00b28ed2776005918093af002ca6049d38016483a4e1c00b26c126b60059458934f002ca08499d801644da4c7c00b21a1262e00593b0930b002c8bb497f80164ed24bcc00b268925ce005920492df002c91346a580161a92368c00b0da11e9e00592cc8243002c09046a380161a8a303c00b258904c600581308bff002c7d0423b801642020fcc00b0bfd007e005801e810318b4026823b04320134303823b004a1fa43f587e10f4e07e41a2808092bb25746d484171b4d257621884251d8125164748a072676284249ec5970b624c942e683632bd924a62cb965a8c17002c3054925924a24a465d8693198124a634f86951a71249669d8cc30d2e351a48fc6150d61245e37c86b2906720cc3ef48f9806e01740c8808e91e7178c39b48e586de06fa470c3ab070616649e281b491bb0cf4ad248d189be158c28346218386142428585fb808248922f8cf551f964e422f4c4cd20f5118e005829f0536027c83143e584e20f8e1dd837a87c3102489c43df872202fc92d421383d60a1a0dbc1b716160cfc58441b7868a0d2c63b40738016188484f4031800e441a016cd551a6e54bc6bc401383560c4c0d2400b842606dc016807300160f841ef85b100260f8c1f2854f1c66263c48b87c7254e00c4b0f8a21021a3e9a1f2c3e508c500c61f18013042606dc00583df254e159c0998e3327de00c2231c5f123ea034423143e58e520f8c00583e107ca17a22f8c3e3002600b4005898f0ace38ca2f4c15f156112ae1bf968087df0d4c8d343e38026084c0db802d00e6002c1f1898f133a156ca979689130a27cc4d643e387c647d406883ef08c6084c2a881b688c7084c0db80730b6248f4464884d09560f84b5c85d087df084c0db807300260eb4541855b07de4c921f1c5f10bf61cdc0098073042606dc25583e107c61cbc541855b0992174443792a51f92174c97e9391027e0344231952713860d24b1d43ef842606dc2ca8a9a802712ac1f0801309a212c406888d128ea234425583e300261344a2b8073075a084c0db83ef0bd2235e2a8932491a30f84255801309a212c406883e328ae002c4eb8073005a26744e1860f86925a2a2f4c213036e1664016800b07be0f9494589248027084c009878687df00b4397899c833b07643098033248500b60058f1f00e6067401683830b3217a4005897310de21ec7e2882707de1244b249543077a055c19c87292366294a0cec5e9033a01cc005968912de169c80085c312ba54bc4f9893c8bd317a40ce800b07c20f942a8961f2a3a25722f4c54f1c6601cc0d68383005a15442f485a70c1e4fbc8008723021a170c5208a1b1f4d17a600583e107ca2b0ca8e803087df169ca73422b859e4212039c073033b479c00585e90bf60f34779969e80e701cc11581b680e7002c00980730aea067452c422b8026) (ReplayFast.packedGroup 6 0x1af4503499183c6079451a8a5b154e26441bf9543075a510440e8ff1141525664a089392a5e256254bce151c1e10bc70b430b85fe0e7c0f281e703c202041a9830b0541281e0f181e5238127f65038a6d2882261a4f4c37f20c52606776891b81b24032378c0d90a05111e77a8edf0dce3bba185c763060d0bf61c1859d0365064e4c085630de20bf40c98f0103c20eb4185419383261bc448d83ad069627a42238383078e207c3e48a96888f0eb422389fc93d326040c98e33073627f40c9891b06960eb43788447a69a2ab217ec193130217ac004801b0bfa27a44c082fd0e5216ec2d084df14a64334223908911a127d638889f49333134c87d42fd867226042dd86f11e023d9c17e84df13320794467881d26a64dc44d44f67867226043788fd7021a0eb44678a47103a15e48f84f0183262604719c5eb0012006c2fe89e98e4e04f47eb4193930227a41a985eb0bfa1c9c2b585bb0b4223447eb81932422111c86649e98de226044f483ad0bd617f439383831c66293c19f83c3103e1f247eb810d2cee16745564e33875a17ac2fe8727070638cc1e449e99302078c4f4836f2c350c2e2cf838307920c2ca514ef7816e4b6a63bc57121992afe03d8442952f2ab42ce838303ca07840da80ab053128f61a88f6686171c4440f8c7706151c161838705060926661d6838303ce07842cf8a972746291a4c0c6f1075a17f42f9873703c6079c4cc8339067e0ccc197813f12ba0dbc1de89e9130228f490e8fc729b527a60f381e127a526661d689991dee2afa4ccc3ad07060f040f381e10b3e266454b8a470e221c540868a3d06160c341a9839b13d24d344714999875a3bda4b5d21d1331257e94890a68de325ac1c286f111a60d2c1d6895f249a25624afc3ad12be25ac37888d306960e142dd85630b42137c1e3881d26a624842a2c16b265e129c2a2495f92d61bc446996b712bd3bee39490fc95a320747e48fc5151d1bc64b585eb0bfa1bc44ac815f15a224841d58efb0e4e24e419f925b1d0a257c804856b0b76164c90888d1088e482277dc1e303ce07841a9946b06de4f4a742c5971d030e1419f96c7206d2b4637892c112b11bc64b581e303ce1bc4490931f23f2055c1de835312be0cdc49c85970aa23bea378cad106a61bc271fd0472cf12b462db851312d60e1471f813f07564f040e542e1a19a16848ec42db85c2386416d8e0a959756f440e4a97a93e0f1a547d2fd299e49aa525d26b1321290e2d9855f1463165c2e649f5821a3f5a4f7c0b7035d278e7dc954293ab16acb5e44ad876a12b24e8c5972cd926ce38a898092571c5451a44ada44e12b248bce811d0912b625681e503ce0f441bd44ad922e0f4c25689fd125627d434989e292931dcc37185ce92570e4c4ea89fd072e24ac4a481e303c245da4a4c1e303ca079c3be86f513de403c15e88b10b6227447e283b1159512b61e98949122e17ac2fe81e106fa0e4c1cb8a8f1462249c4d9859f0e4e12b48078fb11e0128c634a85fd2aa253e4518800903c2005c5258a42946317f4aa894f90012078400b866b0efa28c449c925b148703147804a3183c2167c54b8a431462156c2d882db0b9a412498d4a978012078400b80c51e0202dc54b4acba51a1dc2547c96b139a5544568866b0efa2a3c565855b2dc92b46568869715593c0671482811e013ec60558fb111753c467808f11046237323b0c7150ec1245e80c8ead07a20e5c0048017018a245c70589492365245e2fc85eb122e554292dc71512d5490e0f281e7072a0dea525ca4b0e2a2b42915ca430e2a2b2a913c399203125760f180110036079c9fb816e89eb257427a52258b4a5a32907c3a1019148162fc85eb0742480e35894d8a247126489151eb81b22872223c5eb0012111c1fa4ff1877654f2498cff111f91fd64b2944112610f163fa83c4a3130e24aaa5187874a406271fc5f303c617f439b8332952f381c1718e0c8103002400b80810192382a08dc7b5023529f64ea871513f926c64778715123525d64d886c51fc225c24a4d1eb1d41243e4e6890f136512b64d98715139902063db84ad017626ec4a48081038a1b142568fe10176282a040c4ad017602044c892c10b8a3f9c4ba83551d4125d625680bb11c5252625680b7017602043db80ab20962a5c4a48975132125261dd81e106aa252417049758776078c0f28a7d207625041d9897494fb2ab452d9623103a0eec53e4a97817626ea4bad3392a7a2072471c901152e4cec52d46f1aa5e24e2281d389079512b604087b7135e140c1a8835513aa27641bf86f111c6412c4ba84ad14fb078c0f2953c91c702043db89af0a060d544ec835113aa0dfc4e883a9078620747e488e3258254bc4f449858a220aba471c9d1272225d2378c3bd077625d44e880d92d15140e75080818f6e17e42f985eb0bfa079c19c8081135e140c47183bb1292276437886b3067e27541cf89848de3078c0f295510de20af24a4c5f90bd655441e98399122d238e040833903c6079c471897525820ef419785f30bfa1cda471c08113a203640e286c51c81140e040833903c6079c281931f12ea238c19783bb13a21b147f048e381020ce428185f30bfa1cdc39481e303ce4c7c4ba815f219649a44e845038102238c19c80ab03ce07844a4834513aa0e4c18283070a06043438881c11256))))) (q (q (q (ReplayFast.packedGroup 6 0xf2425682ff14f912b606683a1297653621e7c71514510bfe40f8fd1249224aa0c9c4ad14da12b41ca94d912ca2512066c08103c6078406684ad072a006ca6c8945079e097c37c8958819b006c04087830326250400d8a730722167c52d80cd05fe4c4c81685f88327006c0c945f983ca0784803829d14521a0c3b040cd8bf217ac004801713b203348d786b9237e3862240c4d32199020635989b7003627340408927075a1202040c8cd074e406404048cd8036273435989b7119a26bc8c388de919b09fc0404481835a1acc4db81e10eae167c0c988df138a26bca588e891f62207c14084808d671acc1dc89448d67006c4e689710d662714a56890f136e12b44668974921f0eac46f89af213e26ea46fc38503c23b4c1e48683103e53649ef83a1124d1ace4e685f90bd6237c4e5890f136e064c53689af0d664e1a487c9cd03ca0784256912d072a29b414d80ab124e1a0c89e48df91be1df44db48df92e2243c46f89cd070a064c1e085eb0bfa4efc4df90fb23ce158c37f872706c219d2487c1930bd617f4941890ea25b07940f0912d095947662af9082a38307ac17751bf94e61a7c52d51b384d6527223fc47f1c1d120eb14847f090543961a190e4a35f27644a080bf14b5466e2d890d8a30f166c4dd51778c5a009280cc3a12031448e2d990e6a1f31c54a514f9f9f8a3f242dc8f9f0395436626696a4a1971cbc7595089a3ca59fa7f8c5a50012005c0df920f03793f8e09f941a9f9b1a4c2cd83ad1da53f1e26786b68aeb15d4b464fb9899e12ca7d8c5971da53e7e91693409ecf137c2b185469eaf16eca834f05877e55fa780c1ff26b5189e3139304843f087cad44ef78ad243e277ac72f243a1564ad04ec984ca00e412f48359d92074a126d19b106901b6036824c809301243d24eef88ee13c276fc49d057d20fe34f883e9cdf0e949e84e4d820205d40a74e33807246ba70ec5dd08ba15da63dd2d120923c1a637c38321052b4619f897a955b0e0c40e881f1f921f242e9817703652a9e16791be952f5b8c7114a77876249524eec3bb13b929b600d920494cb159c7cf4a598b4e29da46ec37f11b90f7e2ce83de94ab16c491f4747884a1d1a415c42b10550c8e1ba832280af16cc02b4a53806e4c02525c56314a528d68c38a64940b0ed450248d18b422342516c61721b125fe1bb897e850b0e1c1424a27877656e24eed4c913b9274e2e089d2943b0ea4a5c4a1b873a289a505c9c31435281e05d92ac8e1f0b5c38749fd93fa52b42cc85950af2164c5c88a072b9e322c2ae85d110de21ec7e48fc5104e3bb46378a0b07660e940e6932901a2325485f847724d61af485b939a941732141d588fd23ce31ea503c59513fa4a849f38c949407137c2b28e6c93fb52b42cc85950af227f45c88c95161e137c95390f50ace04b493986230e4627546428c7b00820eac19f837f07ea453409f8e6c93fb165458785950b322e449398c85295a0e94903952f18f5278ea88881c934747dc4c8c86f130f3f14b3f497b9cde17320a9c2d502a6432a16ec2dd102925ae35b930a92cb1be41e7955092bb2b4496e49598bf217ac90149518c2200924a6c59d2cc5251692184ac91a73f8c93648af877a461a00dc01b11a60e942d5801727361ab4a6c401b915e006c3c3492187060eac2d99217079203c47e649139dda13343d049018b32593a469c01b115e234c3c348e98b3a130c9fe88e38b624aca46cc3a31e09234e17f808103ca07841d186ad054123361db9242915f0ed491346c58b62006218dc3832d390c661bf85e8861f4e940fb430b875a50220f3c3892625006e3bb801b230e0eec0f342a98ad24d5a0f3c01b230e0ef446988e30036461c1d382a906960c3c1e5881d1f8a079c394934124b225ea0f3c8d311c6006c8c383a705520d2c18785f90be61b742d181e303ce0ccc4ae856306150c3e4d185b923d6140a185c3cb103a3f147e485bb027e1b14a6d897b0d8e448c52584c51ead0aa648988e9288223620f3c01b0b7a079c4a6801b230e234c1e083190672238c1d384ff128a0f2c40e88231f8a1ebc81d90cd015612e407d80d912d5079e2fc85f300361b7446988e3074a461c0f181e703c20ef4362830f0e520c6c183830b055225ec501934106fe278a154c2a91c990c3e00d9187077a1b1446988e3074a168c3b486830bf217cc36e83a703c60784a2e897b11d228744668a0b0b720d2c26290351d423acc7588e891d2e1afc361830f0e56184445748ef8ad25a32471cfa90035234e3bd87770036461c1de83a7077627f23fac0bb252d0f8e9ff93fc86170d2c19f88ee80370f8c4a883e306161dec17f800900361fd409e8a5b07061dec0f281e111c6240451a8a591dee0e8c15087631fad1fd63bd85a30bf217cc2f585fd11c61c8c2b188d12d1a28b21f1c30b0ef60bfc3bb85f30bd600241f1839f0fea02e44b28a6d098a384c26785dd0cda0fd454b8a548feb078c0f2894111a64cc41d6881d26e224847f887f487c7002400d813d03ca078404083a305421d8c1f180b912ca381c70e8e0105ce28a21f1c95925820f8a4b2c1e503ce599ca04430b8ef60bfc3bb830b23f202041d183e3132124e61d5940887c707940f0808105421a0c0f38939130e0ecc1f189fc92730eb4a04896512722484262833f2d1616e43fa903501a2) (ReplayFast.packedGroup 6 0x5a2cade8a1291e316e41d588f106fe0cfca97914d121204fcaf04a738a9e15c42b18a25a30e242250dc6df13af0f043c0489d8076018404747f58b6e275c04b96588f8b0d2c99887c528d10f961f2912d13ca1fd44a584bd209624cc36386590dda224c7e2943b2582256a3fac7f507ca213e1de8a34900304740aa47f5a37e44b44b683e50fea22742bc89e5152212f42d283d9100227fc1d0905d018241649a181bf217204c448e86a300ba01ec0358da89003412c512869726411fd68df83e5225a25b4427880112fa27fc34b904b0fea28924bec5a50742417406081bf01860ef4466489d93ca2a4425e83d707b6121c2448697015641744ff43e593ca0f5c1ed898d097a0f9486289aa87cb44b449189e5131a0e9425e83d707b2196450d843d103619641d284bd113a22acae186ed0d061a5c3638e6f12ee25f43888755067e260c16783e4943715841e688da927704347f8410387ae0f6c08143cf943629cc901896d13ca252c2d083c10b7a0f3c46a8f3b09be29949a9893b103a5572901c5b90b3a0e0c9014a7392a629cc1c185b924070eac1ee83db250a0f22539c38313ca29ec1d583d707b215e41e4881d10463f247e2883d039604fc902920314e649ac9a085190dc210f2902c9e5099629ea901c9e514f60eac1e488230f3a525a50dc9e523e2288c50d51f187ae0f6c4c68993124612f40814ef79dee168c3c051eb8ab2461a862c3850b3643128f2c90f037d46fe1c2859b222146be1f992c8a32f0d2c8835187875a2172896c4c5101521761ee83d90e5e48742da885ca2230f5c1ed84c5218b1a4c914925ea13f196c03c81e9049121664ce88590a41415e924869f205b22e4425848ea0331f24a3e4ff18e463f5a405c3d707b64ff42ce880a9fcb1a0c737452987ba0f6439785289f630d2c4674a138b720ecc06880d914b6284c5318abb06964cc440e88231f923f143f881cb0ee64d0409f86bd0e52549c46089c11eaf084432d8079048d3cee46a895b128654bca03893a9e3f0f5c1ee83db0b3a02e442187c7108e4ff424484c514dd3bce47b8fa9128538ce8cb848895630f741ed85830fba072a505ca0b01a207348fa87db0e522324a5f84cf151b1004893945694fb04e47eb4a5b87b215644ec8a5a94e72a647ab923c94db0e1496e4a5b87ba0f6c2db8559102e21644eb4a4f8b361a4c7694a33825a259a078c3dd07b6160c3ee87d1039a03c40da4a1b8b72286a514c40112b5288e2cf859b12a5040e349810294370f741ed8a158b0628464139622941710047f249f383d6090a39ec38528421cf496e49e58b4215bcb4649d99316410c462967e93af0f741ec81470a41274e2e19210939b01e41a0818e93970e4c85049c58e221d524e1c55f2c810b4616885f6937f174495792c293774fec391820a878b0eb41358381078926de138837105aa0a6c80b803f003d26ce1dd821d057a25741bc833905bd26c6aee8d8090cf219c0db491b8172246c9ed49af992a319c34b8c9e935b25644d4d04903cd269e2cd8934933b0f6c1ee8816931f0eec944498b8af615e4397851e92f30e942d5958892eb1c6c09888bf8c0e087a241c6ed117e49aa23fc5a30ed10ff6241847e849b016420b824d07f925c62df86a503a51bee37d903092df0eec1aa92888c23196c03c834d242a1bb40c680fd0492091c3aa87530cee1b0c02886112d6925ae1da933d251e08741bc87292abe0af24b2c79d0fe21ebc32d807925860d3490a82810491257e1d683852d12165c1e387430e924794b2449598b2a24d24a4c3a52c3125160fb8d2e9283007c09e80c1218924ae412884d103a3f141d685b10b2e25247d84839812a508a1fdc05910720fea33ec4cd256919ee33d867c924f00d402d90a50332514a125c24b1c6500260048f3a921f002454648df8012415a466c009156101ce0048072915f002478f47b780123bca231c00908c5002e004800a8c17002430547a7801228ca3b0c00914351b460048a0a8d73002450a46b380122842352c00913e5055600481548547002415146a380122792303c00913ad17f600489d28bf300244e145f7801226b22f9c009134d17ae00494188b0b00244ce44d58012263a256c00913150bfe00489788477002435241f980121b420f2c0090f4d0486004812083c7002435141e18012181a098c00902610666004896e832f002411d4193801207e200fc009003d015602a9110819b1a0c9f540098f6e0022040c58503a5006e1bf9642802f156cb4440098102033400482ff032600462e3878280130bfc00d8081019a078c004801103c212b42d285bf0bd6065c0cc81c103ca454c00b896b04c1005e06680170df253649cd41e583c600240f2801103c2005c26a808f0192098437d829a833317ac26982ff0102033400d81970b7e00240088ff103721adc0479392832f16940c995a30b7e078c0f081d312be06640cb825c8bd7020406682ff03261e02256c5eb0bfa07dc393922b1d610f3e2b08ea885ff006c45780cc80370204066819305fe006c3c042ff803603348f38081019a064c2f985eb0bfa1c9c2568eb105fe26cc1e78eb3075a0e1439b90f513624d04465882726dd12b60f18a731352293c1bf833f2aba16e44ae881d299a288c7e486bd0bee4bf217fc0cd0102064c2f585fd0e4e3ac41e783ad070a)) (q (ReplayFast.packedGroup 6 0x16bc290904310e617342cb889d115e26ac40d8a74915f0f641ee85af0a42410c43985cd0b2a264c2d783d907ba148482188730b9a16544558a5c90b71cbc42d48ab874a14a244ec3cf0b5e0f641ee8521208621cc91d85cc90cb0f641ee85af0a42410c43985cd10bf16544a947dd87b20f742d7852110be1f74a6d43cf82060f3c4b045f78262436a243c10d026e04940c5813f0bed0f3e2da810307b2121c4cf814713b20f3a243c103090e2b3442cc3a5108b0ef4004481b872e14a61dc8008890f040c55085c502061204534937313e20e841de88ae89030e5c1dc88ae87d70ee4040915682d3124c4464103890227940b4885902062a0493991e712123cec51f83450ef62b0438a83b507d62704220c3552d7d0fae1eb83d900fe197c220881b0ea9040e0b48859090e040c1f589e524e6479c29488650aaa0f741ec872f108a147c1d9885711b6260c451834524e121964c693e711f514a64f2877b152214a44d54859890e040c24089e51296256c491852987662112243c10302d20fac24096a30f6e04fc4ad852920862314825944f126505a6081848102d227941ee83d914ae298c4a185550b6a1cbc28f88571146121c4c491e7145621641d38a3514ea47e438a88f710b70d143a8485982d2120453189e5108a295a243c48102d2298c2da83dd07b2279452b85550e5e147c82188c526810fae24085b50b72256c3db899a820705a40818a5d090e0fac08183d910b2155442e89d9132521664f2810314f5121e1f581ad2d4604fc42c885a87d7040c2408a988207167444e848709021674432889d0b420fac853877b09722b043be81031575227643289e507ba0f6c2da885d10b6205c2aa813f11865a8cb3f898c90cb12040b489e514ae298c2aa885c90b70f741ed85b510b614a242ec3dd07b20f6c2da872f10c9121e24089e51502121c4cd43eb8a9e167424089e52d4604fc42e8a810ef612fc1f58ac090bb16d41e74847812a19cc6d744818ac61202243c4bf0b7216744fb448182d2227424092c1131112060b4889d0b72121c52e816914de279452b84bd108e29d478f84811de5211e1eb83dd07b6166c42e4487913a05a452e889d02d21ddc53a85b913ca295c1ee83db0b36210c42384bf0b3605a41eb83db090e122434f80ab13b6417405c8942913b259c0d685a522ae1edc3bd8915115627944b6898d1356166c50d8481113925b62dd89670b4a177c45589e5035a455c3bd89150972367405583dd07b616e44b689770b361a4c8db49779522120448e496da4e6259a48ac77d13ca2a2c2408a331229259e4f288ab14261df442c877b14e6259c4b6810313ee12042dc8a1492db22ac539877b10b20f5c4f28a130efa259c1ee83db12da25dc240848711aa211c95d88430b7247c24b3cad312ce0fae1eb83db07d5284e3bd8a73115627944a58a910206284a539c4b921f5284e3be8a8a93ef0f5c1ee83db017238ca455c77d155222ac3be877b13ca29ec557895310b2196450989e514f615844fb880b0b720ecc55888c3144b04fc511d341143f1ca43fa4a1387ae0f6450948ab8b4a16ec2ef8d9d13ca29ec1eb8a1f0cb215844554a1fa4e6240a455cec523723b8a40dc81b1155286e1c59110942b247495d89aa93ef264c95d890292ef1a4c3bd896c90bb1a4c8eb485982d221643bd89430b3a297242cca2312da167455743cf87ba0f6442c4169879e21740b48aa9075a21144cc8a98879f25dc42e8169075a211454c856325820f3a4bbc97710ba05a44f283ad108a2a644fad0f5254e17ec931497782d2240c42e89e512ee158c2404977a3d605a454c493180f62b3a44ec8db2506260a42ec9e502d229ea405cfd10f9251cc4fa8fe88feb16ec7b346a3956214649a043cf82d20f3c4c9448182e212021f2c3f511a105a61f289e5075a05a44058a8b108a43ec55d416989a627941f28a8b02d21fd449889671f522454240c561113905a61f281690d461204405c4d30fea42ca351c1690b420f941d686a324c64164055880b15a6134c4f28a9121f62b04422c55510b9202e3fa83d7108a25dc405883e908b166c1eb83dd07b616e4422884b0912202e25c90868d47279440586a31449202e491896d07b60f742cd85b914291a8e2cd83dd07b6286c2dc85830fa24ff2240c9a515a624542dc834b11e105a653985bf0b421fd41f289e5219a12e4405848115162b4c4b3904b23ce287c93c89f720b24d0c1d08915217206fc2ab86a3128205a455d4f3b8aaa15844844159a57a056426f907494e71fd41f289e509022b4c545893112ce412c50f927913ee416444e8914944b289454844818b7e1fd424048df8742417406081bf0186237a512c93112d922761eb83d900f636b4762889d1d9d286e498898c91cb04fc08688e503a524c625f880a920b1c5419f859b201121062dc88428feb153c3fa89050ac6210451283bd069647ac1d68a1b146a479c5608a3f0b3624c481b4a1b875a441c4ad49058a9e15ac8fc8841a30e266a3fac5b90a9e15c42b18a250fea0d2c4788841158123c61ee83db0b364a1453648418fea0f943bb8aba87cb27941f288f10a9e158c53983d707b21fd454084bd0696196421e8905108123c61f281c5079e286c93f8fa90b4604e42de88f1210d284e7628ee322323b3a478c6df078223c4998834b103a) (q (ReplayFast.packedGroup 6 0x23c42d6878691e30f3c08185ad14d223c4486894b159a2adc0fb8a4492970f3c2ce81030b5a29a4478890d12961f2440f895313e202fcb6b4953820616b453488f1121a0eb4b1888fd1489252e1e7859d020623c448691ef26aa2762481c4df2b2123c608185ad14d20f3c47885b90b6a267c55a93f31432210455048f1820616b453483cf075a23c419c88cf103a3f1491e921d0e52542c55a48f1820616b453483cf11e2271c1a4890312962074467494b8206267c2d68a6902e20eb47e2923d243a1ca455a88f72219240e08185ad14d223c44e38349079e0e0c1d6914d119e04fc40e8fc5247a48743949509156923c608188f11432040c2d68a69079e0e0c1d681f721ce0f24522899f103a54bc0ab8fc5156a48f42e1947891e3040c2d68a69079e0e0c1dd821d03ee2914478833f133e5334abe86bd278d23c610e81030b5a29a41e7838305be2574167896c8b5b040c1e785ad0b3a2a822d6c3db07ba040c1e785ad10861f1c0fb8a4503ce2a822d6c103079e16b42dc85b5133e2ad495d890d03ee29148f781130f961f0c1a2942f150a1594200816b24210b4e27282d290830ea4a0443d78e761d721e7c3d7020621041e78ab49083040c1eb88f1133e2104566896114b6266a1e7c10307ae25844208acd074a16ac1e7854f259e42e41e6890d0ac22a1485f85c1080211dc908816d003d23c608183d712c2210456683a5079e153c1e6890d0ab2158455a8903150921061eb810312c20f3c3ab8783129624342ac8ab511e2040c1eb896123ce29144a988412435252e1eb810324e62582420c3dd07b6210246ac087281a020c00f41b9837204dc0e8890f05fe019c4e943d787ae23541e7854f0ab615444a5895b1452137c0af95ca91ab0f5c1e7855f11a9278e4f194b093b74aac9ae499d8c76250e337891d8c2e185473748658816572a1ebc3d7079e153c2d889db10ca157c48e8aaf0b2a49cc53a90f5254e137c1ee83db23ce416452890d721de0cfc87b89ab250a4b72432cfa9079e157c2ad83d713b6153c47d886511b6240e4a1927e90cb0f3c2ad855f11f6137c2d8854f0766240c2ca899d118621924edc5cb0abe15447d489088b97154456043d7879e172c2a883d68d470f741ed91df0d45270639d877087af157c48483d715311a8e1d986a28b97172c2d8859707ba0f6c1e690f506fa1c44917875c8b970f3c2af85ca934b230c4b3c7710ee61ca435e8a8c9287170c26f8125026e074496981e5003e101c4e941d18b86137c2d481d1150644d40f248659df61dc22e5c5b10b2e0f741ed890322fa269a1e7c8650b960f3a457c4c314b921762d484df12cd172e2cb85ca887f2b1c2e643d78b2e416493180ab128627aa1e7c3cf10ca0f5c54c85b114250f5e4e088650b6221744ed89f712ee0f5c4c989ff09821de44d243d98e224dea1ebc8af12060f5c1ec92a1087e29ea4fbc85d13b6217c4d58aaf10ca22be2ca88ae93b721942d889db14262aba4edc9c110ca21744ed8a15075a16c41ee83db143628ac2ca89f69457240c2e8887b1306209c47e8a3694370eb408685ab0986240c26f8983146e0cf447e881d10423f143e1964903161ca409f85c1217e153423b840b0261285643285b114ba284e26189ff8b2a0f741ed89f7a2fa17224edd27f10b927064ed886510ba0f3c4e0812d0b620f741ed927f14ea4aec8ab89ab0b12164c1d98aaf102e230c43887730b921af425c84bb28ae2a424edc3c110ba04b493f81030f0527067d48ac090cb21741e7886491e3217c4cf486582062ad443288f113b624341a58345138229a24edc865020649cc4c1896d14d123c60818acd02062ad443288f124e624341a289c19f7a2912478c103156a219453488f1133e170c4e091e714892706081833d1fce2432478c8f1103a22c42dc8953133a230c39e923c91e316e41ee83db12a6210a432c1032582267c2dc89c114d2219456688f11541219608189c10f0e040c4e08a692582267c4ed88210f8620747e492fd01a227dc1eb927f09fa21924fbc103131239bc87a810d0dfa24340c7806f29d5276e08192dd2aba0e044ecca452c6227c24e0c36b0b520f5c1ec85c1217e11dc098816d0816484427d8ec093373ea4486498d8aca43f24c4c9d50b5652dc7374983827229644ea49778b863bac1dc903b24fe243c0e949678aca142a47bc16b02be236a457c3dd07b616cc8bf485f8b86120242ec10312c2217c42e443f899210fc2e8883b10e5217608189610b9716c447b43cf90ba0f3c081885f12c10f3e1e78fa90b9622bc4a985af11ed22be939812d0b96254c0818aa1020629a42d488af12ce1a7c82c89f092db0cfc522496787ae0f6c816958a915f040c05580bb03860e844f845cb955e04b40818acd0b2a16bc26183d707b622bc2e588711092122405d89ff074206ea457c103159a16542d784c307ae0f6c05588ae92a7040c2cb859b1541250e1eb83db20ad248e1dc85f2913b0efc25681ce8fbb1ce437743cf879e040c486885d0b2a240a1e7c7dd028e0f3c49183bd28650f3e3ee8147079e22748c3813f131224ce1de90b0922b165c71f903691ef0f741ed917e913b0e5c8568147113a264c2ca885c913b04fc44e9154915f17347ee8488913b182c03383d707b23b0427d8ece90cb141476247dd879e21943ee83d907ba) (ReplayFast.packedGroup 6 0x51f498d94731fd24bec056810f0c121c0c350888b101220344214a738726157c1a782cf121604fc9d2806f03120634086834d060a07ec5c94a698b6229a45da92b5196129a62cb85b10b9e21c43e48a69256a29bea3e8cd694d32e9493c8be094bb13342618d7a946f16c42e788710f9229644da8a3694b334fc9688bea946f2ed49688cee9427284c2668ce0942732c44da8ce09423412c68c49c3898635f24d5c5b116d61d7c1dc8fbd1a824d2c5f68009872e00223afc9ab0ebe2d9c62b8d5b03ee34f419e8d87070a0eac2dc85f1299a453447e8d150d7a04fc40e882307763f247e287f125fa4d0406887292532230464e821100f2090c0f58cdf124309c4ab1475f8ebe270c4d58a37124247b42618b5e9243270c4d58a370ebe290c508887a8ebf26ac49089c3146e16c42cb875f1aba133486c85cf19925714437475f854a1d7c66482712ae2284a51fc9a71aa51d7e36f8b4d14c2165c52184b581e20e3c43788711f8a3f4425a926a8d1703c41c783b30b2e173c837886f10e23f147e884b5a68259b43af87030c5e182434584b4946f16c42cb8c3d15fa0e144f9c3ad23b1270e62d89ab1242357c4f98ce3138609c41d583bb1437558c8de49f39abe0eac5b594b1103a207c4118fc91f8a1f243f894db25fa592493592b9027e034439486bd17da4a6446091e7194208446a08079068e27ca4ffc4c312c1270e1c1837f17da479c6a04921938627fc4908b4d16660e148914921924228fc77685f11f92284e5098d529243286c67d8bb511c324844704a1b9dda17c43ea8bcf0f9228661c893131aa527fe2cb8c3d070a590c2618c4e93d732c42f88cc8938728dc62d49ab9356361c4e183b71b0e315c0fb8d3d13d609c4ab188b1143127ae6c38cdf18ae07dc69e89eb17d20e5c94387b9193927ae0fb95011a79270e50d8d14935727fc4e189ab0efd274e266932693570edc4d58b6b13a62b9c1cb89ea942721bc4d349eb93d63f247e29563151e09dc2d48227026206fa4e9c2b3164613dc5af49ab876e26ac1388a132302290a4d5c9d3076e0e5c52c90b90b5241040df803d13563f247e29563151e09dc113801e94b3274c1cb8ce31f7a4a1c3c68d4103d632824e9c3b713a609c452c82b314b929662d98bed0b32558c7d049d394b216cc52e89d314c7157c95b4a5d8b2e290c4388fbd1fa2296e81b8bc294b32fb467192b90f8e1f347e487f125fa03447de92870dae0afc6a08ca104220d0403c89f294af40ac4384a518faa0e443e493131af527fe4e189ff16d62ccc9c88fc910de29164d38b5e947f165c52188711fa2479c4e349ff938627fc4e18a379a3228ce9c88fc910de28ae4ac8d7c938716c457e8fbd138528a606c83af00f24cb250dc1f71a7a315c9c887d51fa2286681b859b1af1285661189cf18b1284e1db827118b635f4ab1886f12b127fe2cb8a4310de21c47e48fc51fa24e44a6d9341206e04fc394890b19dd27de62d8d19289a36224f8c3b32722036413591f50e524eb24f5c86f12b22d7a4e9cce313a6290c4edc34f13b3544443749d399c632f42cb8ac71485271e81b8cee9387316c618855f0b2e10fa4d5c86f1485269632d848292e316946cd81bf007a25c209ac39d1b3616949af813512e30ef44b8809f21a5267e93f890f2075266e11d89b68103517c7f691ff0256161c06082a301020dd40858154932703044004441876a1102382c39b03f60b3c382496d875a3eec91949618696270a4aec3b90b8a25240ea40cd8b2e24a4066906c92b721ec413955c92a7207443788b1078e28c43a495e292970d3c1c982cf241a0f3a495c33f12b9243680b803f0c4a55b41064909843a2572313c20723a6189a16fc2cf06a20b7a47dc3b3269a4d5419c95110f8d23deab1881c91e30eec16048eb9f923f14457c21d151d0f6e7e494db07b64bf240cc1eb048a1ce493394d105d51ee60f5878dab763a22351d563243516b649596228b0739ac9a743dd869e535a1edc0f10e2a0144aa4900f27b222ec08081170f9e053c98d878d0f710f3e3ea88c32682536c081c729027e242a078c3cf020616641ee83db0b624b2c8bf88710b9e22bc2c185ad0d460ecc40c9407147e0e24078481987ba0f6c08183cf2596230c2d693410e521f54a6d813f24d616c42cc88710b9e4bf406886bd097245fc2e5c54f13b516b645785ad079e040c1ee83db259621c42e592bb12b2264a2e5c1030b620f3c2cc83dd07b64b2c43885cf2cf2130c54c4583915e16b408185b1079e16641ee83db259621c42e7917f103222ec2c187d111e223ac95d85cb07224c6ca149679153123c608185b1079e16641ee83db259621c42e784b922fe153c40c88bb0faa230c93592fd29b64d0435e80d1027e1ca44ed88db0b9523ae08185b1079e16641ee83db259621c42e788191176160c3e889ab07224c6ca14899291b71cec7f448af91e20f3c081859907ba0f6c96588712cf2242445783b30762236c47b933711d522be47883cf020616641ee83db0b6245fc2ad88fb259621c4b3c88af121123c608185b1079e16641ee83db0abe45fa457c5cf0972153c4d245ad820616c41e7859907ba0f6c96588710b9e22bc08185b1079e16641ee83db259645fc40f88c307060eb4b248743078d160e1e781030b320f741ed85b10b05040e0818aa10206)))) (q (q (ReplayFast.packedGroup 6 0x35ec9b98ce094d329442cd869326e63b4c1d48cb094a34e1c66b41c794d229441c28a6f14e62fac6bd8c591a2e166c06c90f9079234fc40e882302724e147e487af0156071c4e080f71ade05cc0bd856f1ccd29ce53783850792207c7e8925f06b529be1d583a9184529a65348d7b1082345a534c59f1432540c7aa95810752207c4118d3529463b4c1a587c90fe21c44341966328e602ac0869367192a427c14e4a5192e629445f58d7b0b3643e48f38d3e94a325cc1c283c9103e3f4492f8a4592fa2f824b9c3a90f0b25f45da435b9a1a03e62f88c4e80d301a45a680090efa01a45af8b6901f2540c57340f980d22da40048b4d01f22d7c26286930b3616943db83971b3a476c57e803d0b7a0d6c591939b27320e3c0518fd51fa61af432c84b3099e2d5a1adc5b907660e5c5b48b5f098a1a4c2cd83b704e245441ad8fc50ee61af485c897286b7224c4589215206e2c441ad8b4081f301a45a680090efa03e23acd48f28f903e60348009169a2da45998b5f01f22b9c2cf8693098a1d6457e8ff301a227923acc0b90f0903e63db8afd01b203e43be8b6881f31b1c4238b5e80d303e40348758947f0edc1ca89f384e244848a8406980121df403443fd87fa58a2034c9f300d2412c50282b3021e55243e487d1117a4bec1e7892480d327cc0048a19145228147f980d10b7e01a46bd86c70e0e3f1c6b24069a8fa540c27b87d100d2338445e8fe90e220d3c0704a29a72251345284a199a2e540c6864a0598b2540c62749f380121df44f980088e0f132c38349f397d62f843498799170227cc5f08ba50bca032c82649f3a89a2ed41db8693098a09c4ab188931162497c1c58bc329ae0d6c90a8b928f333fcc068879913cb1b1c423c693098a41e4375836506c63f6a3acc0f90012211c5e787591aa630f4a3e84f70f8e33247e489e52b8a33ea4f2d39118791d665e785bf1aa651f405c87cd0f5e134c4e08758923f0e6c48f49c180f6560a48fd36d03f6521a423c0f9179e3574a818d528f671ce4376475f80f65262383c07b0cb251220a2cfad263503e6004875f028a1df407c419d80f6132c32c80ff0f661bba07cc009033a03e44f287071ade01ec9438c9f012a19ccaf547078e0e4a1c04a8673191a210e03c865b1b5d1c1e03d8659250e211a027c07b0ac219640278ee51dc60344b62891e8b5b096c04a40f98012316462785bd0d263f1c2628d9d0156311c03d80f8833b16f47e3819c891f01ec136c0d9009d06766ce80ab033a09b403d848f099612fc6bd448f809e036468b8d0d0d2603e607f87b32b85013e97e804f01f109b66b7944d1a0907d680692fc833b316462785ad184505163c0875f001207d40788c3d09a616e46a9859b0b7a1b5c4e08cc924921a7c05d88b111723f247e287fd1096536c97e926b268205040a280d101a618bc2598471091e210c14388690e0e09b40ce49c1987a354c2cd82712ae222c481b8ffb1a4507d6004875f0f02354c2698cfb187a03642cd85bd0b724e448fa87d50fb61cac3968fd1119240dc93586c903ea12fc3acc6b71a9507d60788d23059e49e4664859b14c228a4643835103f6484c74887110eb21a640fa48098bba3b123c2c0d901f61eac3d68fc9109247a49ed475fa09600243db8cfb0f6e25f44f98cc88d4316947db8d53015616b62cd954c80131d7c00485ad0d42356c6c3878528722022406c59f23dd1a862d68d8700121a8468a480999be4dcc6bc46a19ab607dc69e83a9120a35e21f8c50d0a160fc427084e30da217e426a94708b5b00243af880d0d422d342d68b6913822ccca1c88089383165c1d48f55294620747e285b113825a22404cb2326e62d7a350c80d0d421d7c4048a0512c212e426184c91432165c2e280eb0dae45248ba84b11aca12cc20284772c265a24388854f0262142a50cc4c3070a165c68683a90b624762502ca5d101220344e1c3850b2e590a404c80d0b2e00243af8809138650e46a98cc90986492434f80bb117222ec425884d23aa12324e1cd5d1386466c66449c39aba16c47fd8d230716413c6a94809801220342cb8809001220344e186a093e749e46a949c38b2e354c4d388711fa2270c81b8d229387354c4d384c310ea1ebc4e1943101fd270e037830e901b002440649ab8d2e02ec50e480d9abe2dac4ff8d7c901333ec4e78d5c8d4300243af86a1169a2b9c404884116bd20268258b328d431a840048809101a165c1c8888b8b6227ca406ca190f9221c451f4809979e0e142cb964309862f823ccd04b17691a860048d5f17da0e0c2cc89c32c8518264208d7c80131d7c0048d8710362d9c5f4859f03ee53d469e40098012412c3af410fa6d629ba066c5b114c501a6aa48d3e801326ac3af806913561d7c1dc80cd00122b9a066c597148a21c43e48fd128e640dc7f4810d07b22d02034c77f103616c408784b9098613243048069019a552469a40cd8b2e296c2af879880d3165c3508d0d0722165c1d88d650abe58fc06687290cc619ac485806914091a862d88bb50abe58fc2e6872910e61f0c53946098b622f845318cd6821f16c42cb85cf10e21f247e8810f14b651f49688d34821f165c2d885cf10e23f443e48a69021e2ed4a398fe9021a0f62087c27f0b2e16c42e788730f8621c47e887c910de3f1436f83b120de1dc4364872914e6) (q (ReplayFast.packedGroup 6 0x49845e18a5b071622c47e98fc50cb61dc45c9872912dd0d6e366815506b6269c5da8be1170203644b949a7809e49cc0aa497393ca1e663be8bea86b71edc5f0877d0f322faa0aac04f06b605542cf83ad2812528c7d989a70e22335c1f9c133073644da0aac35b009e1b340aa82a520960fcc46f897286b705546a9835b179e412c61e947d0f8e13dcae28cc886b7354c02786cd0b4a0d6c0e38d5c92e7255c5c0868917c1241610f819887e7274c94189730d7a24141c283f324020eac62749d397d62e045f083ab149d25ce9418973120b31646bd8d3f075624124b9c38507e60da41d58c4f1fa621a432d86a192e6304a1f9ca4f1a6a3d7c82c806886b74a0c691838b0b4a1a820aac6cd009e274c0aa83ad281247e41ad415593a60554366804f11be0fcc2df84d318ed274e67d86cd009e274c5e791f9187a4e446a990190fa9274e0aa86cd009e237e2d281c78b7a134c905415591be05540e38d1717d621046bd41c791be055436681c7009d0fce1f98bb4838f0eb452781c71a1a17c48fc8a0491bf055467d8d5d179e1b1c1c892011aa51a867e986590aea352a0aac6a102aa237a350c6cd009e4a0c67d8d5d1a461c543508cc90d2a415214fd04b170101b61d683c9103a3f147e4827107420a7c14d8c4f01864bf4547914701a201b4b2a48d58cce235496b49b3874256d24d5cc4f1dda34324d3d59d1a691b1626186930d89055682c804e821703042c381550546042a366c6cd0f0523deb43804e8e07536c93587030c5e035408088e585a2214a46dcbeb13a62e02447c5970b9e411c92447a18762165c06c87a11dd91f169ed911725711e868fa87d525c23f4446d46cd809e1b34b4380cb073a382a366d273009d0e761ce80bb01722e921ceccd7016e2f821a3c5b30f423bb20f6d47d0f9221c44d340af899a503a034c6930d2a335a027c069009e357c0578c5b07562dac6be8abd28122fb436683bb0f8a338c1c094b1103a208c7e48fc50fe24bf4a6d926b2682034406a80d3027e050435e87291182549c1088ca100f20d1c12181eb03da3504168839d059e0dec3958269059a20523e2c06916d60eec138956d19420d1c47b83ca8d9b316c68c869981b20d2cb4540af80d200245b58d7d009e357c50885bf015e362426983bd03a604fc3e286b71ae102be4208bed12fa26ac671404f80d20024027877d1b11013e0348d7d00122dac0578c5b0d32013c5f6859d01721b7c26286cd19c61c1e06585e521311b360fa80d1076e09c485b95630d7a1eac3e390ff01fe05cc0d8404f876e35f41cb8d9d0efa02ac6c484c503ea03443668ce30bca1a5c76e84cf0bba013c6b846cd84e25b4a34cc77d13ed043e1b29312815f01a46be80090b7e1edc1dc8ff32d462fb4068877d1b121674262886b19c60e545b580af13e63462057c6c70e0e3f1c6b84069815e00240348b5f021e2bf4483888f0d1316e41d58a4f0b360e1476994a307921a64344881d1f8a48f4935862f0e061b32447c10f0be22bf217cc0b90289043e9b98b23021e2ccc0eb8ae72a0650e45b4410fa6e62c8c420897d15cd02be17c80692c46207c3e4810f015d046e36b89b2815f01a417c80af20960eb415283850792207441188211f923f143f887c311be1b7c36b888f26e62a5462792fd2682536c068805101a61ca409f81412532230464a821100f20d1c12382430e7e07ac0f694af02360002447c3ad070a0f2440e8fc519ae279c609859b24d64d0476994a30cee18bc38186990d9b1b34447885091bf0eb41c283c9103e3f442f28a7324be294217cc06905f2002405789d711be23924e3cc4f232e2e02472c3ad04e20e141e4881d103e23947e8859b28123fec52d4973aad6300246fc3ad04e20e141e4881d11be2396ab88c4e91bf1b5c26983ad070a0f2441187f10f5e20741d082710b363b4c341901705361c0405581e9138255c43278c47069619ac6008079049118467ab8c9485f3412c05741d78b4a237a0e3cbe11f9a2faa057c0690012071c05781d7021e1f2440f82f91eaa343217ccf5505f103c60788610910703c4441478f81e21e3a42ac0f12a591e560788794800303c4000485181e22142429c0f110a91e4e078911a8bc303c42f0478581e2214a168c0f10f25075e0048069038e02bc0eb82d106b50be69b98cb085a3166c53783c11da64dcc4f5915e83af134c2de80af070a075c6868be107520d2c2d291530a9e1adc6b287c511ca24c20ebc59b26e62e9465883a921f204d465e40af815e0b440eb835a85a302bc2cf81d706965674b098a471a6a1c44086839b077a0b3c918830d040a0be416882730d49075e9fe87c901f3207c7d840af81e202bc1c280f9176a3434611859b06964b7440e881f10463f247e28fd10fe2271cac5942102721a0c34486990e224db4638807925fa49ac9a080d50c5e1ce4b5a824681f302bc53780f903ae0fce2f88b8083af166c2f890f923ce30c2057ca450f0a134c2cd89730b7e0e147aa94a31da6207c41188210e221a0c7e887af0f8602bc4be8a5b0696168448f856f172601e41de8a6901a2075c09f8187021a0fc61f883f30a1929a607e942901ed02be0788f5510421f0c41187af0b3625f44ab8bd9069643e403d87c5097e50bc4e080fd020200a405780d7023600020e3c0690012071c2f28a6914e7) (ReplayFast.packedGroup 6 0x5914482406d8f0e015c079806d009e1ab41d188f1106a0c0c35683ad0b62020425c84c309922f846b2838306360f24841810d103a153c7e287730b4e0fc435e871b0e3e520c36840818b62173cb21886f10f627ac7e288272c920f2c394833912c501b602786c1009e1ab473780810db20884036812a84430e8c356901711b200fc2ca8c4f2c62065c8d48d3504420dfc495406d8d5a1b6436b8e6f0972130c264806d0e0235941bf866303c234d2095c3a3010216c43ab96430b9e0dfc437887b104e0f2c19c951102551b062d889930d8216546868c4f2c62439c1bf8d348d83264c2d886c10986343462780d923ea4aa43a185028d83264c3568e6f07460eb42d887572c86173c1bf886f10f63f2441383cb067204ac9c88cef06921c8438e8f9f18e20894368412b867206b4618812b06920b3c18281fb149913ae7d4804e890f0e04841430393ae130c5f08c4f1a1a0e0c89140f380ae16c418180f3106a25d44ac86c10b9903ce1818057075a16c4027897512b2269c5af8cd70abe0d2c1c09339299a208435e87c3090e13ac627927f0a060434079818e89d703ac99b9299027e4d9464a4487875a335c1a5933910421f0c40f881d1f92157c02783a51a1a26ac1e285c523ce0ef41638d35090e0dec4ea80ab230645c44fb8e6f08ea13ac7334975875a21ec4138653a9620f2c1a58b228607015c3c38303009e1ab432948f191b209c480b86d7007e429447846538ca6130c5af899517c1194e41a89a710e221ec3e488270ca602acb15896115cd0c0e02787870d5a39bc2d88057140a49fc81d92cf0156030450888d9060646a43128974942328442618b5f1a1a313c50cc34b0de128464b08afd13022cca502c3a31089269e4ac85d10d83157c5af4653aaba25841e586530692504c58840579aa61e1c3608057179e013c26185b112b226b495a886f10e2348c6648fc90f920e7c989947f06c604341a982cf226e50f4182871d0da207ec4d38c3d27223e7c1148cfa934f0b3c1a98ff7257e055c1de9179263d015e02785ab074a354c4d38cc912b221bc43888751f923f143fc88110fe2281461e805725fa536c935934119f6034409f86bd0e524a641f788c1190e348c1088343103128166a9804f134e16ac1d29399257d269e1d286ad1cde25644378fc91f8a264c61e92fd29b64e44935934101a204fc67d86bd0e520fbca93827129d11b065a685b1140a33243608a63179d1b066a984c3169a2814664895910ea1ebc9ac8c8710de1e1c36086d711d630f407592988d83130c5a68a051992256443a87af10e2212405d85950f0e013c67d86c1138203ec1d885c51a96034483784d10d7a12cca38847108ea269c2464a058b622d343c3804f140a2f3c9a596311a4528163c3804f0d5a39bc1d18a0511b209c480b83bb1ff600fc31291a91f2a07e4ab54a059aa625644378fc9009e0e8c67d9391108a30f24fbc7f906fe0ea4135952929c927ce061801e93d70e0c1bf8bc283e71a440f9828693cf313ca268d0c932749fc09489932075279634b848c93af29bc41a89d7242e502462749d7976a275c5c0474f8cb64854a9d874e93af0364aec49d3829e1eee3dd8000934f065c7f24973875a16647d9490592022e9247bc0bb0d2e0a2241ac5990b2a2f823ccc6af0d4e064a360c04f2b2e1b02383c079242a121407f46cd95ce50245af46c199f6260461e465392c22d02304c6530d1e1bba2c6c6c10d0e1baa151c3bb24ad0556868934082a31b5cab54081877e09c41d089b30102227425682a30b1a0752040c151023a20d2027c6cd01021df404086cd02aa013c6af88df120902060aa860917da02046718d89016e1c1c6be4609809e49cc0aa8d5f0102338c02786cd0b4a36241d694b1103e208c2ba88490f5e1e746b884cb1afa1a5c05d86ef091610cc07f4081810218243be804f0c1228340aa8d89009e020468c91f9289a316a304c08102aa013c6af86090f32346447b890597da0c2c6be48f7833226cc00786d713b91e668fc8c5b0b724e447e4881d0f324a0caae8d408c1305546af8081009e362430483ad11ee25cc5f648f7875a169494181d720ba350462d80ab1afa0dfc26283c9103a208c2ba8fc50f5e35c493580ff00fa1af44828ca08c1305546af804f0102362468c88f70c122fb24b9d4091af923de8fc8c5b01b20ea4941905d1a8202ac6be837f262e4e7c1e4422b871206d2040c8f7045605546c3808104e250e462d8a2b2ae221ba489d04927f91e665f6838321cd02060aa8d871abe34640408a3318b50e767768fc910de16cc83d408182aa35f40aa8d19010221045f6408182aa361c02784c30b2a590c1bf80811a8108ae0aa8d871b1213346be859504560e7462d8799264e34623ccc5b30b2a244a1ced04b02aa35f46c385951b1213344da8d188457361c2ca8d89099a357c1ce8c5b20c616ccaec837f269e03646a0886f10f6346441383cb06720eec115439d94220d6e2ca89ce82ab1b340aa877d06b606b43cc80cb0bca0e746bd84f719c10e760d6839d00d238623ccc1550f32283402747998d9a05543be835b134e25cc3cc84c51a1a28a462749a78d9a47e402749739a2e28a462c479987221e64a268a188f33308c91b8c4e86b7013c366815506b6412c4d38b8117c21e642cd8693098a0ecc2dc90350d7a))) (q (ReplayFast.packedGroup 6 0x1ca435e88c10776089c0178b69033225e2017c09d016a3164b4580d1079620747e293410e523f24a6d813f24d61af4a938c9f118208a411382110e5a1cac41087c310461fc406980d5075a2ae42de85a3028201e412382430cbe195c39f8d6f031e133c01784b305a211dc23a8853041619e469f837f05b901b6027805700ee01c4040806d17c204ac03a8b5e82570e0c1d683c910461fc440f87c9103a3f147e48a952096313c97e94db268249ac06880d501a604fc394872b0e5a1af435f83ef2a4e230469a8c9504220cfc32d8247048a03bc0f781af0f2a178203acbe107060eb41e488230fe220747e28fc90696412c4e385b9229a4bf49a0926b027e03440ce406d809e015c0388077010201d41d6940912ae131415286cd20962e04036881d10463f247e2879d25fa536c9a0860901a20354069813f0e521cac1f789eb178649ac39686bd0d7e549c429885117261ef490a814f0d2e0c0a036cad507962e941a4806c80eb0eb4a04895700ea0a7a040c12b01023ea45af4081874a02d41d682a50b7a168c2628081099e15d457e89070b720a445a0837f067e55747e7914d299a207440f882301a20354069813f0d7a1b0c35f8fc50ff220443f8879d26821824394872b10a61e4c42887bd0fd2549c0a7821b16220b2440c879110290a46148881d1f923f1497e926b01a21af4a3884b3096211dc23a840504150a467fd86528103479c0408fa916ad020626280b5075a19647d48afd168216e4241837f067e557435e8fcf229a207441180d1027e3f143ce93412b861ca43418e6f0db20202095c0b50256313c2dc834b2662140c40e882301a23f247e287f129b649ac9a0813f033b1af439488c12a4e1842095c3a5016a0eb42d184c502560674267856f05220d2c1e5881d104620843d7879d0f360fe418d807503ba077c51d837f10290c6e1a583cb10461e7440f8849103a3f141e2831a87f313140b8822d00f21c1c3a783611ba23d3c394845b1ea50f1626283ad18020f1439f86ef0dda1a5c35e86a0878b13143b7923d0d7a16042bc956b182602ec4f2431b898a3cda148d3fb0e464e1409c93310d0602ac286881f07ce2124245419d988e29fc03a412b86960f2c41187af107a1e7426286590ac2570c03d875f090a111205ac3bf146901de0388057009e01dc6bd8d17075202d4079d40917d502d604e83cb109e2074a468c58813b0cfc1a58d3f25062da203bc071009e015c03b809d17c20e0c68683a90792279c40f896d0f9215e40d9812b021a0e8c8fc8b5f231234d49b882cf27f61c8c148830c813b01dc02b804f109e279a03bc07100ae01dc1d69409176a51345c0809d23f22b9a04ec3ad28122ed4a268b810d8e255c2629331103a208c7e2879d0ede182437586510b1a1bb439586830c9e19641de885317b220dc26783f921a64144223407780ae01c402783ad00ee513450780751f522cca03ac5b9098a0d2c998968b103a208c06a80d31f923f143d7879d29b61dcc9a0860902821b0c35f872b10a60b4403a80b501fd01de42780771f522bf203bc84f18461b1c4cb83ad266220747e2876f207602ac396872b098a4cc440e881f10463f1442487af0f3a48cc07f875f0b1a18242c0857910a61224418911280e3027461e80711aba354c2628057009e01dc66480bb0d2e06745e7859d26aa21ac3e680d110961e7424684710b7a1bacae186bd01e506760278fa9013a30f4027805700e20e941d98d531aba01dc66486970b72131481a86bd017607d406885bd0b462d340ce8d4b099e0ac6a5e84b284170e9416782df0d66078435c820b13a901de6ae8d53098a0ecc13f82a514c20ac45e780b903ea0354069956d190e196c24186c30d7e3fec691838903ce1f1c3e68fc50f5e1e749a080ff0c121cac03b885310a20b44181c79105922052158c0e31f520e8c2dc83b304e2354c2628b4d077655b41bd8c8705aa196c03c8483265a1af406882c5044e4b3c00f40f39f72352a04ed04b00e335746a984c5009e33ec0388c3d013a2f3c2dc891a813b35746a98c3d01b21314acb81f480e3357467d804f00ae354c36383b1098a01c45e780b90b3a4b6404e8d230712079c3e387cd0f963f143d7884b0f3a204c07f91f9169a0d14089875f00f248cc3b785810f6612241f682ee813b167405c8e6323f501c6027884f00af015c6bc81f71a7a356c038937717d101c602b8d5b03ee34f41bf8787009e0e942d5807118ae0eac04e8cdf01e6345436b85b905620cfcaae968b229a207440f882301a204fc7e288110fe248f4394929911823274108881885630eac1bf87f70ff23f2440f92fd0786034419d9299193903ce04e8cdf075607dc69e80d9067e551499c409d8b560e940fb8d3d06fe1ab43b485b921ce345448688d880e3412c02783ad0b8a16ac1d28d7903ee34f41bf8ab31a2a03cc66f84eb017609ac5b3833d2672207440f88230ff21ebc94b828313821a0c0f881eb1ada1da4268831b08f61c7c38d85f9078a01c4068830280e3200c07b82b10556027403886cb04320fc616887ea878b0b241e2431b89a203ec068871f0e3617e4181d4710966088623a819681e7171407980c301820ef43529461221103ce81d804e810354cc0cb406daada2e4a02bc05701e60eb403684eb106a04ac26180808257335c7d98be08103) (q (ReplayFast.packedGroup 6 0x169c07392c10d721ab41d187690e3e1c6c2fc86d108121e543de86ff0ba221ec4138ea90ace1cd4326822510ce0f2a3dec5c10d5a0e8c2d387690e3e1c6c368840909be17f4360c7350a991ae626f86c1110a1ab41d185a70ed21c7c38d86d10812153c2e0854310da1ca490885f92582039c2fe84b90f7a1ae446c90170f660afa3dec5990b2a58722fec6d1081217e42e085fd0f7a018c86f46c181ce4b0426f85c1100e58042a7855b0d81201e2e384c3099226c46958e8518891ae62ad86b88fbb130c4d847bd87461ab436b88d9202e12c43d9c03f21491e5626184c917ae34ac19f8490829f15b40a74791a54230ea3afc03b114111d62d3847508ee065c090850a8e0f1c1c3af84192a351d7e76884331b511c1e7608ec7084e369a366c03b008a0692360c5b10b9e21bc9a98b7d185a26b462246b98b6240e499146a58756548a0e1c3a1003e0b7409481c28d430e840df46638b664c520a7c4d10802053a32bc86f10e23f247e88eed0ca730ac81b8c428c2305b40b2801e8c130b747db458da592435c42e44eb89be572a19bc2cf066d139e39a87331ec1123e94d882b20c23daa0f2c0c103c911ee26a84e7094e572a223c5d1255e03fa0f2c0c303c9111626495fc8153162405443f984e20fe2203c03713a910163cc8e6e87f30e84a1a43ef8b16572a0ffc271053207fc45f431b90f6209ca9142dd818227ca121c6ad202d039e073905905ba479c1d085c70636164c2cb85951f6e06fc06084df254204c420583030a9e13f412189b1095634ea1e2c2d52afd0b7682c80e723ce171c18d85930b2a3edc6908b4b0156157c1a282dd06c24a84ab68d4919f21324247431b87660e8426f85a921724d0c0df89410b82102c181854f264a0a34394813f0a950c0e2e095cb2206150a14fc5cf120621ba148c0612ad1039e073905923ce0a441d085a9037e043414f830313fe30ba181c55f06960eb42d8837f11fa5a04498881d0972130c7e28c450aca259a16ec3a10b5206fc75d87870f0613f43568e6e853f2bec57a859512b624d2148d1e71876165449a88730f8621c47e88af70abe144c6158345206e310c93f903b021a0304a57942f17f630e40988565080e088c76785331d39090ea448e6e83df089c2c28e588333102c2a4414fa1be05749ce40f385320a7430a91c881cf03cc1d080e705fd03ce9a181d0815f13444b340818aca19ca036c077009e00bc1cc877b0ef203cc0368cdf17d202dc0408d8519be07dc69e835727ca02bc80f8c9d0cb607ac1a18ebd1d1646847064081805e013c3bd877900da36140798cdf00ee2fa405b838d16ce07dc69e8113035e1f1c3e68fc510061ebc3fe808118ae06649358c9d25861b8c1094081876a36148258cdf01023452036c0f3009e00bc03b806d029d02069e591b280db1de43bd806d03de33842d88081256907be1ab83b50b3213342d892b50b9e21bc9f28c13210a0b3c65e89ad19ad01b63bc8399174a2fac2d884cd076a0d5c036901f1726196c9f28b8103de20d42e741ef876621bc43a8f9f210a1fc410882cf2cf62f0a036d3e500d9053e03b802f009e1de4079839903de16640a78ce11646284cae684cd136a5a3c4fc887510e632f43d787f10f3a1f0c3cd80f1233e319a0a7c14f099a45bcb7241ef876a2e945f58ae7099a5a3c43a896524722e4a0a7c5b1256903ce027802f0ef603cc0a781ef141a2d9a0f7c02f009e1dec0a787791b0a03cc8a88355193a196c03c80811d4e3aac6d1846109ad053e01780f3141a00bc027877b0ef203cc7de915106aa02041528077029e00bc02780f300ee412c0f740f3809e00bc3bc877b00ee03cc12193e5015d090e017804f0ef61de403b80f317d202bc5b383b903ee34f4089824306aa395464e80790b4e368c01b8056848700bc027877b00ee03cc3bc9443015d03ceb4387791f7a090c07984cd16d227b469f424397d62ed4573812b9472133409541ef8ef220d446d414f934e21c443a88730f921ebc3f8879d0f861e6c0a78b41135a2d7a0a7c9f914b2157c0788c7c825741acb47406d80da2faa079c599146e2da44da8b32813b07ec803829d0ec64eca03bc02f24e6013c01787790486013c01783990ef607bc03b8c9d19be07dc3dc8d3c80ef013c01781ef04860e6403b84cd19c2327c8f387b91a7d01de03b824303de04ac017804f24fe16ac82080ab0ef602741db810d07324e6c4d380a110de21c443a837b13963f143fc88110f5e1e7416380ff029e03cc5b48b4116222d7c34b821281e74b0c64f8c7d135e4d041a283870fba0bb204ec0ab013a02bc2668c5916d2345c64f807901e50916b47906b1471090e0f7804f005e4b3c93f85ab208201dc1cc877b010202741db915104e2289c105c37b0212161204ec09d015d07be220802e833b0c5c7ca81f9057903ce77680d9100d0276055809d134e03cc43a89810f5e4b0c599419998ae4a1c057414f964601e4633412b95fa31646098c012d1e259443a40f3989e165450a40af9b0a3454a268c56813b327c600944d18e102060578a5d1b0901de02785ab005e01d61dc9157259e015e2e2882d0bd500be02780570eee00ba038c7630a1901b65da944d170100be038806d1af60eb4079806d009e015c03b80b518b201c404e83cb2d1620740688fc91f8a536c9a0926b027e) (ReplayFast.packedGroup 6 0xecc4378fc90396275c9aa89f9195658c467449d7827e0ecc2ca96910e5241bc35e866301a244e41fb840119ee33fc32c8a0e8f6b0e0c7d3817525b912de25b89610f6912de3da92c1096e165461d855f0ba2523443744b7868e12da4e1c1970de639ba25bd2c10b621ed461d83b1096e310c44780e7181912de2e092c120de1af461d85b10b9e21d43d788710f92039c606935516f616ac1d2939b129202ec23b89c1096e100461c47b593860ea496089d713ce16642ca896315ca260c59f87b52a45279e96089c3068e275e57d85950b62173c43d88272c42039c57849c3a5822d2c57b8595068d1ed62d9881d104a3f2442681cb0ba204fc2ad8a0316a900063da80009337223c924869f0b02473a4c6cb4b16a6223c58e48e3abbe35645ea88e3199924d61c0890691c7238c9aa4931ac62221248dd35523de32da483c55f06965722459d66517a921ae1c088b28f67209c459473390e24a8c43a447988f259144e187328f4f2d2c596927916a51d6e65580bb19f111e62cb859508f11cce4b08b2888f325845b240a983aa0ddc0548a8284f711e413d46dd8d662752107c20f008600fc4ea4645874a19062d592cf038241cc15c4407806a101a132c25f04ca00e4047414f84e2053a188c3112ad518e62b284fe8a971ca4b4845338c7a150a272c7451f3512be1ca955889531cccab743efa0ce4d2414d435d923a19b213ac4df131908ce74e82331d25095e31c82570dba09d49dc431d876a3e5218ac0d501a60b42188c5c1094a21aa0a7c227029d01ce72c822700e5067e13883950f65018e07380630b8245441388395219e28fc51383170a9612a44aa414f86f60b5c114899a80c7018cb4380e6819f057c5014063819e018c26880cf0b8e1dfc0a784970571053e031840101ce0e542e3814f076a5aec18f8311063a44e49f68644829f039c3ad8063019e12e40a78401072a171c0cf83b52d760d74ae583ef0a92139432090c9062a246a1aec5c701ce0ed4b5d83211585067e22f845d0471053e775819f029e0c262b28ea88573169c85f419f8b2a27f45ff414f8abe24c2067c0630eb6039c0cf80cf0572016c0a785328573067c03193932582275a067c75b033e018c07385c705721e9c02d84010b820e5495d80890ada426c86080cf21be0a6490c930706ba40742a4837514a612bc18447a7833e0ae402d875b0a67023496080ec895f1d8c3bf42b98eb6067c15c80e700c6104c20084af047215949c9940b0f4e24d430c9128895f144c4838ecd0a663a6a15cc5c125820ae20cfc06308021d6c07389e7272a53ac257915714a6280a0a7c5c1072a4aec0a786f3019d018e07385c700c6067c3bc84d6833f018c25c80e70eb628cc51483950b8e1dfc18786fd0dfe4b040678a2b00ca08e2031c0e700c61de4848875b01ce018c3bc86730b8228cc51492c1057208e49c98dab1db62854860842700ce3b32031c0e70eb628cc51483950b8e1dfc1878ea727264b0486080ed00ca019c0318a2d2b9e08e437a9515146e4e7485a8235033e455a516ca3301ce1d6c2e38a290efe0c3c96093932182018c033806501da3a9c26484c30b82152c3948a3b047254545168f1113621c546954a3ba95a57bcb1f8c6c946f1be4a8a90aa93db13242618bd716aa27b469542b9a3620ae403290de94671d6c07383951466461404a4a338b821d6c07383950b8e3baca7584b914661de418786ff145608e48d883b507a60c7418f854a945716c4a568a2a9467171c26b4a2b8b9e21c47e88a2b24f631d41a38c06945731ac1a38bf894533a1c95d8094942b31b4648944d17f9284e85c82dc93af43040318a028eb7039c1ca89d70eb528460fe944a941f157455f4a0589be4b8c4ff808e8a0b2284282876893ff0174030921093ef1704ae5854708121ccc36849f3985249ec60d49eb977640dc5d6470f89ca1c3a4f3c40122811c3e399870e895f170425784772a9d279602e80612b95058e2e081d302c613523d3ceeb2726027c3d380412815275e1aa80e68f6740f43d9829a938f0e2c5e349afa1d6365c6d281831b5926ae2f19172934f028c257499786f209cca764993a3960a724c0d4eb272a25d68b3945292cb01e46da49638b2e16545b2495b80fa37124abcbf7136a301249ad0c10333018c0cc4931960e0d1c577492b8b2e1654689491ba7da064a486c4cd09863442483c4cd09863262482c6672af523c61c5838917a9236e21d842f1bad22fe2d38a6490db1af4ac940e781ce171cb19888490d752d42c2485d80b656c2416c39b03f60d44a09948510330e6c98e480788024e723dec4df0a8601ac27f47958b8e130cb4489b08e0f314c4e78c208d7313342618be48caf156c5ef46538b2e16645ea45fd8b62576a14fc2711e09039e442829f09a2159426f8e6d01ce171c32987830d5a169c1d187690e3e1c6c2fe4653853e19362b284df02d639b214fc0e70b82221432985a70d5a0e8c3b4871f0e3617e436884090d720a7c22285d125821ef437f886f1d523f2426f856709f21cd42a6864d027e0894a6d80950e0e30e2329c29f0d72039c9609601088a174443788710cae3f4432995c51a0240dc674429f8d724b0426f88850a9e575c14f86ad0b4e0e8c3b4871f0e361b442048302853f1ae407392c12bae16cc2a79601088a0a7a35cc8850022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b1cb2f8d8312ee1c1a52ec4bb00c603342af83b10b62173483688710d8e1f2466d929f17c903362af8017097603344e0965f25821de462a49c19382157c4e8c5b10b82173443788711f923f449ed89d10e2212044dcd27b137230ba4e0c5b100c6157c2e6886f1f924f6c3d0d2c11821033600b84bb01990a9e8f78cba819b0a9c2d887a1019a157c2e6886f1f924f6c9608b7e8f43018c3bc8cdc854f018c2d887a1054e205c066855f2c7e1734394887102d63f44485927b1781205e0668b7e854f0d1c25c82a68f432e8c2af87a12a9258fc6088cbb0e5205ac48547f3a54235aa26ecc2f26962dfa25bc55b16a90db69508bd6854f165c2e58fd1076216c4289855f096e290c93d95d5264a0a3435e82a7109a0344394872b027e05049ae8471102e13743f9836d0722242c5e0499b99da47bc5d944bb898612ea2a5c595133512ee25d854b0e4926fe2af8b028e4b171c3bf454b8a96018c25d8595002e16c42e7886f10e23f4439289bf111e157c59c49bf8976018c2a585b1002e16542e7886f10e23f4439292b5017641f459c8bbb137e110463a4725996a49ec1da8ca9069e0b3c84292c11811152e9608a610b2a1c941a384df148a43f41d8854a8e4b29745308063097616542e8886f10e221d47e28fd10f5e0d1c2d883b12c7e02bc392927901762c0c4e08c4c8e4b1ca460c927b1816137c2d49385027243f43924a5d80c616540658a5d068e296c52284d11c25298600b85c10976153c530848100c6174443a87af10e21654b1f872902d64cbc48580d126fa29a45d589ad198529a67e887c928fa49ec5ce4a6194c2005c1cb806314cb17042d481bf273611dc4464a618a9e29762e888711fa2005c03184bb0b2a0d1c51ecfbd1479296e05d960694b3157c5804a518802163a4e3c391138d28f65199249147929362a78902948b156c2af8af8947b2dd460589f915e128ee59c92f519e928de7f4875d07162de2519cb03186e4bd45c3489b964e49245b847958dde1cce3498697165119363498697183112ee00b877909751576205858e897719342ca80170e66153c2d384df09761e541d896910b8215743948543094e526a3cac55f0ab62cba25dc4bb0982157c5ad455d8a9e16c42e7886f12061e544da8c4b0aba2c02399c64d2122174443a87af10de171c26b80170e66226c03189770816163c6258b01182e01ec4c4c0bb01fd226e03180cb11351cce32690910b8e135c0318595002e26d45198595136a018c4bb87330817561c23b85a7298e10242058197131128ce06587911c25160e1cc858316ee2bcc97a8c1b076a4fec391834f059e0a541834a2d868a2a8a326c64d0ef2005a326c4c3080216542d885cf10de163c03180170732193432085828b1f3f147e485c1254a536c2c793408e6716542d885cf0b8224c43998c08926316c42e7886f1f921704952969929b6163e2c78fe29137411470947338d2e02ec39996848f6b1a5c05d93748e671af439947958abe2bca2c1c5950b62173c43887c90f2a26d4604858316ed1e5660b935517091e4605c80bb1735039e1d88af28037169c8d7401791361e443da80e70036005c2af8794802f2d9400b8b54925b4a84af2489ba582039c3c887b50b624a8444d46d39262585a0bac17512591b3e36786d28a0b01142824927924e442a400c129100126ee1cf89ba9427166455646218b1e1882180c3a114250bd618082f487f718dc1fd48678782219a4e5c3b513951bee30a86fa91e30dfc47842438746090a515c06300d928a61388e82942b0eec51e4a0f8b8257824fec3ab229918862c486208a07034428149a7ac622f0249ac3a30d5a1da2073c01b0f221ed449a89a70b560e94073959e934f279c26489a693cf13245aa49a7932a2f5a49ac7910f6a4b0449a84010b82006c25c89e70b560e9403189492076269c9cd49e7a542275e4ca8b7e926b1ed432692a115f524c67e2896691372bec61095e518aa0ea444d4907870a0e0c5f3489b870a47622e5c5b311861f54438934124d6536c97e85cd0e521af409f80d10b9520f61d9889a8f23004400d879108891b4e36989c28f2320f43da8790913710042e08fc91f8a07340e580d1027e4fe444d86bd288e153241ec7b50b622d2c2af8063198e4adc5e68949265d1ed6261801a896f157c83644aba542352200dc4b7107a006c960892b09561ed42d985cf10f6209c1d580e712be24d465a47b5984230a42d8888f01ce3022255cb39212e2bca00dc7b5107a12dc00d89070b2a260c2af84ab19d9241e00d883d13ae0eac2d984b70b9e21ec41388fd1262241c1c080e7195124c64c187b480371ed441e84b71662165400d898316551ed625b87b50f7716642ca8bb28f6b144c25b883d13ae0eac3dd85b30b9e21bc438887b1f921f2441381cb11fa1ed45d68907070224c45cd47bb875616cc59888e715ba16542e795d910de21c443d8fc90f92209c0e58fa72c56233c08080511c9a00a405887ba93af20f425b92c118422bcc2ca83ad0b62173c43d882711fa306c7d8898316ed20f625b85b119f220f4680888f01ce32aa41ec4b7258230741d985b119f216542e7886f1f92072c09f96910e5241bc35e866301a220f45d783e18b5644e41f0840b2b0e531c0cb8477131304c44c4483d965a30742d885950b9e21c43e48875107a) (ReplayFast.packedGroup 6 0x3ec00b881710da2bec8ae89e690db03ec40b84bb09924a845aa43dba01e0f6c4584817802e412c3bc84bb01f6171c40b8597125a26c240bc5b1102e157c4bf85cc902f005cac687790976005c07d806310da3ef44f692a1102d21b666e8c1110da290a4b5cb7f23de30ba153c2a7174512ee96080fb00c61de436f8017054a16c425d88ff15f62d943458b208977018c3bc80172d1e21bc4b5898d097657924c6c96b2d1e25fe4388fd110de03ec0318779002e21b44bf84bb872e3f1436b84bb268125ae07d877900c6005c2d8968f0dbe0a944368fbd256a25ac5f3894f0d1525fe62a966d0e2226e24b5cb7f13f230ba436c8711fa221bc66e8c1124f654441a78cba88fb1a5c23e483f8d2e358a36ac2c703d253f2331c6bd12f103ee00b904b01f511c61a2838723810c261aa896a81f703ec184847115ee16540318af10c83130cb22447d8702402c1b4828a88e3005c18480fb0b62018c57884c3256a2b5c1cb8471160211f43208b0288fb0c2407d806315e21a5c26185b1256a2b5c05d859520fa5b041c7883f10d23f4c2a788b11faa0da42178fc50d7a1dc457c8729080243f42c58587273111c62388779160511c626180bb0b2a1a7c83e924911721b5c425848d148a11c423e453d90da2b6a184c4c30b8e03ec29e80630b2a16cc2e7886f11c621c47e886630aba16542d985cf061221ba331c5e511361ccc76e453d81f614f43318063002e130c1d985b30b2a173c83786bd0daa24c61dd89788dab21ec41388710f921b549aa886d95aa2b8236acadb11c22c72331c0630b2a130c1d985b30b9e5a444c6887110f63f44413873d15aa2ca229ec0fb0ef214f22a0c4c3111d14f603180170b6616541d9853d0986173c8378663111e21bc43a86bd01a21ebc15f858f043a100458b8a0716b914f62ca8b2912b221bc4388fd1206e54441a78b1a88f31b54a6242d3982e1a7c63042018ec63b8207dc2d301f627444e040fb81f60b4c44240fb898621d43ce87af10e2212416985950b8e14f407d853d002e018c16988750f5e1fc43ce88730f861e6c23c8465076e16c4261886f1f8a0a942e3820306aa08744b584a902ca1dfc2d582008a7b018c16988750f5e11e423284c3182e4d642208c0488cb032c52d8e0a840759bc0788bf4840312540f08585080e09741018201041d078610e952b1d060784232914e892b17041aa8495092e127c2c8853d12dd125610e8e83092a453a23cc2d3126211e207dc0bb0d2e123407d86eb08e221b2232c735043a3a0c15f952512fe44c40b685370a82187c2328264892b08742e082bf2a4a125483849c590e61e6c43a879d242a196c1a686831389078673786d903c2064c48e9294937f1af494c493190de157439248e394a2135a23cc86f05a60c262e38fc51f924bf493580d10d7a163c880840109262602169c95905a6018c00b887110ea21ec7e887af104e0c244718479129216ac1d2903b0fe74e6c05084c306ce1fcc9ac8e8312c22fea3f9ca13181911e64df85b1098611e43f948e389860b4c00b830910e61f0c43a87af10e23f444378fc50ef2018c4df85b1076e1c1c1a782cf154e25ac10e8a15280605940b68729003e5b5413b95348e0f16c42ca870720fa4d6461b8c07068a0d5410e896b027e0634b1c806f283a3132383cc19206e302a184c2d300c61914184436787764282184c5c70f060b4c1cb8017076e21bcab1827700c616a49cd42d392b2018c43887c91fa20b4c49884c30ef226fc51e42d380c6005c2d9830906ce0eac16985952bea47621b3c30910e23f4400b836705a721bc7e2926b0d7a4d043948fc929b604fc97e80d1118208a41dd89d92ac61c1c13c82d286cf018c26188b303da238a184c86f00c6032c00b83b72ac63f247e28a8f056a29341849287012a56ca174c36705d1284e7348c0a938b27147374183844e04c20bec3830306284c96e87c702fa2b12504c38507062e1a0c1cfa70706284c0c192dc9263580c1a58930938316c42ca89c093a316cc2ca846693834d3c52c85cc937f26fc924966e9263157c2d885950b9a21c443d87c9104e580c1d683c709220e045ba47f3988641f460642d383c20b4c0f193fa8e0f21bc7e28fc9115e0d82369c4c10d2e4852340c4710571150e238958689771ca425ac5c109be16a453285470a864e649cd84990d010c0e2d882e50ed90a2e9aa80bf290108de1c7869f26aa02fc3e387cd28ca20543fe828a819b30149ac8c16802f005c25d80cd16620c0c3dd892b10be30842af840b2542163cae88236860712ec0668303121a34440318caf002e16c486c92b51a262ecc4bb8707081624c2181c5b10dbe12ec03180cd195e2824598855f256e17345d9886f2582308425a858f0816344a066c4bb002e03342cc86d312c62b944bb84df15f651345b1840b0fe6153c18146d3819a12ec00b86d3048a170424089c10256314a4e0d3911f9221bc95090912d1d09162cc86b9048a2f92369c017019a170436984810abe005c06687f30ef257923f9c017097603342cb93911f9221bc2e884c90ef21fca369c7792c01033625d8063019a005c1d88b210b821b4c57289c10ab62d54950848115f5270659083b10da62b94b2f89d115f625745b246d38b624a7c95b92b50f8e153c25c86d2819b297406684bb002e27042af83b120da)) (q (ReplayFast.packedGroup 6 0x1306089949081cb0ef41d0827101c912ee2d78f46896f0d44a3544b580f24d8a23cc363262511961678139270a52ac1a889ba877f09dc1b34279843a3a0c15f847904f2270a03ac0750782165400b83be87af1a0c41643bf898600bc39785fc861f154c397804c85d30dfc445423b81761a5c3778287243e03fa03ac30f00ea479c11d42038a9632aa03ac01700ea00bc4ac886f1f8a08ec101801105d20f5c1df866310510f5e4ac886f1f8a0f5c4ac88730f3621c43fc886f1f8a154c397944f243a0d143ad8cab06d20d8c3a887111cde1a0c14442e9874a16ac4ac887b104e21d43d7886f1f8a165400b802f1f9612ec81d89490fe508ee1018595002e01d401785530b62032c2e6886f10e23f143e48fd10476130c90e836326262e7c45980bb2cae384a11dc595002e00bc2a985c70b9a21d43d788710f92032c36f891b177a2e7c26180bb25860e1c70a8e130dee387437e8e1b05b6385c2bb81e921ba18ac39783450826383c30282e881cb03947ca86ab047607e4a2240e584e20ef41d090170182053c1bd82bb01ca26da105c3a11089080e03a820308ca005c2ca83a112b221bc7e288590415119603a801087af513c674420b805e12ec1dd82710e5e20a475986bd04150c3e03a88848407005c03a802f0b2a16c42a985c70b9a21bc7e288710f92080c3c183a30e5e513c414921d077a3acc35e836326262ebc138820b864a0af2101c5950b6200bc2a985cd10e21f244378fc50a5a12d2066c36911ed02762d592cf00ae49fa03ac09d061e16ac03a8465061e082c00b80770b2a3f2c4ac886f1f8a21c43fc944f07ae16c41da8829243a1af40668309043a00c415e82bf04ee42f400589d4819b0d8c1b4895910e61e6c3e188750f3a1fc43d788710ff2130c06688f704050f5e1eb8c270f6a4872105c46512b221bc7e288730f361f0c43a879d0fe21ebc261830f0b2a005c03b944f24fe4b3c00b80771f96154c1cb83b50882082c61380f112ad11963bc830e841709c41058072861f0e5c294830e87d70fac0c7430f8b8e1dfc2ca801700ee3f2c2d885530b9a21bc7e284c308ca21cc3e188750f5e21c47e8830f0e0e0d3c1678aa72806087450a87290eda1af415f90bd27090c3e2ca8fcb0b62154c2e6886f1f8a130c43a87af10e23f442e384b7061e01bc4c483d688cb206c23243eb831a043409f83ea88cb1c9400b80770b2a16c42a985cd08ca09c41db886f1f8a0e5c18e88290d7a2554114823b207a03040a744658b2a16c403b85530b9a21c47e8886f1f8a3f2c397944f185227cc4de893c88ab0afc2d49398813b191426184c1013a119422a85950b62154c2e688750f5e0e641dc87790a064d6443887f910de3f1490e836906c623dc91c8b968a0716542d885530b9a21cc3cd87c310ea1e743f887af10de3f145d489b5173603ac5cd80f1105226fc5c444558b2a16c42a985370b99027626184652096119426085030c8a16c42a985950b9221cc3cd87c310ea1e743f887af072a1b743b989b508aa2eb41a79371132e02742c14455936a16c42a985c910e61e6c3e188750f3a1fc43d7886f1f8a24bc2a980f10e5e20a41a28b8b0d861afc3a895c706aa1c5c38986591e3a214c5d88f1b08be115441893831b7d1dce2d885530b9221bc7e2944f17711b762d885530b2a14dc2e446458a061c922c1c0f11715140e26185028a6f21bc7e288710f9214b2281c4650ef213047de904b0b62154c2ca85c910de3f1428181ed289e28ea281c5b10aa617244388fd110de3f14a2789ea8983005c03644658b2a005c0368fcb08ca005c0368503072a16542d885530b9a21c43e4886f1f8a3f2c3928537098226d42c1915104e20c745138317033e255436d87988a6f2e14296d31306c64872281c5950aa63f2c2ca85b10b9a21c47e88fbd0ef2130c51981ed146e1c545bc42e990de21c47e2881105d21dc2263c72f25d512ee7e5944f183912dea2789f2896b2f3c7e58b7a87af513c60440fb8e5e58fa00bc0fb002e0f5c0318b2103c22d2c1c083ad0792207c3e492b915ca0e9440e8fc52c921ca42d88b4b075a1dcc35e84b489532074a5843d781f6005c5b2896303c22d2c1b6c385075a16c4b44895f12a6207c7e28fd107ae592200bc1e100c6005c322801082fb0e041bf8cba82eb02ac36e401782fa03ec0ba80170696258425c963d0d72412c36b8b7f27f216cc281417581f605f400b8175209616640318c11075a3eca0bec1e100c603ec00b8cc7179a166494f87c910e2412c1b68c3a82eb0e0c2cc85b3075605f42e6897b02ea0a32252c903103912568f78d2088cf0e041c18ba286db16cc23342b593ae30ea0f0c1e101f612ec5b185b100c62c8426690d9256a2d94572897715f6157443792a1096e17420f0c0172096018c25d8017076e03ec2d882b506da314c608855f21b2133462a85d10b5627144378bff1f8a0d5410e83090952125479b81e10a6e14b4252896e86db12ec15a855f06da12ec2e385d110de15743bf42b58b62018c07d82b516fe298c608436da542424215ac4bb0abe171c00b83b706da17444378fc91f8a558c2c788e3151e0ad4200898086db12ec2af85b101f6005c40b84c706da166443689db0b990db607d836c90db16c407d934b254234aa40bc55f0b622f942cc934b0b9a276c69c44bb8976) (q (ReplayFast.packedGroup 6 0xf66a81944d15b90ad60878693056a0f6422a81d723b6131424a8af52aae22e43ce921508822bba24ad15104e20edc1794455a0962b5a1ecd503021d0ad61db810f287e0ad46ce91db0182060a15ac271076e558c15988b12aae0f7456f410f96ca2dc415a8b7116ca0f6458187b71fe62bb4068845520962ce498b87ab0f5a200c3e4810f29390f665b284c5289a2ce41db8271287e558c3e3889307b22d1c11381e715da476c071813087b3454413883b7233e0f649c54455815602e482e8aec87d702e498b8fab03cd0f663419215162d0c3e0808882854f0ea48404285867e2caa11fca2907f216120aac155050a0a9c5b28b5316de08fc581897107420ad211fc4c5075a16e4a268b39061e2ca439980bb296240d40fa881d103e208c35e80d11f923f143fc87af0f3a536c9a0828701fe1e5409f8729047e549c58b430fa89a2ce41dd956d04e22c5c9fa881d10463f247e2953d0fe21e74a6d934124d6084409f8729242a1b84397834900ee091c154807d16b90ad62f287331d590a9e1428155056a0a9c5a742e9899e259a153cb4b054e2bdc1de897121a60e8458e80eb0f4d0a9ea268b2d07760a9c58e924910d222c41349562854f5134596956d16160a9c262869311264852153d44d165a09c41dd8fc92a7a536c113813f054d0ad61428fcd16c2588c40e8fc5056a2bec960904b16be50ec59842b5ac4620747e28fc929b64d0409f87290fea59fc5af42a781c60a569a181312332007a142c15516c62d445b6891116e24dcc59383a112e22c0413cc5f10d110556142815516ca2d4c1858aec82ab055413c8b4a82ab0eb41c28fcd16c223fc572859f2c46584c40e881f0e223f143e481b3021a055457d82951662563490e8b5e852b50ec7eb8b5e82ab0e142cf9623103e1f240da80ad016606cc40e8fc51f920eb476986850d1a584c2dc81550e063f3a142cb6316a20c2c5754279aa062b82122c4c123dd06762bd87a28207040c0ce888482070a1408183b904f2067404e8075056a154c2d882950af616641228bb3099a1cbc2e8886f10ae5584291429580ea0ad41dc8399054e0d3c167937127f61c8c33f8307052a417a153c4bb10de3f1451c88730f361f0c43a879d0fe21ebc43887c90aa616c44cd8829099a1af407880eb216e0a9c95b929917210ad65f285991e0e21c43e491ef1a722f94783886f1f8a0f74a278d10850b005c0ce80751af601dc5f088350b62157c9a585cd1a6a21bc7e28a3907ba3432081c279033a040c1428075056a154c9f3896900ea21cc3cd886f1f8a28e4610839908823da45ff8339098d0ad69f38c52850b040c00b80768207067403a8103050a13747e584bb10de21c47e287c9147225ac1ee8c20850b314c5f285991f95040e03a85b1002e20d4627810317c109e6392819d856a0ba4187801704f201dc99d91e70ef2154c03a8d210e5e0d1410582850ea21c440ce42858e5e15ec2bc88a31f8a215ca2783eb0a4506763bc8cc723ce34841a28e6f0d061aa437986f9041e0a140ce8cf8850b1cbc1d8944f04d6230c4628285114d0c3e15a82e9002e01d403b8779061e11949f3952f185d0c3e9f38c3a85d3005c03a82790b2e35f415a82e91ab254bc8f38d3a85d309e42cb8075056a15ec174881b18a90ba600b80751afa154c0a383b30e5e41da13cc2b507b209e418783d9056a0ba413c8075002e222c1c0963119ad0ba613c8075002e0c3c1748d3484f3119413c43ebaac233e213cc075002e11541f584bb10de21cc7e2879b00ea005c1f585530ef234843978345289e20a4ae3875119f21af4327871101ca39bc66386a9041e06760ce8efd299632120cec0e5041e1de41de83a506c2067413c821d274209dc13081312216275222ac3eb1f961de461d43eb8ef2354a1ecc3d900ea005c187836d1af90f6615a83d923ce0ad21ecc01700ea0f6425d886f1f8a3f2c1f58d21185e0e5c397944f10523acc67686bd01ca3da418f845487d701d400b83d91f96125425d88730f86154c48a83451ab20fac22080791935125648a8c5487b316c46be8d3505eb157c21f42b580ea005c15a82f50b3220d4b0083ad07b258c4233834b1fbe29521ecd52f17810bd615a8075002e0bd41878be085eb265415ac075056a1664b00877917990ad603a82b50a06125417a84bb10de21c47e287c90ef22f34a2782cf19f23fdc94f8cc685eb125425d886f10e23f143e48fd105ea2f346ac944f26364bec67c80ab0d0646949b58cc685eb12ec4378fc50aa60ee41c983d917ce1cbca27893d17661c44167834f26f60c1c92294e1024e0bd413b801e87b312ec438886f1f8a3f443e4921d289e0d8c0d9810d07b20f7468943d987b23fa224ac529097621c43e48779092a2f32294c4bb10de21c47e287c91fa214b48f78d3b289e0e442948d208a5b2f9c48a8bc08a5347bc0da8d3b19da02ac97d8683207a4dac153450380ea005c6a9801700ea2f842d8855f2696173469a8871059e0d3c1c9920d0ef235f215ac50300ea0ad426ec59927ce2dfa15ac4dd0a0601d43bc82b489bb140c03a85b12c0213742968528856b3f2c15a452d859e12ec43885c70f060e4c1a7920d1f963152294cfcb16fd137625d886f1f922aac26e4503802e16c403a883517c2354c00b8075189e040e1d9855f26964c9414681031a69) (ReplayFast.packedGroup 6 0xd840ba94e283ff55749fa8b1b05be2c120b1c16308ce0eb41e4881d1f8a48745af81ff09b9058e1d681ff01de4cdc10c94b102c60f2210cc3ad103a3f1490e816b005d07fe1d684c10756556c29e41d787560dbc1be83731435058e1c18ada81df2b5c23e8af081af043c0eb80d701de2c545a88b3716c60e8c9fa881d1f92058c5758165a7220a820b1cb3716a22c549fa881d1f8a0ea490e8b69103e1f247e483491222253417e80bd016205549608b0082ab536c97e810101ba274a077c0d703ae03bc5968b0b0d8e196c75790931d5503be07780d703ae043c1d1815505522cc20aac3a302aa51342628401069225c4577415582c6100a077c0d703ae043c0778b4b165a2c2c0ff86c70cb613142678f3d21263ce2077c0d703ae043c0aa8b0f16622b941a4838311a65704077415583fe055436384cf098a210479e8ad921265a0a06bc1d7021e035c59b8b5116c60e8c10c8165054325c4580416587520e8c9c885b901b21f6487391f52d1620141b2837f0e521cbc19c82ab168a2da410881fb229e3d64199964702ca05b43b182dd054108665a88b3710822baa06bc1d7021e0e8c06b8b3104320aa6a26897115f508665a583a915ca0e0c1e4881d1f8a49b4a1d80ef95f64b045af40d783ae043c1d180d7165a03bca26897115ed03be06b8b2d0746168c0ff8ae10b3a02e48fd86830ed203bc036943b11861f240f38723167503be2678ef681af0aa41fd84c50806100436384c5075a08b41d1833f01de13d41f48077287616d439788c5118e232c4b68019208620143ce882706ca1a3c34386ed0ca25ab4156874b01ae076c10c85110fd2147c26d879287d3133c2b4915308ca2bd2077c6c7098a0eb432c86ed1126225444b889f1f8a200c424883b104e48cca1d876f2d5a5b2c2c085790e861cac39680d706ca0ab40ed82190fd61fb441b83ff088610f407783e9091a1a1c2f044018d8e0eb41d183cb103a208c7e2879d28761dbc376802f0e52196427a8401149513d64b88af888070e8c4b88af287f70aa4a26816285ef16e47e2883d243a01da0b1c2f70672430c0b142f7875a13d2170c4cf0ad2502a154c3a30b4607fc0aa83a90d8e513426784c510822b5c15488c7119620143ce88270dd65ab4aae96cb07961a0c0688adf06ca0ce43b482ad0e421c7410883bd265e0b3c5108f590e1251c2154c6c728761dbc017872902d60aa20ebc2e105ee2c545a883ad16c64fd4a04881d15d63f247e281d7243a2c045b48a2529b50d9e09f8a1e85ef0b8417b8b4b161e0eb49fa865b103a3f1490e8b5f2b1a2bec5a583ad161e4fd440e8fc5243a2d7c2c784010ce62d5404a807d1b5d0bde08783a305c209c415282f7098e0d9c58584c50cb63fec59d83431d7a247433992f30cde104c26784031e260fec7a84367874609c426381d70b460eb4262852915de0d9c9fa865b103a208c4108fc50f3a1e6c90e86ed242a1d3c017876b0d0639bc38887550a9e0ba43398af9012a01f46e94529874609c41d6836709eb13041e5436786ce219a260c81d1f923f14a6d921d268212ee09f8a1f005d0b8608782e116c62d441d183ad04e212ec8838aeb03ae130225dc33f06ce2d12170c4f503ae0b84ab68afa85c3043c27a82e106bb131475342e183ae09c41d185dd099e0fbcab68af91d523a8c170841706ba12ec75245038816292a27ac2f716962b941d68383079220747e2921d16be55b426ed58d15f51306ab68b00897b088427742f7821e07fc8b284cf03fd095e17b94e884970e8c35786170ed107fe0ff824b04ae12f4753424b83fe177412b8ea90cb21554755802f049618f431d8a4a85c33aa4755842f1d4509567bb8f91086237ba125c3a30cda46d4357847e83ff131428181ff0bba196476d8673049641fcab5424b874613720ffc3a304e20fbc26081ff22ce514c27a83bb20c907fe1d1827107de405c3b182e104e20a642f783ef097613d404a824b03fe096412a826489830e8c13883ef0b461302281cb4906162b8a26ec6af1e01131e1b3836089830e8c26087690db2065a260c76326fe1e6225dc6db0c963b7a1e2c27107760f121ecd627105e46aa12bc257165d0a165968349160d06de87281b684af2d244208ae282ab2cb41d6815482c70a145964155965a502456e410f8efe055408781630bca095c5b193871641095e0aa8163021e095c593889b09ee22c45758fc91f8a1edc58094db2cfe0ad69a0813f143e2da212bc10f02c617943498eac8307479c58d4163821e058c5b1818315f60ee47f982b516621b1c1ca83d31d5e552c24f8ead1d4e1b9c755825721250ad60c1904b15f5060e5b1944d16620acc5728131a3b6038c0c180e90261060e8a88271072a289a0b1c10f056a166c0b185a51b3a1edc0608b0103062cdc06c939123ea1f543ed87291fa2232481b944f168a2da43b0816d1215060e3db8b011b3a03048ed83b7030650fa0b1c59b15d651f405c87c70fa244f47e48fc5117a1a0c7f4871107b22c041dc8ff3033e2cdc1d8921d206e2da45a28163008e23421ecc2b327222cda15ac10f0d26166c15a83d9097636743db80ab23f62bca25dc10f07b20ad425d86c72a06211c56b80d11fe512eea818adc87b30ad408786930b360f646ce80ab098a47ec25d88b90f3a48542208b068977555c24ad1e71655)))) (q (q (ReplayFast.packedGroup 6 0x43c06b80470eee2d9459884d316960ea411b8f54808f043c06b8165008e048c3bb8b53165a134c1d8815515ee25f45704155a8fa1f1c7e2921d0541049e32f807d1b25048e3bb8b530b362cb41d780d90b724e448fa87d50fb61cbc3e48fd1119200bc269947d206e2b8459d8123169212fca168b0b012a256a091c56912cd02c61c88a92808f043c06b81650eee0eb4058804716720a142cd910702c62b72023c1230eee05542cd8f55103a3f141d68ed30d06584c388884121f2487401781d715ae2b7c4688fd7008e049c26a932e83af0e844b8818394fa2bd2091c777024605560aa88e70d122ce20aac5f1162e036430740b1875a1ddc05881551672166c0b18add0172408c89e83d71655058e2d283a1037e04344d0849482ab0eb40c1859b2c26055476987110d0625f487c816315e9060e3bb8123960621044be8aec81630eb40588b390b363a04595839b03f60b3c1a88305060e043438893d928422b7445881231f923e7c84292fd04460ddc06882dd24ca1aca058c5f10161058e9c6891e816316e41d680b101b24e441d091f52d161f64873872906720cfc4028365168e0aac16781fb0422097c182833304ba19ac47c41558b365024a518ed321f21c44341891f15bd02f62b1890281632ce448c8aed02c60e0c5a3839b03f602c419c82cf060a0434a0f82fc816316741d6894d017a02c44678a47103a3f247e2944f02a9059608780d702ca060c5908b4b075a52c440e8fc5243a2d7c2dd856309be4d4c9608afa8307060c58e80bb0eee2d4c1c7869f09ee492457084d3116222e43d787fd03ae0a220f2c37304ee4e6a0ebcfc51f9209a41b4921d005e075c5858a0716920bdc8ae8af683af416c4578af683071ddc0eb8b29075a060ca048ada8307166c1d690f90305075e3bb81d7075a402c9b98aec83af0eb40f2921d005e0eb40f294b1103a207c7e48fd12492412c58185bb0b4a075c97e926b01a21af426982b083cb232c41394b082cb043c06b816516960eb43bb8b652c4620747e284d303c905960b28b2d16324dcc3bb8b3882cb059458e87770f4d05961548165054e0ad20b2c2a70be22bc4269816505410ad64208ada85530aa43bb8b288553588440e84d31f8a513c150d0fb005d08de40e8fc503cb487487d8b5e82cb54bc09a8b1a821f035c08781652872035c150810f02ca1de45b78b610b3607dc5a18271076e1a8c57f41658542043c5b08b3505522dbc0b281f716860ee42cd83b1206e22c445d8fc50f9e171490e947d16ce2ba40e981e52d2d05965b082a916de166c59a8aff03ee2d0c3e99390821f0a840b282a1021e2d84154904b164a2dbc57f83b70e2a492c458956304d24382087c10f03ee2d0a087c23715fe2c941508b6105522dbc59a8715249622c445d8fc50f9e4d54574885f021d08de59a82a116c20aa45b78165164a0ebc13582d9046e2ba41cb84410f722c4a154c2a10ef2035a05fc0bf29264d52153c59b054d0a865a78b6101ae07dc5a182a105522dbc2cd8e81206e4dcc57f88bb164a1f3c07281e715d10aa61508b4f03ee2d0c154952f2b1a2d9a154c2a1169e035c57f86d705522364121803f078a2772154c3ab03ee2d0c19f8b61164a4ce49a6881d15d23f141d285ab20764e6c051967f2b0e2d9a150cb4f03ee2d0c1bf8b3507520cfc1e1881d1f924e4457f8fc5289e50920ffcf0f243905d67ef923c82c716741d4833f2a5e55744a68a47103a02f40588fc902a9043ea278b6681af035c0878b6102c605d40ff8b350542412c57f42a1876e09c40fb8b432ac650fc3e381e715d208661388399078a0c74114822705ba1e6481e41ff81ae043c0b181f716862d845b6944d15fe0ee42e2809d03aa2ba406883ea82eb035c0b181f716862d845b684c5164a1a5c05d838703fe2c4c10c8aff22da02ec34b8175218d0866a269287166907fe90a94c3042505967de8b4282c7035c3c340ef8f4a122a06bc10f0ef6043c06b80ef16a20eb45938b6302c6402c575416381de2d4459383a502c62cdcb10881d1f9205920b1c0ef16a20eb405a8b0102c63f247e294db243a0ad20b1c3ad09522c9a077c16301de2c745a58697165a131405d81f5803205d62bc91fa81df058c0778b3107522c84b10881d10063f1490e926d23662d7c9ea8afa81df058c0ba8b1903ea0ea456d8383079220747e2921d24da2c8c96080ee83eb058c0ba83a5163251344b88af082eb058c05d8381075a0f24411879d0f5e207c424881d1f8a1a5c50e921d2b86131407f802f165e122c03783e705c1058e0b18b4b163a1a5c26280bb02ea2b849aa838d0f8e1f341458fc50f5e212c3ce836901fe122c03783e7243a570c01782e1169105d60b18b1d169602d457b80bb098a07d406a80d301a20ecc34b88f502ea01dc90e88c3118e23243fc88490f5e1e743ed8287091603fc90a95c329b600cc0a5878e82eb16e41d990350d7a05d45a484cf27f105d6ae1855d1125058e0b180b502ea2c8457d83ad15aa20747e48fc529b648749a0813f143e2d7a0bac0b5075a05d457886972962131405d881d103e208c7e288490f5e1e7490e848b01fe570c01783e700de0b8457c4175875a05d426081fe82eb0eb434b94b1103a207c7e48fc50ff2536c97e926b268204fc06886bd0e520eec4609527044e558ca8892c704d2) (q (ReplayFast.packedGroup 6 0xfce4c8967880533ef401442c9861e0732101c551009d00a6014859706da00a4164855119f2080c5d784f7145632aa101d385145602ac2618202859300240738029059216cc2cb85cd10e23f449958baf1fd21c441f98cab09ee33e2187c051061e06ca164c59706da3072014c0e70a5e039c00480290592501c2a8855b1a324a8468542c99852154445f8c228053039c004843d09b60b246808d19075607bc2c985991fda2eea000c02900010b2607382c925021eea164c4f501ce4a041d581ef0b660eac1648bb489eb33ec26ec98710de59e42ca8cf889b7307461183ad03de1654610443d81ce002421e85b309b634041d5932b05922eea26dc8bf01cd10f645f8c2881cf10f4004810301ce479c56e859903de005c59944c18986268a24ac10315e5120e2ca81ee88f3165c4764009a7ca0022186c7c910e259e2004c009087a0c34004801702062cc45998595098616bc2a885c910de21c41a78fc50f92121c90e847915b90c364428009087a040c59884c323ce2b740f68b390b624ad4b188b1880eb2d1403a8d38860717bca7f412b8abe2c6a004d3e5001103ee05c80b71975002607d8009025612540318077061a040c5a285510e5e13343638b3f0b2a0c0a186c5af02062cec3bc8551289e2cfc4b188c9098647f2095c0fb09060c342d8812b168a2c6c33e8ade825716c40958cc114c62f1a186c30d01f60024081895d16750c3607d830d090703ec241849582062b7c1d88599002e07bc5a0448381f6002424a87790905125600480fb0906078403b8103168e154439785972c7d120e0818b3a861b040c59f83130d8a2d1209dc13b22f503ee9f280fa85cb16640f7c72f11ad03ee07d80090206120c0f785b11156005c5728ae70b2a130ca27830d05c9120e08185b1002e2d2c017859509861544172944e83df120c0818ae116a6165c1d8801703de013a243c3b92d7d120e08181e123ce013c1d885b115da48741868597119221342e484c315c903ee08185b1002e03ec5158b5f1646130c95a40fb8aa2166407d443d82062caa1e6c5510e5e0c0a198c55101f50c4e69d8075168d0c362af855115cd048e9aa8b2280af0db45b581230aa258fa00ec07f048d002600e8009075a015ca588155995228ac2a8872f009a16546764057803a00241e0881d104a3f144268a552c9200bc39485c302d6465431c854f214633aa004c01d0012015c515815525021eec189415580ae28ac2a880630206055459885950099015e02b9281061a040c58c430d80ae0f041d694b1103a3f1490e8983005d015e1e0805706622e6c1c083ad079220747e2921d06190cc64b988e9195d015e02b810315b9015e2cc838312e6222c58c4009803a00245158551075a1cbc495932480130cc41e6932b001232d42cb805680130eb41c08009002e165c027933b16710f3623e8bba866316644b9805786da32d200ec057003a21641d48331145616bc2a882c917821654189c3132cf10cc61988b9d2c422094426895917810b2e0818ade803b015c1658a2b003a0e841e6843d10f6209c7aa83cb06962d1a00ec5af07521544164801d17910b2e02b83c121e25b2c412884d08fa0b2a21ec5af0aa259e451885951a750c4e4378fc514a90c3645f802e80af120c02b843c81c313342618b6280af171cb1885c5073e169c39193fb253a074c0ea80e105e20c4c186813b00ad120e21e940723ce0ea41e08017020600bc2d7855105922b9456d8595090d00262e383c9002e2094004884d2cf111f62cb836c887b0f0400843318b3221047da8cba8597256469d42c98b3231ba05fc5b9075e09ac1c393550f8e3f247e2881529b60b1c16582c9027e0cc439487750d961b2405f4409a7ba4212201c7150ea2228c45288571fa2534a200c56726050f5e1eb83ff87fe236c12a43ff885210d421b8dda87f7397c729817b1b2d0fa66f795f70846378a1ebd6711bd90a9e60a82a718650dde39c8eb2860f000c09e43058d5e1c7c73742fd89be1ef4a45854c85ef05b427e886485c30ddc1bc8359065907c635685a7051624d438f81f08517169c38d893483e31b442fc8664817f09ac1c3828b017e4bf434e81f101ba036c47242b187663f247e2953e8317044c0c582b104890b061a682b58cb63bd212ec55904b90ac60ce87be85570e64aac42a98d222392153c1eb1805046619f8118850b0cf480188fc841f0e942d5924f041d097e2ce918884bb1cbc8f1944e846f057c2b381a8825f057c2e094792681047e08f812f003d077e2048567229504661a48c7e8003000408c41dd83ba077c40a42238d8e120a073c3b301cd07d638a838b211107be90e88c31fa240dc8f38b3a83af081400f4183a04e48720b2c4c503e9035e936837f067e035a087d1e715d9042613883b72afe40ec967927f021207bc16e40d78f66232a023c0d7021e1df402341558e5e2cca091c72f16d5011e08780d702ca011c0918b4b02aa50e457b41558eee2d4c2cd827107761a8c7fd8b3a8247048c3bb8b6502aa50e457d4155aada05520b1cad906762b7a0aac2710776558c40e8a6d1ff6219a091c6d728721ddc0918b03075a166c1c2956b15de0d24a04961321f2570456b8711030600ba091c6d704e21ddc091859b0776558c160881d1162034439e91f4824709c41dd956d2ac62c5c40e93f4808f) (ReplayFast.packedGroup 6 0xe1c2ad80af16fd0d1e5c0855106ae0d1a223c5c70efe0f9e4f0801a87ab3d7477c434783d60d0c7814315958e173a091cfc907664bf4091881484df3f442e5804e83e72f245df893716f2132406440db8c7e250a057c69f1251006e9f2800101b602bc00d8cc7181a32dc2ca85b30986173c43888491fa249ec66681f3025a27540558595254e0f9c340848883e7006c05793e5181a331c2ca83148037036c0f9801b0b6609bc2ca80bb0986173c43888490aa20d1c017426f803607cc05785510ab612ac017401b83e6036c09680af27ca30ec05d84c30aa2156c2a5802f1872006c62141f381b609bc2ca80bb09861744438884903e60d1e95383e70a8612220f9c26f03e6130c2e8886f1f8a146a0f9d3e5015e09bc06d80bb0986152c7d48c428093130c2e888750f3a21c442487f901761a5c369848b2562111c0f995c3009109be06d800127ca02bc7d4826e85d70d0c0f582ea864b0c94162426fabbe30ec6908d590b6610fa0dac61d0e4d05f634f883e819316cc86c83470d1502be00080af019209bc0be81b484df03242d9859507aa09bc8dd43d58b2a03241d585b3015e0004261851f0b9e039c437887b104e4fd46318359043a3e7a0bec0c90b6602bc06d800102fa32ec19f89fd027e54bc017856709be102cae541b599763a1466e40c9815e4f94608859507aa02bc9f28c110b2a036c29e802f036a156c0968c0f0037275400d80c8836b00040da8c0a8a7b0004a978c0a815f02bc2ca864088eb057c7f540ef8b6211d2057c53d01b64f9400080ef015e16cc1d590f5254e1c4486b85c90b2e528a2e4c3811a760cfcab989fc815f57942b38381075a52c42d89645103a17a42648fc5015e314a29ec53d005d160e1d5954115a914f61d69541296114a61a193e08a3759fc0174475875a25ea077cfa901b703bc06884750a524f9428d85990a7a4a7c06d453daa261f1a297c567202914a623a80ef27ca2dec06892fd1f9221bc4ac8bcc888b15b40af8806840f40dc62a40efa7ca000423a80ef0b32081c6068cc7196e03762d984c301b9081e9f2847501de032c000851b0b6602dc95a8dff088a130caf98d210116022464282072d99146e0008c2b135a30ea077c47527ca171c0b88001177a2e7c5bd85b301962f342ca84c30a3e02ec70985cf175e37fc438887501aa1fe442487af01de1bf437b84d1057e56ccb5982da81df2f3405d8e1317a6135c34b81f3082603fc10980ee88eb4f94000847511c225cc60889ad181511d69f280cb08ea000428d8b9d13d22e8a28dc38115aa418c40e8bc11f923f142e99649027e1ca4a979509005d11d608f8e0a88e754bc01743f38ab634aa18dcb79181630bc27b8c36851b0a34073415d82ba2192187cd6909ee35da15cc5990b2a2dfa146d52f176909be1d5831a836b0dfc2d883ad15a104be2e387dc820b137c2b38475057103764d485ce81b7000466389ad196d00a6266890080230d64947400181b60b64008800907e6000426d812f066200a2000c2d9002204bc2a8800081b74cac081400182064cac000847307e60b640088029025e194c13796212cc22072000c10326560b64008812f0b5e173443d882710e21f2401483af051a052c43792e101ba036c23983f3020605c40da962100022f5449f810480035484187964d2cd229c400041b5875e0b640818171036a2eacb448b9e836b548418781b3036a27ec00044738a5e040a232c0d928e90fcea03810287ab0db460c430f9f9207340ee830e862b0fcc664426f8b2e16645d54123862a09ba08fca5b2be23042008c10306a60042087c2cf1e460efc08f4011a9ae040ca03801082070b6402b8ffb0246154408191e70a51040e00b81232b9a14f4081810f05b2015c3bc858308ca154400b843d16be23ec5734123821e479c091409b8b9a21bc7e48871076641b499292fd29b60f5433b862f0e62146c428917f013611ca2c1c10f15ee2d341d9852c8abb0b7c5c4453d9f7a2212091c1030a6216c42e6810310de21c47e287c90a7a59fc00b826b02462b9a29ecafb15ae4d545784537871a5204b3445318b32165457243d9ac4e0f6441787470a6114a608180170a522b9a23cc4211f110ea602f808c821f0b6482580579f7a039c09781030a6e002429e851308f20ea4087805687530ea42cc859508ca2b921d4c3a903dd11e62a88478821f1664087453d875207bc2cc91e715ad14de073810300122bdc09783af0a5b120c5a5452984d6040c59184f716d513d618781ca820b0e3c082412f9f7a04ba057c0af188904be097802e84d7040c5af412f84d6039c1ce826b0a5213d40978a2b002e159c48380e7075e16cc481881d2c42254c66e4529802e22fcaef826b01ce13d428f8bcd0b66018c3e28cc68a3f130c1a3426b8012039c135851f025e57941b6451f825e315427a8841170d13d6995801684d7002461d80e7025e310c03195d2820b09ac1d785b30b9a0a34992906d125221bc396872b0d921a6c40a8785020a1ea226dc5970b322e1a21ec10315f905560b88102825f22fc00b40c98192028cac340e78052002460d80e7195228ac0978ce909b62eb42cc83f2825f00a40aa80e78052002460d80e7087a2eb42cc92b90f8e1f247e288712cf204bc677443d805210f467484dba4e6039a21ec0090052306c1c0906319d9))) (q (ReplayFast.packedGroup 6 0x2c0c94387b9162d086607480cd0432130c5b2421981d203341cb85510e5e040c2e889a310e62c0c3cd848708823acc19c95bb162e0c7c3a9864f211d081e00480e303c3171c066877e83870eb4a58955d1635033606680e900c601dc0ddc3ad020654bc0f78595167d0336066877901d22d2c261859500c601dc08180cd074a16ac00483cd0d7a02744988008819b03a4081800900c6038403b80cd2096268c57a40cd80c601dc07480e1074a16ac00483bb019a2d8c5a8872f1346165458083cd03761af40f28949064a3aca066c009209603320ddc3c5259e28fc44e40cd80c601dc07480e10386268c8fb8afb037621c42ca81ef070e1fe406641c380120eec031807701d209c44d18af715f608642ca95350799053e1aa952481d303a4392801b01c60022074c009003616ac1d080e911b224d41218625018204ba074c0e90011038e1d080e2825f09c41dd8f9503f204ba071c0e30dae04be1dd814f206503a600d80e30b56171c1e281c301d201cc3c3409d8d5a24d4138956b29d1015e1a2942e801b28ac00d40098012027402b93e5059d00260aa8057001a171404e80090902018c1f3410b868a097204ec155021602741d880570012018c09789ad05ca081a097cae702b207ba085d3e500ad027602b810b01ce01dc1dc83b1001a027409781ee8217015c006800900c600bc1d8952f0a59039e95d81e080af015c14682571852039c08582f515e5042e146805704ae30a4073810b0035095e146805704ae006c24a4257851a015c07382b9145654bc3bc8c1c80af0c6402b8257051a0cc40aa8ad686b72bdc63d8c2a8663055457d89ad15e90c6600d8a2b04ae0a3415c83310b32136c3bc963107fe2de217ac5970b620bd212bc28d06320ec40aa825709062bea18cc28d0572006c515927306325794198431994560ec4b188319090630ba18cc3310b2a54bc61d428d877e0a34167828d073a0d6a146c3bf051a006c515831901ce0fcc2cb81f487e70ecc1728bba877f0a341df84d50a0a144c07393e707e50efe2608504851b0ae41df850b09ba1de41d9851305ca0a32285c2b908ca13763bc8063005d0efe1df84d509ba1416031807689bb0ecc0aa848316611356073801b24e628aca9784dc877f0e7418c835b8982081a18cceed0fb623241df42cf82aa039c59889ad15b90ae616780630572309c1d88c590906314a15cc5b1059e0ae40aa80e715e630842ca89ad06322ddc9398c1c857305542e389cf06b60ae457d84c9a4e61e1a18cc3ad0631130677687db11920ebc90e43bf8036513c51542ddab0e01da167c2cf121a018c16e89a31a190b760738063135a130403b8bb4859f018c06c839d289a47d43978d7a83af0e8416e9016821f0e6c1a983bf021e0b3c8bd8f2303ad12ae4708bc886eb258456f434796f230bc4898346801b003400d41bb80362bc2094cae103ce2d2a031c01700c6006a08ec01b163a4adc570410b922a28aa054d0111d650036085811d100202a400682dc821726cc2f98375074206ec08581be81531714094811d10021354054448babce331a223c05d02dd078e7ca81e2887b0dfc19d83c287ff54bc5bd428d851a2eba1f9cb33122a2ce21f3cb332a5e2cb21a3cc2f269e30d218dc38910e2554c43d43158b4e142c282850684df5a1c00d426b8b2a269cb00426783d614a2087c353021d095e00b843c847b0de412b40af8b8602ba070c0e1008d081e00b826a83e7153c1ff415982aa14c2097c963008d03760738cf080af0b6402b40c98b521632057c56702b1006e057801b27ca49cc06483e703e6037409785b3040e130c959947c840f02bc00d93e524e607cc09785b301920f9c06e8001173a130c18a40dd80022eac60c80dd198507ce9f280af003649cc1f380c90002337465d8c110b66245481b804f11763f4442685cf0972172a097c00118162dd44d68c10819316642ca8ba2815f02bc2d9812f019207cc95b855104cd07ce00d80af019204bc3bc85b30cfa4ad495b84c30aa24a846bd40c9815e006c00081f324e6165c3ab85b30a82253c5e080c903ea40dc25c826e83e704bc2b980af003649cc0f9960117ce130c2d985cf10de240c11e804e83e7081c0f94267a542013a0f9c12f015e006c93981f30d724a844d18bea83e702bc09784cd2542268c036412f815e16cc00081f325724ad495b87d1098622f4133812f201e0fca133c1f3015e16cc00d92b50ef24242097c5b3025e4ad20f9c0af0b66006c939826703e615045eb41f384ce165c3ab80af0b66006c93993e500020c6c4388fd1206e07ca18dc4c90b9d099e223801b24e6099c3bc8bde84cf111c057801b24e6099c1038657099217444378fc91dda4a1c5dd42678002006c93983e71792195c5cc84c90ba207ac43a87f10a51033e54b8e90815f02bc2b9844700360004067835f0cd6022c13390dd2829033e1f3831b003649cc9f284db019e0d1c81b88bb0f9e4ae21a3c0cf07ce0c6c9f289ad18a9033e00080af0ae6189c1f3831b003649cc9f28b73019e0d1a18dc01b24e64f94000831a840f1de400d40af87ce006c93993e5000202bc6168b7d189a1c5448a93d9188e04341ab8400815f006c93993e507ce0004057855b003649cc9f283e709b600042d885cd10e21f247e89355040e0c6a244c65f06864742057cb79170e) (q (ReplayFast.packedGroup 6 0x55b40318cc083c300042dc8d270756350c1e5881d1f923f140e5923d2cfe04fc39487f51a7d072624b859083873ffc35240f18b72282a054c0a901e1027e2b7850c807f00fcab5815103860e543c0403f9452027c01f83a103c20724780812e83c300fc2208780807f00fc1ca81510f01071e04f954e807f28a404f8271038e072414d803f018d0726355812e838f55ac514821d04e2027c8b39565214a553c23181fd2286185413041c384e255e480b41bb8f0200042698d6082fb16947f680c882c70d140c541598dbe1e020aac5bf21a64b4c466412d814e13c2095c061082104a6251852a823b0004a878d60821f16849114103820613943a28f630e863e8a081c71110c61d147ce87491ec903c677480f11de10326064800d13ea01da064cfa9001a01dc2b6812d09be032487e40f18e7e3aca077c3d703e603bc12a842d1ef903be21c963481d3000466595a71a49039e00082a681cb0004ac740e1a5ee21aa066c001023234941a18c88803700046a6833f1a5d00368f39273001a237c7d48780801b000400d92731a4a000400d800d209630cc0668583197d033600680e30991006e939952f0035026eab5821d06b224140fc401b8002006c0068d550002166c0fa946280c70eb44f1401b9f520004a978d60801b49cc006806300364a0c6748fa919ea4164654937319d9006e939806323f2018c941800d0136033482c801a819b4a0c61583af20b232dc0c18d208137018c941800d08ca3ea461b401b870a006c6179279181501d600094f080c7003403191e701b9018e9f2800d009a00042328c32809b00040fb4049a4461e02006d3e52a5e00342d281c7009100369398001187e00341c5871528de4222024d273001a00a63ab8780801b54bc006401b8b6e439a006d273000200347d488df1ac1003682c8fa9188634042f28d59199a498c06c817d279e3942004c85b114622947e28811248e1dc2000c00d00023fec0044017878a043a006c01b0b6200a4006801702aa2c6c95a84c3167d00a6024800d002e006c014806303da2cfa014c017009200a43bc800d0625012600d800d002e01240aa8b3b12e62c6a024ca2b001a005c0aa81bb1675006e00b80cd0596003600d9687003600a4024800d03da005c0048d2111c250e4617400d803600a400b80cd0012003469484ab287230da006c0490b3200341868009003600a412180ab00921664070800c8093006cb438029019a005c5de83ad001a006c13581ee8053005c02680750052026c02481ed002e3ff465d4029813601240f6804d0052005c0318b3e8137013400b80cd0595018e515855301cd013613780298092165c00b802906da349a014c063009207b400b80291a41012600b80090092166402685b10136351c266867d19864c9c8258c36813716c404d8049002e0394074812b0cfa157c5a240e98092026c026839901ca16c42cc801700120a9495b85cd1636330443a8873099a1ebc3f8879d0f861e6c078953718c5039604d80491456166400b81552cf22cfc43880b90f9203860e481ee813709bc026c049002e03840268049002e026c070c15500ea00a459d409b80920034999886f001a16bc00489872786005c06683471855012600b80cd1792026c2af85510091026e066801700c60e645e384cd00120a942e8887510e61ebc3f8879d0f861e6c1378adf01e254dc5c64063802e03345e384cd177a0dd402680cd002e2ef41d68bc7099a1744074886f07023f145ce96490e5e28aa024c00d15bd005e00b804900c6080a00bc0170ef203942d8809b145603bc0aa806301c24ad459140ef819a039404d815500c62b9a00bc0e50092154400b802e81cb0134024409b8aa20122026c55100190126024804d01ca026a073c00914560e5452b933281cb166407285990b62173443887c925a208ac05c8b648137026c2cb80e58b6210fa04dc0cd009a01240aa8aec809b09bc00480490b62039c07285990b9a21c43e492d101360eb4248804d063641b419c833b0e521af44c78b16813716642d885cd10e21f249688fd1019a0124478800916a6047449481ed1fd228ac38c809b20960d6a072c0e501cf0034a97800d122a039c024800d266621bc7e280092cfe4f0c62140e780920034a9780e681d313342be85d081cf033448a8bd4809316c407380490b32173443887c925a226b42d892b70b3217344378b2100120eec138956320960cc2024c0e90ef2039c07780cd02aa2b9456d804915d503be00480cd1456055407089a308a903a607385b1019a03a407785990b9a21c443d87c9104e4b440e1811c81df039c07240e981ce16c4066800902aa056407285cd10e21f2411580ab048626b4094802916c50396066815502b2039457040e78012006c0738a0d0012006c2cc800d266621c43e4822b0156090c44240e78012006c506800d2a5e00340668009179a25644378fc5278659fc5bd40e5875a0dfc0668009009a03bc836872906720cf40b186bd131d03360aa80e9020603340738b470b2e03941b68b3a81cb039c0748103167e078400483b7019a03a408180e7168e16c42618959111e21bc58d82712ac6039457a40e7840e039c23e83ad019a03a459494b1104a213406680e912b22d92073c0cd01d2039c00b804e81cf245410380cd01d2040c0048b5316520e5c10c804f01ce) (ReplayFast.packedGroup 6 0x1a4769401d814a0cc400e8b7506fa2e7c3bd8bab2d4604fc19b8adb00920724201c5b50e5e1564201437d814a0cdc56d833d06fe00745ba95c103910cde198801d23f22dd20e4d2c11749029600e8b75209602940e48baa814b2e74198801d16ea16fc1cf83bd26e212d405281d48393072400e8b75173e0cc42df8757070a1e042698c7721f62b6c5d28235869657020e4cfbd1739070e2d084df039243ea024c01d16ea0cc41a291f915b500760248b9f046a2ea419b8ba503862eac19885a1003a2b6c90484b909be16ec2b89353289a224c4588b9b17461a4c92f921506fa407c5c44049866e2e9402481c389be0cc42dd801d15b615c43bd88bf173e070c5ce43378b720ecc198921d1192232c3ed8827066e2eac3bd8b9f27b655749fa84c317350cde3ab8049173e08d45d48757003a2b6c19885710b4215d45d08ba30bca155419b4049803a2b6c19885710b420f0402444c38aba2e7200ec01d07660cc49f38ba501e315a4078401d803a4f9c5d2401d803a158c198401d9742158400e8b9f046a2ea4198877b17462eac2f283378d263b92078c4cf01e109062dc83b328ce072a00ec34b09862e749f38ba504822ea44698b9b07760b7c5c4865b26d220744118fc91f8a1fc4a6d9341027e1ca419b8a51042200745d04241a7ce2e9419885630481130e2dc833d06fe0eac19888dd11fa27f45d2881d027e3f145114241846a2e7c1d5833106960904afa95a5078e2e94800881c84831ddc19842358efa0cc2117c5a10ae9036e759872f00d90336066823501b60902066d27f019a294c117899d066512b672b8da5080f53cca82440185920134a4a871501b90b86aa482d7809a0372169c791016e2eca158c55910b507e634a8693195d054e3268c110d2a315206fc2d318a5033620383a8813715b40234001813615b4000833f009a121a000c09b0672013400080c90f0e03341c1833f03f212540a9881d2d96037410e83bb01be50fc26a4153867e0eb40008fc91f8a487401792c109aa55b49c8815283f30eb41c180b72962207440f8fc50f9248740d7802f021a10020a9c33f01b9033619f83128137026c02680cc81371e1c2b684c30672160c04d80df877608740ab957d2a4a0b8416b80df24ae23540fc409b8afa0c9404d83bf016e4e0425183bb043a01342408389099a16e41d982b10f8e59a40d7857b021a1004278872f0aaa3acc83b813f267a0b8416b913b24ad026e10e81530776026c51491a32ade0344256872923ea13322c1c56d098615f402684810b0615b42c6d3e50985160e1468325071213349c887d50f924c4c255457da3ce03222b6c34b068a0134240455f875e051c1b3424f849e0ea2118cda31d2e08e41188e892a2e545407695b2896b0e7c9b8867f27f511f623e81e11a8e04643bd8d268233046461a84b5258234fa25ac0b1168a11f408c8c3503c2351c77f884f178d07860588b4508fa046461a84b5178e1edc693834b070a0784ae08d3e896b157c69381e11a7e11f408c8c352d4604fc1c880b1168a156469c84f7262633043e587c3095e12d4640455f81622d140f08eff1a7d078608c92c1186904660f781e08003000408c40478002011a2adc001128900b6000802c8aa7000467245518002362a2a5c00115fd150e0008b248a830004564453d800232ca298c001184914b60008b348a57000468e45298002285a28fc0011b01146e0008bf08a17000454e45098002337a282c0011ad913d60008be889e300046ad44e58002312226ec0011705136e0008c5089ab000461944cd800230fa264c00118b9130e0008b4e8983000453344bd80023582255c0011aa9128e0008d4c892b000465f4491800234da243c0011685120e0008d3c89030004692447d8002350a231c0011a8911560008b6c887f000457443ff80022dba1f9c00116b10f9e0008ce687af000460a43cd800233621dfc00119950ebe0008b12873b000463f4375800231ca1b6c00118d10d9e0008c0286b70004644434780023292198c001174d0c960008bd0863700045ed431980022f8a189c00117890c360008b9485eb000464b42e58002328a167c001191d0b2e0008d0e859300045db42b980023452153c0011a350a360008cfc84df00046bf426b80022fba12bc00118bd09560008d74843300046b942078002359a101c0011a5d07de0008d0683e7000466841ef83de02c45a241ef8002350c0f981f70faa1f240f7877b1a8d07be0f78bc728fa34e20fbc0011a86168408685bd1556536c69f813f0ac6137c3fa8fd70a121cd425e90d683eb0e344f741f38b7207bc5e381f30f8e1f2c7e487c31556536c9ed8d3f027e33cc50192871a6232041a6942e83e751fc69c41ef81622d140f793e71a7d07be0f080011a860e5c0f784b90bba07ccaac8c8083e700046a185bb09be4d4c3d58d9d015602c49618b4483df000487d8d4283db0ecc2dc880b11861f549a08367039502c60b881ed186a02c4036800d03c200045e385b71a8629243bd8d47138e167c1d9872f243a47d446188c90f921f6c27a40b1800207b461a8d430ae216840b88a490b76137c0f78d270ef649cc6a38bc7138e167c2dc83b301624d4c3ea87c70592072a0f7c1ed186a0f040f041ed800247e46a141e19a4e16e40f0833906920d2c6408b4501922f1c1c190e719e6))))) (q (q (q (ReplayFast.packedGroup 6 0xfec20092c116f910062f889470d122f5a1fdcbd90e5e49f2170cbbf05be2e3a16bc67328010506b5883f4822b51cc699405782820b5c02b811485af0504298852906620b220a0c14127ca14b20a0c2e10592015c146952f25820ae202bc7571036015c3bf41158a620a341fd8e8080af0b5c3bc852b0a62015c29696870a7a49cc20040578ef214ac1c585b9076614a49f382b9076a101c45888b71f923f14528858f0f8620ec97e81cb24d64d040fb83f70596035406981410c5e1cac03d8561097e015c221859b0912045432a837505a20d5442986790811101e81b83fb8b360b2a141c4d50506137218ec081073a037411e940085670d1c1a18462847b0e54a8c91690c2a0fea115c3130566118a0cfc08104e20ed4ab187c7287e08a411683950efe0c741bd8799033e40f411e90b701561da435e8593081e08ac2038490881f0c64203c4c513490ffe20383ff01ba0b2429483310a55101e26a84dd04ae543426d43ffa7221f543e48fd1080e0c4c1ff851a880f101c23181e70a3d101e9d59037022f13543ac84908223045c088811313a5085636f82a5082608b4335821d1c2e382431682150fce221c33088a91c0e437470741bd8b4a06f40df945300b6435218fd2c1009d0bf617e848107060c4a17ec37f07120c92172c0cb05263832153c0cb1c160a4e25a85b1079909ae1eb881b003908e626a881b062508962d880bb1036136a0c3c7570efd02063c3877f07320ed41e98787069e0d5c1aa847d08aa0b943bf807907a202041358113019b368c2038e5481030b9493f810d019a02040c3421986aa0d5c960806d0e5e3acc190831f0b864554894823910ba423a0c3c5530f1903363bd8779103613249f380770b56013423e8345019a0b9494382a701b24e448fa91f30fae1ca435e87c30816531c16e85c1285e0bf40cb91270432437c112845d2c6d03363bd8779103613249f3807709be16e41d985ab009a11f41a28079276e04fc20594c70b821b040cb40818ef61de403c804d069a0e640b88029282e1d940c3826b103641040df84c901824c3c149810d27ce0ecc2dc93b700ee04fc1da8f95019a433c3cc8295062e103c84780810a91061e026847d00f20d3408981e70f961f0ca1789cd030e08642ac813f140601b22e4c399282d171e08980b71caa45147054373843a0eecaac8373073248843bf4403809a079c24043fba5e625521f4c25b0ce50f6e1ed83fb07d2100c6f245c38bce23ca181c303226516de2db834506860eba2dbc39d069a121a2d9c65924e915ce7a486e31e95122638a84890eb90ffe9d590368507095caa4854a84cf0d1c1b6830d09ee0bd20a8c463092a0c4c27b849082371e240a8821d023651ec12b411b8f12054402684bd08c60dfc08d41518f12013413384bd07fe05441f38463067a0d1c1b0807903d636948c68e8a82a3118c25e83ff067a054452f4267809a118c25e80c92786146c12b800107560dfc1e1881f0f924ff428f41278002032409384810b660c4a093c2830ff61fbc0648001024e16cc13f80cb0176032418681eb04fe099c2b942838192000409385b3061a07ac1c3827f019602ec1418369087a208c3d78a070ae70c6c2b986271c3d16ce2ce8a6a824f09fc06480cb01760d6c2d98627231a36ec2b98127094516ce13f80c9019603a405d8e1e8b6302ec05b83188b5f09fc25a80b717ad16660cb859487cb16541f242178c62085a245c4b5091602dc5e645979ad61a5c66a459591a201147eb4589a8a640fa2c3c5a1217d160e0148d7724f2334a193c56314960c9c908456d875a0ec4146456987e6080c19e84a28abb080c38a82548987207c3e493fd092112d605c80bb003902be2e180af18ed129618680b905e9123e34186e1280a39ba23cc3510f15100e1fd841f1be90fee1ed83e9086a10746f343e9887210dc23c43db87d257dc21d84251f090df62c3919c8497168c125426f84de123c41596de840b3bd461e413b8736081409d43378ade419a0c2c1851cf505de1fd817702e6060473d41779b5a05dc6cc42e98c4611fa137c48f04de10b420a8de684df376c2108f6e814b16248174029848a355c7de826f048a355c014877b1b0500a6014804705d209146ab826f027e5a8c62981471af611f438a83450b720ecc19b80a51ad10cde0148047048a355c137813f2d46314c0a38d7b076603c2174c47d048a355c014804704de1dec6c18345080635ec19b8be51036476c629810d076616e4a6d93b715361f6c03d854f11920ba46b44337805255240234245848a35ec014933b008d091612292c118a509162dc84df04de158c2dd8029008e0d2c37893531a2220749fa8ad5193255b466d40f981f2360c13783370b7600a4023834b075a3ec440e8fc50ac60914629837d247a15e48c48a47127611f21bec26f0e5205ac3fa40f9866e00a4023826f101603e219bcd7b00523bfc02342458052011c77f8fb1159635ea014c24508fa00a4a038d82805300a4137824508fa4a0c5f291f90ef6314c4a58d82848b0b6413782451aae1dec6c191f918a611f4552927317ca0cc681283da848b11f4122952f1af50916137824523f2314a122c33f04de15ac1bf83ab094a0f0a0bac3ad02e9062e0c58579048907261a28402814b158450f925c80d3010445a4049870a0eb44b685790b6a) (q (ReplayFast.packedGroup 6 0x1dba0dcc3ad281204440284155875a006c0be91f900220456a048c4480c7018ca2681c31a05018eab685b9075a0eec16f821d00c6045440e8fc91f8a54f40e5934106f250aa031c339067e018c65c409b870a026c11a8af882731ddc00d41338b4a137c2b1815503720dbc82e93988037156c00d952f0265006e2ad83c1009a006c06483f3075a23f440e8fc51f9215a4272939129b64bf4935934103ee04fc06886bd0e52549c167809500f20d846d2401b802201341e083ad0036441c1034133a582141204dc385075a0f0490e88cb104e04cc1e3809b026a3fba099c3ad243a232c41388c31fa21f247e28513063600447d892fb2a1e2c343418b3d0022167c1c283ad078e12a40d98339163e043440c4115a5ba55741c08cb8817b02f408c877b044102f608c82210efa08842dc80bd27b61f6c464967f03c2158c02740bd8232088405e8133195a335466985e50d260454943804718ca02546d84133823204cc6848d77076e09c42cd86a31ff607ba099c119072a08842d08115008e04cc2dd84df0ac64d4c3e38893116204e410181e72aae0044685934300e642e42c24139872a0f741a795ff22f6342c09c947d0021080e2628d3319d61a4c943921518f107862dc82210232045402381330b76137c9a9877b11624f9c2d093db289a1f546bb85830406166c81b81e1072a00441a795ff279904ce9f3877b009d04561d992730ae21dec1ab80110b3a0d0c027921d118623243e487db29b604fc0d3810d026659dc08a43438ae216ec26f930326a604348d34119844204642d085b9289a03648fa87290e5e00bc2b187f502be011c50c92231a9d046611080bd05d6207408c8cf7127232b435293f5002233aca168c6c8233088405e82eb103a0d0c08c8d1f1ff6331208cc1c327ea046416f8ffb18c90d0e11080bd05d62074aae8cc504420bac3e381e7002205f4023881d2aba09c4ab68c8307420d0c263883885d716e41d98fc91f8a536c3b8967f0975088605e85b903e6156c11084a30d4a0dfc873881d2b8a07da110c55b0b72088412a859b206e22c47e48fc525fa4f6c93580d1153e07da110c77906ba020205ec5b9017a230c3ea881f0442156caae93db094607dc17585a7250e0e642ad82d904fe0b3c928959485d716e49ed81f70176156c16c83e10aba22dc45c8a8f10261ff410e82eb059d088605e87d529b604fc46185b9076659fc3b887290fea013c3bd802e817b0ecc13f87c926aa00447e89249017a3f2440e82210692156caae84a324e60fcc2ad8345074a16a493f903b2736043405195bf05b90d2605e8fc9103a1f249aa80111fa2492411087db119216e41d9967f0ee201dc18bc7290a05088613f82550b520ecc8f38d332aba35441cb8d9d23b649cc9cd810d008e028c1a295bf1ae216ec26f8590817b08841a48fd1249235dc3e4935500220f843be8d51062e1a94a97881d017a35c21f0c2552aee156a1a4c22125fa03443e49355002216a440887f90b720e941a480810ab64f6c05d81f70dae4a6416782132a760baa1a4d4db027e3ea40238aab00ee16ec2b1840b242108863e4935500223f449248349118e1e741108697098a1baa110c3491196209cb1092fd01a216a413f86bd0d8e0f841108d0b1aa207948ee4221a9b604fc7d4804727ce0b341d285a900ee16ec26f85630e6a1644110831487c31b7c1aec4d706b90d26a6d813f25fa03441d9926b2682487435e8729059a09541f08504859b1fd403b4245812a210a101cd6f101635da08cc203023233ac63c8cb90eee00fa0b5c7c9103e0eb41c1955d2d9652c46958d031ff6333a028c3ad070606b49fe820702d601441e4416ba7fa091440f8827119605aa122d6231ad505ae6b58207075a0f04091c80b243a00ba088c2071f8a0f042bc923d0e521cbc01785bb09be158c3fa935302d63112028c81f0f9200449fe962b0eee091405680b3253e0e0c0d98a79103a3f141e0921d005e01449608c4480a33f147e4838325fa536c9a0926b289a0144080872b0d7e044416882cd02450c6e1e0802f075a4874465882727e90c5e8f38d32860712d45e0417782ee011a170c5af25c9070e1d586df281200441e0878702fa011c1a583cb103a3f24a6d813f265200bc2dc8fc5143e48f206bcc4d149e3112008c31b03862f7c1818b7d0ef61ddc5e58bdd0b720b841a48bbf06fe0cfc06b89fd02ea2ec409f872900220c5a1a4c2e106062df418d81c317be1ddc5ee835306920b7ca268bb086930c6c0e18bdf0eee2f743bd8bcb171e19cc1a4967c85c30c0c5be831b03862f7c2dc877717ba1dec5e58ae30696234c5d882e1103a3f247e2937929b649ac91e80d1027e1af43949527062f0b5c5c742e186062df418d81c317be1ddc5ee877b17960d2c4698bb1076623f49fa82e086070c6c8fc831b03862f7c3bd8bcb15c64cec9608bd883870fec5e5840106360c0c5be81c323f22b8a0e1c3fb17960c6c1818b7d2d4604fc0e181c917b10c0e0e18bd907f62f2c3ab831b2cfe4f9c39788c915c61f6c1ab94db1d6604fc2b881a9034e0cd40998bbf06061c5477485171da9070e0e1840716fa2f741fd8bcb289a2ec41db875717ae1a4c204839504e250fc18b91508813032c2f284b51c31101e1fd8bcb0efa0c6a200cfbd177d070e1fd8bcb06363fcc2dd81c287f7) (ReplayFast.packedGroup 6 0x35c3bd805100c600449aa902119a9045606b81150efa312a08ac0a7189a02c457c805100c600444068c2d07264c6c0558115183e0edc7fe8c0f29ae09c481e82f1053104560588af900a2018c00880a7189a20346168393076a0d3caac902117fa29dc60740a78ef6035a028c0d70ef61f4445e80d7014e0454028806300220e443be812280a3044402887c71f921f2406b806300222aac0f683cf1a59045605380510f9234cc1e78c4c814f045406b90fb01ae168406b87c700a20444027872f2d4604fc2ac88570b6a148c26c8eb306423f14a2785bf0fa222f42c885bf07725184b5181611fe6029c00f877d2096018c0088ceb1a16342409d81f925f5045606b87c702225a8c09f8ff30b7e215c2ed84970b224b0426c804f0ab21cbca5241118162011a028c05101ae1f2c3e181110ef6035c058806300222d746b88559145a04fc0a396a31899014608a87d1117a1f343fe87c71f8a3f2406b806300221dec8078d772582313497e934124d649b406887290d7a342c85b896f05c2014466a82131925048e6258c4524be313208ac77d01ad04463e888bd00c6403c00840f9aaca55d206bc0b107e6018c008855b01ae552412a40d7873202c41f99559059e025444c40b181ae1df43bd91f9022203e4058968719a902c60589687181d02c603180111296540c544833101610446031801114f235ac6228331129634aa07cc27f01f20144031840881f3018c187801081af018c00882072d0e07cc4f084f704a9018e07c81110036035c0318d4f207205f40238d49022a01dc3bb8d5103064f9c662897d1871045600d80f900c6353c4cc80d68223412c07c801b0137026c6a440f981ae1df440d80d7072e16940318d69189603e413f939b27323f8468483b7258e1dec35e96dd1aed03e640d8063189635a406b91db19a603e468483b70ef609c48a88d770b360bcc3518d3081f30e5caac881b00c6312c06b93910fb21ebc06c82a51b3a02ac6488e4101ee430402d807900ca2d6c941823080c7018c06bc01b0946206c27280bd040d02d61008edc80c7035c6ce80ab103602d403180f90222045405e8c4c8233025403c8dae822b206c08a955723ce02f46164115898a206c1cb88b90f3a4854a9b80bd17f9044603180b501ae0e5c40d8d9d015603e42d28d6b188a0ecc2dc85bd022a22c40888fc91f8a12e40e6926b01a21af42598073297904568f392531a5504462dc83b3116222e47e4879d039a536c90a80d1027e053c64540f981f23114a268d0281f3059405e8c1e81af02d40ac406380c602d63bd801b1a9202d467b944d109e30e205ac01b016a026e05e8c3880c71a0c02883a100c6206c8ed80d70d263114a26809b1a05035e40d83a1189a5134685809b876e09c43f2943f044e075a031c01b1a921a4c6a840518b2e1a4c34a8cce809315c4023401b80c601449b980491ad2035c008801b00a20f040be80f90135018e1e0801b01ae00440be80f900a2018c0248cd30137134c04d82a081af035c02840f980a2018c1d685f101f200442cf8fb3022103e602885f100c603e4088c9df0d12333a07cc01b02fa0eb4a58881d1f923f14a6d9341008e04fc3948aab0599014602880f91a16006c1e083ad00c640141e4881d1f8a4874017958d05d6313207cc05107820eb40319005079220747e2921d005e3f249c892c11899018e031805101f234cc0888c4d0b7204547fc90e70231045607c805100c634cc08a81199ff6342a08ac05101f241645ae81110d323132088c06300a203e4699839b003604444b88010822301440aa80f98036035c00883a1070a018c07c8a2f1a5625c461685b921ce1a2207cc0d723ce004206bc385075a0f241d6801b0782207440f8fc5024502ee1a8870480c70eb400d806302fa0044811801b00c6014405d91f9189902ee028837f075a16e48738d0b04e20eecab695631926207421e406381ae0044031837f00a2012405d8d77189a16e487380e31a1502ee1d68063008e23f440f8fd10176535462240bb86fe02ec00d40d780c60eb4811837f00a2006c62680bb16b9018e028801b00c62d7406b897d0021035e1d688fd103a462412f811080c70f04239801b0b7e0eb42d084df0b22018c2b183a12686188409981d081770eb447e881d1f8a0cf41e085b911ba4d0425d89fc80c7408c008405180920f0402881391ad2046462540518036213c00d801100921ddc18580f88093012411686df05ad01261d6801b0092322ca0481c3149e00445fe884f1925012608a8051002202ec6b5804900c63112024c01b12e2412c96083a10092340a05dc01b02fa011c1d681c3149e131406b83bd026a25c48698d330742034419e8cd501761ec2028c11502aa167c1d68a4f02d601420aac3ad281235aa08ac01b00c6168c1e081550776087408a801102fa0e9451a8047188a0d2c1e5933b103e208c01787f90f5e1e740dc81e1181e0e040e541e187f20c4451441cb898a23dc11d8269224106e61dd801b146a0d2c1e588210f36207c424881d1f8a0f0499d802f098a08741d684b7185a0dfc0dc872902ea1dbc2c085790d7a123cab5848d0176303a0dcc7f50035045603183ad022a006c1e091f9008e3bfcac6802e82ab0eb400d806302aa011c998881d1f8a207c3e483c1267600bc0dc8011074a25c460f86c7062e))) (q (ReplayFast.packedGroup 6 0x1ebc07f423390f2391c119429f86ae00bc1a980c9034208ec14f835b03de1cbc7718eb30543170c8ac429f85fa0ce4ae040118862004214dc65d00210a562198010851310bc008407d80fa0042142c4bf00210a0e2b0801084e7132c008426f885a0042134c42b0021095621b8010848b155c008423b8aaa0042118c427002108ae21280108453108c00842218842004210dc41f0021085e20e8010840f106c008420388320042100c417002107fe20a801083f310ec00841f7887200420f9c435002107be32f801083db1964008409d9ff602720f2d3fd0805078e13881e483a718dc0e941e18b760c9a0cfc5a7033d0566230815880a7014c10b416b82d6592a0ebc37f0509074e02c92e70435003e007830683a310a4008415384e20e541db837a80f701ec00840df82a6037a0e6c2d3096a32ba0e5d0bb0ae642ec37286e71e99070e31e8129082103ee07d8302837300ec0c141b3835626bc0234177834a05da0cfc71b26fd03be077846f0021067612c86728307228417483f482d7168c026415984b629020aac0610926161c2084135826a01d41c48113035a0a4c0d787d1117a1f2c4098471201e05463bc83e6826b04d403a81ad0526032c1a28e0c826b01d4089835506da0bd41ef8134827304e403a40c7876a01d4089804d035a05c40a880c72cee1f1c3bc828312420ffa02bc0570a55045e2ac8a2c818f031c356868300ea0e5408b80792ab20bd409c94f7068d045e06386ad00ea044c0a896770f961f0c08b818f0ab20c7a063c07502260544b3b87cb0f86031c08b818f0ab24b043bc804e82a3167c2ce814f8ef2147a08bc34500e9031e257807b00f20e5413f83b500ea0e24089804d035a05c42db82f50b3a079c3e58813022e09cc09c82ef03d20a740638041007a0fb473241398e2a04d63bc8346822f0a6c36a837a80eb013403a81350272053c06e83b3022d053e1d88074827304d403a81390762013406e8373063904d60268495016e01d41b183a706d204e40d6813501023ff4231839907660ec426a80dd258203ac99b83232a56120c09f91150b6a156439785a7032e1da434182890a6e06743fb41358ef2054203ac139009a04d42318779009a04d4231813900ea135496084830b6a48742ac872f118623143e49043029e03740759337064604fc14f8523092a15ec94f414f809a4b04241921d118e1e7440287af11861f2404086c70922131405c931320261bb407f8365073a193c03782ad06aa4cfa09ac04d00ea1354960848303fe0e4402693130921045ea1c84d480eb04e402681ad00ea04d43ab811701ba08ac1534117838a013408b41358272013409a4075835a05c409c804d029e125405b807501ba4a1c705839d28b622620a7c139009a06b403a80dd250e067c1ce4139809a120409c84d500020eac88384908277130c96e4139809a120477f92c1090504d63bc8462826753ec319407f80fe004208cc46d0231048ea66832482330f6c0084115862654bc19241118452078a06bc4952a5e0efa05ec46904de0042058c3d9002102be293857f0a49029e46e809b860a4d0c2d4807705ba137c20594c70b8211dc308854d09ce0a52031d1e708820e5c028c0e70f19006e0f583468023006c028809b1a3e029c9fd86830022353c0318d492632059405e8cf7209630e2053c01b00a200440588d4e8023014400d84a309a6006c02884a32166006c02884a3014e00443bb8d508023014400d80af198a018c00884f71a9102be028801b0946158c6a5809b1a3e02bc028801b0946018c00880a70eee35441c888c30f924c4c6a440a7803601446a780a7016302c46a840afa43a3fec81c40a780a2006c0538cc500c6353c04d8d1f27f61a0c6a4931902ca3fec67b40a780a2006c03184a30ae22d242b18d4b1a9e4f9c61c872f0b6a026c68f8011071a02dc7fe8d51073e4fec2ee86831d66431c1de93710b8640c467b90d3056e3aac75386e51d5d026e00d80510946018c008809b0a9e15c42b18b491a9616d43978163027e051cb6c8c388137014400d81111aa2128c04d87771a9d026e04d8051003604446a882d9014e1c4425185a100c6035c26f80af0b2a0c54584847b06de529a06bc0510036045404d806300220e246a580d70b6a1cbc5a4904b0ab20d1467b903902c6513c36382b5027e0ef446188c5118e073c3e49043100a03440d989851315045604d80510036018c008811301ae2d22088c715014f014400d84a30b42026c2df80a70ac6137c2a24009868a156439785b50011029e028801b1a96026c06b8b490ab21cbc2da80630022029c68f838902260d1400440d7803601448fc84a2814f014400d80a71aa21c8c77480510036029c6a88d4b0e5e16d4251809b0b7e018c008854f0ae22d2475983bd03a604fc43e832b0642058c68f87231daa3afc74f834d0a21026e00d8051013502c600d806300a23524a818010814f006c031805126321e5c008405181ae029c3bd83b900a202c40318011008e04446b5859d23de34cc3be8fbf1aee324c2d986730231044602880a701ae018c008877d022202c4023880d077251f46958fbf191619cc122411180c60044a3e8d68814f029c088805100c6004408a880d23de16746b54115822a018c00880511a6651f46954115822a0d3c1da80630022252c06b877b1ad6) (q (ReplayFast.packedGroup 6 0x439c164956d07760c3419d968b0246034435e905282a7091403d818c829b09fc15340e581d61374072877901020534a26829f0591053607280eb0ef2020432d804d062608b426e944d05923aac11e801d1b765652072c0eb0a3603943bf40eb9f7a0c4c0a9830d038a4f9421f8341029a03ac28d92c109ea1dfc0b39439059103ae0a9830d27ca10fc96084f50b8a1de404082c129360ec407582c8829b0a4c065814c82cf1c5412e4153a7ca10fc96084f506aa054c16480eb266e08747e1919f1d06059c0b082bf0e520c4c13b801f0d7a3b242da864f0eda23142ac83452c21054e96084f50b6a4f9421f835502a602043639233118a231c3cd879d030e146c026839906260ac438885a706321da4262954682a70ed43bc851b2042007493c831881cb13743ab804d062603941ff83b504e24eac35140e589ba0134189801d063216c4924869f01ca22c445c86d71f8a1ff49a082130e5225bc18640e5a4f20b2204cc04d0b560e947378711014e02640a98779019249fc086800114be03941dd8001099a12041df838711d6203c0ba82ec81cb0134064927f021a0eec1d285ab075a039426a854b03ae05d616381e306f5039602680e5000203244848a5e82a71e1c097c099014e39bc1db871f0e36181c4bc4099814e39bc04c80810a7a3ab434b82ca8133013406e853d070e14c43bc800101920a3429680990b7249fc26f817513fa1704394813f09fa151a053ce6f074a013482c81530ef240ec0608047025e037429880a7051904be46c8625025d054e3c3905902a614c42968225a7ce026a0a9ce6f074a1b64138804d076e054c117870b1e02181c9a8819282cb0f5c0b282d9044a389c34b84da82cb0f5c26d82250d2e389c0b282f285b30d5416c42f38a620edcb5f80ca85b30f5c16c836721d25652178c07506250bbe11d81ed1e7d0ba67668ec304063b6a170d44d0a59070e03381c285af371c1038f28813b0274255414d829601e46c794f32a0a463470196cd0299049e1df812709550b4ea599454859f0a246d342cd9b5208046d342b9857238f471b82011c610ae615c8e2f040638d215cc229051238b215bc77900ad0a7e186928709b90036006807684933b6c14a8ec283b7076c124426b9bd607fc6f8424d8ace21e2124cda71b5e080c6d441a181960a4c9c995b31b1a135c24e86ff034108ce0f78dae845f0e8c3b194e8841b16f4105864321c5082e854909c80af015c06e41db83b63b1c1038ed083b708c414a8ec0834338441188e1680b3016412a81d11b8101666e280111e4d009674481a103b608b412d8251041a08bc02c822b00223cd41058f091e4a185c31a91b90dfe46d42f690951e622804306802480b308346db8dc31b9e093439d8dc11b9a18648dc86ff236a363c2f68059212a372a02cc63700b24584015422f841a08ec74486fb045e36dc6e18dcb00b218dc1008dc12372363c419802a845f18ec11580111e4a1bfc879420d841a37141158f2c841b085c12a8dc283b70a0c10681db04aa08ac5208f2c83b7370c10b81da84173ccc39d8f3483430a0c0d0844b041a082c12a801114823c9a106c055008d082e6e081d103b729046e241d983b218c402986770fd21fb442a918a83430a0c1ac8046813b05f404e81db0596068410585f109b5076e1e087570f12038c0d0c3192b3a0134248409d82fa0f043c3851f0782013424883a3005a557440e8fc91f8a169c96084db272249ac16586bd013905f60d0817d2662011a0d0c3cd078220747e292410342335a0bec3cd02fa119c9f141a185d61e820bdcda51d7605ec739419580fa01ec1d7414d822609aa0a5c075047104ee0658d8c823b49cc023410f84e607b437740fda43a13c2052c46b0569027e1c8838f0039026629895a5057101561ab810f01fa027c04c805502763aaa04fc0e904921e0204cc0e9032a06840cd867308a6116c230837d1fea00bc48b912b013d015611782b700aa026401d80e9032a06840cd83f5041a179c03693e9122e44ec2c54099807601840484055856e08bc08e80e90342026415a805500c2190c97f85bd014a071c2594099821e08bc3394055856e08bc0ca81a1056a0cd4759802f053e0b3c24e80550a320a2473a405580c2024401083351d6621e473d8e491d3a08cc70a814b029a02640ed83f100a90ad615a8ed11dc6080476342b7833603a411781a1056e043c33982d31dc63b1c0e882cd1db50b4e0cd80e9045e068415b82cd059f0b3c13482891db10b3e76281f31d850b360d080e9032a176c50742b78076050215ac2b504520a2476042b59d9e080c762410f81d20684087429f9dc6146473e42498b4615d2117c22f01d108362d0901a827707bc0f68c04823b05f407440fda3f203a69f2833906a60d5c06482fd01d2120426a813b062503a61a9835701fa03240448249064a133414f802f0f0e1cbc1d98eb3023a170c10691f501b23a2414688d901d10a7e0ca8a0284930d4c1ab80fd01920ce40ca82fd1406091eae0802e81fb0d5c1a9833901920bf414f92c101fa0d6c1868367075614049fe82f481fb0d4c1ab80c9053e4b040f781a1067201bc15a93f5103a207c41187c90f5e1fc4124824704220adc18984dd063207ac142801d01fa036416483bb04e254f215bd3fd1206136a15ac325095602e40f282850f9a) (ReplayFast.packedGroup 6 0x206c07581c5015a1dfc1cc85a70ed21c44023814b022a0e24960800900d902b603a881b01d602b4059c0c7008d02b602680ad016607ac74440b3838a013403a814b015a206c07581350526032c09c96cd2a920542056c075103643a48e1804705260454701401b809a01d440d80eb038a02b4059820901ee4f943bc8e8903d6052caa4801b07cd03de03a877f0732461405680b3009a01d440d80eb0b6e54c405b836d008e01e410c8115095902ce056804d00ea206c0759687008e045406380b31c1603e472a40b380ea206c08a804d0b6e129403c8219095902b6341804d00ea206c07581c5045a03dc0ab8389022e02e405680b327ca011c0b180c701020d142858075103603ac1de92c100da1564397818b209604fc0a4814305820b2c0e782d1118e1b1c06887eb100a1e7415791050dd1058e07b8075103603ac0e2804d02ae0e24149811682af052c24a9687008d045e07b8075009a206c07581c527ca011c0a58115035e1f1c3e587d11f8a1f0c45e8157201e0f9c3bc81c5009a01d40a5881b01d6045c9608508822f020408b943b0b6a04fc184853c82af01d440d80eb27ca011c08a81af0f961f0c3e38fc5038a01340a583bd018e055c997806d04fa045a0abc1c5009a01d40a5881b01d603441b9808107d60b04960806c81ef01d41aa8683103603ac1de838d016e058c0238157039e034407b87ff050e07a4a8f8e0b0586087488440f78f9e1e7c0d781a301ed058e03a881b01d60714026814b02e209fc2e3407585b20ef417180e500ea4b0401785b50ab21cbca19816285c721643c142d98b1a0134960802f27ca54bc24342c1a8760b2a140c3a50b562722135c891004a41fa125c5a10ade13ec27484f92c1107ae1d781cd890e07ac2a14195812a06546d24115822a03920e5d1672aca05ba0e1c701039602020b5c27305e9037e0308632819f1264b29402b808e01ec1228f931eea37b414095851c710096188861505b200ac76e80df0882037c012861b0c2e0c6406f83b501be00941e985dd0c2e18540158669004a18641b8816b019e009430a86170bc6179c39b83d482d7143400788d10c6621dc13540df8056009416c86190c2a185c33387871dba177418f83d4819f0b040af8253065900ae16c861b0c321854333866901be0c3c0b5802b0f02247412580cb019e0ff4176402b8c2a19a4333861701be0c3c16c816b0bb2186c7488025045a1dec17181cd00561f7c3f39393272a094c0e1831685c70b8c1ca839701950b8e33386150c2e05ac23f95590f0107363c08e911c7638ac17182e9063505ae30b86150399037e30a861701be0c4418e816b123a11fc12580cb062603ec71487491c490c7e46885c28627185c30d86190cd20c7c74482e306250c7e30b861b004a0c7c1b783710cd2094c47c832c863f56ac744431d8cce1e0418880df0cd2009430d86190c2a185c2f185e711a214340368737063e0c6c91a8eb30a2a146418e82e3062623e473f431d863a3a3c7ad8d9e863f009430d861705d10c669d989ca8623185430b86670399088eb4380cb0526388a06fc6150c2e199c06f81cd8efe17243c340df8632009430d86150cce0c7c3c08ed7063e009416c86190cce19a432783110646032c06f804705063aea06fc0871246037c1118e0d250e0732191c6691b3a49ccac2431f804a186c30c8615123a1dec12580cb063d0a06242828105d90c7e79082ed1e321214710431b8f023b5c4924319804a186c30a86170cce0c6418d86670102009416c831f0bba3ae218fc6670cd2009430d86190c2e0c4404085bd219a02042f18eb5246a08040aa8eb6863b48d40088e8c8633199c30b86150c360b6401283191d621d24754431981021774748831908fa0b8c770431b88fa0c660b596471f7e1e0216bc2d71b790c5e785910f1e590c561818f26859b08ac6d68809040e3b3a115c2cd002208ac76043139d9636cc0088ee886233aec6d280111d690c3e2ee84d6861b0c347ba8dd704563daa186c30d0022081c7c1430d9bc608046f642d79e2a081c78b402585b20094753402789422232012c6670cd2135c33486190c36096c013849d0bba0094128c2d71e5d009e12d8669004e0d7c0ecc04700b301ec6d140278cce1e1c01382d91d4d009e2ee861b1d12094412d86190c2a185c3348601045a01640128f451e1a3d046e38f29004e081c7978e4f03b2126c7a1430781960ff2182c07b008d0c0e6d582071d990b66333866905b20bd6142802885e7369c1108ec085db05f466342e9ac8e3efa16cc66904e50b260a685dd05690b1e6d3827784d236ba0c6c26f1d8d01fe1a6807f031902c605888a104ed097612e8f871be2081c7bc42c18ad611d2158c72f243a47843a6429f8ec6471a13bc277053e08a41188df6853f37a40fc8f8a84ef37ec7cc822b1f1d09ae1358de91bee08046ee426b84d63dfc1158f7084d700441038f8a80673a44b3a80331bad097612e8f730442377a12ec26f04d509261188daa847b112427d8141082108be1c183810039084e1248daa83af36b41148da8830f36bc1678dac80b301647948f3704de371a0bace151c1e0a2470b414d85d2053476381ff1da10536134821b1d81048e0f6823b0ea50456089807481cb0394026812309ba4b0408a84f4824716e4072804d05fa0c4c0a6801d064a)))) (q (q (ReplayFast.packedGroup 6 0xf401b8e0d1b4a01ec07a84d11d710206039804d0036000402381151cae003c17e86bb1ce60204501802f028e08d4266408180f63f62039c04d00e600041ac8ea080e7020403980c9075a09fc0728001220e0272040c07306b6120426080c905fa0394032801b099a0cc41d984bd0b4e0a2c49a87110e3e020426884ab262617e43e384451f8a03f2040c01b099a0ecc05f81ef09e208ec1584073824e032417e80e500020eb41e1881f0f924ff404e80c901ca01cc17e8001075a0f0c40f87c901d207d4086852f048d01ce064800105c901be22381471ce501963c3806524e601943c389e10f0e0194b4380cb052617942a88e1880cb011c026817100ca04543c3877f07323954aac80f9019a382c03c84a480cb024c3c3405183220b4a004c5a900120e5c02891e52d2d0026032800d008e0064027806f0012156473d406f80120204032800d008e01e400c804f00de206c09f81790abe0d540bd40098102019400680470032013c40d81ad00e602640b98147009a095c1eb8239071e002204cc08100ca003402380790032013c22091e7073a07241a34073895e01ca049c0190efd01ce0408065001a00640238079068e479c1ce87150b520e5c0df84fd1d61019603292730aca0c12032c39700a20194049835500e605b417f409380ca01e402880d10102206c1b391f50c161ca40cc406580de01940234051810201bc7de844100a253aa040c11d00f615bc912807a80eb2fe4603838b00131c54004407380de05ec0bc818480cb00341ab832880a3014440d801906ce01643bf4051876a49cc0328051072e5afc9a19697008e0a3c44c90cf012a463c22f844f0a92245c036406580a25afc9a1804700f2368c0ac824f211d01460288059010201940e6865b00f23aac33984611b4501961cb878c80a30e5c40d805080330064084807280331dec3bc80811036006405084c500ca1d8c0978ea7093e1d02032c81b003256bc076877b0ef2020402685ab072e1da40399059013249fc81d8941261e016c032809304c2259403a40938ef61de4040881b00320e5c2d5876900e6013405084c52b5e49fc82c80ed1282024c0368067133e3a9c26b845d08ae067c202863b122d028626d944d0595024e289809a80eb0d9ca26837480e700642d5807480331dec3bc881b003204bc72080d9009a06b411c8081054a01cc04c8e6f0e22042c04d40738ef61de440d8019025e020402681ad289a059411c4019a4e6024c3bd86830ef2020440d80a109b6131403980190b6a026a039c77b103601cc29840a18126089402340938ef6024a04cd05905c2152a049c04d0b56410498785ab10360e9402692732ab23a240f580e727ce567c036402d874a42e481d85ab2736537c051804d019200acac3816e8057024c81d85ab074a25249cd802b01420a9436b83bb01320444162402ba07616ac1d28001009a25249cd94df08ee561c16e802d01ae011c026820f207602ac367802b0d0639c405381470a61029e0708fe1099900ae93f83a51cde09ec85784fd032e029ca388e89050a00aa053d03b09a2514c0534093a07649fc2d583a50f0e24d4857871f09fa1c6c279830101361b444fb840d122e41a404982b481d702fc2b5815f2a165a5487d85a1092614fa05fc0bf0f0603769399687054d02fe05f80eb24e61de406e40eb815e000475040dd810209cc26b8222817f159c0af84df2a16219439a81a906ae04143c140b384aa085c0e88dd4815f0d6402a40ad8ce6009481840a79d52368c0088ea280b3134c02c80a7015a49cc07240ad89a6016405380ad0eae5a1c02684d1097206b414981452636034406c87cd00ae1ebc36b80ff00fa5a1c94c8266815b5a1c026877906ae0ed493984630a3e15041f380e5096a032c0f380bf1c421f1c29588eb0565029e269805909a212e402680c901ca0a9c13f80ad014e169c000809d126a3a8405c86ff0e3e0d640748e0b1d560bec6d182951d45029e08d80a6815b134c02c804d01920a9c07284d1097202bc17c81e5017202b406887cd0dae09c415f90530f5e0dbc07f83ef1d4600441038ea9049a3a92057c27f013902b617c80d90a5209e414640a7897a14ac28f80d907c5016602c84d1012a076202cc4d3008e134403d8059014e110402380e5018e0a4c09d40a789a20164053844112e9029e05784d1038a3684269804d2d2e039405380d9056d029e02382f11bfe02e4aa4814e80b302bc269804700b2029c2b68047009a0a34165805701ba40ec12f80e4814f134425c85b90159016605784d100b2134c023804d00f612e405589752b0a030413681c500ae0a040534059808e134402c40af89a6134436b80af0166087c07580f72ad6068207bc4d3008e045402682f101ca134431994531c020a4c05c82430a3e2adc25540eb89a60dca059c4d3008e02bc08a804d05e20394268807b012a365c07c8d8d052602e412195490a3d02be2d481e30dae011c268807b054650da056c07b150d018e40d8062812f025c0574075872e4e6200dc075015a0dcc059807501ee4f94056801b009a206c07581c5008e0a4c065814b022a4b041c481af0f8e3f1408b84d10cd6070c35e877900ae013c2da8db8822f04542bb807b261a38140998d90816701d407b93e5103602cc07540f7815a01d4155877e815b4f9400d804d00ea) (q (ReplayFast.packedGroup 6 0x460988043016201bc00880630ec6037428340638262010c0588011010601bc031849701ba1642041c13100860294058806f00c619ec358861d25aa14340cd8132802304c43c08083008604c400880b08107010c09880b1000e0244041841110f20cd44d587630a1a06440cd8332816303bc05980c300c210444d580570181010e833861f227e04840988043011a0f444c985e4808704c43c09067238a1d7c09880430ec6187c07a814102ee02c4b298f3f0212371a058d0670ebe04c402187630c3e03d40a096c304fe03e443c8649016237e47ce82311f19050696f801b0c7e09fc07c41318dfa03da021c61f0f021d8c07a8042824347143af81b281f318a474e8dad1dd2254474940cf803626ac3b1863d00de01cc0678506819300c4845401181521d8c039806f238e067c35386af0326004406780a4802318f4039801100e604840c340a980e64b7cb6185e50ec6067c06487370151037603982b5019f138c003807304d64b7c00d89ab0b161d8c3b3850d0262016c06780370bfd033e12c80dd053101c6037807300c64bbc88f4043847601b2003c67300e201cc0038013808600467958f3f00223722003c00700e201cc833861f019e179435a87670cfe004a067d1c50366033c1e887670f01033e89f91c502ee06cc30f867313261d8c19080a8802747140bb81b300264472003c07100e6011c003807b01f1001e067807100de01cc8e288a1000e000c0bb811d093a126444040f98ce6061a067c04700e219cc0398daf1dc6060407c91c51cc101c63af806f00e6050447c8143019e01c44d541438ebe19cc03982b48283025402a875f0ce601cc0d3927700c20ad2099c58b09be1384279913b020504860fc829501c103e677180111d8d02c634180b101f201b408e8ee30a2a3b4208ec1d703f204261188ece815702ac04d8a0481670504099408b861a02cc186808b1bb207fc6f240f781360302045c30d044209bc7b64051812201440458087024203da050ce451c920a24725409181860144048808b014202ac26f811d032213fc32381088123028426f811d032213aa028c1430156028404d80c309be27fc971811d00a202420a1c0ab0142030c4ff91908283050c0f981408287050c10b81d11edd050e7bb82011f090506099822905123daa09ec29d07fa0b6c176412189be0284055815d1dde048209dc22f27c504e6055801b015a14ca09ac4df023904ce0998f751eda086c7be413382663e0c1018f90826707fc1348f88800308f40004131859a0002097c2c90001049e1258000823b458c000411b841a000208bc20b000101260248000822b06e4000411183060002085c2eb000104260aa800081fb166400040f98b2a000207bc141000103d61f2800081e3161c00040ed837a0002074c3370001039e078800081cb0df400040e391de0002070c80900010376493800081af3bdc00040d18fea0002066c8cd000103264688000818f433400040c5ad1a0002061d0fb000103068438000817f1adc00040ab8b760002053c5d50001028e2b88000814315ac000409d8b7a000204dc5a1000102663bb800081271df4000408d8ef60002042c4cf000102062ef800080e71774000406f8bb60002032c5d90001018e2eb800080b3169400040578b460002026cc770001010e0218f29052a371a021c1f9059d00fe01f80431be609a46fe4043852a09bc7cb403f9f0237840fb8f7a807b15bc000402d89a60002005c00b00020e842d283010381002e113800a804b158c000400b804a002c1e2823e801700949679059001649fc012c001074216940df803f00020094061905c804b4164005c02506c200041d085a50382030413883bb1f2a416415e82bb00160ccc19682d51282019c0f0913a804b04c4000401b8ce600943364015876a3f048c2400f84560942000c00101ba0194000800f008e039406382a7001f000493980650002110400a800f00b20e5c2d4969721da4e64a754015801e000400c91e700ca038c02b80d90882002440d8e4128a2368a007c04723ce0194000881b0032135412b83450e2a018c071805702ce01dc26f8eb10b525a5c18082f722ad001600280030035000600a800f007a0004002801b806a17da000c03d0002005400780730036019404784d10f0607c4016403d807a000400a8073008e021498685771d5100f62898783001e006c032809b005900ae2e08a048003005400785a900e601340008361032a00ac26f856525c62794046402b803600040398047001e16a400a804d06c2065401584cd09aa0dfc123402ba9e600ac037802e8057144c26f856525c60234a5483a900c2390c74c8eb701b2074a00ac0150f06003c039801b00ca267c01540159b4601cc02380652ca201ea007c073009a011c08a8e55001e005407c95b2802b003c039804d007a0194023801b022a02041b08e55027a0054ad786d72ad603149c984d10341003e039804d007a0194023801b022a02041b08e55027a005435d800f01ca18cc02195af14061b5cab5802f018a035c05b8214808701940398047022a013472a800f0c66134407c9394807b0194039804701ca01340408361007a045472a403d804208b401e8037008a010c04984d100f636346d38d9f017202dc30987e32611024e01b803d272502060398047022a00040328e570102) (ReplayFast.packedGroup 6 0x296042806900520294642829b02e2029c03f80a30ce608ec77140a7810a03aa052c08501d64f9461d817100fe02142be80690052028ca26823b19f255b4065848b1c29025e034878081230274016803f018d02262c4808e810f137c012817100f60a0c0f6807d027237d2041c3b301cd020604d806e80ff00bc02ec00d008d012e6218147012e2aaa018c06d00220fdc025806900620254016805d029a024c0348975005a01fa02ec04b006201a400296a10101012e1fb80311d2a01a4016803b07ea170c759851d011e01740254031810600c430c82fb005a4e4a018c3f7005a00c2041c3f7005a009a040c3f72caa04ba03fc2590279019e04e80a301010156141807e80a3473414e404d872a03ca022c1910073007c0428066806f0e0c9f1401f803e014443c8335015e0cca00fc069003e02b4051800d0a92245c017401f814604bc36683f50146188c0578674801b028c0064015804e001c029400d801a027400a400d814e0034b4380ca802b007c053801500aa01b40068069008a021c0448039006e19cc001829d034e013425a82ef00510136053801500aa0ae41da918506e249ba022c0a7002a015403680910006464c022823b1c290116053800d00d212d401481ed014e01b411d800d011a020c05080fb0e2a248c15883b3023d007e02680150076029c02a845907ea170c74a803b08b20fd43118102802b005404e8357035606a4022810702b63bbc00f40158156029c05280ef010a21e41ab81a910fa0052058c04522d604b406640ab8156029c06d40ab81ee01a404280ac8153021406140a780a2029a02ac35f00a9029e1ab82368143026c05180c500d2000c9fd8fbd0f01024604d80c4811703b401b88f92d422222041c083096a02dc5f34083896a337203ec025015501c6034804680df00f4062406b813a02fa034c02d00cf028c07b4065a14a045a031c08b00d2046202dd167082221dc2f182fb01de071c01a811a806300c402d4027804e0c52018c031044207dc76840538426014c163405b9d9a092476d404b9cee39f410d8e78808702540308f5b10f20992010c0211b5500fe0518025007a010c01f8eb300f601f43978b10807f010c01f80a3007a0254012809b0542076c32391330e6e1c34287804b00a7084c0fb818c8097027401f803d014602540b481da8087028c01e8095007e369c0218073012636ac3398276808700f40518095007e369c02591e7008619cc6d7826900e6084a025c361036e3692021c0a3007a025401f8da7008636bc134802d0425010e051803d012a010c0168daa808700fc051803d012a009425c802710ee18f437c91670ce2186c09e403f807a028c023807b09d213ec053803d0082028c0398095007e00cc10d8daf00d24e4a020c09b21b61a842c8804120e500ce274809b1b52129c6ca8041006500fe051803d012a01cc6d5403389d2026c8548590806336bc10d8da8804f0bcc0ff826f1b51008672e817f1d71006e04e849309dd0006030803b0001001e31e801a80033ebc0004003804222840088003000e01cc0b591ad004e114410940278042000c00391ad002205ac4508073062900860088003000e01cc341816b004e59cc228887d004226aa013c00700e600440b580a3004e1d7c04a814d0c2a40c496f801b0c7e0fa44d58767229e2842013cecd1b560c0c1188ec31db603a427c92df003618fc7488ee104fe18a44a88e9a80231be4008800700e6009c0a64011800e0194001806b013259cc97680110a6a00cc37c80a700e600c403640338d4204943044031ace6192c1fb8047027e153c01883bd02c207542f584a709b201ec6d18047012a3b2419c81530f7e215c2da8520806314d401881cb235a4e4a001c007009205c401380030de6026437c800700ca01cc0a68033004a53ac43c80950256018413291750bde44bc1a881b50a1d00ce003807300ca000c37c8027029a04a400186f9004e001c039814d00ce019403684a70a72432a013c00700e644fc3af93928007001c039800300661d7c0b580271cf100ce001800700e600cc96f814c8067001c0398003006612c4135814c8067000c0038073006619cc05e80a3012900ce003807300660a5c0fe939301465a82019c003000e01cc01987671356006c0a6403384fe08b4019800700ca016c89786a1038e000c0538073029a14ec13590df2c1a0a62019c00700e605ac00180a71f4a02f430a801b0c7e1ac4314804b05ae1d8c12e9161006642347484027860636ac76184fb1cba05cc02440118146001a001c00302d626ac00380730c7a191c34180208007001c053806500e6000c2f287670021008605a83771db500462f28011037e25249cd8027115900460b5801b01963b6c70981ed096a00a2001c16b000609fc00d800700e61a0c3c087630f321c3c008812b1d2203a4109401180e602d476d86030e1e21e40958e9b22ee36aa001c4af00061d7c09580910129000e0038025011a17d400d800700e601b4208873700062284397803e800f010c0088093011a26ac00d80b10022024c04685e5095e001a008c0430262004400d80cf1356039402b829e8023018c00880470262010c07b8007045a127424d80a904fe0284038809b09be5abc036824501c23a747738ee3052a014c0c387e905221f84010803910c23a4a031c0430569))) (q (ReplayFast.packedGroup 6 0x44066800316f600040f691e7005e30ac1a282050e5e0da41b183b102463074452800b0ff223dc6064011802a02040084015800a000c05a81710032031c1bf801b050601ec11a801500ed006e00280ab0032031c1bf8003016a08d403b8a0304ea026c26f80c500d211dc39a80fd0c210066002800323ce02d2008c27300f60a0c1a58011001a00b475040038006015c0554003803600bc2ac801904e601ec00681710032006c0178559012a06b44ba801104b206b40018039053a007200dc0190036000200ec1ad017202dc0be848a8033006401480b9010201ec14181ad02e2016a00cc0290172020403980d700f606b40b88dab12ea00e2006cdab00e636b2002c00d000a4f9c0364005815200340008004802307b47718073003d00360088047001a029a008c08100ba00bc11d8047001f028c7544005801e0014023800d0afa0044017801908ca02f200cc00d002200bc2be80bf2cfe54bc46580c7104e0b7c9fa80328023020c0754005801e05c400280190046020c03d8011076a0d5494380bd003a54e405d401d876a03648fa8729003a04fc068401da7221f5c3e1807b0506090402a818906720d14019810d018e11e400e809f13e1008e9f38052803300649f3802e803305c400d828300f60052008c0110065005604d8007804a00ac6d64005802a016400280e327ce01da002c07b00b202640b88019000a023cb50806101560e94088812f0c9e09ac003858b00e6008a00ccdad0082004a00ac17100320024018801508820044025403186d6043402c809900120ed47de96bf018e0ce40c787c11fa253540144011812a004411940238506019406d8ee2803f07b41398eda801f003c04081ad0196035c011800d008e01ec01c80b9016e16e40148a8703da32bc943801e804706b40658023091600e405180310b3a013c46188c90f921f6c0d894db021a00d2027d67f009b03ac017403981ae018c70940238766035c1c180872c4a0c2c7e48fc503ba207c411802905da4bf4a6d926b26821f243d7879d016e07d406980d502021afc361872b01fe043c01182a8806b04fc01c401b810a024200ac08327ce013a007c081001e02c400a801b050608ec023804f006200d4a8181bb018500d6059947d0fa222f4059900f0142031a00fc011012a36ba00dc0d71d5201cc7534015801e005400d800d03b1006e0068395035a02544ba801b003e00d40fe8291025d00d600681ad12ea000c14e401fa0ce014200ac00d008e0e5400781ad002a419c00f897500a1007e03d80d71b5500560078015001a06b44ba801b029a018400180888037033c026400f811a02c405280310172028c0b883a300ae00d40019417001e08ec03f84df0e3e036c038809702ea385c8ad801b0239003e1d18057014a028c0019417016200c405c8171006a06b470a85fb001e007caa7847701e201fc04990ca814b02c41d18057006a06b405280b900c7011c03d828300e6016e70a89751b5900d606b81ad006a011c03d8dab000625d408a83fd014900d60d68171014600c405c80c301ae01fc11d8e3900b600d4031405780ae01ba058c3c10216021e40e9624800f001c13584b080030004043404d80020132028c00100a1027604e80b0800f000400340db800204e206bc00102d5033e000819c815b000405640538002014a066c0011881031e000847c818b02742c840bf80022f4a05ec001177102ee0008bf2816b00045c24029800200a2059c0011ac502ae000878080cb00bc12280b2806b00d4032401380e60052007c00f0156004a059c07b038a051c6d680c91cf502be01780a7814e019a04cc54f018a0a0a04bc71f05f6041404e81df000202b4323812e81270004056887d025d005600080148123000406b407181460572034c09b298d00e601c81a480a701dc5f5404b8122329a019c091172d00c60068096805b02bc2d64027804a04d2008c0910ce5000604e802d000201c405f807b004d00060348047013a02640008093002200b406380bf004a013c018872f27ce3acc5bd893310fa3b341428bcc8023027401680990002024c0488053009604340898d29017e00cc23c8d5900220c1a025c09d012602640008053005a012c72e80bf050a3562025c053013a024c04c8001005a031c05f802509f6153c02780310e5e012c6ac8011077a24cc43f890f07f9014e04e802d018e027401695490132009402780bf006201ec00080930e5e4f9c7598053185624cc43e8ecd050a3482029c09d005a009405f80310126000404880bb0196122c6c683351c210006038800100660d2c0294033813a02441a8802d024e031a000c09d005a02fc038807b004e031c012803100660d2c029809d018e13e427d80bf01d200047478ecd1daa396c17382851781014e04e802d017e01c403d80270132031c012804f000602cc4838234804f027401680bf018e0094018809b00d20104013813709da014c0a68da90dea5a84258405380d2129c06f802d29d5009e01680690d42436ca6f9585004e21dc0294041813a13a427d8040806700b406183830132013c0348235008d000604e8001006502ce048802d00d20a141fe8dab1d725614044825b00c20532055c02d089a001a052c0a500520ecc04b804727ce00bc0738086814b025c023802d27ce030c0174097814a019e04b805700cd) (q (ReplayFast.packedGroup 4 0x5024610400d800a15f400486bd001a4fd49f1813b070655ac5b9400d800620747e29241015d002e00280b5070600dc40f87c900190026000800500120eb43b788c3118e1f24402879d0016011c2be80b5070600369898028801700040238005075a0f241c1836507960ce4aae93f50afa04ec5048b7316f2005c0fd847916ee0114156821104c6193c37684c516fd00261d6881d1f8a1dba003c0f700020122001c05d000300047de809b0002001c1aa803f01820214001800106aa00fc0044007800e000c4d7803d00e601ec0108273018e0d146df4007800e3ef40004007800e026c037802500150026141807b1b59001e002806d0ab20004003808d021a000c00484af00ea01e4006400982e200248a28003002201cc9c9401180da15647544009800201b42ac800300121104006c03f1b8d001e040800700170a0c03d80031b59001e00083b9013a004c001c003010a01ac001c171000601f4064809500020d54021912502e2025402f8253011e00ec097400382e2020404a80012b360d548b596a1007623e401383b92ab2010c1b8812f015a094c1974001813605c4040828300f60004003802e8003002c04080d70002000c99d80bf03da412c5d786c72052513a005c08101ae01ec141800102e2022c0064001800a004461d8081000a) (ReplayFast.packedGroup 2 0x49f28003000a001c00080850e5e0132000c001008d0016004800b001a02140008003000a03ac57b400d80020014001800900ce2bda005c001000a000c0048af7014600bc07b80850476003a004c001008e0014004857d001a0eb400586c716ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39041 : (runProg 6 (evenMask 217) (s39041,get4 s39041 0) p39041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h24 h60 h63 h64 h80 h88 h91 h102 h103 h106 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s39041 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3534,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z923,Z4364,Z923,Z923⟩,⟨(R u103 Z1796 103),Z5202,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2522,(R (R Z6902 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z165,Z3771,Z165,Z165⟩,⟨Z1114,Z4567,Z1114,Z1114⟩,⟨Z1937,Z5348,Z1937,Z1937⟩,⟨(R Z2731 u125 125),(R (R Z7305 u16 16) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4086 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1350,Z4933,Z1350,Z1350⟩,⟨(R u106 Z2180 106),Z5540,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z2889 u88 88),(R (R Z7509 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z580,Z4202,Z580,Z580⟩,⟨(R u29 Z1502 29),Z5067,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2303 45),(R Z5809 u102 102),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u128 (R (R Z3312 u124 124) u127 127) 128),Z7757,(R u128 (R (R Z3312 u124 124) u127 127) 128),(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨Z969,Z4408,Z969,Z969⟩,⟨Z1825,(R Z5226 u102 102),Z1825,Z1825⟩,⟨(R u113 Z2555 113),(R (R Z6971 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1146,(R Z4603 u102 102),Z1146,Z1146⟩,⟨(R u103 Z2015 103),Z5406,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2757,(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u106 Z489 106),Z4122,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u91 Z1396 91),(R Z4957 u102 102),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2211,(R Z5599 u102 102),Z2211,Z2211⟩,⟨Z2990,(R (R Z7638 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨Z611,Z4236,Z611,Z611⟩,⟨(R u93 Z1534 93),Z5092,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z6780 u16 16) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3339,Z7830,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3660,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1009,Z4448,Z1009,Z1009⟩,⟨Z1842,Z5264,Z1842,Z1842⟩,⟨(R u113 Z2612 113),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z281,Z3881,Z281,Z281⟩,⟨(R Z1198 u88 88),Z4687,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2044,Z5439,Z2044,Z2044⟩,⟨Z2791,(R (R Z7444 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨Z513,Z4146,Z513,Z513⟩,⟨Z1427,Z4985,Z1427,Z1427⟩,⟨Z2235,Z5641,Z2235,Z2235⟩,⟨(R u60 Z3061 60),(R (R Z7668 u24 24) u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4291,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨Z1606,(R Z5118 u102 102),Z1606,Z1606⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6819 u24 24) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1038 u88 88),Z4529,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1863,Z5308,Z1863,Z1863⟩,⟨Z2651,(R (R Z7196 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u103 Z341 103),Z4060,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1321,Z4910,Z1321,Z1321⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5495,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2841,(R (R Z7465 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z550 91),Z4171,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1465 u124 124),(R Z5024 u102 102),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u60 Z2262 60),Z5745,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R Z3183 u61 61),Z7716,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4332,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5159 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),Z6846,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3559,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,(R Z4385 u102 102),Z931,Z931⟩,⟨(R u103 Z1808 103),Z5208,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2527 49),(R (R Z6933 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z182,Z3794,Z182,Z182⟩,⟨(R Z1119 u24 24),Z4573,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1946,Z5368,Z1946,Z1946⟩,⟨Z2742,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z440 65),Z4099,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,Z4939,Z1356,Z1356⟩,⟨(R u106 Z2184 106),Z5547,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u113 Z2921 113),(R (R Z7569 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4211,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1506 29),Z5073,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2315 109),Z5858,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 (R Z3316 u124 124) 128),Z7776,(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z980 91),Z4426,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1829,Z5233,Z1829,Z1829⟩,⟨Z2575,(R (R Z6979 u24 24) u88 88),Z2575,Z2575⟩⟩,⟨⟨(R Z244 u77 77),Z3861,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1167,(R Z4607 u102 102),Z1167,Z1167⟩,⟨(R u103 Z2022 103),Z5418,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2771,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),Z2771,Z2771⟩⟩,⟨⟨Z496,Z4128,Z496,Z496⟩,⟨(R u91 Z1404 91),Z4964,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2215,Z5606,Z2215,Z2215⟩,⟨Z2999,(R (R Z7645 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z616 u80 80),Z4246,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1555 29),Z5098,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R (R Z6784 u16 16) u80 80),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3361⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3672,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1015 u24 24),Z4453,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1846,Z5272,Z1846,Z1846⟩,⟨(R u113 Z2616 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3885,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u29 Z1260 29),Z4701,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u8 Z2048 8),Z5458,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u63 Z2802 63),(R (R Z7448 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z521,Z4150,Z521,Z521⟩,⟨(R u60 Z1431 60),Z5002,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2239,(R Z5708 u102 102),Z2239,Z2239⟩,⟨(R u60 Z3068 60),(R (R Z7673 u24 24) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4296,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5125,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R Z2456 u64 64),(R (R Z6823 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,Z4535,Z1042,Z1042⟩,⟨Z1867,Z5322,Z1867,Z1867⟩,⟨Z2670,(R (R Z7232 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u103 Z345 103),Z4066,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1328,Z4916,Z1328,Z1328⟩,⟨(R u106 Z2164 106),Z5510,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7471 u16 16) u80 80),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z556,Z4176,Z556,Z556⟩,⟨(R u29 Z1474 29),Z5043,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2273,(R Z5757 u102 102),Z2273,Z2273⟩,⟨(R Z3209 u125 125),Z7730,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z883,Z4346,Z883,Z883⟩,⟨Z1724,Z5178,Z1724,Z1724⟩,⟨(R u113 Z2509 113),Z6851,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,Z4398,Z936,Z936⟩,⟨Z1815,(R Z5213 u102 102),Z1815,Z1815⟩,⟨(R u49 Z2531 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3823,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1128,Z4583,Z1128,Z1128⟩,⟨Z1950,Z5378,Z1950,Z1950⟩,⟨Z2747,(R (R Z7403 u16 16) u80 80),Z2747,Z2747⟩⟩,⟨⟨Z465,Z4105,Z465,Z465⟩,⟨(R u91 Z1388 91),Z4946,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u106 Z2188 106),(R Z5555 u102 102),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z2946,(R (R Z7575 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z593,(R Z4218 u102 102),Z593,Z593⟩,⟨(R u29 Z1510 29),(R Z5079 u102 102),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z6724,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨Z3323,Z7797,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z992,Z4430,Z992,Z992⟩,⟨Z1833,Z5241,Z1833,Z1833⟩,⟨(R u49 Z2588 49),Z6995,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z256,Z3873,Z256,Z256⟩,⟨(R Z1172 u24 24),(R Z4616 u102 102),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2026 103),Z5425,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2781 u102 102),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u106 Z500 106),Z4134,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u91 Z1409 91),(R Z4970 u102 102),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2221,Z5613,Z2221,Z2221⟩,⟨(R u63 Z3011 63),(R (R Z7655 u24 24) u88 88),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4258,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5105,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6788 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3697,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1024,Z4463,Z1024,Z1024⟩,⟨Z1852,(R Z5280 u102 102),Z1852,Z1852⟩,⟨(R u60 Z2633 60),(R (R Z7113 u24 24) u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z300,(R Z3938 u102 102),Z300,Z300⟩,⟨(R u93 Z1286 93),Z4714,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2062 103),Z5468,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2817,(R (R Z7455 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z539,(R Z4154 u102 102),Z539,Z539⟩,⟨(R u91 Z1441 91),Z5008,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨(R u60 Z2248 60),Z5715,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7697,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4314,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u128 Z1645 128),Z5143,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6831,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3458⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3759,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u93 Z1070 93),Z4545,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,Z5334,Z1871,Z1871⟩,⟨(R Z2678 u124 124),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u8 Z357 8),Z4071,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1335,Z4922,Z1335,Z1335⟩,⟨(R u106 Z2171 106),Z5516,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2867,(R (R Z7476 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z565,Z4190,Z565,Z565⟩,⟨(R u93 Z1485 93),Z5052,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u106 Z2281 106),Z5777,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7736,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z900,Z4351,Z900,Z900⟩,⟨(R u106 Z1752 106),Z5185,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2513 113),Z6860,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3595,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z960 u27 27),Z4403,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1821,Z5220,Z1821,Z1821⟩,⟨(R u113 Z2551 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3829,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),(R Z4599 u102 102),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2008 103),(R Z5386 u102 102),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2751,(R (R Z7412 u16 16) u80 80),Z2751,Z2751⟩⟩,⟨⟨(R Z483 u42 42),Z4113,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u91 Z1392 91),Z4952,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2199,Z5575,Z2199,Z2199⟩,⟨Z2964,(R (R Z7633 u24 24) u88 88),Z2964,Z2964⟩⟩,⟨⟨Z601,Z4230,Z601,Z601⟩,⟨(R u93 Z1530 93),Z5086,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2333 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3331,Z7818,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,(R Z4436 u102 102),Z999,Z999⟩,⟨Z1837,Z5258,Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z7009,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3877,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1193,Z4677,Z1193,Z1193⟩,⟨Z2030,Z5433,Z2030,Z2030⟩,⟨(R Z2785 u102 102),(R (R Z7436 u16 16) u80 80),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u106 Z504 106),Z4138,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1413,Z4977,Z1413,Z1413⟩,⟨Z2229,(R Z5621 u102 102),Z2229,Z2229⟩,⟨(R u60 Z3054 60),(R (R Z7661 u24 24) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z714,Z4276,Z714,Z714⟩,⟨(R u93 Z1582 93),Z5111,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6808,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3718,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1031,Z4516,Z1031,Z1031⟩,⟨Z1857,Z5299,Z1857,Z1857⟩,⟨(R u60 Z2645 60),(R (R Z7192 u16 16) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u8 Z308 8),Z4054,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1307,Z4905,Z1307,Z1307⟩,⟨Z2083,(R Z5476 u102 102),Z2083,Z2083⟩,⟨(R u103 Z2829 103),(R (R Z7461 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z545,Z4166,Z545,Z545⟩,⟨(R u91 Z1447 91),Z5016,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u60 Z2252 60),(R Z5723 u102 102),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7710,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4326,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5151,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u128 Z2473 128),Z6841,(R u128 Z2473 128),(R u128 Z2473 128)⟩,Z3464⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3763,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u93 Z1083 93),(R Z4553 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1917 109),Z5342,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2694 49),(R (R Z7299 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4080,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1344,Z4927,Z1344,Z1344⟩,⟨(R u106 Z2176 106),(R Z5533 u102 102),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u128 Z2877 128),(R (R Z7481 u16 16) u80 80),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z573,Z4196,Z573,Z573⟩,⟨(R u93 Z1493 93),Z5060,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),(R Z5802 u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u128 Z3305 128),Z7745,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨Z907,Z4356,Z907,Z907⟩,⟨(R Z1786 u39 39),Z5195,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2517 113),Z6867,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z925,Z4370,Z925,Z925⟩,⟨(R u103 Z1797 103),Z5203,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2524 49),(R (R Z6905 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z175,Z3773,Z175,Z175⟩,⟨(R Z1116 u24 24),Z4568,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1940,Z5363,Z1940,Z1940⟩,⟨Z2734,Z7323,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z415 1),(R Z4087 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1353,Z4935,Z1353,Z1353⟩,⟨(R u106 Z2181 106),(R Z5542 u102 102),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u49 Z2895 49),Z7515,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z581,Z4203,Z581,Z581⟩,⟨(R u29 Z1503 29),Z5068,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z5812 u102 102),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),Z7769,(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z970 91),Z4414,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1826,Z5229,Z1826,Z1826⟩,⟨(R u113 Z2556 113),(R (R Z6974 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1147 u88 88),(R Z4604 u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2016 103),Z5408,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2762,(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z491,Z4123,Z491,Z491⟩,⟨(R u91 Z1400 91),Z4960,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2212,Z5602,Z2212,Z2212⟩,⟨(R u106 Z2991 106),(R (R Z7639 u24 24) u88 88),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R Z612 u80 80),Z4238,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5093 u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2358 109),(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3341,Z7840,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1010 u24 24),Z4450,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1843,Z5266,Z1843,Z1843⟩,⟨(R u113 Z2613 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z290,Z3882,Z290,Z290⟩,⟨(R Z1199 u88 88),Z4688,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u8 Z2045 8),Z5441,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u63 Z2792 63),(R (R Z7445 u16 16) u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z516,Z4147,Z516,Z516⟩,⟨(R u60 Z1428 60),Z4986,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2236,Z5643,Z2236,Z2236⟩,⟨(R u60 Z3062 60),(R (R Z7669 u24 24) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z722 u77 77),Z4292,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5121,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2421 109),(R (R Z6820 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1039,Z4531,Z1039,Z1039⟩,⟨Z1864,Z5314,Z1864,Z1864⟩,⟨Z2660,(R (R Z7203 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u103 Z342 103),Z4062,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1322,Z4911,Z1322,Z1322⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5497,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2843,(R (R Z7468 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z551,Z4172,Z551,Z551⟩,⟨(R u29 Z1468 29),(R Z5025 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u106 Z2269 106),Z5748,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u128 Z3195 128),Z7720,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4334 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5160 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),Z6848,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3560,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,(R Z4386 u102 102),Z932,Z932⟩,⟨(R u103 Z1809 103),Z5209,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2528 49),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z187,Z3810,Z187,Z187⟩,⟨Z1120,Z4575,Z1120,Z1120⟩,⟨Z1947,(R Z5373 u102 102),Z1947,Z1947⟩,⟨Z2743,(R (R Z7400 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨(R Z455 u77 77),Z4100,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1357,Z4941,Z1357,Z1357⟩,⟨(R u106 Z2185 106),Z5549,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u113 Z2928 113),(R (R Z7570 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4212,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1507 29),Z5074,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2318 109),Z5864,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3317,Z7777,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z985,Z4427,Z985,Z985⟩,⟨Z1830,Z5236,Z1830,Z1830⟩,⟨(R u49 Z2576 49),Z6984,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,Z3863,Z247,Z247⟩,⟨(R Z1169 u24 24),(R Z4608 u102 102),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2023 103),Z5420,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2773,(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z497,Z4130,Z497,Z497⟩,⟨(R u91 Z1406 91),Z4966,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2217,(R Z5608 u102 102),Z2217,Z2217⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7646 u24 24) u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z617 u80 80),Z4247,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1556 29),Z5100,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2365 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3675,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1018,Z4454,Z1018,Z1018⟩,⟨Z1847,Z5273,Z1847,Z1847⟩,⟨(R u113 Z2617 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3886,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u29 Z1261 29),Z4702,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u8 Z2049 8),Z5459,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u63 Z2805 63),(R (R Z7450 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z525,Z4151,Z525,Z525⟩,⟨(R u60 Z1432 60),(R Z5003 u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2240,Z5711,Z2240,Z2240⟩,⟨(R u60 Z3072 60),(R (R Z7674 u24 24) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4298,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5138,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2457 u16 16),(R (R Z6824 u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3741,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),Z4536,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1868,Z5327,Z1868,Z1868⟩,⟨Z2673,(R (R Z7235 u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨(R u103 Z346 103),Z4067,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1329,Z4917,Z1329,Z1329⟩,⟨(R u106 Z2165 106),Z5511,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7472 u16 16) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u91 Z557 91),Z4182,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1477 29),Z5045,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2275,(R Z5759 u102 102),Z2275,Z2275⟩,⟨(R u63 Z3228 63),Z7733,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z894,Z4347,Z894,Z894⟩,⟨Z1735,Z5179,Z1735,Z1735⟩,⟨(R u113 Z2510 113),Z6853,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z946,Z4399,Z946,Z946⟩,⟨Z1818,Z5216,Z1818,Z1818⟩,⟨(R u49 Z2532 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z191,Z3826,Z191,Z191⟩,⟨Z1131,Z4584,Z1131,Z1131⟩,⟨(R u103 Z2004 103),Z5380,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2748,(R (R Z7404 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨Z471,Z4106,Z471,Z471⟩,⟨(R u91 Z1389 91),Z4947,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2189,(R Z5557 u102 102),Z2189,Z2189⟩,⟨(R u60 Z2950 60),Z7580,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z594,(R Z4219 u102 102),Z594,Z594⟩,⟨(R u93 Z1527 93),Z5082,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,Z6725,Z2329,Z2329⟩,⟨Z3325,Z7798,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z993,Z4432,Z993,Z993⟩,⟨Z1834,Z5242,Z1834,Z1834⟩,⟨(R u49 Z2589 49),Z6998,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u8 Z258 8),Z3874,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R Z1173 u24 24),Z4673,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2027 103),Z5426,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2782,(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u106 Z501 106),Z4135,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u91 Z1410 91),Z4973,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2222,Z5615,Z2222,Z2222⟩,⟨(R u91 Z3041 91),(R (R Z7657 u24 24) u88 88),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4262,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5106 u102 102),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u45 Z2386 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3703,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1025,Z4464,Z1025,Z1025⟩,⟨Z1854,(R Z5281 u102 102),Z1854,Z1854⟩,⟨(R u60 Z2639 60),(R (R Z7173 u16 16) u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u8 Z302 8),Z4050,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u93 Z1287 93),Z4715,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2064 103),Z5469,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2819 103),(R (R Z7456 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4155 u102 102),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1442 91),Z5010,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨Z2249,(R Z5719 u102 102),Z2249,Z2249⟩,⟨(R (R u60 Z3077 60) u64 64),Z7705,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4316,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5144,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6833,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3460⟩⟩,⟨⟨⟨Z149,Z3760,Z149,Z149⟩,⟨(R u93 Z1076 93),Z4546,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1894 u39 39),Z5335,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R Z2679 u124 124),(R (R Z7296 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u8 Z360 8),Z4072,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1336,Z4923,Z1336,Z1336⟩,⟨(R u106 Z2172 106),Z5517,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u128 Z2868 128),(R (R Z7477 u16 16) u80 80),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z567,Z4192,Z567,Z567⟩,⟨(R u93 Z1486 93),Z5057,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u106 Z2283 106),Z5779,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7738,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z901,Z4352,Z901,Z901⟩,⟨(R u106 Z1753 106),Z5188,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2514 113),Z6861,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z962 u27 27),Z4404,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1822,Z5222,Z1822,Z1822⟩,⟨(R u113 Z2552 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3830,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1143 u88 88),(R Z4600 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2009 103),(R Z5388 u102 102),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2752,(R (R Z7415 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨(R Z484 u42 42),Z4114,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u91 Z1393 91),Z4953,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2205,Z5577,Z2205,Z2205⟩,⟨(R u106 Z2978 106),(R (R Z7635 u24 24) u88 88),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z605,Z4231,Z605,Z605⟩,⟨(R u93 Z1531 93),Z5088,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2337 45),Z6766,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3333,Z7820,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,Z4445,Z1003,Z1003⟩,⟨Z1838,(R Z5259 u102 102),Z1838,Z1838⟩,⟨(R u113 Z2603 113),Z7013,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3878,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1195 u88 88),Z4679,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2041,(R Z5434 u102 102),Z2041,Z2041⟩,⟨(R Z2786 u102 102),(R (R Z7437 u16 16) u80 80),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u106 Z505 106),Z4139,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1424,Z4980,Z1424,Z1424⟩,⟨Z2230,(R Z5623 u102 102),Z2230,Z2230⟩,⟨(R u60 Z3055 60),(R (R Z7662 u24 24) u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R Z4278 u102 102),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5113,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u109 Z2409 109),Z6809,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1035,(R Z4518 u102 102),Z1035,Z1035⟩,⟨Z1860,Z5301,Z1860,Z1860⟩,⟨(R u60 Z2646 60),(R (R Z7193 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z314,Z4055,Z314,Z314⟩,⟨Z1309,Z4906,Z1309,Z1309⟩,⟨(R u45 Z2095 45),(R Z5477 u102 102),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u103 Z2832 103),(R (R Z7462 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u91 Z546 91),Z4167,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1450,Z5017,Z1450,Z1450⟩,⟨(R u60 Z2259 60),Z5738,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7712,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4327,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5152,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u128 Z2475 128),Z6842,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3465⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3764,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u93 Z1088 93),(R Z4555 u102 102),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1927,(R Z5343 u102 102),Z1927,Z1927⟩,⟨(R u113 Z2708 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4083,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1345,(R Z4928 u102 102),Z1345,Z1345⟩,⟨(R u106 Z2177 106),Z5536,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2878,(R (R Z7489 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨Z574,Z4198,Z574,Z574⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5062,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2298 45),(R Z5803 u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u128 Z3306 128),Z7746,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z920,Z4361,Z920,Z920⟩,⟨(R Z1788 u39 39),Z5197,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2518 113),Z6869,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,Z4372,Z926,Z926⟩,⟨(R u103 Z1798 103),Z5204,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2525 49),Z6910,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z177,Z3774,Z177,Z177⟩,⟨(R Z1117 u24 24),Z4571,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1943,(R Z5364 u102 102),Z1943,Z1943⟩,⟨Z2736,(R (R Z7336 u24 24) u88 88),Z2736,Z2736⟩⟩,⟨⟨(R u1 Z420 1),(R Z4088 u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1354,Z4937,Z1354,Z1354⟩,⟨(R u106 Z2182 106),Z5545,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u49 Z2901 49),Z7516,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z585,Z4204,Z585,Z585⟩,⟨(R u29 Z1504 29),Z5069,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2313 109),Z5853,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 (R Z3314 u127 127) 128),Z7770,(R u128 (R Z3314 u127 127) 128),(R u128 (R Z3314 u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z971 91),Z4415,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1827,Z5230,Z1827,Z1827⟩,⟨(R u113 Z2557 113),(R (R Z6975 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3859,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,(R Z4605 u102 102),Z1148,Z1148⟩,⟨(R u103 Z2019 103),Z5410,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2764,(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u106 Z492 106),Z4124,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u91 Z1401 91),Z4961,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2213,Z5603,Z2213,Z2213⟩,⟨(R u106 Z2992 106),(R (R Z7643 u24 24) u88 88),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R Z613 u80 80),Z4239,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1536 93),Z5096,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2359 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1011 u24 24),Z4451,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1844,(R Z5268 u102 102),Z1844,Z1844⟩,⟨(R u113 Z2614 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3883,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1200,Z4694,Z1200,Z1200⟩,⟨(R u8 Z2046 8),Z5454,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2794,(R (R Z7446 u16 16) u80 80),Z2794,Z2794⟩⟩,⟨⟨Z517,Z4148,Z517,Z517⟩,⟨(R u60 Z1429 60),Z4987,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2237,Z5645,Z2237,Z2237⟩,⟨(R u60 Z3066 60),(R (R Z7670 u24 24) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z724,Z4294,Z724,Z724⟩,⟨(R (R Z1628 u24 24) u64 64),Z5122,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6821 u24 24) u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1040 u88 88),Z4532,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1865,Z5317,Z1865,Z1865⟩,⟨Z2661,(R (R Z7228 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨Z343,Z4064,Z343,Z343⟩,⟨Z1323,(R Z4912 u102 102),Z1323,Z1323⟩,⟨(R u109 Z2121 109),Z5499,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,(R (R Z7469 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u91 Z554 91),Z4174,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u29 Z1470 29),(R Z5027 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u106 Z2270 106),(R Z5755 u102 102),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u128 Z3198 128),Z7721,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4336 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5161 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),Z6849,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3561,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z933,(R Z4388 u102 102),Z933,Z933⟩,⟨(R u103 Z1810 103),Z5211,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2529 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z188 u72 72),Z3820,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1121 u24 24),Z4576,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1948,Z5376,Z1948,Z1948⟩,⟨Z2745,(R (R Z7401 u16 16) u80 80),Z2745,Z2745⟩⟩,⟨⟨Z459,Z4103,Z459,Z459⟩,⟨Z1358,Z4942,Z1358,Z1358⟩,⟨(R u106 Z2186 106),(R Z5553 u102 102),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u113 Z2933 113),(R (R Z7571 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4215,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1508 29),Z5075,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2319 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3319,Z7780,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,Z4428,Z989,Z989⟩,⟨Z1831,Z5237,Z1831,Z1831⟩,⟨(R u49 Z2579 49),Z6992,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3866,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R Z1170 u24 24),(R Z4614 u102 102),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2024 103),Z5421,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2775,(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u106 Z498 106),Z4132,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u91 Z1407 91),Z4968,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2219,Z5611,Z2219,Z2219⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7652 u24 24) u88 88),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z671,Z4248,Z671,Z671⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5102,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2382,(R (R Z6786 u16 16) u80 80),Z2382,Z2382⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3677,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1019,Z4456,Z1019,Z1019⟩,⟨Z1850,Z5275,Z1850,Z1850⟩,⟨Z2626,(R (R Z7107 u24 24) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R Z298 u102 102),Z3919,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1278 u27 27),Z4703,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u8 Z2050 8),Z5462,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2810 u39 39),(R (R Z7453 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z530,Z4152,Z530,Z530⟩,⟨(R u60 Z1433 60),Z5006,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2241,Z5712,Z2241,Z2241⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7678 u24 24) u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4306,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5139 u102 102),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6826 u24 24) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1051 29),Z4538,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1869,Z5330,Z1869,Z1869⟩,⟨(R Z2675 u124 124),Z7244,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z347 u72 72),Z4068,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1330,Z4919,Z1330,Z1330⟩,⟨(R u106 Z2166 106),(R Z5512 u102 102),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7474 u16 16) u80 80),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u91 Z558 91),Z4183,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5047,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2277,Z5774,Z2277,Z2277⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7734,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z895,Z4348,Z895,Z895⟩,⟨(R Z1736 u42 42),Z5181,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2511 113),Z6856,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3589,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z958 u27 27),Z4400,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1819,Z5217,Z1819,Z1819⟩,⟨(R u113 Z2549 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3827,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1139,(R Z4597 u102 102),Z1139,Z1139⟩,⟨(R u103 Z2006 103),(R Z5384 u102 102),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2749,(R (R Z7405 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨Z473,Z4107,Z473,Z473⟩,⟨(R u91 Z1390 91),Z4948,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2197,Z5572,Z2197,Z2197⟩,⟨(R u60 Z2959 60),Z7589,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z599,(R Z4220 u102 102),Z599,Z599⟩,⟨(R u93 Z1528 93),Z5083,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3327,Z7801,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z997,(R Z4434 u102 102),Z997,Z997⟩,⟨Z1835,Z5243,Z1835,Z1835⟩,⟨(R u49 Z2590 49),Z7002,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z260 8),Z3875,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1186,Z4675,Z1186,Z1186⟩,⟨(R u103 Z2028 103),Z5429,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z2783 u102 102),(R (R Z7434 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z502,Z4136,Z502,Z502⟩,⟨(R u91 Z1411 91),Z4974,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2224,(R Z5619 u102 102),Z2224,Z2224⟩,⟨(R u91 Z3045 91),(R (R Z7658 u24 24) u88 88),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4264,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5109,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6794 u24 24) u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3706,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1029,Z4514,Z1029,Z1029⟩,⟨Z1855,(R Z5283 u102 102),Z1855,Z1855⟩,⟨(R u60 Z2642 60),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u8 Z305 8),Z4051,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z4716,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2073,Z5471,Z2073,Z2073⟩,⟨Z2820,(R (R Z7458 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z543,(R Z4156 u102 102),Z543,Z543⟩,⟨(R u91 Z1444 91),(R Z5012 u102 102),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u60 Z2250 60),(R Z5720 u102 102),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7706,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4318,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1659,Z5146,Z1659,Z1659⟩,⟨(R u128 Z2467 128),Z6839,(R u128 Z2467 128),(R u128 Z2467 128)⟩,Z3462⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3761,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u93 Z1077 93),Z4547,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5338,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2680 u124 124),(R (R Z7297 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u8 Z366 8),Z4077,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1341,Z4924,Z1341,Z1341⟩,⟨(R u106 Z2174 106),Z5519,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u128 Z2871 128),(R (R Z7479 u16 16) u80 80),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z568,Z4194,Z568,Z568⟩,⟨(R u93 Z1489 93),Z5058,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2286,Z5781,Z2286,Z2286⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7741,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z905,Z4354,Z905,Z905⟩,⟨(R Z1761 u102 102),Z5193,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2515 113),Z6863,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z967 91),Z4406,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1823,Z5224,Z1823,Z1823⟩,⟨(R u113 Z2553 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3831,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R Z1144 u88 88),(R Z4601 u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2010 103),Z5403,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2753,(R (R Z7416 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z486,Z4115,Z486,Z486⟩,⟨(R u91 Z1394 91),Z4955,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2209,Z5579,Z2209,Z2209⟩,⟨Z2979,(R (R Z7636 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z606,Z4232,Z606,Z606⟩,⟨(R u93 Z1532 93),Z5089,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2338 45),Z6770,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3335,Z7821,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1004,Z4446,Z1004,Z1004⟩,⟨Z1839,Z5262,Z1839,Z1839⟩,⟨(R u113 Z2604 113),Z7016,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z265,Z3879,Z265,Z265⟩,⟨(R Z1196 u88 88),Z4685,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2042,Z5437,Z2042,Z2042⟩,⟨Z2787,(R (R Z7438 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z506,Z4140,Z506,Z506⟩,⟨Z1425,Z4981,Z1425,Z1425⟩,⟨Z2231,Z5638,Z2231,Z2231⟩,⟨(R u60 Z3056 60),(R (R Z7663 u24 24) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z4280 u102 102),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5116,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6810,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3722,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1036 u88 88),(R Z4519 u102 102),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1861,Z5303,Z1861,Z1861⟩,⟨Z2647,(R (R Z7194 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z317,Z4056,Z317,Z317⟩,⟨Z1315,Z4907,Z1315,Z1315⟩,⟨(R Z2107 u42 42),(R Z5479 u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2835 u127 127),(R (R Z7463 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z547,Z4168,Z547,Z547⟩,⟨Z1451,Z5019,Z1451,Z1451⟩,⟨Z2260,Z5739,Z2260,Z2260⟩,⟨(R (R Z3181 u61 61) u64 64),Z7713,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4328,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5153,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u128 Z2478 128),Z6843,(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3467⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3767,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1091,(R Z4556 u102 102),Z1091,Z1091⟩,⟨Z1934,Z5346,Z1934,Z1934⟩,⟨(R u113 Z2713 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4084,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1346,Z4931,Z1346,Z1346⟩,⟨(R u106 Z2178 106),Z5537,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u128 Z2880 128),(R (R Z7501 u24 24) u88 88),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z575,Z4199,Z575,Z575⟩,⟨Z1500,Z5063,Z1500,Z1500⟩,⟨(R u45 Z2299 45),(R Z5805 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 Z3310 128),Z7748,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨Z921,Z4362,Z921,Z921⟩,⟨Z1789,Z5198,Z1789,Z1789⟩,⟨(R u113 Z2519 113),Z6872,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3542,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z930,Z4378,Z930,Z930⟩,⟨Z1800,Z5206,Z1800,Z1800⟩,⟨(R u49 Z2526 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z181,Z3793,Z181,Z181⟩,⟨(R Z1118 u24 24),Z4572,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1945,Z5367,Z1945,Z1945⟩,⟨Z2737,(R (R Z7398 u16 16) u80 80),Z2737,Z2737⟩⟩,⟨⟨(R u65 Z434 65),Z4097,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,Z4938,Z1355,Z1355⟩,⟨(R u106 Z2183 106),Z5546,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u49 Z2907 49),(R (R Z7567 u24 24) u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z586 u16 16),Z4210,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1505 29),Z5071,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2314 109),Z5855,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 (R (R Z3315 u124 124) u127 127) 128),Z7773,(R u128 (R (R Z3315 u124 124) u127 127) 128),(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z979 91),Z4416,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1828,Z5231,Z1828,Z1828⟩,⟨(R u113 Z2558 113),(R (R Z6977 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1164,(R Z4606 u102 102),Z1164,Z1164⟩,⟨(R u103 Z2021 103),Z5413,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2769,(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u106 Z495 106),Z4126,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u91 Z1402 91),Z4962,(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨Z2214,Z5604,Z2214,Z2214⟩,⟨(R Z2994 u124 124),(R (R Z7644 u24 24) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4240,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1553,Z5097,Z1553,Z1553⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z6783 u16 16) u80 80),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1014 u24 24),Z4452,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1845,Z5271,Z1845,Z1845⟩,⟨(R u113 Z2615 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3884,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1254,Z4696,Z1254,Z1254⟩,⟨Z2047,(R Z5455 u102 102),Z2047,Z2047⟩,⟨(R u63 Z2796 63),(R (R Z7447 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z519,Z4149,Z519,Z519⟩,⟨Z1430,Z4989,Z1430,Z1430⟩,⟨Z2238,Z5648,Z2238,Z2238⟩,⟨(R u60 Z3067 60),(R (R Z7671 u24 24) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4295,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5123,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2435,(R (R Z6822 u24 24) u88 88),Z2435,Z2435⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3738,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1041 u88 88),Z4533,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1866,Z5321,Z1866,Z1866⟩,⟨Z2667,(R (R Z7231 u24 24) u88 88),Z2667,Z2667⟩⟩,⟨⟨(R u103 Z344 103),Z4065,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1327,Z4915,Z1327,Z1327⟩,⟨(R u109 Z2122 109),Z5501,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2852,(R (R Z7470 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u91 Z555 91),Z4175,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u29 Z1473 29),Z5042,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u106 Z2272 106),(R Z5756 u102 102),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u128 Z3199 128),Z7724,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4345,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,(R Z5163 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2508 113),Z6850,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,Z4397,Z934,Z934⟩,⟨Z1811,Z5212,Z1811,Z1811⟩,⟨(R u49 Z2530 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3821,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1127,Z4582,Z1127,Z1127⟩,⟨Z1949,Z5377,Z1949,Z1949⟩,⟨Z2746,(R (R Z7402 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨Z460,Z4104,Z460,Z460⟩,⟨Z1359,(R Z4943 u102 102),Z1359,Z1359⟩,⟨(R u106 Z2187 106),(R Z5554 u102 102),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2942 u125 125),(R (R Z7572 u24 24) u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z591 u16 16),Z4216,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1509 29),Z5078,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2322 109),(R (R Z6719 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3320,Z7782,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z991,Z4429,Z991,Z991⟩,⟨Z1832,(R Z5238 u102 102),Z1832,Z1832⟩,⟨(R u49 Z2586 49),Z6994,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3868,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R Z1171 u24 24),(R Z4615 u102 102),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2025 103),(R Z5422 u102 102),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2778,(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),Z2778,Z2778⟩⟩,⟨⟨Z499,Z4133,Z499,Z499⟩,⟨(R u91 Z1408 91),Z4969,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2220,Z5612,Z2220,Z2220⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7653 u24 24) u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4254,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),Z5104,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),(R (R Z6787 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3679,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,Z4462,Z1023,Z1023⟩,⟨Z1851,(R Z5279 u102 102),Z1851,Z1851⟩,⟨Z2628,(R (R Z7111 u24 24) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3934,(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z4704,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u103 Z2061 103),(R Z5464 u102 102),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u103 Z2816 103),(R (R Z7454 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z536 u27 27),(R Z4153 u102 102),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u91 Z1440 91),Z5007,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2242,Z5713,Z2242,Z2242⟩,⟨(R (R u60 Z3074 60) u64 64),Z7689,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4308,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u128 Z1639 128),Z5142,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6827 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3456⟩⟩,⟨⟨⟨Z141,Z3758,Z141,Z141⟩,⟨Z1065,Z4539,Z1065,Z1065⟩,⟨Z1870,(R Z5331 u102 102),Z1870,Z1870⟩,⟨(R Z2676 u124 124),Z7254,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u8 Z354 8),Z4070,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1333,Z4921,Z1333,Z1333⟩,⟨(R u106 Z2170 106),Z5515,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7475 u16 16) u80 80),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z560,Z4184,Z560,Z560⟩,⟨(R u93 Z1484 93),Z5049,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u106 Z2279 106),Z5775,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7735,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z898,Z4350,Z898,Z898⟩,⟨(R Z1737 u42 42),Z5183,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2512 113),Z6857,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z959,Z4401,Z959,Z959⟩,⟨Z1820,Z5218,Z1820,Z1820⟩,⟨(R u113 Z2550 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3828,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1140,(R Z4598 u102 102),Z1140,Z1140⟩,⟨(R u103 Z2007 103),(R Z5385 u102 102),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2750,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z476,Z4108,Z476,Z476⟩,⟨(R u91 Z1391 91),Z4950,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2198,Z5573,Z2198,Z2198⟩,⟨(R u60 Z2961 60),Z7597,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z600,Z4229,Z600,Z600⟩,⟨(R u93 Z1529 93),Z5084,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2332 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3328,Z7806,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z998,(R Z4435 u102 102),Z998,Z998⟩,⟨Z1836,Z5245,Z1836,Z1836⟩,⟨(R u49 Z2591 49),Z7003,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3876,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1190,Z4676,Z1190,Z1190⟩,⟨(R u103 Z2029 103),Z5432,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2784 u102 102),(R (R Z7435 u16 16) u80 80),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u106 Z503 106),Z4137,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u91 Z1412 91),Z4975,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2225,(R Z5620 u102 102),Z2225,Z2225⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7660 u24 24) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z696 u13 13),Z4270,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1581 93),Z5110,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),(R (R Z6806 u24 24) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1030,Z4515,Z1030,Z1030⟩,⟨Z1856,Z5298,Z1856,Z1856⟩,⟨(R u60 Z2643 60),(R (R Z7191 u16 16) u80 80),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u8 Z306 8),Z4052,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z4904,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z5475 u102 102),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u103 Z2823 103),(R (R Z7459 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u91 Z544 91),Z4165,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1445 91),Z5015,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2251,(R Z5721 u102 102),Z2251,Z2251⟩,⟨Z3158,Z7708,Z3158,Z3158⟩⟩,⟨⟨(R Z776 u77 77),Z4320,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5148 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u128 Z2469 128),Z6840,(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3463⟩⟩,⟨⟨⟨(R u8 Z153 8),Z3762,(R u8 Z153 8),(R u8 Z153 8)⟩,⟨(R u93 Z1082 93),Z4548,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5341,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2682 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4079,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1342,Z4926,Z1342,Z1342⟩,⟨(R u106 Z2175 106),Z5532,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u128 Z2874 128),(R (R Z7480 u16 16) u80 80),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z569,Z4195,Z569,Z569⟩,⟨(R u93 Z1490 93),Z5059,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2293 u124 124),Z5784,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u128 Z3304 128),Z7742,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨Z906,Z4355,Z906,Z906⟩,⟨Z1765,Z5194,Z1765,Z1765⟩,⟨(R u113 Z2516 113),Z6864,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3615,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z968,Z4407,Z968,Z968⟩,⟨Z1824,Z5225,Z1824,Z1824⟩,⟨(R u113 Z2554 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3832,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1145 u88 88),(R Z4602 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2013 103),Z5404,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2754,(R (R Z7420 u16 16) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z488,Z4116,Z488,Z488⟩,⟨(R u91 Z1395 91),Z4956,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2210,Z5598,Z2210,Z2210⟩,⟨(R u106 Z2989 106),(R (R Z7637 u24 24) u88 88),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z607,Z4235,Z607,Z607⟩,⟨(R u93 Z1533 93),Z5091,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2339 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3337,Z7824,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3658,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,Z4447,Z1005,Z1005⟩,⟨Z1840,Z5263,Z1840,Z1840⟩,⟨(R u113 Z2605 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,Z3880,Z267,Z267⟩,⟨(R Z1197 u88 88),Z4686,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u8 Z2043 8),Z5438,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u63 Z2789 63),(R (R Z7441 u16 16) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z512,Z4145,Z512,Z512⟩,⟨(R u60 Z1426 60),(R Z4982 u102 102),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2232,Z5639,Z2232,Z2232⟩,⟨(R u60 Z3060 60),(R (R Z7667 u24 24) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4290,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),Z5117,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2412 109),(R (R Z6818 u24 24) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3724,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1037 u88 88),(R Z4520 u102 102),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1862,Z5305,Z1862,Z1862⟩,⟨(R u60 Z2648 60),(R (R Z7195 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z340,Z4058,Z340,Z340⟩,⟨Z1316,Z4908,Z1316,Z1316⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5494,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2840,(R (R Z7464 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u91 Z548 91),Z4170,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1456,(R Z5023 u102 102),Z1456,Z1456⟩,⟨(R u60 Z2261 60),Z5741,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7715,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4329,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5155,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2483 u80 80),Z6845,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3488⟩⟩,⟨⟨⟨Z161,Z3769,Z161,Z161⟩,⟨Z1095,Z4565,Z1095,Z1095⟩,⟨Z1936,Z5347,Z1936,Z1936⟩,⟨(R u113 Z2714 113),(R (R Z7304 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z4085 u102 102),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1349,Z4932,Z1349,Z1349⟩,⟨(R u106 Z2179 106),Z5538,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u128 Z2883 128),(R (R Z7506 u24 24) u88 88),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z579,Z4200,Z579,Z579⟩,⟨(R u29 Z1501 29),(R Z5064 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2302 45),(R Z5807 u102 102),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u128 (R (R Z3311 u124 124) u127 127) 128),Z7749,(R u128 (R (R Z3311 u124 124) u127 127) 128),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩,⟨⟨Z922,Z4363,Z922,Z922⟩,⟨(R Z1791 u39 39),(R Z5199 u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2521 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3533⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39041 ok39041)
