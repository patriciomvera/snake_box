import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s23034 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13422362691) (lf 57349) (lf 57349)) (node (lf 10846928735012479320070) (lf 116561118134336) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1679563) (lf 1098960780235767830) (lf 1679563) (lf 1679563)) (lf 70926084202601)) (node (node (lf 84122371432583) (lf 6420169582758764707864) (lf 84122371432583) (lf 84122371432583)) (node (lf 12953444497) (lf 16845553686) (lf 12953444497) (lf 12953444497)) (node (lf 1761367) (lf 9076689887159191650340) (lf 1761367) (lf 1761367)) (lf 3195139)) (node (node (lf 9731956877) (lf 7379562406379015110684) (lf 9731956877) (lf 9731956877)) (node (lf 101717107974297) (lf 1130531063107223622) (lf 101717107974297) (lf 101717107974297)) (lf 14832738461) (lf 3178821)) (node (node (lf 118209782210711) (lf 123156845821996) (lf 118209782210711) (lf 118209782210711)) (node (lf 11806492703664705601592) (lf 6051207674188580175886) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7986815079) (lf 109964250185800))) (node (node (node (lf 1597587) (lf 15033983072) (lf 1597587) (lf 1597587)) (node (lf 1351817) (lf 117661971955796) (lf 1351817) (lf 1351817)) (node (lf 112713566560397) (lf 11140726822) (lf 112713566560397) (lf 112713566560397)) (lf 1675403390463279156)) (node (node (lf 13624254603) (lf 98966247473176) (lf 13624254603) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 12349300792) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430150857) (lf 9445624786226239815748) (lf 14430150857) (lf 14430150857)) (lf 3162391)) (node (node (lf 46731190542357) (lf 117658213859356) (lf 46731190542357) (lf 46731190542357)) (node (lf 516123) (lf 1130538762775740532) (lf 516123) (lf 516123)) (lf 1585320401457348688) (lf 3424597)) (node (node (lf 10268893321) (lf 117659421818926) (lf 10268893321) (lf 10268893321)) (node (lf 1728707) (lf 675621313334919188) (lf 1728707) (lf 1728707)) (lf 9076870068535266164902) (lf 963853888912908312))) (node (node (node (lf 10000375941) (lf 774706006990356510) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964965) (lf 1130512367248523272) (lf 59926403964965) (lf 59926403964965)) (node (lf 130856783528078) (lf 13288210502) (lf 130856783528078) (lf 130856783528078)) (lf 1112522164304265398)) (node (node (lf 112709673787525) (lf 116558433779736) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702322458773) (lf 17181925504) (lf 134702322458773) (lf 134702322458773)) (lf 761939) (lf 3227941)) (node (node (lf 99516339626117) (lf 7896071241543333707806) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227824150015983770) (lf 127552476479496) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1990885) (lf 3539297)) (node (node (lf 990878240020267148) (lf 7822338320538517733428) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 1044916484390387732) (lf 1630279) (lf 1630279)) (lf 16040960235) (lf 954849988058832926))) (node (node (node (lf 9597689991) (lf 12214992950) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594852390) (lf 1130537656284774412) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1744981) (lf 140753461313646) (lf 1744981) (lf 1744981)) (lf 1720445434319454270)) (node (node (lf 1215997189164187654) (lf 7084333436405832597532) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 101717107859607) (lf 1130511270958104632) (lf 101717107859607) (lf 101717107859607)) (lf 2056403) (lf 3424567)) (node (node (lf 84022336846697872777953286) (lf 7084360466799689891884) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362592287) (lf 1107960283043332104) (lf 4362592287) (lf 4362592287)) (lf 7047258149) (lf 3252619)) (node (node (lf 417827) (lf 109963377180726) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 8707601875600417259542) (lf 57729796874309) (lf 57729796874309)) (lf 1080994218402152620) (lf 12080930868)))) (node (node (node (node (lf 1138821) (lf 1080976073842098252) (lf 1138821) (lf 1138821)) (node (lf 12282355879) (lf 131954281152576) (lf 12282355879) (lf 12282355879)) (node (lf 1679437) (lf 9076843001849941131286) (lf 1679437) (lf 1679437)) (lf 13577380161132323242064)) (node (node (lf 110510650499205) (lf 6641539518842936737816) (lf 110510650499205) (lf 110510650499205)) (node (lf 1417361) (lf 1130512368188047382) (lf 1417361) (lf 1417361)) (node (lf 12618104422856248672278) (lf 882806687403638840) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293443)) (node (node (lf 1204243) (lf 8855301932278463594524) (lf 1204243) (lf 1204243)) (node (lf 1515703) (lf 1130538759688732742) (lf 1515703) (lf 1515703)) (lf 794719) (lf 3211591)) (node (node (lf 7896026202252887867526) (lf 7822239238048180518958) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1441222253865304120) (lf 129751902421006) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 7449927719) (lf 117660831580246))) (node (node (node (lf 1409359877) (lf 702645114417414168) (lf 1409359877) (lf 1409359877)) (node (lf 1908921) (lf 131955757547606) (lf 1908921) (lf 1908921)) (node (lf 1062970472097464516) (lf 107764488110136) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16443416757)) (node (node (lf 24740957888523) (lf 7379562404179991855128) (lf 24740957888523) (lf 24740957888523)) (node (lf 12282388627) (lf 13288128539) (lf 12282388627) (lf 12282388627)) (node (lf 1761481) (lf 9076843027138708570180) (lf 1761481) (lf 1761481)) (lf 3391773)) (node (node (lf 46732801187861) (lf 7379472335485979164702) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548467) (lf 7305577260705321746440) (lf 1548467) (lf 1548467)) (lf 1585337444088905808) (lf 3490135)) (node (node (lf 237595) (lf 7896026217641687826484) (lf 237595) (lf 237595)) (node (lf 97926681079912863791333380) (lf 108861583835156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13282160193960349040712) (lf 711654507528044572))) (node (node (node (lf 13221666949) (lf 10604380190) (lf 13221666949) (lf 13221666949)) (node (lf 11068532865973856059428) (lf 1130533257969762312) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 62127843418185) (lf 140750776959046) (lf 62127843418185) (lf 62127843418185)) (lf 2023657)) (node (node (lf 95118293049477) (lf 6346391615862070296604) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002839869819446395028) (lf 1130531060825522212) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 680011) (lf 3211559)) (node (node (lf 7822122132367603810436) (lf 109961766567966) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094074925) (lf 7305658325498614562824) (lf 4094074925) (lf 4094074925)) (lf 1990887) (lf 3211625)) (node (node (lf 1302559) (lf 8855392017465150701620) (lf 1302559) (lf 1302559)) (node (lf 98531217821732469624815622) (lf 108861718052886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9224444023324234301610) (lf 10603749406))) (node (node (node (lf 10134610055) (lf 918844284810657864) (lf 10134610055) (lf 10134610055)) (node (lf 16040452263) (lf 10403086356) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262509879316) (lf 7231871364596804927524) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2105473)) (node (node (lf 87420906365063) (lf 8855220867485170778140) (lf 87420906365063) (lf 87420906365063)) (node (lf 9076653869361651925142) (lf 1130533261190987832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1810525) (lf 3359035)) (node (node (lf 118207768879251) (lf 7084369473998944649260) (lf 118207768879251) (lf 118207768879251)) (node (lf 516151) (lf 9445795890026731372552) (lf 516151) (lf 516151)) (lf 6778560549) (lf 3219847)) (node (node (lf 1466531) (lf 116560447045686) (lf 1466531) (lf 1466531)) (node (lf 12101532530700077023300) (lf 7305658333195195957270) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 1080994217999302828) (lf 12214362166)))) (node (node (node (node (lf 1138823) (lf 14228414548) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 117661166649416) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162629) (lf 107763145932836) (lf 59928820162629) (lf 59928820162629)) (lf 17248952559)) (node (node (lf 10268844169) (lf 7379472332187444281368) (lf 10268844169) (lf 10268844169)) (node (lf 16174653585) (lf 1130533258909286422) (lf 16174653585) (lf 16174653585)) (node (lf 14967038151) (lf 1044936275599687736) (lf 14967038151) (lf 14967038151)) (lf 3178761)) (node (node (lf 10134659219) (lf 7822338307344378200092) (lf 10134659219) (lf 10134659219)) (node (lf 12416622745) (lf 138005084799056) (lf 12416622745) (lf 12416622745)) (lf 778271) (lf 3457353)) (node (node (lf 13745439023113) (lf 7896071250339426730030) (lf 13745439023113) (lf 13745439023113)) (node (lf 1153027620231151800) (lf 6789140487533087719438) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040927463) (lf 1179715))) (node (node (node (lf 2483134469) (lf 783712106733486108) (lf 2483134469) (lf 2483134469)) (node (lf 3154485291) (lf 1130484879457419272) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472097415308) (lf 135252279214136) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7986798679)) (node (node (lf 9887797121270128132100) (lf 105563317338136) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339638579221) (lf 16846225512) (lf 31339638579221) (lf 31339638579221)) (node (lf 1745097) (lf 9076843028238220197958) (lf 1745097) (lf 1745097)) (lf 3359007)) (node (node (lf 117108257235091) (lf 7895990176750040891422) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564851) (lf 7231799291609604079624) (lf 1564851) (lf 1564851)) (lf 843877) (lf 3440987)) (node (node (lf 1269907) (lf 7527136372163099492404) (lf 1269907) (lf 1269907)) (node (lf 125907571875973) (lf 135249863294996) (lf 125907571875973) (lf 125907571875973)) (lf 1908967) (lf 954870333855924252))) (node (node (node (lf 2617319431) (lf 11543904300) (lf 2617319431) (lf 2617319431)) (node (lf 15906349229) (lf 1153059502443986952) (lf 15906349229) (lf 15906349229)) (node (lf 5839167571) (lf 16509747280) (lf 5839167571) (lf 5839167571)) (lf 2007225)) (node (node (lf 7527046280383705464964) (lf 7822131141761518780444) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 31339772796951) (lf 1130512369261789222) (lf 31339772796951) (lf 31339772796951)) (lf 1810635) (lf 3326247)) (node (node (lf 7822230220957885309060) (lf 8855392005370522796062) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953559213) (lf 8560117987306438590472) (lf 12953559213) (lf 12953559213)) (lf 1925315) (lf 3195245)) (node (node (lf 855771350710796430) (lf 123157382692916) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8486466154191170060422) (lf 130851950936086) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 132507057873101) (lf 11544059948))) (node (node (node (lf 13355901063) (lf 1080976070419546188) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 1130504671472320532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916693) (lf 7305739405685070168100) (lf 14295916693) (lf 14295916693)) (lf 70926084087873)) (node (node (lf 10671497359) (lf 7527082315773431414812) (lf 10671497359) (lf 10671497359)) (node (lf 1515577) (lf 1130512371275055172) (lf 1515577) (lf 1515577)) (lf 6241820749) (lf 3506491)) (node (node (lf 100615582834823) (lf 7822284272944942678060) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953575607) (lf 129751768203276) (lf 12953575607) (lf 12953575607)) (lf 15906676933) (lf 3408255)) (node (node (lf 12148121765) (lf 7822320312737077985344) (lf 12148121765) (lf 12148121765)) (node (lf 110514274869385) (lf 7305793441184017317910) (lf 110514274869385) (lf 110514274869385)) (lf 7449927727) (lf 963877535526600768)))) (node (node (node (node (lf 1204363) (lf 14362001475) (lf 1204363) (lf 1204363)) (node (lf 1368201) (lf 117661435084876) (lf 1368201) (lf 1368201)) (node (lf 100344827939109294114947140) (lf 130852890460196) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7986896979)) (node (node (lf 7379382255801213173892) (lf 95667712540696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16174817425) (lf 1153059503383511062) (lf 16174817425) (lf 16174817425)) (node (lf 135804116164807) (lf 8781695115361749106744) (lf 135804116164807) (lf 135804116164807)) (lf 3244301)) (node (node (lf 1220629) (lf 7896161312436369653788) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 1130534364192292972) (lf 516157) (lf 516157)) (lf 14967038111) (lf 3539277)) (node (node (lf 1261021641035644936) (lf 109962840309806) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 680003) (lf 8781388847497343172622) (lf 680003) (lf 680003)) (lf 16040911015) (lf 810731500307120152))) (node (node (node (lf 4630814725) (lf 918820095554846748) (lf 4630814725) (lf 4630814725)) (node (lf 11745452171) (lf 1130493675550572552) (lf 11745452171) (lf 11745452171)) (node (lf 16040648847) (lf 127556503011396) (lf 16040648847) (lf 16040648847)) (lf 16577880247)) (node (node (lf 95118293049483) (lf 7822338305145354944536) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987297813) (lf 16509747227) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843353) (lf 1153049056546455632) (lf 1843353) (lf 1843353)) (lf 3490079)) (node (node (lf 99516339658901) (lf 98966650126366) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466539) (lf 101164197019656) (lf 1466539) (lf 1466539)) (lf 942147) (lf 3408225)) (node (node (lf 10478164998020038606868) (lf 105565196386356) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 7822338331541218279556) (lf 882786896194338836) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16175145161) (lf 13087506460))) (node (node (node (lf 4764852231) (lf 12080775220) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 882790748511567884) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 140753058660456) (lf 14295916691) (lf 14295916691)) (lf 1153056760913526968)) (node (node (lf 1171471) (lf 6715389547731715719196) (lf 1171471) (lf 1171471)) (node (lf 65424633258023) (lf 1130534359494672422) (lf 65424633258023) (lf 65424633258023)) (lf 1827019) (lf 3359023)) (node (node (lf 47830836387863) (lf 131951999451166) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992669) (lf 891787498379329544) (lf 12684992669) (lf 12684992669)) (lf 1876069) (lf 3195253)) (node (node (lf 8191210140077751713934) (lf 7896071254737473241142) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 40136939708425) (lf 6789140491931134230550) (lf 40136939708425) (lf 40136939708425)) (lf 132507057823917) (lf 11677319203))) (node (node (node (lf 1188989884648439812) (lf 14362476630) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16174669997) (lf 1130534358286712852) (lf 16174669997) (lf 16174669997)) (node (lf 16443416773) (lf 9002893903664964468772) (lf 16443416773) (lf 16443416773)) (lf 17248821441)) (node (node (lf 10671480967) (lf 7527091322972686172188) (lf 10671480967) (lf 10671480967)) (node (lf 35737953542169) (lf 1130533261996294212) (lf 35737953542169) (lf 35737953542169)) (lf 15101305037) (lf 3473729)) (node (node (lf 118208171532435) (lf 112161729380396) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819292319) (lf 7231862344203410636812) (lf 12819292319) (lf 12819292319)) (lf 15369543845) (lf 3277185)) (node (node (lf 125906229502117) (lf 7896125303430559924288) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012101) (lf 8560181045397803286550) (lf 15638012101) (lf 15638012101)) (lf 1080995317913796782) (lf 13087801408))))) (node (node (node (node (node (lf 155653) (lf 13423370312) (lf 155653) (lf 155653)) (node (lf 10847144907794593103878) (lf 8855401031261475225664) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980235) (lf 1107967979624726550) (lf 13758980235) (lf 13758980235)) (lf 62129856913489)) (node (node (lf 110511187370119) (lf 7084252369413516525592) (lf 110511187370119) (lf 110511187370119)) (node (lf 16174817455) (lf 1130494776001740822) (lf 16174817455) (lf 16174817455)) (node (lf 65426780905495) (lf 8781695104366632828964) (lf 65426780905495) (lf 65426780905495)) (lf 3219847)) (node (node (lf 9731956873) (lf 7527136358968959959068) (lf 9731956873) (lf 9731956873)) (node (lf 12416639157) (lf 1130533262130511942) (lf 12416639157) (lf 12416639157)) (lf 1008927826794610844) (lf 3195205)) (node (node (lf 118209782145159) (lf 131952938975276) (lf 118209782145159) (lf 118209782145159)) (node (lf 11806492703664705601592) (lf 675618014800035854) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7047274567) (lf 112163273441356))) (node (node (node (lf 7158066364012550996100) (lf 16107462768) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1908901) (lf 123159530176596) (lf 1908901) (lf 1908901)) (node (lf 130306960629957) (lf 129753513033766) (lf 130306960629957) (lf 130306960629957)) (lf 13724904574675183108148)) (node (node (lf 13624270987) (lf 7379517368183718068248) (lf 13624270987) (lf 13624270987)) (node (lf 12282405043) (lf 16845832248) (lf 12282405043) (lf 12282405043)) (node (lf 1761493) (lf 1062957271447371844) (lf 1761493) (lf 1761493)) (lf 3277079)) (node (node (lf 46732801155093) (lf 123155772080156) (lf 46732801155093) (lf 46732801155093)) (node (lf 417835) (lf 1153059509825962102) (lf 417835) (lf 417835)) (lf 1585337444088922204) (lf 3359063)) (node (node (lf 12416393367) (lf 123156980039726) (lf 12416393367) (lf 12416393367)) (node (lf 46734412161093) (lf 90169885884436) (lf 46734412161093) (lf 46734412161093)) (lf 1908841) (lf 10939990040))) (node (node (node (lf 11074117765) (lf 819742003264143390) (lf 11074117765) (lf 11074117765)) (node (lf 59927477723173) (lf 85221278613512) (lf 59927477723173) (lf 59927477723173)) (node (lf 130856783495310) (lf 127556637229126) (lf 130856783495310) (lf 130856783495310)) (lf 17249001717)) (node (node (lf 95118293082253) (lf 117657945423896) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936804533563976614036) (lf 1130504672546062372) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 761931) (lf 3260709)) (node (node (lf 117108525670533) (lf 8855301933377975222302) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575925) (lf 129751499767816) (lf 4362575925) (lf 4362575925)) (lf 1876163) (lf 3162467)) (node (node (lf 990895282651873428) (lf 8855355988668131672116) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 56630687899719) (lf 90170020102166) (lf 56630687899719) (lf 56630687899719)) (lf 15906726091) (lf 963857187447791646))) (node (node (node (lf 10134560903) (lf 918839886764146752) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852366) (lf 10403037198) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135043605) (lf 135256305746036) (lf 64327135043605) (lf 64327135043605)) (lf 1720445434319323198)) (node (node (lf 87420906365067) (lf 7527055294175667142684) (lf 87420906365067) (lf 87420906365067)) (node (lf 135801968320663) (lf 1130512370469748792) (lf 135801968320663) (lf 135801968320663)) (lf 2056395) (lf 3506487)) (node (node (lf 84023517546404981246148614) (lf 7822230229749414133804) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 532543) (lf 1152996279988125704) (lf 532543) (lf 532543)) (lf 7315693605) (lf 3277175)) (node (node (lf 1351843) (lf 7822338321638029361206) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 8781388851895389683734) (lf 44535120437257) (lf 44535120437257)) (lf 8855504637150434525356) (lf 12080144436)))) (node (node (node (node (lf 1204357) (lf 13691543628) (lf 1204357) (lf 1204357)) (node (lf 12282290311) (lf 112163608428616) (lf 12282290311) (lf 12282290311)) (node (lf 44535388921925) (lf 9445777883324803252246) (lf 44535388921925) (lf 44535388921925)) (lf 132507192107241)) (node (node (lf 10268778629) (lf 7084261376612771282968) (lf 10268778629) (lf 10268778629)) (node (lf 1974445) (lf 85222218137622) (lf 1974445) (lf 1974445)) (node (lf 103367511432038389123694614) (lf 8560172056890246201400) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3318163)) (node (node (lf 1543675923) (lf 105563585773596) (lf 1543675923) (lf 1543675923)) (node (lf 12416639129) (lf 1153059506604736582) (lf 12416639129) (lf 12416639129)) (lf 6510338079) (lf 3227975)) (node (node (lf 7896026205551489900678) (lf 100067235512366) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953575609) (lf 135249460641806) (lf 12953575609) (lf 12953575609)) (lf 7986798663) (lf 131954482741360))) (node (node (node (lf 2483101701) (lf 810731505474502680) (lf 2483101701) (lf 2483101701)) (node (lf 1908873) (lf 131956428636256) (lf 1908873) (lf 1908873)) (node (lf 990904631520952460) (lf 12348686392) (lf 990904631520952460) (lf 990904631520952460)) (lf 1103514964915290292)) (node (node (lf 42333143932939) (lf 7527136356769936703512) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308953267) (lf 16845946950) (lf 16308953267) (lf 16308953267)) (node (lf 14430052505) (lf 9445795923012080205892) (lf 14430052505) (lf 14430052505)) (lf 3440925)) (node (node (lf 83418980840614172431630340) (lf 8855211861385427648542) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548459) (lf 666607517010395144) (lf 1548459) (lf 1548459)) (lf 17248821471) (lf 3539287)) (node (node (lf 253979) (lf 8855256909476329340980) (lf 253979) (lf 253979)) (node (lf 97926681115941660810297348) (lf 9932767252) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1621353597059760200) (lf 819740898585133084))) (node (node (node (lf 13221798021) (lf 810742500590780460) (lf 13221798021) (lf 13221798021)) (node (lf 11068532865973856059404) (lf 1130534357481406472) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 62128917192781) (lf 15570108496) (lf 62128917192781) (lf 62128917192781)) (lf 2023609)) (node (node (lf 112710479093893) (lf 6641539521041959993372) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857884217955877012) (lf 1130537657895387172) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 12765570287955020955674) (lf 3227943)) (node (node (lf 7822230220957885309074) (lf 7822338308443889827870) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094074909) (lf 7231952413996934955016) (lf 4094074909) (lf 4094074909)) (lf 1892547) (lf 3260777)) (node (node (lf 10551960965571011592206) (lf 116560312827956) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 14430052551) (lf 10066984982) (lf 14430052551) (lf 14430052551)) (lf 1941613) (lf 13087522846))) (node (node (node (lf 11208351879) (lf 954873081829687368) (lf 11208351879) (lf 11208351879)) (node (lf 16040583343) (lf 16845537300) (lf 16040583343) (lf 16040583343)) (node (lf 12544308434414017740820) (lf 7305658340891777351716) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 8657969249)) (node (node (lf 96216999387271) (lf 95667980976156) (lf 96216999387271) (lf 96216999387271)) (node (lf 9076626847213796245654) (lf 1130534360702631992) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510321749) (lf 3391803)) (node (node (lf 87421443301511) (lf 7822239236948668891180) (lf 87421443301511) (lf 87421443301511)) (node (lf 4228243487) (lf 7231790286609372577804) (lf 4228243487) (lf 4228243487)) (lf 15906709733) (lf 3416479)) (node (node (lf 1351717) (lf 117659958689846) (lf 1351717) (lf 1351717)) (node (lf 12101424440460528091144) (lf 747680006884605974) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 1957999) (lf 13087719478)))) (node (node (node (node (lf 1204359) (lf 14227767363) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 123158724870216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 108862657576996) (lf 44535388872717) (lf 44535388872717)) (lf 17248952557)) (node (node (lf 110511187435657) (lf 94568200896536) (lf 110511187435657) (lf 110511187435657)) (node (lf 1581201) (lf 1130534358420930582) (lf 1581201) (lf 1581201)) (node (lf 16577650887) (lf 1062950674377605176) (lf 16577650887) (lf 16577650887)) (lf 3211529)) (node (node (lf 14161191059) (lf 7896125283639350624284) (lf 14161191059) (lf 14161191059)) (node (lf 1515701) (lf 138005219033168) (lf 1515701) (lf 1515701)) (lf 1843423) (lf 3375437)) (node (node (lf 31337759301653) (lf 8855301942174068244526) (lf 31337759301653) (lf 31337759301653)) (node (lf 565315) (lf 7231862345302922264590) (lf 565315) (lf 565315)) (lf 15638257863) (lf 1597584))) (node (node (node (lf 4630618117) (lf 810733704497758236) (lf 4630618117) (lf 4630618117)) (node (lf 11745468587) (lf 1130485978969063432) (lf 11745468587) (lf 11745468587)) (node (lf 16040681671) (lf 140749837434936) (lf 16040681671) (lf 16040681671)) (lf 7986667575)) (node (node (lf 86321394720907) (lf 7822320290746845429784) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339638464533) (lf 15838961772) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295834777) (lf 9445777909713082318918) (lf 14295834777) (lf 14295834777)) (lf 3408159)) (node (node (lf 99516339626131) (lf 95668115193886) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564843) (lf 7305586267904576503816) (lf 1564843) (lf 1564843)) (lf 827459) (lf 3539291)) (node (node (lf 1269899) (lf 7822284277342989189172) (lf 1269899) (lf 1269899)) (node (lf 125908377247941) (lf 6789140490831622602772) (lf 125908377247941) (lf 125908377247941)) (lf 16175145189) (lf 963856087936163868))) (node (node (node (lf 4764803079) (lf 864786795630952494) (lf 4764803079) (lf 4764803079)) (node (lf 15906218125) (lf 1130484879725854732) (lf 15906218125) (lf 15906218125)) (node (lf 102158438002440724053245970) (lf 17180917840) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2105577)) (node (node (lf 7527046286980976582794) (lf 7895918118056491204636) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 31339772698647) (lf 137999850012710) (lf 31339772698647) (lf 31339772698647)) (lf 2056413) (lf 3391789)) (node (node (lf 1237015) (lf 116558836432926) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 8560172030501967134728) (lf 12953559197) (lf 12953559197)) (lf 1925283) (lf 3285391)) (node (node (lf 999886538786652302) (lf 131953475846196) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1646665) (lf 135249997512726) (lf 1646665) (lf 1646665)) (lf 132507057873069) (lf 11543273516))) (node (node (node (lf 13356032135) (lf 13691387980) (lf 13356032135) (lf 13356032135)) (node (lf 1433773) (lf 1130512368053829652) (lf 1433773) (lf 1433773)) (node (lf 117112149942421) (lf 8560118002699601379364) (lf 117112149942421) (lf 117112149942421)) (lf 1729453182927241280)) (node (node (lf 11745239183) (lf 7822230220953321111580) (lf 11745239183) (lf 11745239183)) (node (lf 35737953558581) (lf 107762542051396) (lf 35737953558581) (lf 35737953558581)) (lf 6241820701) (lf 3350935)) (node (node (lf 118207768879239) (lf 7896071249239915102252) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953575599) (lf 135249326424076) (lf 12953575599) (lf 12953575599)) (lf 15906676901) (lf 3441023)) (node (node (lf 12148056197) (lf 7896107289032050409536) (lf 12148056197) (lf 12148056197)) (node (lf 15638012103) (lf 882787995705966614) (lf 15638012103) (lf 15638012103)) (lf 16175194347) (lf 12885426211)))) (node (node (node (node (lf 1335435) (lf 14362894422) (lf 1335435) (lf 1335435)) (node (lf 1908903) (lf 123158993305676) (lf 1908903) (lf 1908903)) (node (lf 100344237589254090412032012) (lf 134151425392676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577880275)) (node (node (lf 1006739467) (lf 6715425574329711493144) (lf 1006739467) (lf 1006739467)) (node (lf 1080969475363537040) (lf 11007123492) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 135804116066455) (lf 8781713129760258621496) (lf 135804116066455) (lf 135804116066455)) (lf 3211535)) (node (node (lf 29139004465171) (lf 8855392004271011168284) (lf 29139004465171) (lf 29139004465171)) (node (lf 499755) (lf 1130537662727225452) (lf 499755) (lf 499755)) (lf 1826975) (lf 3195219)) (node (node (lf 1261038683667218452) (lf 112161863598126) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1614019) (lf 9002749776382260445198) (lf 1614019) (lf 1614019)) (lf 16577781959) (lf 819738699561877528))) (node (node (node (lf 9463472261) (lf 954848892573876252) (lf 9463472261) (lf 9463472261)) (node (lf 15772016811) (lf 1130494775062216712) (lf 15772016811) (lf 15772016811)) (node (lf 130856783528134) (lf 129755526299716) (lf 130856783528134) (lf 130856783528134)) (lf 16577781975)) (node (node (lf 112710479093899) (lf 7896125281440327368728) (lf 112710479093899) (lf 112710479093899)) (node (lf 99517816152213) (lf 16510050422) (lf 99517816152213) (lf 99517816152213)) (node (lf 1646745) (lf 9445795942803289505896) (lf 1646745) (lf 1646745)) (lf 3522847)) (node (node (lf 117108525703317) (lf 7379517371482252951582) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466523) (lf 107761266884616) (lf 1466523) (lf 1466523)) (lf 106994141370981130044981282) (lf 3473761)) (node (node (lf 10478164998020038606860) (lf 7822320306140008218676) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8412634141899923931268) (lf 8560172037099036901396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1908937) (lf 864777994370547742))) (node (node (node (lf 2617434119) (lf 918834389206007862) (lf 2617434119) (lf 2617434119)) (node (lf 25841409253391) (lf 1130512367516958732) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309215443) (lf 135255768875116) (lf 16309215443) (lf 16309215443)) (lf 2056435)) (node (node (lf 25840603750411) (lf 7895981168451274506268) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424633258007) (lf 1130537658029604902) (lf 65424633258007) (lf 65424633258007)) (lf 2056415) (lf 3457327)) (node (node (lf 47832447000599) (lf 7822203208151649861676) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564735) (lf 8560181037701221892104) (lf 1564735) (lf 1564735)) (lf 7315726437) (lf 3309941)) (node (node (lf 303139) (lf 105565330604086) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 7231862349700968775702) (lf 57729796874311) (lf 57729796874311)) (lf 132507057627309) (lf 11677491246))) (node (node (node (lf 9740205143286557491204) (lf 15033565280) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1581231) (lf 1130537656821645332) (lf 1581231) (lf 1581231)) (node (lf 14295802005) (lf 9076680879959936892964) (lf 14295802005) (lf 14295802005)) (lf 141303352131776)) (node (node (lf 11745353871) (lf 7822239228152575868956) (lf 11745353871) (lf 11745353871)) (node (lf 1405154423445291032) (lf 1130534361507938372) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 15101304989) (lf 3506497)) (node (node (lf 118209782145171) (lf 7896161321232462676012) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226783) (lf 7305649320498383061004) (lf 12819226783) (lf 12819226783)) (lf 9003074085041038983332) (lf 107212585435160)) (node (node (lf 125906229436549) (lf 112163071557696) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490495625) (lf 1044917583902015510) (lf 13490495625) (lf 13490495625)) (lf 1974385) (lf 918844288233209928))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954875276826345539) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 117660629778496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1925323) (lf 1153003976569520150) (lf 1925323) (lf 1925323)) (lf 62129722695761)) (node (node (lf 13490004103) (lf 85772107743256) (lf 13490004103) (lf 13490004103)) (node (lf 16174669969) (lf 1130504671606538262) (lf 16174669969) (lf 16174669969)) (node (lf 12618104422856248672326) (lf 9076843009546522525732) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227907)) (node (node (lf 9731940489) (lf 7822284264148849655836) (lf 9731940489) (lf 9731940489)) (node (lf 106115288719513) (lf 1130534361642156102) (lf 106115288719513) (lf 106115288719513)) (lf 1826911) (lf 3293509)) (node (node (lf 7895918115861830975622) (lf 8855247898978539700270) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1441222253865320508) (lf 90169483231246) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 7047274535) (lf 116561319952468))) (node (node (node (lf 1089541) (lf 16107044931) (lf 1089541) (lf 1089541)) (node (lf 15637717129) (lf 131955623329876) (lf 15637717129) (lf 15637717129)) (node (lf 121509793800333) (lf 135251071254566) (lf 121509793800333) (lf 121509793800333)) (lf 16443662517)) (node (node (lf 7453250302387237781643) (lf 8855256894083166552088) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 13153894427) (lf 12148170899) (lf 12148170899)) (node (lf 14430150809) (lf 1107993268392165444) (lf 14430150809) (lf 14430150809)) (lf 3424537)) (node (node (lf 29139004465157) (lf 131951865233436) (lf 29139004465157) (lf 29139004465157)) (node (lf 11584834534455200006170) (lf 5534689829625983565832) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 12987084341976450695248) (lf 3408215)) (node (node (lf 10268876937) (lf 131953073193006) (lf 10268876937) (lf 10268876937)) (node (lf 55531042086981) (lf 101165002326036) (lf 55531042086981) (lf 55531042086981)) (lf 13282160193960349040712) (lf 10201096216))) (node (node (node (lf 13221601413) (lf 918821195066474526) (lf 13221601413) (lf 13221601413)) (node (lf 59926403915789) (lf 137997836746760) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770662473870) (lf 129755660517446) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2023669)) (node (node (lf 112710479126669) (lf 123155503644696) (lf 112710479126669) (lf 112710479126669)) (node (lf 9002857885867424759972) (lf 1130512369127571492) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 761883) (lf 3309861)) (node (node (lf 117110136348821) (lf 105563719991326) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575917) (lf 135249057988616) (lf 4362575917) (lf 4362575917)) (lf 1876131) (lf 3309923)) (node (node (lf 990895282651873420) (lf 112162266251316) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 47833655336967) (lf 101165136543766) (lf 47833655336967) (lf 47833655336967)) (lf 16040943819) (lf 1080971123556745246))) (node (node (node (lf 11208302727) (lf 954868683783176256) (lf 11208302727) (lf 11208302727)) (node (lf 91277957943849737030778894) (lf 137998239399950) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12544308438262509879364) (lf 140753863966836) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1720445433782452286)) (node (node (lf 96216999387275) (lf 7822203199355556839452) (lf 96216999387275) (lf 96216999387275)) (node (lf 7010591510958326464662) (lf 138001057972280) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1663131) (lf 3178809)) (node (node (lf 87421443301523) (lf 8855247897879028072492) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228309039) (lf 9076842994153359736840) (lf 4228309039) (lf 4228309039)) (lf 7852564549) (lf 3449251)) (node (node (lf 1368227) (lf 112162400469046) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 9002749780780306956310) (lf 57729259970569) (lf 57729259970569)) (lf 1080994218401956012) (lf 864791188510081078)))) (node (node (node (node (lf 1335429) (lf 13690830915) (lf 1335429) (lf 1335429)) (node (lf 15503646887) (lf 116561655005256) (lf 15503646887) (lf 15503646887)) (node (lf 59928820162635) (lf 91270471270436) (lf 59928820162635) (lf 59928820162635)) (lf 141303419363565)) (node (node (lf 110511187370117) (lf 7379409281792660979736) (lf 110511187370117) (lf 110511187370117)) (node (lf 12953428113) (lf 137998776270870) (lf 12953428113) (lf 12953428113)) (node (lf 14430134471) (lf 891813886658396216) (lf 14430134471) (lf 14430134471)) (lf 3449251)) (node (node (lf 3422724115) (lf 7822320292945868685340) (lf 3422724115) (lf 3422724115)) (node (lf 106115288703129) (lf 138004547862608) (lf 106115288703129) (lf 106115288703129)) (lf 778327) (lf 3293511)) (node (node (lf 7896026205551422750854) (lf 7379562416274619760686) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17248559295) (lf 140747018862606) (lf 17248559295) (lf 17248559295)) (lf 7986798631) (lf 1179683))) (node (node (node (lf 4630585349) (lf 10201727000) (lf 4630585349) (lf 4630585349)) (node (lf 15637880969) (lf 1130480481410842632) (lf 15637880969) (lf 15637880969)) (node (lf 1062962225558880396) (lf 127555697705016) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2023543)) (node (node (lf 24740957888517) (lf 7822284261949826400280) (lf 24740957888517) (lf 24740957888517)) (node (lf 1482805) (lf 2056272) (lf 1482805) (lf 1482805)) (node (lf 1761433) (lf 1107994367903793222) (lf 1761433) (lf 1761433)) (lf 3473693)) (node (node (lf 86321931657363) (lf 94568603549726) (lf 86321931657363) (lf 86321931657363)) (node (lf 1548443) (lf 8559955857719852957704) (lf 1548443) (lf 1548443)) (lf 17248821469) (lf 3359067)) (node (node (lf 1286299) (lf 100067638165556) (lf 1286299) (lf 1286299)) (node (lf 117111747322053) (lf 127553281785876) (lf 117111747322053) (lf 117111747322053)) (lf 1621357445551800392) (lf 864776894858919964))) (node (node (node (lf 1006706695) (lf 864785696119324716) (lf 1006706695) (lf 1006706695)) (node (lf 11611185293) (lf 1130537656016338952) (lf 11611185293) (lf 11611185293)) (node (lf 62128917192777) (lf 15838576720) (lf 62128917192777) (lf 62128917192777)) (lf 2105589)) (node (node (lf 112711552966797) (lf 6715326497336932417564) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424645268) (lf 1130504672680280102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1827037) (lf 3260711)) (node (node (lf 7822230218758660702340) (lf 8855355976573503766558) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4094009373) (lf 7305739390291907379208) (lf 4094009373) (lf 4094009373)) (lf 1892515) (lf 3309929)) (node (node (lf 10551960982613777399830) (lf 8855401024664405458996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503909063) (lf 127553416003606) (lf 15503909063) (lf 15503909063)) (lf 62129722466349) (lf 918828892922937388))) (node (node (node (lf 13355835527) (lf 1080973871396290632) (lf 13355835527) (lf 13355835527)) (node (lf 16040452239) (lf 1130493676355878932) (lf 16040452239) (lf 16040452239)) (node (lf 12544308438262509764628) (lf 8560036937906308562980) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 8657969217)) (node (node (lf 9731956871) (lf 6715425576528734748700) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651826838) (lf 1130537659237564472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510321741) (lf 3440955)) (node (node (lf 100615985504407) (lf 7896026213243641315372) (lf 100615985504407) (lf 100615985504407)) (node (lf 516143) (lf 6051207673089068548108) (lf 516143) (lf 516143)) (lf 15638241477) (lf 3359103)) (node (node (lf 10773348923200854310916) (lf 123157516910646) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490512069) (lf 7305739397988488773654) (lf 13490512069) (lf 13490512069)) (lf 7584210991) (lf 900827140743299136)))) (node (node (node (node (lf 1335431) (lf 14228676692) (lf 1335431) (lf 1335431)) (node (lf 1368229) (lf 131954818023496) (lf 1368229) (lf 1368229)) (node (lf 59928820162573) (lf 11006509092) (lf 59928820162573) (lf 59928820162573)) (lf 1153054011731837160)) (node (node (lf 13490069641) (lf 7527055291976643887128) (lf 13490069641) (lf 13490069641)) (node (lf 1974465) (lf 1130537656955863062) (lf 1974465) (lf 1974465)) (node (lf 14430036119) (lf 1071957873766563896) (lf 14430036119) (lf 14430036119)) (lf 3293449)) (node (node (lf 14161207443) (lf 8855355975473992138780) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 1130534363923857512) (lf 12416622745) (lf 12416622745)) (lf 15101321375) (lf 3391821)) (node (node (lf 31337759301641) (lf 105564793733166) (lf 31337759301641) (lf 31337759301641)) (node (lf 581699) (lf 7305649321597894688782) (lf 581699) (lf 581699)) (lf 16577847527) (lf 702645109250031640))) (node (node (node (lf 2483200005) (lf 819740903752515612) (lf 2483200005) (lf 2483200005)) (node (lf 11611234443) (lf 10402988040) (lf 11611234443) (lf 11611234443)) (node (lf 13624729743) (lf 108864805060676) (lf 13624729743) (lf 13624729743)) (lf 13798700558169410289718)) (node (node (lf 95117487743115) (lf 7896107267041817853976) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325255864357) (lf 16846258284) (lf 64325255864357) (lf 64325255864357)) (node (lf 1745049) (lf 9445795924111591833670) (lf 1745049) (lf 1745049)) (lf 3440927)) (node (node (lf 117108525670547) (lf 7084360459103108497438) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564827) (lf 675614716265152520) (lf 1564827) (lf 1564827)) (lf 942183) (lf 3318163)) (node (node (lf 1286173) (lf 7896071253637961613364) (lf 1286173) (lf 1286173)) (node (lf 117111747289221) (lf 828743700665794580) (lf 117111747289221) (lf 117111747289221)) (lf 16175145161) (lf 10940022812))) (node (node (node (lf 1543626759) (lf 954858788178526254) (lf 1543626759) (lf 1543626759)) (node (lf 130303739076749) (lf 10403020812) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 129757942218856) (lf 14430150867) (lf 14430150867)) (lf 2105529)) (node (node (lf 7527046286980775231620) (lf 86871887822876) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424767508519) (lf 1130531060959739942) (lf 65424767508519) (lf 65424767508519)) (lf 1810587) (lf 3457325)) (node (node (lf 17044108140563) (lf 117658348077086) (lf 17044108140563) (lf 17044108140563)) (node (lf 12685058221) (lf 9076680864566774104072) (lf 12685058221) (lf 12685058221)) (lf 1990851) (lf 3375473)) (node (node (lf 999903581552459926) (lf 7527136373262611120182) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120453701) (lf 140747555733526) (lf 44535120453701) (lf 44535120453701)) (lf 130307900154029) (lf 13087637548))) (node (node (node (lf 1122313) (lf 1080980468466057300) (lf 1122313) (lf 1122313)) (node (lf 12953444525) (lf 85222083919892) (lf 12953444525) (lf 12953444525)) (node (lf 14832804037) (lf 8707691955289546227748) (lf 14832804037) (lf 14832804037)) (lf 17248952545)) (node (node (lf 10671480971) (lf 7896017197248293535772) (lf 10671480971) (lf 10671480971)) (node (lf 31339772813337) (lf 138001863278660) (lf 31339772813337) (lf 31339772813337)) (lf 6241755165) (lf 3375425)) (node (node (lf 118209782161559) (lf 105564659515436) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953575583) (lf 140746884644876) (lf 12953575583) (lf 12953575583)) (lf 16443547845) (lf 3506559)) (node (node (lf 15369412773) (lf 109964048269376) (lf 15369412773) (lf 15369412773)) (node (lf 13490512009) (lf 8560172038198548529174) (lf 13490512009) (lf 13490512009)) (lf 16175194343) (lf 12886237248)))) (node (node (node (node (lf 1597579) (lf 15033720928) (lf 1597579) (lf 1597579)) (node (lf 15637733513) (lf 131955086458956) (lf 15637733513) (lf 15637733513)) (node (lf 100344827885064449117683724) (lf 135250937036836) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 9224480056519836713138)) (node (node (lf 5033287691) (lf 7379508360984463310872) (lf 5033287691) (lf 5033287691)) (node (lf 1466419) (lf 16845668388) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 8560181070686570725444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244303)) (node (node (lf 46731190509587) (lf 116558702215196) (lf 46731190509587) (lf 46731190509587)) (node (lf 499739) (lf 1130537662861443182) (lf 499739) (lf 499739)) (lf 1843297) (lf 3375445)) (node (node (lf 84122774184073) (lf 7896161322331974303790) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630403) (lf 9076536752677232869390) (lf 1630403) (lf 1630403)) (lf 16577781927) (lf 864774695634100248))) (node (node (node (lf 10000343173) (lf 1080949682140479516) (lf 10000343173) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 1130504670667014152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 122059348295822) (lf 135253084520516) (lf 122059348295822) (lf 122059348295822)) (lf 16577781943)) (node (node (lf 86321394720901) (lf 112160387203096) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716973625493) (lf 16846340214) (lf 101716973625493) (lf 101716973625493)) (lf 1008923978503880856) (lf 3178789)) (node (node (lf 99516071190661) (lf 100066161770526) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056371) (lf 108860778528776) (lf 2056371) (lf 2056371)) (lf 1892581) (lf 3490145)) (node (node (lf 85837127663780156267462668) (lf 7896107282434980642868) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8412670170696942895236) (lf 891794095449096212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449976939) (lf 878307491057238046))) (node (node (node (lf 4764917767) (lf 954863186225037366) (lf 4764917767) (lf 4764917767)) (node (lf 61026049777679) (lf 85221547048972) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 140753327095916) (lf 14430134419) (lf 14430134419)) (lf 2056427)) (node (node (lf 25840603750407) (lf 8855211860285916020764) (lf 25840603750407) (lf 25840603750407)) (node (lf 65424633159703) (lf 1130538757541249062) (lf 65424633159703) (lf 65424633159703)) (lf 1826971) (lf 3277107)) (node (node (lf 47830836371475) (lf 95669054717996) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362592311) (lf 9076689871766028861448) (lf 4362592311) (lf 4362592311)) (lf 7852597349) (lf 3342709)) (node (node (lf 319523) (lf 7896107283534492270646) (lf 319523) (lf 319523)) (node (lf 44535120453641) (lf 7305649325995941199894) (lf 44535120453641) (lf 44535120453641)) (lf 130307497500845) (lf 13087653934))) (node (node (node (lf 1188989885655097350) (lf 16107307120) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1433745) (lf 1130538756333289492) (lf 1433745) (lf 1433745)) (node (lf 121510330671253) (lf 8560181053094384680996) (lf 121510330671253) (lf 121510330671253)) (lf 3162371)) (node (node (lf 6420178585566483398790) (lf 7896026204447548293148) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 106115288719541) (lf 1130538759554515012) (lf 106115288719541) (lf 106115288719541)) (lf 14832804045) (lf 3522881)) (node (node (lf 100615985488007) (lf 116559775957036) (lf 100615985488007) (lf 100615985488007)) (node (lf 1581121) (lf 8560027917512914272268) (lf 1581121) (lf 1581121)) (lf 1892455) (lf 85771571191836)) (node (node (lf 8412526040113556504708) (lf 7896161332227578953792) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044945627757707400) (lf 1062931982679932950) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 62129856946281) (lf 1080973874818842696))))) (node (node (node (node (node (lf 1106053) (lf 954875284275494988) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 123158187999296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663115) (lf 8781695096670051434518) (lf 1663115) (lf 1663115)) (lf 70926084153425)) (node (node (lf 84122371432581) (lf 6420178589958019465240) (lf 84122371432581) (lf 84122371432581)) (node (lf 1581229) (lf 1130511268676403222) (lf 1581229) (lf 1581229)) (node (lf 12617996332616565440534) (lf 7305793459875714990136) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3260675)) (node (node (lf 79724123619464) (lf 7896071240443822080028) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953526455) (lf 1130537660177088582) (lf 12953526455) (lf 12953526455)) (lf 6510338135) (lf 3162439)) (node (node (lf 7896026205551489900690) (lf 98967723868206) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1441222253865320504) (lf 9530114062) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 7449927751) (lf 117657408553027))) (node (node (node (lf 872488965) (lf 16107724912) (lf 872488965) (lf 872488965)) (node (lf 1515657) (lf 123159664394326) (lf 1515657) (lf 1515657)) (node (lf 130305886822541) (lf 140748629475366) (lf 130305886822541) (lf 130305886822541)) (lf 16443547829)) (node (node (lf 1155085) (lf 100065759117336) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 16845930564) (lf 16308936883) (lf 16308936883)) (node (lf 1843415) (lf 1153029265336959044) (lf 1843415) (lf 1843415)) (lf 3375389)) (node (node (lf 46731190509573) (lf 6420241643651337650206) (lf 46731190509573) (lf 46731190509573)) (node (lf 1564861) (lf 81372987424776) (lf 1564861) (lf 1564861)) (lf 1585337444088922192) (lf 3424599)) (node (node (lf 828746454143238280) (lf 7527091336166825705524) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 46734412128261) (lf 107762072190996) (lf 46734412128261) (lf 46734412128261)) (lf 1621357445551800420) (lf 13087473688))) (node (node (node (lf 11074183301) (lf 954849992085504030) (lf 11074183301) (lf 11074183301)) (node (lf 11068316684945203691532) (lf 1130531058946473992) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 53331750395977) (lf 135253218738246) (lf 53331750395977) (lf 53331750395977)) (lf 2105591)) (node (node (lf 112711552868493) (lf 131951596797976) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424759956) (lf 1044925283906158628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 778267) (lf 3162407)) (node (node (lf 6641530511650192507012) (lf 7896107270340352737310) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362575901) (lf 140746616209416) (lf 4362575901) (lf 4362575901)) (lf 1925351) (lf 3178857)) (node (node (lf 8117414155484147122316) (lf 7896161325630509187124) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736542807803314182) (lf 107762206408726) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040943787) (lf 10940039198))) (node (node (node (lf 13355786375) (lf 12886081600) (lf 13355786375) (lf 13355786375)) (node (lf 11745452199) (lf 1130485979774369812) (lf 11745452199) (lf 11745452199)) (node (lf 12544200348022960848916) (lf 140753998184566) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1720439936224313406)) (node (node (lf 9731956875) (lf 7895990175650529263644) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925158) (lf 1130531062167699512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9224371956932425629850) (lf 3277113)) (node (node (lf 100615582834835) (lf 98967589650476) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228309023) (lf 9445777875628221857800) (lf 4228309023) (lf 4228309023)) (lf 7852564517) (lf 3187075)) (node (node (lf 1400995) (lf 7896161326730020814902) (lf 1400995) (lf 1400995)) (node (lf 57729796874249) (lf 9076536757075279380502) (lf 57729796874249) (lf 57729796874249)) (lf 1067481769849749676) (lf 954863182198366262)))) (node (node (node (node (lf 1597573) (lf 13691805772) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 8855401035659521736776) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388921869) (lf 101166076067876) (lf 44535388921869) (lf 44535388921869)) (lf 16175194349)) (node (node (lf 13490004101) (lf 86871619387416) (lf 13490004101) (lf 13490004101)) (node (lf 16174817453) (lf 1130531059885998102) (lf 16174817453) (lf 16174817453)) (node (lf 14430134423) (lf 8560181064089500958776) (lf 14430134423) (lf 14430134423)) (lf 3547567)) (node (node (lf 5570224147) (lf 109961632350236) (lf 5570224147) (lf 5570224147)) (node (lf 12953526453) (lf 138004682096720) (lf 12953526453) (lf 12953526453)) (lf 6376054815) (lf 3342663)) (node (node (lf 1253401) (lf 7822284274044454305838) (lf 1253401) (lf 1253401)) (node (lf 17248559289) (lf 6125057700878335901710) (lf 17248559289) (lf 17248559289)) (lf 6912794663) (lf 1335440))) (node (node (node (lf 1409392645) (lf 774704907478728732) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279761125512) (lf 1130481580922486792) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1062970472097464460) (lf 129754720993336) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7986896983)) (node (node (lf 42334217805837) (lf 8855301930079440338968) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339638579237) (lf 15570526312) (lf 31339638579237) (lf 31339638579237)) (node (lf 1843413) (lf 1153030364848586822) (lf 1843413) (lf 1843413)) (lf 3490077)) (node (node (lf 99516071190675) (lf 7822203200455068467230) (lf 99516071190675) (lf 99516071190675)) (node (lf 2056381) (lf 6124994647185017716744) (lf 2056381) (lf 2056381)) (lf 140752589668572) (lf 3391835)) (node (node (lf 1302683) (lf 7379562419573154644020) (lf 1302683) (lf 1302683)) (node (lf 112713432342661) (lf 129752305074196) (lf 112713432342661) (lf 112713432342661)) (lf 1621357445551784008) (lf 918841536836894748))) (node (node (node (lf 1543577607) (lf 954857688666898476) (lf 1543577607) (lf 1543577607)) (node (lf 15906218149) (lf 1130538755527983112) (lf 15906218149) (lf 15906218149)) (node (lf 1728595) (lf 15972810832) (lf 1728595) (lf 1728595)) (lf 2007273)) (node (node (lf 6346382602072256233604) (lf 7084261378811794538524) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1499191) (lf 1130511269750145062) (lf 1499191) (lf 1499191)) (lf 1810643) (lf 3309863)) (node (node (lf 7822230220957683957892) (lf 112160789856286) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953559221) (lf 828737103596027912) (lf 12953559221) (lf 12953559221)) (lf 1990891) (lf 3342697)) (node (node (lf 10551960982613777399822) (lf 117659824472116) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 14430036103) (lf 129752439291926) (lf 14430036103) (lf 14430036103)) (lf 13429734148749317144652) (lf 11543085091))) (node (node (node (lf 11208417415) (lf 13422952520) (lf 11208417415) (lf 11208417415)) (node (lf 131403384938639) (lf 1130494775867523092) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916741) (lf 7231952429390097743908) (lf 14295916741) (lf 14295916741)) (lf 8657838145)) (node (node (lf 96217938927759) (lf 7084360458003596869660) (lf 96217938927759) (lf 96217938927759)) (node (lf 9076653868811560468630) (lf 1130538758749208632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510321693) (lf 3473723)) (node (node (lf 118208171548823) (lf 100067101294636) (lf 118208171548823) (lf 118208171548823)) (node (lf 516127) (lf 90169349013516) (lf 516127) (lf 516127)) (lf 15638241445) (lf 3383707)) (node (node (lf 10773348927598900822020) (lf 131953610063926) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128106595147973) (lf 828744800177422358) (lf 128106595147973) (lf 128106595147973)) (lf 7449960495) (lf 954870336271843392)))) (node (node (node (node (lf 1597575) (lf 14362632278) (lf 1597575) (lf 1597575)) (node (lf 1515687) (lf 116561923440716) (lf 1515687) (lf 1515687)) (node (lf 59928551661581) (lf 127554355527716) (lf 59928551661581) (lf 59928551661581)) (lf 7986913395)) (node (node (lf 13490135177) (lf 7822203197156533583896) (lf 13490135177) (lf 13490135177)) (node (lf 1974417) (lf 1130538756467507222) (lf 1974417) (lf 1974417)) (node (lf 16577650839) (lf 8707908139066776682552) (lf 16577650839) (lf 16577650839)) (lf 3326217)) (node (node (lf 7748434236364146507923) (lf 112160655638556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526425) (lf 1130538761970434152) (lf 12953526425) (lf 12953526425)) (lf 1827031) (lf 3457357)) (node (node (lf 31337759285257) (lf 7896107279136445759534) (lf 31337759285257) (lf 31337759285257)) (node (lf 614467) (lf 8560027918612425900046) (lf 614467) (lf 614467)) (lf 16040911047) (lf 783709901133471768))) (node (node (node (lf 4630683653) (lf 864776900026302492) (lf 4630683653) (lf 4630683653)) (node (lf 15772000427) (lf 16845438984) (lf 15772000427) (lf 15772000427)) (node (lf 14966907023) (lf 13153992772) (lf 14966907023) (lf 14966907023)) (lf 16577880279)) (node (node (lf 112709673787531) (lf 109961363914776) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864341) (lf 16846323828) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843401) (lf 1108013059601662032) (lf 1843401) (lf 1843401)) (lf 3473695)) (node (node (lf 86321931657349) (lf 8855247890182446678046) (lf 86321931657349) (lf 86321931657349)) (node (lf 2056383) (lf 8559964864919107715080) (lf 2056383) (lf 2056383)) (lf 843843) (lf 3375457)) (node (node (lf 10478164980977407000588) (lf 8855301945472603127860) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670172896167502018) (lf 7305793440084505690132) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1974505) (lf 10469531676))) (node (node (node (lf 2617368583) (lf 11678122030) (lf 2617368583) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 1130504670935449612) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309199059) (lf 135255500439656) (lf 16309199059) (lf 16309199059)) (lf 1908921)) (node (node (lf 7527046286980976582788) (lf 6641602571436743295004) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 65424767508503) (lf 1130533259983028262) (lf 65424767508503) (lf 65424767508503)) (lf 1827027) (lf 3522861)) (node (node (lf 30238650343447) (lf 123155906297886) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058205) (lf 9445615746041636225032) (lf 12685058205) (lf 12685058205)) (lf 8929278100447367282850) (lf 3482023)) (node (node (lf 999903581552459918) (lf 7822284278442500816950) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729259987013) (lf 6125057705276382412822) (lf 57729259987013) (lf 57729259987013)) (lf 132507057823949) (lf 1080959579020197934))) (node (node (node (lf 1188963496369373188) (lf 14228258900) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11745468561) (lf 1130533258775068692) (lf 11745468561) (lf 11745468561)) (node (lf 14832803989) (lf 7305793448880598712356) (lf 14832803989) (lf 14832803989)) (lf 17248952513)) (node (node (lf 11745222795) (lf 98966515908636) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558553) (lf 1130531062973005892) (lf 35737953558553) (lf 35737953558553)) (lf 15101305045) (lf 3408193)) (node (node (lf 100615985488019) (lf 109962706092076) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292335) (lf 6125057699778824273932) (lf 12819292335) (lf 12819292335)) (lf 16443547813) (lf 3539327)) (node (node (lf 99517413499013) (lf 7822338327135587500096) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595147913) (lf 891795194960723990) (lf 128106595147913) (lf 128106595147913)) (lf 16175194287) (lf 12885450816)))) (node (node (node (node (lf 1335443) (lf 15033172035) (lf 1335443) (lf 1335443)) (node (lf 1515685) (lf 8855401042256591503444) (lf 1515685) (lf 1515685)) (node (lf 100344827939109294114897932) (lf 140748495257636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 2007157)) (node (node (lf 9597722763) (lf 7896017195049270280216) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 16845684774) (lf 3691421747) (lf 3691421747)) (node (lf 15101255893) (lf 9076689904751377694788) (lf 15101255893) (lf 15101255893)) (lf 3277077)) (node (node (lf 29139004497941) (lf 8855401011470265925660) (lf 29139004497941) (lf 29139004497941)) (node (lf 516139) (lf 1130538762373087342) (lf 516139) (lf 516139)) (lf 12987084341976450695248) (lf 3391829)) (node (node (lf 10268893333) (lf 116559910174766) (lf 10268893333) (lf 10268893333)) (node (lf 1663171) (lf 7305586274501646270484) (lf 1663171) (lf 1663171)) (lf 15503777959) (lf 878307490654584856))) (node (node (node (lf 13221568645) (lf 10470162460) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 1130511267736879112) (lf 1417261) (lf 1417261)) (node (lf 130855441318030) (lf 140750642741316) (lf 130855441318030) (lf 130855441318030)) (lf 16577650871)) (node (node (lf 95117487743109) (lf 8855392002071987912728) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915996881045) (lf 17181139072) (lf 103915996881045) (lf 103915996881045)) (lf 778333) (lf 3195173)) (node (node (lf 117110136316053) (lf 7822284265248361283614) (lf 117110136316053) (lf 117110136316053)) (node (lf 2056347) (lf 9127460872) (lf 2056347) (lf 2056347)) (lf 1925349) (lf 3514795)) (node (node (lf 846763051944411276) (lf 109963242962996) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8412670172895966150788) (lf 8560181044298291658772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449960523) (lf 918841536971112478))) (node (node (node (lf 4765048839) (lf 1080963975791640630) (lf 4765048839) (lf 4765048839)) (node (lf 11142112669538808283150) (lf 1130531059214909452) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8929188018558074372242) (lf 135255903092846) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 8658018415)) (node (node (lf 1215988393071165446) (lf 94568469331996) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 93696104730989123407855638) (lf 1153059504457252902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1728715) (lf 3359031)) (node (node (lf 47832447049751) (lf 6715425585324827770924) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592303) (lf 9445624753240890982408) (lf 4362592303) (lf 4362592303)) (lf 7047258181) (lf 3211639)) (node (node (lf 352291) (lf 8855337975369133785142) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 8560027923010472411158) (lf 57729259986953) (lf 57729259986953)) (lf 1080994218402152652) (lf 864790088797028387))) (node (node (node (lf 1188989885655097348) (lf 5829873772398985314328) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1974447) (lf 10403102742) (lf 1974447) (lf 1974447)) (node (lf 134704470204565) (lf 8781541981979301953572) (lf 134704470204565) (lf 134704470204565)) (lf 3187075)) (node (node (lf 79724190736521) (lf 100066027552796) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639157) (lf 138001997496390) (lf 12416639157) (lf 12416639157)) (lf 14832803997) (lf 3547567)) (node (node (lf 118208171532423) (lf 117659287601196) (lf 118208171532423) (lf 118208171532423)) (node (lf 1441187619047702584) (lf 6051198666989325418510) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449944167) (lf 107212988088350)) (node (node (lf 1368103) (lf 8855392024062220468288) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1071939182068891670) (lf 1663051) (lf 1663051)) (lf 62129856946257) (lf 13423108168))))))
set_option maxRecDepth 524288 in
private def p23034 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1abc192873f0de11b4637986d08d8f07741ca86c70e0e08141e482cf090206226eec403085d376e200842e9a8b35142d44dd98b06358a68dc5091a35375e03f8dd59a8a16aa6e9c55f0b0635926e8c4df0939373e28d8dcd880210ea2f4c5010bd1372e2328dc98e721c7e3b5871e9b8f07941174c9599d20dfa23ec253192911ce23e847287570e4c1d54db783ba08126d7c1dd0b0a36da382c1dd0e0a09746d74d538b06354a6adc583078d028605084e68d2f1a5c6ad85a89b8b356c34b4d1180e23442238c47109cd10de21b84e69b870e74038849b07a1360602d8d808ea3065c15b86e488871da43a8443f887e136422146238aca118c31146e585aa1b9403f46a385ba120c3518db29a8f15b46a3475d8da2188c379875c9a8f11ec6a346e98ede1ba4192456b8ad6170430585e29b830b4c6d94dbf834a00f404c4dab80be36ac6d94dbd8c7e0baa6ddc05f00fe36ae6d586d0877b0e6c1de4db989fe0702350c7670d4136de16982049b5b014c6d6807a9b6b1004220407f83ba01fa0eac1d51ac134462c9839d07e634426d0c39505ba162c6d98da10e193556212842109cd1c162c383c68d171a2c382458d83ba014403fc58d1aa901f603e800100fd36c61c9802d0755351e1cd8db0847708ec1a047039a8e1c0a6d8c0491b6136ce0ee858f040936c61fc83bc9b5f1c346d082029b5b1a5c6d5c6f30e1e353a6d4c74d0b551d3e3a786d09b4f0b4c15b86e51b05369600380170aea11e41de4da388f605226d0c7350d9d366e3868d9b0b4919fe33f87008a9f153c2fc4d9f84a6109c0684d9d8ab616aa6cdc7350e99366669a87469a7b0e741f88d3c9b2f15d423c8d3e99af0e6c66b4003809e058c001807a9b2b0b746c1474f8de61d3c2d3458b8b16120c1e44d939aee014c6c8c74d1b1f01ec34ac7350d290bb62cd806707a10bae175833105d9363601d80ff1ab934b60ed8d2c9b0707746c14d8b8312061c00580f101311d860ee82d5040a35142d646cb8d961a763b0869c9b1315542a48d109b0f001c0c24d8583ba080c6a4807a9b07161402d82049b030774085819305a60814351c1630d9a0b363a986a285930b3419482c89aff06ac284836f0cc633240e64d7d8a2614ba0c5c343068a259a0c3c18b0026061a6bdc3610a1634926bcc401087917a600c80bb19b517962f4853f0bc91b563ab86d48147110c21d80a301f91b5e37f86d69aef160c2d54d758462098a6b9c57903f911ce23984e69ae316642e085f89adf027c0674d6d81ea008a6b5c37705c935a608881849acf14f429f85f8992b15c421385e89927324464a85fd1925356e379874e8da7356c3694d658b56358e33f874683db076c018824503d9358604f80fc9abf145c2734d5d813e03426adc76b0ee133960d78ce509cd356626684d10875075628d81d48ecb0b7c3b986e18eca1b820ebc37b03ad07160d681c48eb31da43ac4d4380a6350a6abc1dd1aab0b541024d538d2219fe33f8707078d354600a85569a9f163c1e3c395078d09ae13585f89a9b0a8c1a04d4b809205226a4ccd30d21123e08a848f08bd351e3b486929a8b334c3a34d43872a0f1c03c87070ece1a426a0c3e707b6290253dcaed056629ea390c7650e4134fe1cd83fb1a7b00fc1de4d3b8aae196c30d84e69a730d7c1c04d378e72148a1d4c39307512dae018803916d534d63b387069a671354272842a9a63076c0f64d2f80c60262360c3930abe0f841d446998d321b02696c2b30ac200d40f746e585f61b1c3b386e481af04440a440d381a6002406b4cd986f23362692cd250a4534ae27e83ad085534a60d5836702ae0732693c5251a4b0e14691c73d0e7e1bea20fc1af03a9107620e84c3083d3486275851e9a3f122468ec68d0d690546503866d1455052e0a5800b02a11a0e02483b88d03001434186809a37149468cc6651a2f331c39b46a58eca1a9268ac56d076d344e2b081ec9a2312541e846018afe18042d64d0f89fa10ba686c2a305cd342e024814c9a131d9c3a346e78ea61b9a683c45509cd108e2b88423076d341627e84e68eb7340c2d5468b8d161d6a681c6bf0e9134062bc804b07751afe3b486be814b06cc0524cff89f233f6200842a8d6333f4358421383ca084a65fc4fb197d33f63b78736826b050c09a8022838713fc0e141d78a3606bc07d81d699e706b46794cfb83ca167c1094cf98bb610b234cc7610d3133c60d68cf08d3f1d4c34f4cf78ed21c0a391c76f0e4533d635487388e531dac36947278e7e1ca2346c68d0e4d1b8e394873f0dc533ce2808cf186a60712660c50119811db638187690e911d562e085e08c1318243b6876f0ea933be177833904e133b606581c499d7079c0f4834099d31bdc354c76b0d51339e1a2897699cb04540ea4ce388a2122266fc2a319bd33861a3890e99bf08cc1aa834099bb0d5c09c838899b707140e08357029933660d7816d03a9335e2ba83bc99ab1af4669c7670d8d1bf666183868d1f1a3c37e47438cfe1d0c29d46db8eae1b6a36cc76f0db133460888022999f06bc0eb4ccd8dea332e3b786b099931dd435cc73f0d71331e3b7876c998b0e14661c76d0ede1bd2660c1ad019a32fe1ac81c4838706b409d81c2871306b40e1438787120c641c34cbd835213bc1a381b88a5306ac28583610399149e29484bf0a4d) (q (ReplayFast.packedGroup 6 0x2e4402d82d3040a15742af8b9b1b2e2e4a047c03300ca023c6064097878e180c6cd408f87f6023c1138c6f0abe16141e985ab0e8e34d46a783f518e1023e02a83d31b5e0b4c367870d1a9e0fd41d58c76806700cc5c240858e8e016669a8d4e806701941e98c1500662f7c5eb858507ea2f746a78d350e8e0164042869d17b502161e985ad1b3a17ec23e8be080b30f4c1fd867e8067089c0328085012e025404783d30066159434280d115922b1c63e8c6d18e601646a7870516da36ac3878c83059e0b543688189030e32141018019022a165433e40d181a231ac63480591ba5034660a8b6d0b8a31c46378d4f0abe36ac3848d35059e33dc3a381891bda00640888605176631d401b825301a1171602b85c503120b3c3518db68b8b015c00c81b1022a1a8c6db820300fe0b3c2e2818681a30ea420480d08b8b09742e28d4f1a6a1d1c2d5855d0abe31e43228c7a8b8b09645628c8118fe16542e246a38d9e334c38687471a9e31dc34ec55f0b551a161fd80648cfb09642e2c6f30a3635e427380d10b8a0a2c2fc45af8ab618142d4410989f210a2019c065010a025c1e98c150aca1a141fd8109006631ac2d78c688067077433e8033072631da084cb7b16ee2de46a7855f1a6a1d1c6bb40338136015c5b6867d18ee00cc084468598fa31b45be867d80ae026c6a78dab0e160b3c34e81870392037a2b2c3f500c90eae2af820482130b743808cd30cfa36dc08482cf0311019610c806485db15742d542dd80662dba116c565075501961158064840f081c4a3815713b9081e0ad8159127501960328b84811711ec1de4065840e019404582271785081e03280671bd60bb4113876f1829019660a8207045a2e3c0328769043a37a2116c08b040e2e0460a82dd1bfa26146a38b7f02162e541168b9103261a8c60942dd9bd22e5c6eb806705da37ac2c28d97173a2e645cd82dd0c0615743a78d82840f081c10e820700ca364c60a40e18d0a0382103c22b040d2e8e26c852e96db16142c78c7c840f30546c58c150116081c03382ed1bd6195460c8c1d0cbe307a103c0670ece304403382ed0ece37ac1e8857d040e14f46cb8d3f08f636e460d81931745081e5ec8b6d17be2f5c5f18be71b2e015c301825d040e2f94669855d1bcd304e3248b9c9787304c5e18c0f1c0e3032706c3530711382e1ba81d09c130de40e84e0785a636aa3b7c76f181d381615281169837303c60b8c0d1746369c60d4c1198220f8460b46858d3a1a125b6cbdf07c22f6a33fcb6d17be2f745ed85af8b060164019867f16dd16b62d785310b59380e28a81d29c0315c46ed4dff88fe335a6fec0670ecd37ee20180a499df0ddc6774df98a36074a5f3c2d305aa2f9a6fbc413075137d600580630ed526165ca83d51725022e03189850016022c3b54df38eda37b26f8cded0abe00dc3a48cf7075537be2c282029bdb157c2d44deb8b2e0f424c2c9851b7137a65cb83db1729379e3a385a69baf2e5c1f08b929b73089c6074b6f88261b024c2c22b130a018c60a81a1013236e45b74dc18ae20eea5b7c063043204145c2876b182630345b78059021204441ca81dd1a9e026c5d18709005e1a026dcc06307a2370c3b48597170a1dbe60b8c0d183a1dbc60c4da182221daa4c2cc1500c606844c280989b271da46c5cc1707b6304a4c2c1a105e2018c1158219052e09f45c28c17181a1dac1ed83e10222304c6088ba307a2365c2cb82c91836306415b860304ba26126c2c0b30045344e28a8cce99db13ec1ab81c499b713ec0e046cb81c21b2c10147798a2635e23b7c0570c061d5a3b5c18503120de428d8cce8ed3167c1e847678b260f423b1c0db0d011d860348d8a8eaf16143b0475380a236123a8c3df1b251d160d68cda8e7f16146eb47058b0e1c12372c0510dc91a8e02f86a28e7b01443a8473580be36822c5c3950b151cce02f8dc08e63184413541db83b6344a0dcc1a90371073e0d581ce8dff140467641ef83b607ba0ddc1a9037506f60d481bc836f06a40db41cd835607320e5c1ab0395081e0ee82068403077410043c9872a0f22101c1dd04051aee37f86ba8e5f1cfc39e46898e6a1a22386c7350e191c5e3ab87168e231d5c38846eb8ed61baa343c76b0d0d1c563b587148ddb1dbc37646df8ede1b7a150c75305411cb63a987788e371d4c3b144538ed2114a33ec7670cf914ee3a2853a89971ccc26546ef8e62132a376c72d09951bae39784ca88a71c6c22943258dda0c9236ec6ef06491a1e375832485431b7415040058d0e0012342c685000919f633e80048d131a240024db3835a36e26c4c0711b1135ce02f8db285db0e74176448f83c635ca0f6c56303d90e861d0848e9a9f017c6a74b6b806a2daa341c39b0d05108e1cd84229a2b0e6c68a4cbf835a32fa08bc1b1022d187632d861c847b079c11e41bf835a06fa0e0c1ad0381071e0d681c683fb078c0fe43b987360ee21dfc39b077d172632e85c887a30e741e8445f8742117a0e9c1af03a507660d781d883a306bc0e843bb87360eea1dbc39b076d370e2cd8dc299f701cc67d4d01873634026f2c33906660b9a6f1c165004537861848186840b16140ee8dd50409377e26884409a1300640674cdf8b0237546ca470787ea0e7424982ec8de71334268843c8d8f160c3638d091aed1bc61bb8cde8d5f) (ReplayFast.packedGroup 6 0x1bfa3b4c3530385076628d81d884ab15cc12a46a38aea1a8a039c0730ed1123e025848e9c270dd47094e6589da112c2924e2189ea388264ac4f5192a3882731c389038a027c09a4e3185460514718466386de198a6b5c2091ad5304e2868c129bfb0edc2808dfc9cc314446658cc7039a0b5c33141d986f603ec0ec44998b3612641e84e5f8cde14242914e019c0210aa72ec0c31abd396e39b85229cb303146dc4e098a0e13bc2914d1f83023822330cd1f0399131e66386650cc2131c16c86e89caf143c0ac81cc9cab03c40834e538a3639460788cce9c9f148c726cd170cc518261b186089ac335842204473809211cc63b4e4b8a0207126b0cd6100da10ea12ac04304aa07f23a8c02b0ac21d426f7c0511bdd1a8e02486a293bb13f420089dc83db1afc0f6418d80e2370c0c64e49857207ba04bc05f012d391e10f82c6831b12540c64d459a8a080a722c6070b59390e16982049b1f06b40d98255019d1c1602f87049aa300e42b48d3096ff182c2fc4833802e3542415c82b032e363c362482b8ad22dfa414c8291056048441948298252048c41446a18d7a1a840b145c7804e0f9c2e343a98abe0ea26d1c303062a061a345c0491b45188e34586229c6f06c40d98e3688ff151c2f0414f88fe053a095c567057204aa069c4e5035a13540d980d3019e01142144e418b12180c386c3e10e1938d6033803f1c6a0fc42a283ba8d9709742c486ca9c7f14440e74e3d8ab616a271dcccd070538e637b837e8d2f0f9c2b086968df31b5437c4da3836206b46d1458787ba161a71bc5430a8a008a34cc39d087505d618581750d3138d60d881b3073600fc0114e33804e01e234cc63f05d102c634c80b09c630c0c16344c9808e13222ddc5bb1005053e160814e9c5f06c40d78495030938b62c085aa9c57151c2f3418d83620cd419d81af030a06340d182e69c5317f42d34e27809e064403b4e2586220b0a20bc41707ca0ea26e2c69500f92bce2858df28b73371403c4095812a16e41fe4a5d86c20e0a52cca5d082a104452c4a5d94ba105c5794e238b06350a710c0af037517462e885d70aad387e2778c189c3b05e40bf802289930b042644e1b87360e7c2144e1986f214640c0841e9c2f0de40b681d09c2b14640b781d29c2714640b7841e9c230de40be81d09c1f33d42914dff8d62149a6fec575086e0ef46fbc0cb038d37ce0e78de98d62148a6e8c5171ba211126f3c3d507c62d32234c45108d1375e1a28c80899315dc0fe440b8992102c2334db9827636ca6afc3571abd36be27d8cdc8ee71dcc3314dab818a07026d4c3cf1af1366e1a7830d0721364e6e1876905cd362e2f68d8386de14443324d65880e02926afc139037d153e2a4854e8c37186c22f4d4989f635f2697c37319bf0c3c1c84cd186a6306a642c6771835320e0628cf2990308c41254c7f880210a263dc40718f517660ff862d05d5174e2ec85d30aad12261b18662817f1c9c24440b5817e02d263ec5ed0cc902d605a802298f7039c0524c7985460b1a63bc571077931d6316815305d531ce10582e498e31b8c16f4c6f89f60e22636c35918d9116622c811698db13ec5f44c6b83e20b12634c13f058d18262f686090cc9306e1b88307072130361bd8c0c9833047c0dc4c17828a0e2260ac4fb1c19304e319866298230d2427880af025206f2606c0ef1a251c9e393877497d3030c0e24be782a618b41744b4989f60712597cbe71692017c02e8b2e96932f9c5a4805b16652f9e027805100a62fa21fbc3f71bf92f960348cd097c707f4066814a847b08f41a0426f80d609ba36ec56100561a4c34886bf19a6076c0f78def069208c4231c58500a237bc6db829f06ca098c36d86dc845b118c1164be1805a1d423b1c6950e9a08062c285aa82c31a443508cd30d2607745be82d3021614dc100876302c12e6e2bc8b9a97bf14646674bdd8e4a12125edc0450771022e1f6808a97b315745ebc029032e1d42563c57900960efa2e3c0790d2a2b1a11ec5c704792f0e016807a9767044c22f4b9d892a0fb43b44b9b80960ef234bc0270afe180c248c69700f11236248848d09cd04ae09581ee97331a546d44b97832201ea04bc57f012d10de0248dfe886b10d421b4b93856a2e4a5cac56907512e4e2b381ee972315a46fb45878b0e009c6a1469f85460ba2095c69f02552e3e2c4805104ba01e46a48202970b06846974b818cfa0ea25bfc037056607ba5bec05b05a636da5bdc05f0b0a157c1eb8d6496f31c843774ac980720f5c56481ee96ef251c3a44b6f85460ddc1744b6d82d2045a564c6bf0e9235da563c74d0b59277622a8d5e930b016435e49478d7e07ba361c51b083d1a7e34f86c287570b4c1d5493b82721dbe1ab850107111db601c85610b521d2467b86bf075234c4204823f1b1910c62c2869c885b10b426884308e1f33f420084cd087509be137859904251c366f982dc88ef0de4174447188ee11c20b0c10b03260582385c6d50db91c2629186eb0e711c060888d0a89bf0a8c16144d789ae137c22046d189ba139421e46a388fe0efa342c5470bbd00ce10c80328cff094c30985e48cfb1db42d245c588221b022b2c6a9197911f619581c4878f016c6d740d184a61792032c55f19bd00ce03285bb0066305a047c5c10c1e17e2019c033044e01941e9808f171e))) (q (ReplayFast.packedGroup 6 0x371e0f18dc696db030401142a5854a2db2715c53d1c553d061b083849e7f13bc27689169e7b13b44394f3b89de13ac48e4e8b80823a2a52cca5915653ce62b883b69e6f0d1c1a288de9e6b0d7c36946b18d6207326f4c50b1bd20732799c05b1c8518f61aa8045009218f2798c3d10a92117a797c4ed129d3cb627689fa8bb71cbc29240cd8bb60332725c0c51c953cae1e8843a9e53142c1b08f278a4a1ac40e74f259c76073a791c35f1dfa24b2790c4ed09d6285a78fc1c70046133c08b4df38a160d846f94f1d868a2142242c507090939ee0088e7a9c2b13fc5f44d0f81e23852674c401018e343a369ce2119d23bf2333cc810da631f22ecc5111996331c36c81cd0cce09840a985d89e370de47294f1986d6395a728c51b06ea39426b5c29310f520ce14f8d6a905700b4415401b803620cc2ab4ecb8aae003c0fe4ec180c23b2c04c423d80320aa411e4dd78626375a746c137037d03f600c801301f920ce419801d01f907062808137038131a628d8ec0855f18a463442478a323a320dec1a9055e091c0de4e8186b23a0278bc3750d853c061b48f008383032c0e04ee181f23b840114d3b8b3634ea6b5c23106921a1a22dc37704120dbc2888d6b08b60b9a36ac7550b821b52779c6b30d6e1a1c36d829d1de6097a78ac5e518ba3c4e50d89810b9a28aa00dc01b002a03f216fc2f505bd3af61b78ebc9bbf13346ef4e7586c639d2780c50d1e0137963548f0e8e170be47728c188dab14f42fc459382b61d92158c5930aad091e15982b10e16091a157c349055d1ab61048cee8647332c71f42af8d4e1ab437486d506460abc123476586d218cc3b28c1284cf099c6f24f118b9610b2787c34b09e604a40dc435d86ba0e0a739c3671ce53c3635481b89c8f010c02082c28597391c1654149800e0522785c2c7008e0b12730c3691cc21a9a784c51106de0732783c36f1cc138fe1b78e3e9d7b0e0c6668ebc9e0b08e405d8dfa83f705040fd82c89ceb39d43324d6584723592781c5730bc13c0631986668c4b0a8c3138625042108ee32e823a9dff05f40bb802285b70da4288866305b60732683c4fd1a0d1be637c8efc9bef14041ab8df683e70d5c0a081f29dfb0d141c2419b8d6a1a940cd44e5982e0d5c0d6850112761bfc2f484e51cd511a630f811908d106061bc818085b30b6412f4efb81b217ac74c4be78a220dbc6658cc717cd3be61618577058d3bde1bc82e6888b101c2224ef580e20622639c37918e53a4e1b1838484973a4c1254ef383fe0b9a263c36d0db2131a757c13d1d5d35be0228d6e882310445ca4ef186da17b41314eef86ea333a776c4fd08513bae28d8db49dd3289c68f89ec9dcf146c66c4ee599d20e0a771c4510cc3143c3304ea989e63aa2770c16b1bf13b7e27983471d5304840dc4637801e00840a445998b3217e222dc62d02a63aa2153c45b0c6e189415345c98ba617242ab4ea786de14447538d829dbb309c16a8c329db70a8c1724ed98a363b5e20f8069199d3b561aa8141019206fa769c3cb1da3145c21d403b80760262737c4ff1cdd3b3e3b88c129d9b04641614ecb801203f21a0c50f06de304c0af8ea685770aec1a04eb18a36107c7588cce9d930d540fb814105853b1e03181889993332463e4ec587a616aa639c17d18e53b0e2868c7c830318fc0c082e89d83054c20f4e7789fe39da75fc15305dd3af62888d28819b033475ac5011bb51bc61518e9b0de2196c75a4ebb86ba0bdc1c14eb983120a9408882c29d6f0a941624ead8bd63ab275ac2a30de20ddc32e8210827f18a409f82c89d6717346264eb182ca03e26ebc62703ea0b2237cc6f91bad07ce0f982c29d5f07cc1644ead81b236d273ace750eed3aae1e5843e9d53198c753ccc903992f9e3318be703993a9628d85f71d4703ec6da4e8783d23a1a0b7c16f03b13a8655f8ac10de13a7e2748cdc9d3b197411b83409d370d540fc862705893a6628b8db4898f131c1304de382d6378a740c0cd1d0135b60b2845881f303e46b64e9786d6073a6fbc1411bed3a566eb8e938daa1ab2281c50309cd3a46099814100453a3e67483849cf313f473c4e8d9c3a107a745c12f00453a2620f8ce503110a9e153861c8c47188c01b45c9880a1722743c2a500453a1631386589d0716d430a4e818a02071a272c1330045034e26a84e501a610ba31ec63d05951a661cf86989cff38ec6944e7d999a0dfa73dc019031139e61d684289cef05140e34e6389fe398a73ac68f0705305e1ab8c169ce7057c738c50f039939be1aa8145019a071a108c5570c720844173463d8672095a31cc6390c7a155a736c5f30bea155a23bc2a308ed39ae1ab83889c7b145c220416180b605825f1c04117c518263368608812f0f6c04b46cb80ae1b2a261c5851c79102e261840a959315a45644dd387ae374a2f4c0090bd138c63148e309bfb15d46fe4c7d86da31f2700c4011c0139262838ce29c5b157471645678ace3922713c0291c4d30661a58c1898d70d546354b9180622e426cfc0451b3d114e1cc8452854307841504da78326369a710c34d1c41198e288866298270da46094e698a2636d2717c4f91bb52e5601c8b949b1f010c6c7422d80e238ba01bc03704592fa61ac8be8982f13fc60b408b8092022a5cec0711739162e02e858a9ccf0dd468946ff835a) (q (ReplayFast.packedGroup 6 0xbec2c0805b0b1a334c3a3864305a62ad217dc05b0bf60a2c17d85ad07a60f9c1f28ad315ea2e6c24782ad0dca06543a942fb8e8e1d2c3a68cd30dce1a542c68a83009e0b5c0ca82fb07560ab42478ace80cb000c2c0805b0c5a088c19e833705ca162c300828b00ca2a0c56c804f032a18443078ad315ae0f9c2ad85a90cb21d34264869514de00a403d40658b161604028858d0eae334c1e983e707ca0f7c3a385a70ab2019415686e5032a2a32032c65d0cb6078c032848f1d96165c57d46018b160b4c4d4855b1522180456b49a98b02169c3a38cd30e6a0f9c2c68a3315b11cd639a80510e7d1cd654182d7032a277c25d88a48b1716042fd82d30e6a2b5c5418ad90ab618140278195146616ac3a3874d1a6a1a542c583ab135128ce1f283df1353138456847358bf60b4c2c0805100fe334c3a3860115262a446ce860507ca0f7c2708a8885a71974169460180a201fc3678695032a01f40ca86e5055a014403f86cf0d2a0eac1e983e707be01942708afb1736022c23c8a791b4e2c72270c5971f5e2bd2032c62d09b6138424e8af11736118423d84791351016e1118221148e28ec519858500ca016c2d08a4b0b2e290439a84830c01016e6ca8cd30e8e016c2c282210eae169c1e9855f0aba28fc526873388f22e6a2d0c65d0bf617f452482d3849e3c0a032c2211f5e28fc03283e11489000e111833d066e0b94110865b00060b4c0128a4e85a7196c1698add004b166c01242d380a20b4c2cd8b17152e0f1c0ca86cf0d2a0eac57e807d07a62e6c23d84791f650eae1f28bc285a701441ce865d0cb6078c7d785570ab20b4c1d580251c862a5a1d5c65b07550b4e32d82d30757009458b42d38cb60f9457e802589261902001c223067a0cdc17282210cb600947d780031f723edc7d586411f5a120416983df07ca2bc2169c2210c022902001cb2f05a6000c5238a3b075628fa001c2d300061682169c65b151e2a5c5448a871f5a190424083c91b323e92001c2d3032a000c39983c71601000e32d86cd0d9e0b3434a800300f61204016864115f9168656a8a8315a22b3c0ca855f17c1009611082230afa009456a8a3b15062b4456e83df0b421a543a682ed0c8a2b6a2d0c19507be01f2012c221044600942ca8b17149e2a5c58483df078e06546e286ce804b15f41108b2f04460cf419b82e50b4200941698a33151e2a241ef8dd91529299e69a8d5a8ea7065c23d8a668c030f4c1108a4714660f5c6c08a3f146207f623d8b9a804b15f46db8cd30e8e1b34373853d0446088432e8601152a07f412c827304fe17840128a99148e292c52486438ab638a2012c57d044200945238d9d1491009629e857d032a1d4c01282fa8c0315f41108b01160a2c5430082ed1616190c5834b159a822bfa0fec57d1b6e334c3a386cf0d2a1b34373853d0446088454a8b150bf60a2c0fe8a99148e0f6c5224a99844206541ef82fb1f560ab424741fd844216b4523819505f601ec012c2ad004a07f254aca33151e2a4c1ef860105da2a643218a94962b2c541e98e06962b262c7dd8a4b162a0f7c4f04fbb8bda27ba7dcca4f16120f6457e4fb794762b441ec8ace9f6b2b345428ae30e6a2bba7d9ca7d1b4e2c824d4cfb315062b445378adb05ae120c15b89a89f670b547d98a9514ce2a242ae82b70c2e1d746b94fb39f66120c5838da714e53ece16a89ea8d97026c365408b8af2022a7d8c59b093619023b0c3f5092a06843b04faf8cba196c0f1839b0af2155a7d6c5830b0a2b427d5cb0115ee0f645234fa98cde12227d3c87d0b9a21ca7d2c55f07ae35da7d1c353037d188e15b86229a8b16146a2431b86be0e1418d82629f4317b468d4f9f86c2142c6934f9d8a2a0dd420f4d05880234127cdc33b066a0b927ccc06101313e5e01580789d1f3a3c65e45db8bb612227cac66b142521c6285866b0a4a345c331486d90da111c4384e4d8a123932434c44d10d105260098148848f0dd41234f9382ae0d9c6f44593853e164a7c8c34b037117262e4843e9f0f0db472743878d1e0e1a2f4c1ad0bd13abe1a38f869c630c447574d6d826235b270fc3571c61159e01a85669acb0d2c70f40f781ee3592363c05f0d8d32561a68c949b2701c46c94f83868e3e0a68cc5091a32148a7c7c4951ef53e362a185510bcd3e2e1a681ba9f130c9c1744f87869a25d27c2c13d03ee0b0a09fc315027d3e0e77281ba854b04bc1524f8188f20b1a7bfc3611cad3df60378d689ef701c41e840118022001c067463d80e6189e5cd822e8b9338f41e841f98c4e07e22bdc63d077107e60fc857a846f155c11b85c89ef314246934f778a7a0f427bac34d0371176e2ed87749c9b39342924f7386620c9c1624f7199f6347c0394f6f86c6346a7b6c4db09c610ea7b5c4ef107d3da6277890e9ecf0d044304e7786ae39da7b2cb9b049a10b27b1c783088e1e027b0ce9107113d7e1a381ba9ebb13b427589f69eb713ac40a4f1f80a6374a743c3571d223a1c78f42a588ba0a92749c3451d253d66223886e9eaf34041db86830aea0b227a5cf4b07713d562b683bc9ea713ac5004f5189d621da7a7cccd1df93d3627784ed09d6244231ec04b0c79201e27684eb100d393e2848e4e9e970d5c0a08045037d3d261ab8e87058e0b140f18e909e8f14042144f4586de2bca7a1c1531bd1) (ReplayFast.packedGroup 6 0x1341f38078829f013c0a742058ac216a20a7c02b032a01ea045c3531cc502160288d4480ff014c6ad405f80a600a40cb807a8097013c0ca83aa806f00b42e24025892e0092001c2150005009632d859d05c61902001c21f004a000c55840258b62078c2b7802500962a8c32e865b066e0cf47d78557006e2b4432482e716120b543f54037806e0f642dd4037806e192457e4037806e2b3a025c003154608840f18a470ade16c432e865b0aae012c3248a4e809728ec01bc337067a18b416a82e70fd5009632e865b073a0ac2001caa3000608840128037147628fc2c2855f16f62904025800100ae28bc02f85a70b4210e4525405f8b0a1d2467b822100be165c52585a1148a088438686c1145a1024021c043049a01960808d5c80bf0e7432e865b03c6155c2b98a490b8a2912025c22116f629042c2865b00961d1c669807f1b6e293c1678fb0809708845bd8a4100e2157c2c284950096293c39f85a707a616846f58a4a80973b146e14037804a00dc0298dd307be160c025805f0b59012e1ef80531bb100de0128aa30006078c01b8acf00a2012c2c68cd30e8e01941f38af480cb16143ab805f9b3a17ec1698af880972bc432d8afd0096126c2cd8dc30ab219041e982cf040900de2af83e5006e33dc3a485ad040217ec1698ad70c0a2b4a01bc0031546019404283e50abe36c423080370d2a1d342d582010a6a2b6c045862314dd00de0018aa300ca02141f2814f00be0b0456d803714dd0b061f2855f0cb6014410283ab059e065c7d88a72829f157c1f28db108c2000c5518065010a04440458051040a0eac167818f1556125477a408b8222011c32e84e3067e136c26981e315a22b741ce8dc31a7612ec0fa814c810b0f942af8337067a18b42c082e70b561d243a38cf719a616345688adb00e200dc53784950222067c0c4406587ca157c32d857700ca16042d587490e8e1d3467b8cd30d2a36c42c684610c560b04537819700f901962bb83e50abe1974271865b067e136c26981e300ca0e742ab8d3b0afa16ac3a4874d19ee1a546d8805f08c20b0431540658c8a2c2202fcadd14fa01440cb83aa80971974271833f09b6134c57e8af1073a34ea012c02500be0f7c02985791546196c025806515b611e4315864d05822b4c56f808b14dd01967d7857d1ac60bb2025c05f004a3ebc551800300ca16543228faf0afa0cbc19e804b0596123c126814f05f60f240cb80850b0e294a1e4c3df1b590bee013802914a5053e58e8bd914f102161ef80851621012e1ef8faf0afa15e40258111033e11ec1df814f161e2c44382855d14ca01a4363414f87be01643a382ed163a180c2c384c314c2109c58d4065804a017c1ef80531f5e15f45518065029e2c84042c08505d9053e2bc865b08f218ac32682c116262c8c53e808b8c0e00a40cb8d910b5901961ef8dba80bf00941108aa31476017c032847917360f4c322864d148a293c52886070ead019602f8faf04420cbc19e8a4d0aba01945cd846108f628c416582b7091e0a2c0458a4f00fe185c3ae408b8b2a292c2d089d280cb017c1e9873f148a293c04b85951495016e025814e804b3ebc2bc839b04422a8c32e84e3067e136c19b84d3067a078c0128a3b148234ec2cb82e7149e292c16a85a104420cbc19e808b07da28c45cd8479149a0b2c15b848f051626aa012cfaf1546016c032802515a22c0c028824f1c56109c57f85c714b500960328aa309b615e40f1839b09a61974271833f1a760cbc19e808b07da2e6c23c82cb091e093c56b802518b501962d1857900960e6c32e84e3067e0cbc26d84d3067a078c2e580651a76022c1f68b9b077611e4165848f05160a1c1268e2f0cf61962032c55b1546016c7d7857d15a2019458482fb0e92110c7d78595160a16f42e784091a0212c456342fb9f5e15f42ad8065161216543218b0480cb1d3c2c6405b9f5e17ec169805b15a22c0c028855b0bfa2c142ca8b090e7e0f4c5cd847b08f229cc39e8b0680b73ebc2bc839b0cba138c19f84db09a6078c69d859700b62c7c2fe8c5a80b73ebc2cb805b16322b642ad80510e7e0f4c5cd808b08f229e439e8b1c80b717f43018b0c804b29dc39e8b1a8007088432d8337067a0b941118003147a2b345738a850b0a016c577806505f62b8434e83c9004a2b8a1e4c58500a21d1c3a68cd31a6a1a546b983c902b60eaa17dcfaf0b2a2bac26d81e30736134c32e84e3067e15e469d8ae304462b9c17d864515d90bee2ae809715c901961f283df15c22b8c2cd8fae80b708840018a3d159a0144542822315ce0cbc19e8d950d9e334c34a874700b601941e983e507be2b84571808b091e3e045cd40659c5a2bb42648a7100522e5a02dc22300062b9c5668a851b2a334c3a38585044228f4127805b15d20f9c2d7405b8446000c5738acd150a365466987470d9233dc2c28221147a093c1268ae914ae016c03283df15c613843218aea80cb156c5668a851b2a334c3a3862d0b0a3ed42d484e10bfa2baa02dc0270ab6105a001c2230006016c0328ad5151e01442c681950d9e1a5417d8af7005a01da17dc22315aa16343678695032a0bec24782ad0dc90bee1118ad500a2093452f802700ed0196001805b067a0cdc172806505f60b4c2c58a8315ae0b5c0ca855b0bfa1cd445283d307ca2b3c25a8b9a8b17)))) (q (q (ReplayFast.packedGroup 6 0x18de6818d2c8c470bcc1ae42b5856a2a8a306c9c512ce17344e9460b9562194c560460185ee3af215ac2b5156d17de00185f715862b2c15b8a6c8bef29ec15a82b914e1178e0c9889b1112057c44f45cf97221c0c71945c780a23e5a0e3c099007a071a2dac25d00ae35122cdc0030ac21574565458b8caa2b02239c00109f6144c07a8473066e0cbc20f86ff17ca0e22239c001080213ec0d6851309ce11cc06580f90b0f044c6728565864e0e22239c4fb035a10bc215847319b5141617c870c836f04840db4429885e11cc67e4417879a37420dac001016e2db200bc001017a3612007c00b1b0d000600787cb002e105c41081b5000212d420b8821002e19bc2848f5b0a4506d639b83631996142421481ce801f003c25a8000801f00040078417104212b428481b51eb6148c39b881b198e304c77387ea892f0a8c5f3400180021e4a1cfc4ef1cbe348c165439d8aca1ce2169c34305f20e0a10ec30317cd008628c8496802f003c3fc4001882e20840008017043a194c3824017801e06d2000c0010eba2082000c00f0b0e1fb4169800f0f7a0dbc3cf8001073a008400b839f1da610fc0c287f10a0a03640ac8e5715e62f4435a865f09621a3472487ee8b0f0b4c4018505073a000421f80d9001e06d46f987ca8a0b12c440385c70dc90b2e1a382ca8937134c26d852e801f003c4138505001e126a282c793073a000421f80f301b20e7c21d85050b0e1f2c3ee8cc91c7d161e72887928aab0dbc6ff8e568a9719ac2a5401d86e2007217ec2fd1a1915462848c7c8a970db47d04543984a317c12e8b8a88530364000839d087d003e147800e879304640dc439b869a3aa200ec2fd0d3d006e1b78e56801f003c00d85510a860e7c1cd86cf00020e746ac400f85320f2400d8001073a003c1cd801d019e1c3a1e4c3c90037105c410801b0852152c14c8f628a971cf42c5442988523e346264429852a1cd200dc5510a8610a42f1801b0ea510a600085510a86179c33b8e828037105c4108001073a0e7c1cd843b1ab210fc28d801b19e236341fe854b0b6a10a22a5c39d0736000421f8d59003633c46c683fd01b216d420b88210936188c7a2401b873a000421f80d9073e10ec28d84171042180400d84291e8a126e20b849a88531efc22587c480370a641ce8001087e0e7c21d851b082e20842a8854b0a86155438b82830035105e000841684db19d429740018002208413686750a2600044108429088713ec29744298002208421484f904da110c3068d7c885310a42c38001104212bc31b839b0f72203c3d388150b9e200a214c0010851161e00084b9104102562288121012910a625b8820812b102c37640018f26000414981b4800317ac04a80010c46346c1b7859a863319bc7b740958f26000440784470129017673e8f7e800309b400082950369000602e840904da17ec1ce839f07360c643608f470c1a000218cc05d0bd60e7c1cd85090f7213bc68d852506320dbc1b487390f961fac35481bb0372029c21584cd09fa33642c3409584da02544014001994e32bc65c873f0abe160c6f68b810e8e0004533405d873e0e6c02e84290c1617da24bc0ef092d17de274826d0bd617dc2c087dc8c171e4c13682990369017602e87b90793171c3c941b58cde1fe202ec26d0c1601741e4880280bb13bc0da84bb09621e9c40a863700b9173e09085ce8eaf0d8477e4753989a1cd641387d50b9a203a367c5e1085109b641387570a9615442fc8543073a0e7c1cd826d01e61bcc2158429018e17822b9c66b0ea509b62f585510a9617e439a877f06de144413688210cd615cc3ba86b90e5e1dec25d84b50d9e34843c2477b8ef6149c72b86cf09521e22136c39d073e144c136843c8eaf152c2a885f9073a0e7c3ab8513087a03cc3c9475d896e200a3abc8210c46126c2a585510bf21cd42f587cb0ea70dbc68c473f873a0e6c6538caf07ae32e239ec44d088e202239ac39d073e146c07d843c8e2f1e2c22587828e1b3dfc6668a5c8e0b0f241ce839b186e31041eb8c4a8dcf13bc1a38f9e843b0e6c10e8c3e8dcb13bc27587b08d9f1e2c22687808d8f21b422588688d830e7c1cd860b1e8d1a6617b8bc48cfb1c5c39d465d9a460e0a321c6a91d51188e276880e8c0313bc27687ae8bfb0de40b6869e8b9f0e8c5d345c7873e0e6c28080c5085516ee0628e768b630e8c61b45af8a0203140e3459d869e16722d1c5011b5516861ec8b408b3b0a8c17e82c68b370b4c3e5459585460bf41b882e48b1b0dd466f421d873a312410e83d718b1162e3fd844b0ff9161e40a81210f4d16061b68d188aef14247d445739b061dfa2b7c37517bd156611f85e08a6b15fc32144e19b92119a24dc8270cd6208202ec12107362e9c1ce8ba907a617ec2da849b07fa2eb435580750b06157c35281990b4a01746b1449b82420e7c1cd8ea9036e0d340538cf90fa9125e1bd8cce888713e470d44178a261a62112c51309cd08761ce821d0ca6312210ec41707b2194c5a386490c9e195c6338c651866089410e8c1f184e3b7401c8d7319aa2e4a20bc39b0ca630fa1e4c39d07360f2461a83db18710f261ea83e118850bee0ef81e10d0d02561ce839b01290b4e1ce839f0a360b4a171c6ab0e42119a169c0f108790b2e1b1838285830b741f0867c856314f42a385e280f3) (q (ReplayFast.packedGroup 6 0x3fe01a8c510b1e08ac5a2809787ba350a034c22b168a00ac2b6800700d22f4c1fc8d471b4a0ef45d88c6308c20644085812a810b065c6a38bb080b30b545b98045013e04046cf8c5b0c0a02145a2805907a6089c6cb8b8501fe28b4618405980c2040402285850ac216a43a487470d7e334c02c8c4707e202641138c311a5a2df44ef408585aa2dcc080809f1b3e316c30280450b0a158406c8ab915762af4028802b07ce0b9c261808518621d243a3874d04b21afc669869503b607bc6db807b047e090c120829f06ca3574192868708c6108421286e10dee025c16f837f188e054c0ad806d03aa0e2c1f6848d13e50b5606c8ab9145e2d1402883e70d2e0b52517c06102060fec01f82271862365c5c28dbf145b318c5e98da71761277e5d8819d17a526ae1f18c50935310e45c549479c4e2f4a44fcb93113d22961ed8c50913f193c63143bf8afe180c1f08ded0e9233dc2af83bf172a00b460e889d84422d1244dc7511761115e22b8d048a8f074c0e884cd0a8d0b5e00580070311058e08582d70326058a444c66f116121b66b28cf51c1121a631c81d8904f0d1c69248218a4e348c77e460b8606182a382c65b0e0911ce28084728a0b0d0c28241b789e606da2c6c34f0b19206e0288e328b270bd42c945518cd61542378c00b0de10bf61b882fc839714440e545d986da17620dec34d03791ff676b8e88847b06c411e460b86ee182a37cc35f0df115ee79c857a8e030d5c38042378bee08da127c24f1ec9174618185d08c3b305c7a542af862a0aba0d9c9dd0da206cc0d883cf036a008c1da8d3285570aac30e465d82763a0226dc4a1004a2772170c2e104e10e3632e852284d70c9c729401f84d6007c0f487f518c107a6149878e803f0e34193867b003e0c4c0f181e909b51fd63fe87f484d7154c2a6826a816300c40588d30902f13d47c145b1889216c237ec6fd1b1520561a38e8e90230d8c3378f78901f11bc1d048098c96191416447ed85fe1fb2403c515083d1dae078876a8fff142c69447f1868e3b9476f47e18782054c24347c78a1219923dec2310bda131a357c6af18211e8e3e888230b9a202a1dfc3e11701051e27c8d7c803f1e3c149800c802b079400a801f03d2061477b8188801b1e3c3ff84af003e12e400681470fe21f843d187b5023e2e9440883bf0f8e19543de47ff8972003400f84af029a168c1dfc80b0fc212e43d18545001a0efc4088123174e12dc1d187fe900719d46a447fd8cda208a3fdc63305bd1f1e3d187b50fc23c3c3538ccb0fea1f1c7bf84a7102d1d8e28781590ec51fe63438e388e170d2c38542459536091455947f18f461f8417c87f48fdf0c9c17242df853e0b7a3f6c2091a191fae03480710de51f767d388508fab1f5459a8bef032e2e823eac7d5165606545da47d5832606445a747cb8a2e0f2c6bc47c59c7607323dfc2a306020b1a3dec5150e051ee60ac8de88f6303c46fc47af8bd610fa3d3c37b0ef51e7e1d183ea8f030d4c27d8b490f020e223c9c51b0f17333c76b859e8f13141c38b46f18032004c37847859a46148a3c1cec700162e123c0cf9d0ea2399a3bfc66f05a51d76337875c8ef714546898001083d1d8e1b0819b833607323aec3631c9d178e0ac8ee284a7134c129408d8566178a041c08d0106008a129c5df0bc2094c67e425184a233aa3a9c55f00a21d8c1d54751813e0104000473f999e151e19381c481ff018407f8dbe8423151c18182a30a9214f4108473d806a16a46f887490246251a39ac5c10b2e104238bc4eb0a451c3e288870e88e70ebc065842a822b06b4200851309f212dc25384b9004a11cc2738d131af237e408a83791de91c3e1b78ccb198e38fc33280d90bd639a2386c4510a0e121a382c33d065e000c161862a8e0713e429746b18a161ac4290400180022f92045c0010115091e00082468e0300047b046f180023d2211bc001046d1b960008e868dbb000474546cf80023a4231cc0011dfd18de0008ee08c4b00046f1460b80021892272c00109c917de0008e6c8ba7000475840f9800203e22e8c0010de1167e0008e628b3700042e94211800208422c5c0010c71155e0008e1c887b00042e84135800204d205ac0010169104600085568047000401143bb87c61042173c58500a2158401582e71b6e0eec03d82f516ee08021ddc56117310b9e2c285611ba90196129806485ab014436e85c6856b00fc03383f107a234f44ee83ba80ff04440cf84951dea01c46b48379173a01fc137c3031a1901fe23d819f0e0100962c5802515821934001833d065e0b1419b864705ce2a7c54e8aa3157a0ad416a89ac804b08642c5826f087a2b04305859f0c9a17dc2cd802500fd166e001833d065e0b0c0d38a81113a28dc0c88a6a80ff000c03f8ae3158a2c1c5848a730c6e38b203fc59b000635dc3a487470d7e34d403f8a39147a34b4518426f9582162c001832f067a086413784db8c9a0b12137cac10b16182c13784db0c9a167c0018aab153a2a9c15a8ac889b7167c19b833d009211ec1de853d09b6342c00981110426191c17444db8006063c5558a9d0ea228da21ecac10b16182c2cf8aab07b62ab2137c26f1582162c2cf8f6c84df162c1048ac10b3e09bc27184db08791b0601f83b88b3f0cf40398493066e167c7c782e919f6129c13d827f0cf5) (ReplayFast.packedGroup 6 0x1ed43e880af101500361ab800c803f1e3c08281030072079455a8ceb16e2007c61186cb171100e614b878e8057331c665851100560732006c00d0cf500de1d084e6806b1454136402d9996331c784802b98ea198a014c0550136038200ac02b18ae00a461e801507c2314200ac029187a00ac62b8035168a00b462880150d261a5467b874d075200dc16e8e450812316c5b9867f18cd005601c8c31005600a401a805307fa314461e8b45005a315c2af807900962e2c5e9801500a230940f2804d042a317c60e857f077e180c20985a916e61d243a886bf1a5a2ec200ac02b00a600a401a83fd168a00e46188c3d18ae012c5e98495005a314403c8b8b00f638cc0c7819716e6005444d4039805200d461e8b45005a013c2dc802b005200e461e869d18ad013602689a880a700a461e802b18ae157c029805903aa16aa02cc059188e014c0148c3d006a2d14016802b18ae1d243a68cf70d2a0ea4204805b16e631442e2807918b62e2c21c8c5f0afe180c0148c3d0056315c2af804f008601941d58c1d00821cf45d8405b8056315c0148c3d0e9233dc16e8c5080b300a461e8035168a00ac78f8c5680a700d45a2802b18ae00a461e805900a63c7c623405998a200a461e8035168a00b40158c570d261a5467b874d07520b742e285ad08122dcc62d85fb01a1014e6288c31005230f401a8b45005a00ac62b855f00f2012c5c58bd30872317c2bf860305822dcc01a8b450056315c0148c3d092a3e3c039854d184a1d443a981971761013e0288160807300ac0ea8c56806b090401a8221183900d60158c5700721d2401a4039805230f401c802b18ae33dc35f83a903b6102411f804f00a6179462d40538056315c0148c3d007233dc029404f8056315c0148c3d007233dc0278c5b00a71714628404f8bf600ac62b8585005230f42af860f18be314472085b516e61db45c54035805210c461e403183421e0a015c0ff005608a4618402b8256086c6128051005230f4015882b176200c43498cf70d7e354411f8c51005230f45ca840904363094028802d0b9e0eec5b98c5b008215ac0328c5f171e2e2a018c029187a00ac016814f17a63444623821b184a261444f402b805226ac61e40298056315c01480fe805700c401483fb168900a6014802b1a8e315a015c02b006a3092015c04f0056087c60e402b98a2016c029869119a637bc12c86950e9a1a4c35f804f0b0a00c41e980750056076c1028059047e17ec303860518ce316c1c78427020e0a6a02dc0530d2a1d3401883d300521a8c631855d0401014e01883d300a6171c60e4053809e00c41e980290af20af440d8b7300a60eb45f1818f00f9014e014847b158d013e2c2803107a600a461882e7183a014c0278b73049a132463182ed0e8e34d41e98d4f07da311a029c58500620f4c01486910d2a334c3a683c705da2f4c63181110d461324660805a809f01441e98e32806b00d4623803107a6085460e802b1c4500d61f680318052012421b8c63006a00c45a2804f183a00ac5c986bf0e92014c63b8c5b00ee16b43028c5080a711ec014404f83fa00a2018c219005210dc63180350aba309423d8b9b183a00c479982e717a62d140ce804e806300a423d8b9b183a309401a843718c600c45a283df0056311c5c9807f0d7a2f4c66983c680633094014847b006a06940278bd3078e1b2435f8030809f01241de85450222018c0278022806300a40d28049006a10dc6318031042e0262018c221020a30745b98031172500d6014803503fa307201acc31006a0582027c0490d0617a406b40359862089c0278029009211ec63b803518b5013e1138077168900d65a280510b0a00ac014843718c615746288605092100a60278097188e00d4618802918ae2ec41e983fb168a014c042404f809e00a462b85610aba30743998c62809f025c6238035186200a462b8bb10406307469686c50d2a013c6318d97168a0f7c02f404f806a30c40148c571762080c60e8d2d0d7e1d2404b8c47009e22941764203812e311c01a8c310052315c5d88bd71139025e0278035186200a462b8bb115762af41f68097183a08545cd8c2508f211d42378c630aba369c5e98f8f0b2e10d462f85431716015c62882030c061d3a04bc3ed009e00d4618802918ae2ec42b08d2d0d7e1d2404b8b451b2e318c2d3822317a6369c120c2191849088e7c7859718a2180c62f4097806a30c40148c57012e309411182e6812f00d46188bb10052315c69686c50d2a2e744a3404f806a30c40148c571762160c2c2857f188e309462f83ed042a2e74039821904d230745e98481168a33ec696804f0322042c16786a0806b00a462b81d502c22ec410f8c1d0482089c5a28051006a01145b9865118c6159c36286951c6500d610f8c1d0052315c1208227168a15845d8803518c61d6c2b34035976200d42ba8479077a0fb404b8c508483088c1138b44844700a403b8c56842f019c62883db188d07562c28161842e3092042cd5300bd01de1f38c5080d32774039402981fe2ec40348c51171600a402682290446086c6188c1d184a021415980770d26058435f8bd303de34442988097812e311a07fc22b168901a607f8069025503fe07f812b8446307207fcbb101fe086c61240ff81fe311c1f787670872120462f8589045230c46c0849517a5))) (q (ReplayFast.packedGroup 6 0xb9c0a9825b0f8209443f3425b8cde05643e4850705ea050c2768153065e0744406825b0f210cbe0ad83790fd10b9e0a987bb0fca09461bc86c282870d0c17c808b87320e5c1c683210e1101ae1a9815902a601ac1c484ff05ce1f02035c15302b201ac1a9814300821f040e2837500b101ae0a9815902b601ac70587c880d7054c035808b1e2e1f02035c153002601b40358251029a16543f3425187260e5423d8c34801b099c006832f0f6e19a440982d5182e09443f1432f801a090616e866f0fed003613382dd0f6e090419788130f9200343fb432f84ce204c16e8507072a0e6424387b70e561a3c1b182d305eb305c3f14241872a0e6428384870e561aec12081cd06d61fdc3ed82810f210bb60328db284a314341b4863302b6094417a829f18e1096e074825a801b0d4c1ba800c83ab0d4c1ba81d485bb079440f426783ca207c133846109020b72133c4eb0a1a1184240853907260e6429b8533072a0e5c17682670e3a119c232812303260644384866b0c421d643a4832f06fe0f4c2d283ed07f60fe45ad437f83ca12f21b2c0671eee34f2197c1e5097a14dc29983d30b4a0e4c1ca832f190e195c64e432f87ea0fcc5a942dd83ca0e4c1ca8aa905ba2a92192c6770b190b9e1ba80591c190b8e337838285bb0fb425e42d58f6e33443f441e585ba19e40f284e91af9079616e86791afa079427d82d505ba129c173850d0a220b8c3e142e785ba0b9c253839307320e5c377872108ce0c940a98f9d065e1ecc3d484b902b21e52197c2e707320e4c1cb86ef0e42119430f846702320b740908129065e087c31984b90f3216743cd432f894e12e43d0432585ce129c16f87b3097204843d042ed87320e5c28686ec843f0e641ca821e85cf12bc40942e39ca21e1a16fc50d04cd0b760f287f685ab06a40d5877d0f5a39443d4426787320e5413342c19e62139a12dc0e300ca168a0f2c4b90f22079412d42b582be39cc68e848683cb0ad40f2804d10190ad625382b4857b0c9c5a4421f843e2f7215ac7a5103209043e441e5895e0792138c3b9076e001c7bb41e583ca09c441242b396f2119a138c271056619d425b83930f92102428a8c530a5e30fc2118bdb18ba10545ba4271856619a425c84af0f92095c13842b38972129c3d282411031079633681e50a220d840d58399072e0acc3db84f5068e1bb437a838485670acc20481e50cda12dc30e87e3094e206425c85050f490ace1c984b71002112461b42418a1e090212dc4af04e1079612d87b70f92079415984bf096e200422482b50fa631b43c842b583ae1f6c2e6860883cb1f2412d87b709f614543898719198e1b5c0f287d30b9a0d1415a873f01e21e4215ac7d3014e32040eb87da83cb13ec1ac8cbf01720e2406481e50fb619b476184a710310ace25b880108920e4c1cb8419083617340538cbf0fa5096e25b825b0892200212dc7c90cda0d1c25b839505661e441ad837906f61fa43ed85ed070a1bd407884c718822e1c7b8825b18410ace3e48e530f2109c63db88130f4a0e4c1cc84f302420b8c76f426d8232048c73587e284d3172c30a418185460602133c21f0e4a121a12bc5150885094e347875684a30e641ca8633091509360d58399072e132c35d81cc848f1aa476f42419efe1ad434682408127024c08342458e1e1bd2121c12108cd09061cc839502b2121a11fc20906120ddc1338270846f11ac260846c84530a8c17f81f318e6008a111c36304620d143fc421f872e0e64375421b8e5e1c5a10bc06d0ecd085600b847d0149084628a80f9083d08161a283808003146c2008501010a081419b832f083e00041c44205835a161c27342039bbe14ba100c6330eb907f62898dcc801b00343c941ed801a21a20d9c00d036507a600687508107003404141e7801a1cd20f2c00d0f4d078e006877a83b7003410841d5801a1e2a08ac00d022906d60068780802f003400b41a5801a06d2000c00d0001022e006808a833b00341234161801a1c020a7c00d046d04d600686e48257003436e40ff801a1b3a07cc00d0c710386006863681a3003431240b5801a182a058c00d09c9026e00685f6812f00342e94085801a03e203fc00d0ba101f6006859e80f700342cd4079801a162a03bc00d0aad01d6006843c80cb003409a405f801a02d202dc00d0821008e006802280b3133420f405386862042028c4f71af9013e1ab8e4a809708c4778400d8f1e0a5c006878f05261fd201cc0af1d2a3882006c00d0096051c3c780390aa615140f281e3051209f42f08c27183e314c62e881d104618142268c5904562d1c02785c702021a4c0f68b74809f15142a985e118ba314c0f28c270a9a2e3402785f918c1013e2ff825d0fad013606285010a3603c439f404b801a00e43c785530a8a177c62e82890f45007e0628eb4801b003432986551b8d003601c85530a8a00342ef800d0f1e041408180390aa615140f18409003e2a6c5318a550456026c55785610ab202c200fc00d03d21e3c08281030072154c2a685450096007c1298cfd1bbe17843988250809735e4289867a803f15342a282b507e20092006c78f020a040c2a68545001a376c21684d309aa0ad4379400d8f1e041408181e703c6003419686d11c6a095c52c8a55048a1f32006c78f051207a43c7810500721e8c00f800d16e2) (q (ReplayFast.packedGroup 6 0x17d41d8807b09520ee2109c0f11a3e229c28485250e821a3c4088173068e228403b888482ff26544338f2d01e2347c2b08e530f622e1c1ad817f0426346c12e8c208ac33cb42b043b7876e01ea2b0c54b1411157627684eb117115660908814837f08c40df44ff9e7e3854790435d85a6261a17ac2f713dd04ee1a3835c811713fc28c808b017a1cfa03bc51902760bd405e80b3056a01dc0e942f58a3204ec0a082f500ee0ad40fc41bf869a06a414f86ae82830d5c0a081be8aaf128c79041f9999e0ccc0fc873e842733ec10985f5087d079e6b381e683773abc0dd448f981e123c61445538bd63aaa2a6c54b10ad151e2f68d18886313b421845458bda16022a1c44d0a9514ee43e8d8b109114e62e0859116fd14de28e8f95142914ce3358a248a6314f434244f789da22f2272cc7719f9138e14382468307083c0c18dbc89c3138c769802489b313b44cd4247883a091a269c34b12150ec62fa809b00f60ec41db44cb8cde19ac50444318896152a123c8670862128c2568f6b1cbe1ce44168877048e20fa1dbc3b70aea15ea264cac1157e2772263c4ef1215130e27784eb1209125628485da892327c44808f0f135d122e6658cc71c7e3ab46c14485807e370223ec47d090a0f5c2d0448598860f9459e447d986a30e41ef8b3a88f720a443b44798a163c9a23ac2f91ce90b8e1b187370e823c1c34782e28863128c43383630a1211d42548cc110ee21cc43784310e821a3c256846c88eb12a466084a308b621dc439886f0746111c61b446f9f2621820c0c303030111b641682d310b10bbe15182ee88d717742ea805a88c71c5c43a445d86c61dfa22dc3591bfa15ea163c64d0caa0b1a15dc0030575115629e862a83f3134405241738686188a0b4c17302d1053e153807b0c7617d420b407b80f6053c2d981f888870d0c21ec2f9071910e627584ed129510c62238d2082d305a4011442d8cd62562213c66b10f9109633588c6883b19bc43344159a2e1542208c013000e05321fccd6f18fd0fd61078cee87330e643a343f380260f421f7c4ed0746148433e841c859b0b3400243cb9e0a03e21e3c30316dd02860508cf287530d2c0dd4397872e0ea205dc51b038214040008df901761cfa064c13701923e8a1dfc0cf07050eee1cd8a20875b19b451443ab8bd618b435640298b9a1be2006c00d0051001600680048753003429d4399801a1d0a1cbc00d0d110e560068680846b08d407c439386c20d7c498438f9a1206121c5c46f1a090e0e7178c7719fd0dfe08f8121138d0cbe5ed868319b50c861ab804081633b64058431d89de2482182c2f71cfd028666386630c5a332c784815305d6083c5f382a9014108463358a28817300747be82fc808313ec5a483890082027e1bc8211013e344a02cced519ba357c09c84cf0172034402c8331022e0382173c00b08bd0b761b18cc518f902ee05d80d085b70dbc0d58ccb198e0b6c37442d585460bfc22d42ab8e6e3992135c4f506de205c7308f5e84cf0ccc5f3425b82a60072126c6791835087e00b8e8c827f07c409f400d85ba142410f800d09de0e641cb81a90e110906314859c843f0b74335882504820a643c841e98cb216cc155805a83cb146c0788db483ab18fc00e41c3880234aa0cec3cb08023b420bcc501035a100428b87cb08e6139c07380ed08ba008a0a1c3750a32070c2b740cb81f20742050c0bb0196008a045c51908aa13fc0d681d3199e1cfc03b83370141000607a8000801b003440c87b701160d4c16e850902861f240d58179101a14041c4811904b6128c409417986de09ac3d282dd0a1213b40bc824d0cd2055c16a414387260e5428c8375033a07542b7841f0232204c0f4825b19e62a940f28aa8811709ac16e85090f6e1fdc3d2866f04ce2034276821f0286022c3e487e305e20bdc0c087e884cf19bc2848267102609b60d684da84cf1404136826684d70034256881884cf0e4c1cc84eb09c21c5a0cec51907260e542b783751f46027c20f819d008a125461a41e587da1a0a0e1c1e9083d05e61cc83970356142c384413b88ba05e40998e0480d703cc74c400d8f6e1e44006806b0276070c6dc8329064e02f4059826b03ca207c3e4850704ce1fa4185817182e20b7e04881a682e3059c0b8801684d735b415a80d103a101ae006806b05be07941358f21103d09ae0f2839307320e541358119026e04b43e4881f10260b9c23387e90e3a1c8c319848485eb0ad42a3426b8f9209ac05e80b305e909ae13581be85eb03443d842df801a01ac0d5850f05ba0c7417a881306420b7c7d1815302be1fa41828105034d0bd603582dd063a0bd2190c11904b50c7627584ed10090bd616e82f50e6e397c3fb42f58a1e06ac1cc83970dd901ae00681e50a021e4472c8c83018a07142d18329064e01ac40f42b581d20ad2173ce1704a20ad6071802280d7141c08c839307320e5440987f709d6119c337871d00d61c8c3168633090e1fa40a9830b05d1025e1ba809684cf0e641ca82b484b70e4c1cc839709d60aca006c00d0f490856128837909fe0744667817709b2005c10a82ec84a303a4708421f87320e5c0d5870880d7141c1cc8395090a087c34683210ee50036006815900d61ea40ad87ab06f231a2045c399072e148c0458737063a1bb2035c2dd001a099c0ac815b00d6) (ReplayFast.packedGroup 6 0xa3c22b844b10f9115e147827509da153443e4395872a1a6a1c3cc1714010d9672888d283f713b401382930a1207ec50285230e6e331c6098f1b13b507ee2768a050307251409dc36f0f71022e1b587b8804f022c45e8365011613640138363092a138c1c384a31e4214241c682f710b5009e22b84170a3a19ec24a84e30bca009c09d805b09b2317430682f9061230ca0bdc44d0a4d016e31f8377035a0d5c18181db05460a9c1e381830476016c0bd80b51df207ec01182c504720aea27fc361060904ee09d808b107213fc337808b027613fc01382cb03ae211227fc4170276022c431413b82760d9633784d885970d1c277850b06c2148c1c683651bd104ee09d808b122d04ee26c84ef082e115c013808b0276147433d836309de1c2c31f82770bca3174123860c8277397c3a0868f02760b2a26cc08b082e27ea26bc361068a0c1220bc08b082e21ca269c66b14390c7e35480c284971734125408b804e075c045424b868a1b4c18f824a8837224c71088848117022c24a841d0116125420d84268117135c269849509da1364363836f0115136624a84d309c617943ee8c4c8413082411744d389a6135e24a884889a713b42858523092a138c01387410d1e0a0c1b788671e3a0e1224ec3771a99125613e802688f319bc335894288b719bc4a2445784fe009a229c3451191113e335892488370a0c01344199c1e359220bc281004d101633589a487631734492439f86a63212125ce21015e092a013c02707620e7c21343ff803a052a1f8c7390d5220fc710885087d70a3413443b786da20ca013c027076e21ca1f4c71719ea0e6a013c3b71336009c27583eb076e28742a887750e5e149c22683e8804f0db40138e5107d60edc1f8854712990fc61f583b7143a17b42b943eb8532009a1f4ca170942282a1dbc39f076e111c254886e876f0edc1cf8856876f0ec41cf84ed0a9621f21d8c295004d0e96174832907210e7e1498026873b3e4c4c543978b9a224a087c5cd125902ae2e6896e804f02ac33780ab004e155c1b18e5f1a321d04347899b0bda3a4c50e810f12f10e1e1a2897886cb064c1ce435d8df61cbc72f42dd8cda0b7215fc66d0df9087e005821e804f102401341e78a9e079a15dc2bf05750c6632d8456806b13e401a41e986d207a2169c66f073d05462658150859b0d0c269426989c621e212ec3f106c9091e1bb87ec83b70ddc0ed423786c21f120f4c15b0ff5055e277807b868e35ea013c0ab0cde009c05584a900f6055c223886f088e13b472f87410d1e3a4c148892919ce35ea03dc4a9004e111c05581e9046e21bc1b18447094601ea109c5eb1a3101ee28484ed00f6339c2768d2480f703c4284807b048e1bd437d8cc70e5e199438b85eb0426377c5f4424785a626fa11bc447116d084e4dd870b121907a6254802702af112c2238a1482ab0e1c3a0413b85ee279209ac347122d037617b813a8187142c69b40ab93f6009c254844713e9022e5798d1901b2154a013c0270cde2654013866f004e022c4588f2d0a1227ec4a2836b0d6214840ab87370e721cec66587150e3e1c440e780d90946132c28b81530cd2276c500863f095227d41d180dd0c3e02ac2f985f5018626e40918467089e0c240f440dd82a6119411b844f032212741e083ea818718fc1538303013616cc32c40ab8c7e38f426b841707fe10140f484190cae09a2013c08b0902009c0aa84d901562264499850b06c214943a0868f05a6261c4cd84a309b2125431683190bd60d8428585250e6e332c0e68f2902a634a43a0868f0e761c4406c898b133e0a8c181869f0666030c4ae834514ba06542548dd104ba2662061c62d0bd6036412380c31d92374463d83cf026902ae26c80ab1266142c1b085250e6e1ce43a08ccb0d521a3c0e680dd11d502ae055888682c713bc27688e281570d8428588950f2e220427684950a4a3ca439b87390e82332c354868f039a32f47af82cb021601540b1802f01560b320aac995004f155c013808b0a12152c29287370e82331c3478e930426055212ec3c10f3d084e08782970425055629d814f8512260a087c291048d03761a38cbd03262972013c02709463d72013c509004e120429287370e721cec66587150e220db468d8e4d0bd617c4316825d035611e47848d2901b2054c0aa84a91ba20f0471e83ff0dd627ec4fa86190c6a1d7c38d84530e960e8c1f485350831014e1d383a5072d009e045802709ee0d7c447850b1e52149406c87370e82332c34781cd1d26054c44983190a9617ac46380530dce3aac45088850946116c0a7402781161424455879d111613b41b68d1b1c9a06ac29284790bd617bc2f887370e721cec06c80dd01b63aac66587150e2210fc71e88a9039a0f041ff86eb021e186425188ad0746106420d83eb07d2009c2ad839684bb2514045c08b083a022c0bfc2970995022e0bf808b09c6084e79e8f1d1021022e0bf80f11a3e022c26c83631316226417b85090a4a1d0434782cb06ba01dc475408b842605fc078825d00ee062c0458f211021097679f8f371021084e0bf8213094613fc078807b063220442f58343068e377c5f488f68427084c27f817f06be03c468f854b13de142417b85250e821a3c3bf82cb13a601dc492421389fe084c0bf407b81e20a9c03d843f1d560f341db407b854e))))) (q (q (q (ReplayFast.packedGroup 6 0x103470f8f5110ee0dfc22887370a36100419c440d8a1220fc1cac4ef104d0ce62838cc70e4619942bb85eb0c5a10ec3f0869e84cf0df4430841d010a0bdc0d78509026a21e413485191e3a3aec73a86fb0bd61cbc200871709c2341c43b405d86c20172095c2930256281a105cce9063211aa095c9d1052e04ac17989ed1e3609f44d18a2b0686255c28882dc82570a2413381d704ce04ac02683430416268c69c86f50db2331c37b898104ce0a5c51589230352012c1db8ec301b23ba215acc7b081a041a133c957052e099c13e89a284cf0afc515420b852e05420bcc50102f104ae14982970671045e038818480fb01f43938f0081d30d1c16e40df80ae0e5406f40d181a2133c266841f03a60cc407482b50256045a043c08701a100ae6658267005638fc10580d9034a37ec011407d8a1a01f2215c3290fdd04c6154813108b1056e28681e90c66056c23b43af876e1dc2065c379019505e60bc85ae83db03cc11f417d81e2146c6da81e71af103de0778d1f0a360764200844102fa05dc6bc81a51bd603dc67e83af03d90ed61da842a897f1bd474944298216049c00641798a2e03140d6840102f210a2071c0e3012204bc0d3433985120ce2206c0ed00450ce633d81511e29017e72987b1066605940b580d100be31ea133c33904cd07860808dde825f04bc09e802283bf077c0f086e885431bcc3f58dea800b0a8400242d18cea12dc253852f046b1ec407887eb1bbe37ac3794203914e18cc4614039872e20b411a8291046a09fc01c40af86ae39ac0998017038900e64628235040614544588893113222f41af82310cea12dc25782570a5e22dc25388c1110a13a41d188c3035200e47108c95015e143422886a705e222843768f57081a30da101c8c5046a19d44588893113222f44478361068a08c40d585131a9222147108c950d4e0bc466586e91e1238fc16880d9114e17642f58202837b03643d740af89ea02bc0de8c94892b0bcc14f8222846b08d41cbc293105908d611a88c7118a20b445e8c6d0bca0e5c25b88b708923132236c06f045d08d61cf8235118e22f44588885118a0d8c1a3882d0da6224c236888f181a386444c840f118511b628882dd04e62262207c50d05b90e7e463866d116108d64168235118e22c444288c5068e303444c82dd0a1a129c4614235917a20b411a888e86d3223c135c8c30682229a11ac8a7118e22c44428511068e09ac16e80af113209dc449414182820ad20f9c1f311e2048c48841f3823e04844e041358a120da431984130982393a042c085026a134c284802703e608d42608a1908da3c8479f80651e7908d60f98085026a134c0138a1906fe1cdc6638a1d0aa2075c4cd41f3810a04d42698509004e07cc2608f2f143a28640ac801b1d4e1ad42f585ed0d1a266c24383c1087e03cc79e41f3810a04d4269840e826b009c04281f314323c8426084bf026a08d44a7856113f619bc1cf89c51c3e11b64f284139826056c24a439f8cde009c0428a190b2627940328872846b009c0428a1902b2006c1b78ccb0cc21bd431989e51c3e271422e846c83e707cc337855a83e708d409a8085004e0e7c1ab8a1906fe1d7439c87410c661c7c34789e51c3e285c0f9856a881f009c2098a18873f0214207837f0e821a3c22e89c4846b04d4042802714320dfc39b8cc7182608d414a89d4846b0e7c4fd41359e7e156c337855b010a009c48b8a19026a0dfc3a0868f1d761ce43548c191dbe159c4f289c5046a15ae7498978846b08d43148a168acf0b2c4a74561810a0a64439455b810a11b614a89fa882704ec4a7440f804e021450c42b38826103c15940958d4e0254355408588da02142abc51d02a2154e14984268a9b0d3c60d421581e21ec46ef843f1cf639ac03880fe80fb056c3198ce280cb094410a80e300fa0bb40328329017a005c07c845888ef1b8c671446d852a0214234c29708390aee1498878812b1c840d48094846b0d540d7837906060a8c63c8f0b058a3a7474d82bb00f208d222bc15b12790dfe283852285ff056c0ac884284530dfc47a8123123107ee045894483e70a8c17f81f1058611a4635408583e607ec276822908ae397c236854d09b213b472f87410d1e3a4c2768e5f0e6e1c8c1b18d190bd61d74316813b10820c0c70f8477109e054c0bb870d07820a8c28d80848a9b13b472f87410d1e3a4c2768e5f0e821a3c1b1882f068e0e12236c1fb09da115c72f87410d1e0d8c114846d1dfa13b43ae863312dd11b60fd84ed1cbe1d0434783631dfa08a422b84ed02763c6c4964457845207ec01384ed06ba1116749897e845307ec276802704520a2443c875d0c662182114c1fb051607cc2768289045206b443e807f08961532114c4ed045108d611a84768453397c39c82a30d520d5441f8303197a07c476641f383f613b472f87410d1e0d8c23681fb09da009c0f98e5f0e821a3c22e875d0c6604ec49c8f1b135907ce4e783630a1213b4221408583e608a4042844487e32134710883683f707ec43381fb08ae0fc226cc737198e304c43044958c6602fa0fac1f500f1115e013887909da14242918737198e304c1a98457089621f433b8c1b10c1115e276802710f204ec424845710fa152c0eb885688af142427685230e6e331c609839f10c10fc60fd84570a1213b41f8852288af) (q (ReplayFast.packedGroup 6 0xa6e1b5850b072909860b8887901aa010c4aa836b140a09842dd8a2104b713ac2a241718436010c06a825b1412256414d84a30636142c37d872f02e10c6e1af8385068e249214dc31b0535096e06a8043064a096c10d43b3998e154212dc3b30a16096c25183bb04d20c6c285851d0cf6314c2268ce105b90eee1af83b30a16096c1f4802507763cec79b8f9f089a28321f4c02508c211ac1ddc17905350ece256835f05360c6c251839d01d10a6e271829a873b223c2ac88d4870f13ac4a943339d2624b2192c0d509463d4c2a2431b82f212a4012431992ea22c450083e9121505e61ab817884c3142c1ca892084b70dac3e5819d01b217ac0e786b719961b6c37a831a843f13bc275891a81d3234428480e88403145c6d4402992fe00a450c41718e2e289206ac987005700ac02180d502e20a3c100421385460aba100c171042613bc499828d04d21014100421382e224cc202821f042609a472e88ea843f23ac3b4899e842713ac100c36f068237a472781530c5a00744c5417f823208020b8c295126605fc4d2840509de0c54109844d02e1084e2858525185621c439b862d19963c1c784825b131505fe475850b127604e43b48fa31336267c4ae89a5014e1734109817189762662029c61f00a6119209fc13902e2357a06ac85701aa26540bf802b008624cc09f899f1cba23ac277850b0fb2148c0e4c4ef06c2142c39b873919961aa429481cf043e32f206ac02b096a26543378043039224cc475899f038a26541b087d90a16035437a86f719961aa440a8529039e087e2148f5e8427111c1f741c9932a19bc42b802b008624cc4ca8361010e04e418a81c91bd1080618681cd0393054c16f41c589de13ac472402b930e00ac0e284050532215a0e2c899008600ac49981c90a160c3c47581c509de396a0e4c0851906215a0e2cccb0ffe262c1b88496805700ac0bfc66f132900ae44c804302fe24cc2858085182e021c29181c503920c0c39b83611bee0d5c42b85af026600aa0e4c08707390716043836f0276264404bc0971a3105fe4998995059623aa06ac9950eae2572068c573012f3bec579408789d6267a03bc34500b313ac6bd404380b2010c03b8e51132901de42b80438086394403b40438086216203bc04300b226e2000c51b06a61bfc0008eee80bf1ce43c44043808601dc14b84ad062a03440d7851d096a03c428d8e530f62017c0498331064e0cdc0b280871c8e035420384410a9e117c2814077808601dc04b4143889a21ba071c4bb13e9025e02c886680ef0dd46cd80970c9a38c2021c05901c6010c7288143111201dc0a1c085009e242a021c05901c6010c43340b189d60e1a021c34f061e02c4442814302fe0dd41a7851b1dde107c76b80f501fe3e8c02184df1d7102c61ba8085016220fa0bfc3750161050e20b85011c1a050c0e240e381c60724334858d02fd072607180590392021472888b08393038c1b681c883f3084c0f2416d835e146c10a81e481c701640718867064a109a0b5c0851059038e07184ef06da151c43e40e380b2038a0b1c9dd042a1382071c32510cd02a62f581e480b302a44c3805901c602a40b1816d0cde080447b80e181e2146c72987b1064e05940b58017043e07e40704201868e142416e89c31e6a0a244b2416d852e0162043ce5306661ec472a8c7b010d058e02c809301c702a40b180e30152016402688f681c702a40718163810a2282071c66f04c20162054c0a900b205b410d8319134203440b180e30402262a18cc0851131086e256802682db0164054816d009e23aa0b6c16d00b108562fa84010632026c03a83b31dd905b60788eeb0bd619bc086c3630219038e70b830102da0944071420b8ce2231a0fbc347070a1bdc35483950a0e25fc1dd88c2827b15444f78c13123d02a633780a900b204f4105405f86aa394c02f83311f0904f61aa8e5300be0cc409e81f71c49082e0548059042a082c027808500ed082e1af8885010a14240d780f10a3636d46bc85eb0b2e1f1c10587750436247210ac0a900b214241a382dd04c2021414888c68127343c078851b0f6205940b5809280ef221403b8c171182230c78d87b1114e080c0a98458815319bc02c80a9042a034666e8d5f017a02cc068421580b202a410a8f370a120b7414b8982842b03c428d8d0f0f6205940b580931e7e037e1ae8e92812735e40d28db5012637aa054c05901520d5c60b8e4b01be17ac03b8f1b0429037e790835f1a3102a602c80a909a603c428d80df1b69134e042888481bf237c2f5835f01be3a4a054cf3701e202a41308085112509861af81c981e23bac2f5810d89de346206fc6f5198e1f1a054c4ef06be07241188f351d26205437a86f70db21aa47af802f0152043406f85eb1dd6021445e40df84c2098c0ee80de821b06a408686e8899f18cc22ccc130e4e392216cc4b51e75099e704887880b3215c42c826705b20c5402c837d083a3dac134835f1c9e18b431985fd10c10b6642c837d083a099c16c893b095a21e479e8f1d06be116223bcc1310b90b664288267062a08c41af8f1d070a1bdc37a86d9198e20fc0d48f350a1219942bb868710e617ac3168eeb0bfa036416c886088d73cdc79d8d2488b3141c692440d8a120b7419cc3451125099e416826706fa10741b1808506f22164181818110f2) (ReplayFast.packedGroup 6 0x83c0fa826e81cb08f47c989db03aa27a202dc0b90ede04cc60b80df1bee0ab400e805b01ca029401180eb040108f628584eb1ea625f426b89e883ef0c3c6658e73092e229a05ec0bd0172320c41640bd817202f4641887c817b02e40fb80bd1906037c11e8e1f0962050c293873719961ffc430423d9ea204ea0fbc0b91906037c156801d0946016c072cf5108dd037e05c80b101ca305c1c3894501be24b2072c0b9190602c442440b9855a007407286690172132a072c1f701ca231a0fbc20b0162039411e888f116222141b086e703ee113425888b6847b039411e4211889a22da072c25b0482082c1b78211051a242c0728920851b13bc165813b1409096e10582410162255446a89450a0e094e1b1839484830904285820b055a00741b782531216237c79b83050eae23fc37a821d86ee0a8c10e42538482142c10582cb09460c62120c20b0162251428e83630cf60e742648952847b02c4447807906de0342108c97f11be13bc3dc420b855a09ec00e41fb8d521ce438b895283ab0d8428584eb0e2e1ee43a0825312d903967bf8ccd0ead02de04280271185029611c80e5080602dc05241cd880239e20d2c4db10f10676151849d00060b120bccf0d0e7105a611d80b482c7193c164413d869a13bc0dc40b9869e34ba058c2ad03ae0076058801d01720a5421240b981620a5405c40fd8a8214f432040b981aa02c400e882d017201e42a288c68173320c4638431117901e62778884803b02c400e82950aa501d627e840101da039c0d283b50045007601480b1069e141c24080d50086021418780b906d6056472b808b0d6a13043468661090e18b41e0813d06e20a8c03a801d05fa09042ce8ef900de3cec3828185190601e407e823d087d04f61b5808b1cae1ae43ba84eb09de058c14a8481182e04f20b1c34113d102e6058804301aa0d3c0b18c850172387c14d807a81730e1c03d407985460c3c74d8371069e06b47408e9d00f202e20b1c0430052031e09a893c8163031c33780c7016200a406a816302d20d044538e1f02ae22120b4c35f118220b4144817882c702c4069c043111d031e45880b18086035401480c708d202c41af80d31cae0b2c66586f51d26058c60b83e9052220fa0b1c28b02d1034e0b18c1705360dfc3a0868f0516034a0b1c0b1010a0e1c1bf87390e821aa434780d31982254c76f88d481a70ccc058c945011602c426340c78052035402180d3018e066c458816306be141c1ca888482c7066c60b88c704b62302063c4cb010a06740b181cd01160b2c7bf8f3b1996249439b8527089a20fc2008f69018e34aa0e6c50706be0e5446a419d82c6131c0fd416399820212069c02901aa010c06988b1081a231a069c1630996034a0bfc9f5089a2822069c0d309de0a6c26388df06d63d3c7bf40d38116034a0b1c16302fe305c265816882ff05fc0cdc20b116105fe0b1836b116205e460b88c082f3141c27583391a4905a61b58e5719961cdc37a808b0f123d4c749897c82c711e40698c17070d034e1bf87410d1e3c8c4a240b39d8627fa03ac11906d6141c240808b02b213040cd866105e218b434f8f7d1a1900a601480b300ea0a6443c40b380520fac03a80b308121794514897f08963aca059c04301aa00a403a89550166084450c8a2912fe21e405e830d12420d3427785ed0aa23a9c3b881530d520f2416f40b381aa00a403a8211016502f66418878816705e40598a2909de1512059c8791906248204dc7390d521cdc665834d02fe06e2040c2a50272357c05980bd002e05a404081a680eb12b4014835d00ea0a6406a84a3013614cc0138c8301360dac79d84250a16113c0b185eb0ae6067435986a901a506760e68d2902a607544f740d38736034a0b1cc83089e142c74c819d01b214dc0e786b319961aa439b839b0a421134069c28d1305026e25180271906026c06c8e991e7617ac2c0409b86d6142c0e78af30d7213bc27587751b16246a03ac02901aa010c20b80d50086034c25180270cd2138c285830f013620b403a887681370a9c28b8e991af20c9404d407590a20a9c200851706d603640e786b30d6e1aa436d839b107e14046ba85eb1b9a35841e680751bb5034e01384e30a16145c06981631ea20eea20bc42709463d442858523080b1cdc663853a87df25642a1894886bb00a406a8043052a0d74216807a86bb128c1c340d381a6184c55f407b8a8a2562014c02900f60a5c43c431b8cde35ea10dcf35124105e604288ba80f7086c014831b02f228143378a0510f201ec2dd8921059612d4461407b8a160d741f7807b12410fbe1ae80cd0f0a11121e7c0a703850d762758a2082f300a42348178864b16cc2498e84803f140400f80c509c905e6014831b06ba05e419283ce87d3224c16588de879f3cdc2518f3b1af505e601480d506360dac25184ad02f2145c28085e902c20f3c6bc80d91ea22bca1aec31b06ba131c28b850b0777148c245873686bb03541b584a31ea612b428b850115e617a40b080d91b510c6e021845b00862554251802900862514192831b06650c96148826886370e1c1ae429b89de23520bcc179003e196c27085d701350986692839508a505c627784eb11a100a62658171145205c406a804304c225540148a0505362482014c879140a0c6c72e8d5f014e00a218dc0851185))) (q (ReplayFast.packedGroup 6 0x384c0d4809b01822154427886506da3a4c11884950dee1a1c42e829d06f205d206fc1d7008603940d4809b0182215443c80df109d039604d80c11075026e072850901363c3c35487390e2d039677380e5023a384c485411d89d6030428485230e6e331c43c8c1311fd039628d8cd90a12075c0218363018213ac1a1838d05e620d2060cf1b023a075c0728e511a1e06a402180930182279c4bd899d092a27f2060c1a9018204fc4b589891e6a278a09fcc13198605ca08ec1d70086039478d88fb023a343c48c411d98261ddc3478173027d039627581d70086039478786a90e72024c08e84eb1cbd039672881d709d6024c6878f1b01ca241c47388db0436244a060c1d71e36263c4eb80c11d9d04fe7288904823b394403d811d027e075c7298d0f1e360d6c4fc8973132206fc4ec413f808605bc4da411d8352141c228809b02523c6c3d88153099e27544b48c110d4e1aac35486ed0e421ce4205851e81cb026c28380f11ca61ec41ad8153027e1bd439b851f099e236408e844b052e0d244f7890901ca23a209fccc70e461f1c38685eb078210fa08ec34911c6240c47c80e585e634e206fcee710ba0ebc23b40c192e20edc4eb40898182022408340ad92b2112c4a7409b83ae010a03dc07b01360ab406f804300b63cbc49d829a80f701ec15680df015a026c01485070086148c3a0868f1d26251203dc09b055a037c021802b01ca0a6403d40e581360ab406f8043109102b604d82ad01be010c496409b80b6026c74f80ac81b70d044ed40ad81b602b4156805b0136037c01485070902148c3a0868f1d26219c08e813e81b70ab402d809b0272037c015836b062a37a40a982df10a102b6156805b013604e406f802b06d60c540148295033602b41b58de902be15144f740ad82720d5c11084de8137016c16c80e5055a037c0158029013605a416785070a461d043478e931216141c29187390d5208c475781bb015a00161b58de902ba2bcc06d80051f0d05a615680df005600a4072809b06d6141c6f4852302be1d043478e9313b5026e06f809b06e20a8c156805b062a00a428381690a45026e15680df0052141c291802b06d637a40af80e500b6218404d88fe81cb03940ce89751e6e35ea0cec2a3055a016c18a80df00520d3c157819d0f1225f20cec371054605a65f3873681cb0ab406f802b00520dac0ce40058c5e001206fc05b096a075c02d80e501be05a41c384ad0a12148c0e4c737198e24f4609895483373d0c0d3413f8336281206fc05b01ca04fc06f816919ba13a407f897f12de016c66e84e906c2057c6f4419d9bd2057c4b7416982720d5c0d682a306ee05a43df413f84fa04fa0cdc50b0a461cdc6658e7313b504fe06f887904f604fc3c48864827f1cdc6658e7305aa276a08ec301027d03fe1a28d7a81cb075c072892d01ca3cec46f885112fa0a044ba87cf04b2072472f40e581ca3cec0eb884905022514075c50906c60982002c50b0a461ce439b81ab1bd22bcc17d86e900aa0012072cf3b0a16148c3a0868f01ca20fc14087571215039679d850b0a461ce43548737199609647c58f75015a039443b878d023a02f2072c50b0a461d04347828101ca1d5c50040e58a16148c39c86a91eea04741408f8b015a0d3439b8ccb04b235ec3f980bc81bf12b402d40c7895a21e205ecf09001a38fa05bc4eb0f1211446e5407f87e2218a02dc05b055a007413b807f0162016c156801d04ea222203fc05b055a007428e8287016e01fc55f82790cf502de058805b09c6037a058c05b051602c410584ca8163016c145805b055a0074143851d0cf63a8428e805b050e19ec05880bd016e12040ac818717a902f605880c7016f016c13482ad003a09dc02dc0bd00b602dc04282ad003a0a0c44440bd816e02f40728e1f01620214447830305460ab400e837717ce1a9c20d88bc81cb02dc042802701bf02c41b440bd816e02142ae82ad003a02dc01380b10a1202142918737198e223c1b78de90cc6054c31683c704d502de02d82ad003a0a0c05b888900b602dc05882ad003a0a0c06f8c1700f202f206fc0b700b602e4156801d01620a0c05ec5090a461cdc447821d111e224c45888a7068a0b8c72f40b989d6230205bc05b055a007414180b7050a107205bc0df017202dc156801d01ca305c05e82d5047902f6156801d00b602e406f80e50ede0d847c9875d1be637a431680d902a63c1407f80bd050a2182072c2cb1e6e180416a88fe81bf02e405b80e5182e3d4c7c980de81cb02dc26380b906de02dc156801d1f26393c6f4862d02a60f1c4ed40df8ede04cc6fb836f055a00746f48af31c9e054c06c862d1e0a008c4ed80bd86ee083c17740b9816202f460b83870a1202c405b82ad003a148c3a0868f128a24b43ae83450c5a3aec05c40bd816e02c44a288d50536142405882ad003a148c3a0868f0eba037431680b9848e24f205bc05b055a0a0c00e405b8162016c05c8085033602dc28384f7118e223c44988b1117a0d141b0844b1a4d02e602d8085118e016c042842500b602c405b80b50a0e0ab400e8373010a22f40fb82aa816b0214447405b80b6132c02d80b90cd20d5c1568d2f0039016e05c805b009e20b202dc05b017202f43b78133182e037c6fb8357035a0394156801d06ee0a8c181823b016a067416282390046) (q (ReplayFast.packedGroup 6 0xc1c1b8834904620f0421f80d91de5014e0718005105900ae0148cc1001a12d4416402790f2136c01340298056038c1b78029015a0014029805502d502b61b7850b01c620fc147839510cd0276071843c805700a4015836f019a014c02ac87906de3d44071809680a7038c0028f510f7220b2015c0e310ae05ac002828f10ee038c0028359004e21e41a0836f1ea2142c0d5878908a21ce43848af31bd23e1c68c871f013a16fc02a815d0c6218bc015813910e61e3443080530f7d00ae7a880e310ce35ec1a18858805321240af8143005600a402d80e300f60d0442f82a302ce02b443a416781c610143c4415f828600ac01480e300f6057c1a0843102ce39bc7b580a082cf038c03d805b06aa084c42d415f81c600a4015850b18fa1dd4397878910ed055e0718554829b06b40d2414390ae21640a6814310f2055c050887c82af038c7b5826d1ea1050e0a680e310fa14ec2f687710eea3a9c354872f02b21e244168877000a19747b5883f0a960ea41e78142829b215c43e843110e504fe071813d81562282098c0e30a4e12c40a1405f8d52017a089c1130299009e071802709c60012096c86d107d04a60718c830105038e2ab829501c61072093c0110075047635483a880c7018c0c2410b86523e2207fc15908ad03ae0f58b9b1e220922072ca0913a60be41a1805c81c70a5c14984ca81b70384021834305f2141c06d808281c3020c0268e51010602ac458807906c607e206fc5070a461d04347886d0276117446740db815239d2069c0a7038622da063c0ab110902ee02680838526020a058c0ab1161020e055800d116202ac006805b114202ac0068083027e02c205bc34305b902d6055888e816302ac006888f1ca202d40eb80ab001a034c00680270f623c6c0a980b0816b02ac05a40b1914e22c406388c2805b0dbc6658cc7005a073c6c18073037902b61aa82ae81570a2400240a18cd61512042c50d0825020e27b803880ef063c058401d855a0072014c2ad005100ae156802a801b063c0424005896a00344be80ab000a00344284005801a260c00680770a16020c0028281190625e422584eb0a3e10544ae4083801a01dc05d88df0696020a03bc0e1001b01dc006887680ef12ec03b408389d604a403f4077800a0a54256800d0106001418b84eb00f621e442c80770f121cdc663800501362124437853b0746215c26c887306e60282055c2950009020e006809b01060d2441f84eb025201fc4244083801a01ec42c407f8a1605e4291402f93de02ac4f2400d85260016256800d005e0014276800d013601ec4a289b9140a1e2439b8ccb1ce6276c18580770746038a03bc7890e721c7c228807b016e119c15b82b9091d00be25a8a00800b003400289fa801b12ec006802f00ee25dc22384ed00f6062c7cf4077801a00144bc402f813624b4006c4ad001a03ac0028f3d01fd003625a800d000a3c8407f400d852e001404d84390a1200340568524801b1cdc0e48cc712b20d8c2bb85510f8e18b449985eb03d90016006800510cd0036006800510a100360068005096a0d147a88d7a801b03ac002c0051c960cac2d1812d0382031472c8c7b056a020c00f4005800a0364017800d00ee026c4a2807f06461a9a03bc00501b200bc03b800d01e6047425a850b00f6042c06f400d805e219c03b802f000a047400684a500ea039406d8a04801b036403d8e3f0d661aa400689b8823b026c017894482171a9c4ca8ccb1d2d01de485802f823a01dc085850b000a03641b081cf19961acc3548737005e01ec4258f0f109e1294133411d8216142c00280d906c2073c66584be8217026c424802f80ee13bc00280d91be60a5c01740e582ce04c2017c077068e001404d80f3005e24ac493835f070a0ecc37a402f81e613bc04d807b06c63bf437a8cc7021600bc25983ef01ca2692085c9370aa2035203bc00500ee142c06c8361039e332c37a8e9311bd001600288670216055c04d80051091042e002883e81d7026c42440bd86de077c05e40e98dee3a4a072c3631dfa1bd41d9893281c3026c4964005896a0012017c363102a04a44a880e9125d001604d807b000a3d3401780e501c2142c29187390d52037a070c93501c21aa439c84ad1c122502072c02f1215037e06f89711e1e258206fce21027a27dc09489b0817701ec4b3407781362352002c09b005e130c28485230e6e1ce43548005121600367878a00800b331c66584c300f624d44d988ef12c21f7c6c18e3f1e1204f47c5834d0bd6042c093800d1d3208c44da82db000900be017807701d63cec09f4077813602ec2858361072a01ec479807711ad02ee03d88cb0a1202ec072402f81be026c03d811d02be130c28485230e6e1ce466586a901c206ac1b7816906963c3c7c883a903be27fc017811b0a8a02f20b4c909089a12ec248415f81d6142c1b08395027e13ac10f844d0976243209fc3431af503ae04d817101d5047603d80df023a26dc22684bb135d047604d811d09de0d1c6bd80ea823b01ec47988d700ee232a06fc29701bd039613f80d481c3233c787893e81bf147433d8c52818f0a7c17987648183219c09f886081770d7c1ca409b896a026c06088768137030404d80c71dce02ec43984bb1eb102ee28484eb09b2147a04dc0bb01350306070809b81ca075c021834b01be) (ReplayFast.packedGroup 6 0x3400080e30a12117473a86fb0bd61cbc38b805f12a61464751405f81c600a4284805508ba1bec39787170dea331c02c800d000221e4293805f01c611da02fc875108e1134435840103b203ec23983ca80b3038c014800d035a016426d80e300aa00a41a1850b09fe14144f58029001a017c06280e300aa0be41a18a5d0dea331c28584890c5a39d42f5836100b2000479280d91e0a08dc0a983f505d9017e02c80e300520154282814d00190166071805500520be41a18a5d0dea331c28584890c5a39d42f583610df61cbc38b8f2501b213fc000823f13d10156021800104fe0154000805910ce0084502405980aa00a400681ad01c6027402a894500520034071836f14123d4c0688a0480ab00a4071859313b6015402c806510cd016602a89450052055c258817e80ab01544338029090200340c780010a3a029407780cb011212f202aca010052038c2758182808709ec000402981c600a405580e1111e038c0148297015600041b7804300aa09dc25888b7118e224c226882080ab038c05680288087038c01480830a0202ac02d8129017222c45f4818b063500a6416802781c600141398000803b038c00280ab04d1000600e80291ca20154013800d0a12000402181af01c620c44368d6510f21aa426d87390e2e2152014c055004e0034000801d008606bc071805909b6017c071899111ce0d8c014405f8086038c436883101b6238202cc05500020714013800d0a12007402180e300b207942f582cd08ea265202cc0e310a620c41b1870a80ab007402a800110ad013639c87410d521a3c6b2845d12150006013800d0a12007402180e3009a00047288f6b083220fa026c059004e00341b68509003a010c071804d00be07940b685eb0f8e1dc43ba87770d521cbc3478d650e2e1174482405f809a009c006836d0a12007402181af01c6017c071812c809b009c006836d0a12007402181af01c60134034805f90f2136c02f4069804e003400e8059019a0134280851b06da142402181af01c6164c02f82151b9e36d41e0806d010e1304262886710c2214417c845d04460de437a829d0e4612c42438025086a12640348ebe810f0074013800d00860134071837f0e821a3c22e886680bf038c4338f5108850166013800d0a12007402181af01c601640008e51010e21e426d805f1aca1a9c3548cc70e721544231405f9ed6017a043cf6b01c621b402fc0a110790166013800d06da142400e8043035e038c02c84ef10da359438586a70d52331c39c85510e2e280c26d89fe80b3016400e8027001a0db4284804301c6017c0f2817d0bd61f1c3ba87770e5e1a3c38b845d121224140e6817b1201017e41b80b71079016600e8027001a0134284804310ce02dc43e402b80b22212013c02b004e007407180e11059016678788c0804f007402184b501c602ac0028269107e21dc071802680570074071851b00aa00ac1ba8eef083e3b5c07a882d02ca008c06480048057007402a80e3005609a404d882c80ab038c05d402b803a010c07180e101823b9c416402989de1c2a013c05f1e1d007601489330052038c01380ab003a24e402c8055005600a40718027010601d407188d510da255202cc02701c602ac00e8029127200a401382970a1201641a182dd12b10166094894480ab00ac01480e3004e02ac00e805511aa24e428480e303f6359202ac02b0052038c01380ab003a24e4094836d0a120e1c02c8944805700a401380e3016900a601580d501c6015401480270056015404388eb01c6009c041807500aa00ac09480c50386268406a80e3052e14140ab8993089a2632043c08706de142c47580d5025201644ca40558056038c01380ab113100ae0138055052e02c4045802b09de038c055801d016630644e789d30942152c22689be8167038c18f408b805613bc07180ab1186231c25082110a9500ae27780e301560074041808b00561aa446388a10a96113406983a8816313bc07180ab003a02c406186a9183202844e940b189de038c46088a11bca030a02ac027052e038c02a8027010602cc05880c7924201d626d81b1067e01d40d940b181c602c40ac8ea70bda2492059cf3b01422492058c0e3018d0156013829700a9027626d8a0480ab009c02a80b101c602ac00e813f013a020c28080c5035a142c6ed84db0386172c059834305ba28a2059c9cd137a113430440b181c606b404180b109b604a450240b1816202760718129015600740ac8ea70bda039202cc34301390156013829701c604a428580ab003a0164059813f00aa050c4e980e3015600742a887750e5e1c5c4e5414381c60dac285808306860be473a8efb1e4901560a189c700aa27320a1c50b01c60d0c17c82dd02aa1c5c50f413f81c6142c05588c7016e04fa059c12914123d4c05040b181c602b609480b080b3038c05580ad00b204ec282815909d63a9c2f689c880b3038c05580590686228202cc50b01c60b7402c88be815b038c056813b1e3213ac35c8775016502b645788ad00ab13ac05040538b7a0e62013c027109100a62778052804f009c014801d01c63dac416883f10b2014e18f8d64805312d4014402b8a16038c69b402790ae06b401480e3004e00ac071807b06d6142c0d588590682014c78c808b0a0a056435a84c11afe3a9c346886710a2218431685eb090e)))) (q (q (ReplayFast.packedGroup 6 0x67c0d181a105862da46808cab07ca0f6465d8d11196901f6013807d0bda3c6c3d88153010a027445184a7095e22d44598f010c66143422880be813b028404e866d004e01f478d835f19ce02941c086f513c21ef44bb40a5813a3c6c05240a1813a3c6c05080a585ee2782050c02718da243c04e866d004e01f41af87f1004e12bc506409d9ca227d2042c4b9004d01f672884b9181a01f404284af112e263c4ce809d1e36262204ec66d06c60bdc60987770d1e037410288e518da256a042c07d181a127c4cf407d80fa129c60689a080fb001425c8c0d113211443368085181a3c6c4c54041930600a44bf850d00823cdc16e895d00fa24b4606885080fb143416e895d0cda0d0416a896e808325fc3368041005236bc4498c1712fa1144042896f06420b544964041805201040a2804c808336bc4bf889312ba3b0c0208775125a1ae478c404186ae01044bf897d12ba25bc2f6807c813719e42c6409785f2048c3b14095852609ec42b408b8802144c3bc81e70881022627c83f91c5d021e0088deb0ef1020e29e847e80ff13e463f407b821e253a03cc8dd0762245203bca7503222a2a03aca69146a064453f406d836a3944010406b985e2d0c0cb8bae80d30de407c86c2800300040954039800200e2032c0011e25017e0008a1a80a30004491403d800227b200fc0011445005e0008a268013000446240058002281c00284a7140900160008a07000a251428a8481003e12e425788b11402114411a8f1b0a5e276c3348084800b001445880010012276c3198367140e178c01e4009802e27ec00288b10036000400288b1140e1acc38f84af003e27d4500800908a20e8c27882431215005e00082cf140e005c504801f13ea01441e083c3078a144c0028285052237346bc88b1132a0dbc4ba85eb01b2056411881cb0d6e1ae436d877504ca360c6db86730e5a1b32028c001140e143c25c88b102b2017c68e801a802f000450384b9000222c400b8051121619a40ac8a0700363a9c25786b30bda280435489951d5209dc75740518002281c00f89f5095e002200bc0011162007c4fa8a0700a2051c6a48a0113f6242c00b844907461a0c61b405f8002281c2438451007b12bc50040178242005c5d5401f800212dc5034017824213cc228850f0356025415981b6801300045008a0718da25d400483d3003e27ec1dc83a3002e200c504401f87a6002400f40178bf611242e685e519450026433800100be25140328a050a1e001c0058009140e13ec00b816105da336c5a489b9140200f409b8329064e041c458800f01b205640ad81cb13b61ad43468ce30c5a0ba432a8d4880cb00042538a0680bf000450384b713ea12bc500805f0cd219d408a8a0913f60cbc2d8405f80023524503405b80ce0f4202cc001134501560008a2a809b13ec7354043800212e4095402b8002255a014c0011301009e0008a128043000443d401d8002281a006c0011ad5001600084b9140d000600081d701c6001403d800104f2038c002805b01562124071800500b602ac0068f670039003600080e3000a01ec119827506aa147433d8abf15821272002c005052e0082002c021004e3944013800d01c600840418005137202a40864027800a24e400289d3004e038c00684ef06de00840688082804f038c00684ef004e04ec00289ce804f0014071813d0043001442c400d800a003447b40058002001401480210502142407184ef0a461ce43548d650156009a010c04d0052038c002800d000200ac0218055026a016401088d480b300341b24055801a3944466402b800a00a407180830156003402a8059026a017c01580751e7500ae071800501561424015405f801a248202ac00d11fd013601480e3000a020c006804d00be015479d88ff026a031a02ac04d00be038c0068f930276015447e405f809a038c0558059801a2212026c50b0356000412c80e309de0d2c03f8523024a046c39b8739009a0472014c0e3000a142401484ef0a46038c0008259035213bc1a587370e721aa41d48f91024a046c0268d6501560384447404d999602f2021c0e301560034070887e8053010c02f802901c60134002402980b2003418e8029120d016602c80e3000a020c02f84fd0002003403280f7001a038c14d80de80cb038c28284c70275016607180050156003403c805880bf142407180050156003479d802b805200ac291405586de038c04b8082809b01d404140279162229c17982d2800b001402684ef01c6142429187390d5235944164005800a038c284802700aa094c277850901c6148c39c86a91aca22c2013c4b5004d0166014888280ab00347b58029106d0136006883e805700340268882804f003479d80e30a12148c39c86a900aa3594013802a80ab003479d8029001a000413d890a80530d8c1a1850901c63492002c0e3000209d4002400d801a09f4000400d801a00a403b8858801b0004014800d00be0154000828500b2212202fcea500ab000413e805f0052015422e86fb0e5e04c443e405f80aa0d0c01482f9001a0004071805f0a1239d42f5806b01c60154284802905f20d0c73a85eb00be0df403b800d031e000428e867b00ca0dec07781d11c96168c619811106561044170818880cb038c014850900aa117437d872f0e2e01644a9405f80b201541a1802905f2) (q (ReplayFast.packedGroup 6 0x24e414489590a1a022c0008363031619b417c83810dea352466386550ca63b0c33289330bd603cc73485e50149029e02188d480f70a4c00280ab00860a24000895911aa24b40278ced068a19b4286807b014e199c13e893281570074045828905263abc0218001095e254c75486a90dee256405e892c812f03145fb402989f200a471780ad0705022e0008097028e025c055800109f20a240458cff1c0238bc25384b7002e1d54056c083000e0f440fe408b812e02ac0008101015a09f404540ad8002144c04b81011af2041427c8c7f07da129c25786550ca618f2055c4010002144c0a386130c2238bc0808440815302a406080c916ad02a65af80cf1941025e00084b90071024e5a18c3b018a311202fc5630ad2328a021c0010a2a0b44021800100be12e4463405f9e36010c02f8a1d0126025c00e836305ea325204bc043029d017e000851500bd024e00085150126017e3818669006a017a049c043012e0a5c49280010a2a13ec12b8093095e12e42538653065e02a40138103020a1cfa054c0711ca603c46d08564812f12dc000405981962cfa021c001096e0a242fd80011ca60cdc02c85e5008600e419383311e3603c43d8801d0a2a129c11a852f0cd2194c32a8097087e029403882f705f236841c482c712be269c12588ec812f000428a84a7046a14bc32985fb1ca60cdc02c84af0f62010c04b83b903ae06bc2a783a109ce10cc04040938002380c4038101057901e603c88df0b9a245a015c02b167d02160f9818f1e7211ec14480a9010a0a5c75980928153063c23d809d052e024a042c08511bd02562ca8dc305f902060408095187203046214095819a031c61a4091992232240618c8c8103310461b80c3189500665b180c5195d002e00c800b077d017e02c84b70049016628981af03ae03c46fc84011b6a02e404581090a9e203a02acb5501822d7201ecca5195a03145b0402b9896006c61b40298daa376a006c5130019007e1d68a04802f12bc25b8c768013003c008838e800309f400b805f003a0df400480d100020a2400f80af01a5007e00e8059003e03440158e930dea331c6c580ba803b0a4c0024009801202dc05540098526034400f801d06d602a402a80050012036c10240098002034400b8293003e02a4002805505e2017c01e82f7001202440148d5f19ba04e404084bb0202078415081a680a3165c7bd40298496014200fc2890051005e14980ad0056005c00ec27d00b1005e14480290002007449d8051003e13cc00280d11d261bdc354834d0372046437a8ccb06be025400b8e711ce6054c01e8001003a0c0416f4095800a034414480290002007449d80510802007c2798e930dee1aa47af80a70e521bd436c835f04620d3423084ab0a2e03ac06c401d8002002400e804f000a00241448029003e03440288edf0d5203a200ec2890052007c06880950532320c02a8051003a13cc090802b1eea035435340d98622024408380d901da039c131825f025e17ac0ff81a708763444117401f803e0a5c02a801d052609f406880010512305c02c800500560d8c79b838501b71bd406accc71b15034e002805900523cd402840d1852e0032057c37904a202bc266841f199e05dc080814080370f9400d40cf87c6006a066c3e10035032e1ef801a81930f7400d40c787b6006a062c3d90035030e1eb801a81830f5400d40bf87ce006a05ec66d1d2502ce002886680db01b42538065030d01ee03d89588097012c00d409d8892006a04bc00700161dac0c240898ae234fa006c00d02a1021608f812112c501f673d82d7019d012e0598de716960f74643402787fa11f400dc089004e283400d8097121e021445b839b050e25da013c4af004d006e03e804b137e009c3538ccb013a006c04d8948813b027415d404b8d4e332c04e804b00fa006c508407d810a22da025c085116e252414a8027013a01f450a86791cce036435386df0db207a44f08c1b06a2075c4bb804b133101f643c807d141d025e0138d490cf2022604b89f4810f02246ed80871cd1025e437827d012e02f41a380bf0a220b744cc40bf812e01f44a440bd804e12e405f80bd012e01f401380390182223205fc027121e02f46368085112102f605e8027121e31b404b866d00fa129c32a80c3129202fc4bb40c3831e27840c382070d3102f60138d49121d025e04b809d894e009a04bc085004e28541b184af017a284450688b7012e395c04e86b3121e338432140bd929202f401340c18cda0914749409d937e13ec60b8e6b009e04645058a11013a283205fc36f0a220d1477e82dd0dea332c6638e3f1e12006c3318d8301b2054c1d58996817b19d411a8d7c81770a5c02a40b989f2100411240b7803a00aa05ac87d0cda219a049c9d3023e024a059cc89191a0f645a740b19772064c5f940ad803a02ae02a80a9852e008200ece51003a0d8c336828900520d1413e8059015200f43de86f5040a0bdc00480438976010a054c27d00b20004728801d051200a41a28181081e005a052cc93014a326c3028c98814b324c0528603192d02962ff8c92814313445d1409d9efe1ad434686a50d661c7c0ac850f08a2338c2788467090e066431883a3074e350a049c9d30246246a032c3530499010e03e85fb0972394472982890f62024c198832702a219ec03285e50086) (ReplayFast.packedGroup 6 0x10c06b82170ece00a403c814880530a4c07187d5005200ba00cc29300123c5c05480d5072e21e407f804301aa007403982950526005c00480a9072e035c1b8806500320bac1728f9b02960cf415487d50c3602e4017401d8526005c0048f17015203541cb804301ae00b40138649007a21e400e803101fe01941ff403180622fcc04b8b348063010406480cf17e1007602587d5003a00c40cb8040803b065400e402d817a0a4c00b80091e2e02a406a83970086035c5cd802d0c92351c05280e30faa21e423d803101fe0dc41d24031973e0324592402d8086035c5cd80bd0526005c00480a901aa0e5c08b8049086e0ef432c802d00ca03f2016c14b1a960d3c75b4029800e3d5414980ef01c201fc00882750a71007624181931651005e02180a9017a035406b82870456005c00e8127005200c4383805b0cb2152422a40298086035c083803f01dd0076059801c802f02f403c80d510f20ab40048f17008602a413d8ec1044200cc115828704320a5400b839701ae049c01688091bae013c69f805b16d600a42be82b1005e017c0f780ff0d7a2fbc6018beb1706334c02b8d56809f002405483970086035c6eb8d3f00ba02440c980b1009e03340608bf8802f02f400480168063052c23d805c802f086407c4009817a02a406a804301ae002400b80c506ea02ec1c88001015e0ca401886c11b2601b61158080802f003c1498b84801302a403680bd0086035406b80a1052a026c000814b020a02bc05d80c5030e306c1a8800901b6005c217409b817a0354054809b0a9a061a00ec0e306a6104400e40f98856306a058c05d0162064c07c41178106045c3ea8191032e03245f6411b966e031c59a41178106046c3ea8193166e031c59940c381660094078803701b9020e04180c3177e03245e0408580723d5c04280a6822703940824037808a10841de8e370a8200da082c039005e03de0898b3e802f005c21181168187020c08280bf177902ae5ce8d8904e2063407083a1015e009421a405580aa32dc5b280c91961017605580c2803703dc02e801b017e2fca020c0411661047e15180731b263b6a035c02b017e01aa065c0c901962fea08ecb41018e2cf2081c11f020604740648b66823f32e465780cb16c50476063810282372d3c5a680c716a1045e00780c50175024608b80908233120c5ac4117822e03040668c8e822f322c0638c86822b02bc05d41139756065c615410f8ca601ea086c07f0802034c057838b091a042604e80b9008a0ef42a0853d07e6117a083c3fb0d8102ae05580c7019a2eda055cbbf01822eea041c0ab165501560418b5d017e32b201ec03d00aa033c0648c9e820b032c0638b2a820732cc05f8b5e82030c2416b40fb985630b40668c288187030c5e040f997e2031c5fa40f7966a2cc40668b3681eb034407a8531090a0354329805b010103d6000802f01ae194c79c802a81872ef40618bb8804338ac2f385c30b910036006802080ff01fc0104017802e0082005c00b004101b6036802081e7042401040b98172008204dc09b0041019603280208143028401040f1865e008204fc09f004103be1c1802081db095c01040eb83fa0082074c779004100d601a802081cf078c01040e5828e0082071cc1500410386734802081bf2d2401040dd99b6008206dccff00410366295802081af12bc01040d5894e0082069c5130041034633a8020818b145401040bd8cf2008205dc52f004102de2968020816713ec01040af89f20082054c4b90041021e04380a916c203345b240a98036033c65b408799522d5405f8ca48107031c0658b608053008420084f90a2600a404380110daa020c795409d9c5e008204ac4e708e2044a012c021004a19a424d408b98de008203dcd7d004101e66a48020809f2fcc5fb80c317f501364a2866d12b100be0178872808712dc010c001004101060608b32805f027443e400581520012016c1491b7d007601d81c6803301cc04a400d89f23772002c019194d000600084af0526001403d800d0086255400e804d000200740578ced020a013c045807b001a0a4c1448361096e0c4c30e85e5003e01e417b80411dfa1bd466585111e1206545a1802d005d02be057807b001a273a057c08b05f202bc03d800d04fa28a415f89a0815f0004401801d84fa0074021807b001a0e4c14b808b05260a245108f37003e0e1437b86a91d522482056cb3b019a2d02055cb2d018e2ca2053cbab175a02fc5934093814e024c06780cd16a1029e6448b4f0036324203ccb3900f230aa049cb4b017e322a03dc4a7000101e60678c2880d7033c61c405d97f6033c5fa400d852e0032026c80300010036240808b0512000403d805d009a007403c8f7f008213ec66583450dea3d04334800d0a5d01360558001096e12bc144805d014e1794045807b02b21204021804d031e2f3c0078da301ae01aa026c08b031e010c000804d0c3a04cc5e78117012502ae00084b7095e0a2402e80a70bca04143608ced00f2313461d80cd0456315203cc0a700ba01ec240808b0512007403c8f7f00821acc66586a90dea388405e8a1c814f0a4c002800100ba013c03d808b05123dfc79b8ccb0dea3d043348146814b195c0b1405d811601ec14482930166062c7bf805d19960be437a89d3017a259a03dc293015601ec05380b30086))) (q (q (ReplayFast.packedGroup 5 0x8600280431f1e14f46c480d71b86344405b86590c56035403981f1004208ba011c043000a3444006802b0043010c06a800500a202a468880b71f1e14f46c480d71b8619643158ddf0ec2076c08f837900023b0200cc043000a034c06b8d89074202a4116843509ce101c00c8043015203540008df51709006602180a9000a34447c7853d01aa0144038807300720004117801901ee00bc06886150516008200cc111008e008a004c0090032007602180d5000a1d9c1fb80a901ae02cc0a480010b6e041200cc10f00130034021801b0086001406a805b0afa019c6f58707001201cc0218019006200740668c090cbe301a00ecbff0cbe300a00cc043003a00646014031980a0334605401d8086193407a801917f630045f58bff17fa157c30b81dd00a614d200cc0cd179900260068bc6800b0034021806d008600340138653000a00042db80090169005e08d8b328027032c5fc80bf17ed003606b80a901aa010c00c8013003a00340628031002e2e6c0198045007e0b5c0168085083e00d41bd80eb013a35c4117403381ae02a406a8043002600340128017077a0ee401a80ef015e031421087fd06f6359c075401d818a00945cd8049086e1a0c1de8c770a8200745d98d54803b02bc6ee80e7064e3dcc06f814a801b004c0628031002e010c05480d7001a012400e40318086035c32981151a290076006803f008a03141bc841f1dae030c5cd8085045e082410684010876023c04e400d98ee0ee4034809f0019004e00080d70086007401683bd0a8203c4012801901aa02a4018864701b200cc009809901de005c02180d7005a3d5402a8cd70152035400c802501e20ef42a080330de2004c0598421006e025404581170216080a019c02d01661d1422f8d54806301e400e402d808a012406e401d803a16dc00e80d10152010c06b802d007e01240728084805b0074068802c803b02a400080d510f2010c00b80d7173600c4329864701b200740078187170a0ef4104822f0a7e166403780a2803b005400e84831882310c01780bf167a00fc7cc80e8806302a40008043005a00fc0248112805b010c06b80e5077100a61cf8159009900765e48bcd018e2f2a00cc01901521a2c02180d7173603540d78187065a0cec1618a7f14d22a6c0468aa0803306c40d7804301ae2e6c06a80a90032003c03181851eaa11b200cc4dd066a135419d82e90c8e02ea00bc0d501ae010c039825d1736005c3b3822e802f010c06b8b9b01aa097403980071eaa08ba004c04301aa035c1498017003a01cc014862700520a4c00b80090086006400d4029803a0a5405e8293002e002405480d5072e) (ReplayFast.packedGroup 4 0x310402c8c4a8037003400186550cae010c06a80a901ae0094113801d04e2006c084868b00e90076050802b01e600c200dc05101550066345822d00ed00461388a4514860422006c0a90072002e05780058006195403d4003800a000c32980e480070014006804301aa02a406b8019004e01cc001801b0046002a001c22d1b120e8411780030171002e000804301aa003400c802700e6001405780d7045e000c127801d01a6036c200807f001600446c782c0803b06b402180d5001a00640138073045e000c054800501b601fc05c8255003a021c1758202803b035406b86450de2186a00cc01900ce001403080e8803302a40218019000200ea00cc005015e003467e400980ce000401d80da800b003402180d5015200e400280190012008405b801d00461c1c0338deb005203ec0c98ba70326005401980cd18a6197c6274033975a00a60008dbe8047024c0ca80ad167d0086010864700f50086014810f004200040218019001a02a401c8009012606540178b3e8043010c06a800500e600641758021001202a401c80d700660004011403380b6152406981af03a61ec421a82e71f3100a6068807a80470bfc43c401f8052007a010c043004900660218021004a0062010c043000a344406a80511f1e02dc0108e2b00461854018c001005d)) (q (ReplayFast.packedGroup 3 0xc2414580ed077201f404e400980260024138801100320432009ca4503222a32007c00301aa02a40804009802a004c0c88118800b035c02184230009001e00186570086035405480d70036003c0038c7700120076015806b0159002602d80090a61005e00180d501523782003c04301aa000c32a800707a20394298400f8036003400186550cae010c06b801d004e31dc211802d0176031402180030cae009c024808301ae195408180d50152003c009801f061e0c1c07f82288027004c00b401d8036000c32b804301ae0224040401b803a000c32b80430036035c00586c10101007600d80030cae010c0058001005e) (ReplayFast.packedGroup 2 0x8600040018657044e0072000c0030cae010c1138001000a047406480bf1885001606b804301aa002c1384001801a035c02180030caa089c00080e50d05000600186570086029c00380030caa192c32b804301aa02a406b8005000221e40048017001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23034 : (runProg 6 (evenMask 217) (s23034,get4 s23034 0) p23034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h62 h63 h80 h84 h88 h103 h104 h108 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s23034 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4583 u62 62) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z957 u20 20),(R (R Z5736 u62 62) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7374 u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2845⟩,⟨⟨Z172,Z4907,Z172,Z172⟩,⟨(R u88 Z1235 88),(R (R Z6236 u16 16) u80 80),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z2189,Z7537,Z2189,Z2189⟩,Z3319⟩,⟨⟨(R u88 Z382 88),Z5138,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1442,Z6580,Z1442,Z1442⟩,(R u109 Z2364 109),Z3632⟩,⟨⟨Z557,(R (R Z5501 u62 62) u126 126),Z557,Z557⟩,⟨(R Z1628 u24 24),Z7054,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u49 Z2577 49),(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4704 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),(R (R Z5841 u62 62) u126 126),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1957,(R (R (R Z7415 u16 16) u80 80) u104 104),Z1957,Z1957⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R u65 Z227 65),(R (R Z4989 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1278,(R (R Z6306 u16 16) u80 80),Z1278,Z1278⟩,⟨(R u108 Z2270 108),Z7740,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3422⟩,⟨⟨Z472,(R (R Z5181 u62 62) u126 126),Z472,Z472⟩,⟨(R u29 Z1475 29),Z6704,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R (R Z2457 u16 16) u44 44),Z3710⟩,⟨⟨(R u108 Z600 108),(R (R Z5575 u62 62) u126 126),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7180 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2626,Z4099⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4769 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1102,Z5996,Z1102,Z1102⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R Z7453 u16 16) u80 80) u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R Z3051 u127 127)⟩,⟨⟨Z286,(R (R Z5040 u62 62) u126 126),Z286,Z286⟩,⟨Z1353,(R (R Z6348 u16 16) u80 80),Z1353,Z1353⟩,(R u45 Z2298 45),Z3491⟩,⟨⟨Z502,Z5262,Z502,Z502⟩,⟨(R u93 Z1499 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2508 113),Z3764⟩,⟨⟨(R Z719 u80 80),Z5618,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1765,(R Z7266 u104 104),Z1765,Z1765⟩,(R u113 Z2708 113),Z4227⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4847 u8 8) u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1170 u24 24),Z6092,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2136,(R (R Z7485 u16 16) u80 80),Z2136,Z2136⟩,(R u63 (R Z3233 u61 61) 63)⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5104,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1394,Z6496,Z1394,Z1394⟩,(R u109 Z2323 109),Z3575⟩,⟨⟨Z533,Z5432,Z533,Z533⟩,⟨(R u29 Z1556 29),(R Z6861 u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2526 49),Z3854⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5670 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1830,Z7315,Z1830,Z1830⟩,(R Z2782 u126 126),(R (R Z4462 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4608,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z967 84),(R (R Z5748 u62 62) u126 126),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1924,Z7386,Z1924,Z1924⟩,(R Z2864 u24 24)⟩,⟨⟨Z180,Z4924,Z180,Z180⟩,⟨(R u88 (R u84 Z1239 84) 88),Z6260,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨(R Z2212 u44 44),(R Z7689 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3325⟩,⟨⟨Z406,Z5144,Z406,Z406⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6596,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u63 (R u45 Z2385 45) 63),Z3644⟩,⟨⟨Z562,Z5525,Z562,Z562⟩,⟨(R (R Z1632 u16 16) u24 24),(R (R Z7077 u16 16) u80 80),(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,(R u49 Z2588 49),(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4733 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R Z5858 u62 62) u126 126),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R Z1971 u104 104),(R (R Z7434 u16 16) u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u124 Z2988 124)⟩,⟨⟨Z255,Z5002,Z255,Z255⟩,⟨(R u93 Z1292 93),(R (R Z6313 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),Z7757,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3452⟩,⟨⟨Z478,Z5212,Z478,Z478⟩,⟨(R u93 Z1485 93),Z6755,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R (R Z2461 u16 16) u44 44),Z3722⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5592,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1735,(R (R Z7193 u16 16) u80 80),Z1735,Z1735⟩,(R Z2651 u20 20),Z4123⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4782 u8 8) u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1117 u24 24),Z6012,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2042,(R (R Z7460 u16 16) u80 80),Z2042,Z2042⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨Z290,Z5058,Z290,Z290⟩,⟨Z1357,Z6380,Z1357,Z1357⟩,(R u45 Z2306 45),Z3500⟩,⟨⟨Z507,(R (R Z5275 u62 62) u126 126),Z507,Z507⟩,⟨(R u29 Z1505 29),Z6809,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2512 113),Z3794⟩,⟨⟨Z724,Z5634,Z724,Z724⟩,⟨Z1789,(R (R Z7298 u16 16) u80 80),Z1789,Z1789⟩,Z2731,(R (R Z4247 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4859 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1181 88),(R (R Z6174 u16 16) u80 80),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z2159 u44 44),Z7491,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3264⟩,⟨⟨Z331,Z5111,Z331,Z331⟩,⟨Z1409,Z6516,Z1409,Z1409⟩,Z2329,Z3589⟩,⟨⟨Z542,Z5443,Z542,Z542⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6877,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u49 Z2532 49),Z3868⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5691 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1839 u44 44),Z7323,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R Z2786 u126 126),(R (R Z4507 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4666 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,(R (R Z5777 u62 62) u126 126),Z980,Z980⟩,⟨Z1936,(R (R Z7401 u16 16) u80 80),Z1936,Z1936⟩,(R u88 Z2875 88)⟩,⟨⟨(R u84 Z184 84),Z4956,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u88 Z1243 88),Z6276,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u108 Z2220 108),(R Z7706 u104 104),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3351⟩,⟨⟨(R u65 Z434 65),Z5158,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1453 84),(R Z6620 u104 104),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u63 (R u45 Z2398 45) 63),Z3656⟩,⟨⟨Z567,Z5536,Z567,Z567⟩,⟨(R Z1655 u80 80),Z7084,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2602 113),(R (R (R Z4043 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4754 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),Z5964,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1976 u104 104),(R (R Z7442 u16 16) u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u63 Z3016 63)⟩,⟨⟨(R Z270 u8 8),(R (R Z5010 u62 62) u126 126),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1310,(R (R Z6328 u16 16) u80 80),Z1310,Z1310⟩,⟨(R u124 (R u108 Z2282 108) 124),Z7785,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3460⟩,⟨⟨Z489,Z5229,Z489,Z489⟩,⟨(R u93 Z1489 93),Z6769,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2490 49),Z3737⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5599,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1754,(R (R Z7200 u16 16) u80 80),Z1754,Z1754⟩,(R u124 (R u84 Z2663 84) 124),Z4164⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4811 u8 8) u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1136 88),Z6028,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u45 Z2084 45),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨Z296,Z5066,Z296,Z296⟩,⟨Z1363,Z6416,Z1363,Z1363⟩,(R u109 Z2315 109),Z3506⟩,⟨⟨Z511,Z5294,Z511,Z511⟩,⟨(R u93 Z1528 93),Z6833,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2516 113),Z3811⟩,⟨⟨(R Z771 u80 80),(R (R Z5645 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1815,(R (R Z7303 u16 16) u80 80),Z1815,Z1815⟩,Z2763,(R (R Z4362 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4872 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1200,Z6192,Z1200,Z1200⟩,⟨(R u108 Z2166 108),Z7513,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3284⟩,⟨⟨(R u103 Z335 103),Z5118,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1413,Z6536,Z1413,Z1413⟩,(R u45 Z2334 45),Z3595⟩,⟨⟨Z546,Z5457,Z546,Z546⟩,⟨(R u93 Z1580 93),(R (R Z6941 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2554 113),Z3882⟩,⟨⟨(R u84 Z920 84),Z5710,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1848,Z7353,Z1848,Z1848⟩,(R u63 Z2805 63),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4687 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R (R Z5805 u62 62) u126 126),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1945,(R (R Z7407 u16 16) u80 80),Z1945,Z1945⟩,(R u49 Z2907 49)⟩,⟨⟨Z189,(R (R Z4977 u62 62) u126 126),Z189,Z189⟩,⟨(R u88 Z1247 88),Z6292,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2229,Z7719,Z2229,Z2229⟩,Z3375⟩,⟨⟨Z459,Z5172,Z459,Z459⟩,⟨(R u29 Z1468 29),Z6676,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2421 109),Z3679⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5549 u62 62) u126 126),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7091,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2614 113),Z4071⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4759 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),Z5976,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2022 103),(R (R Z7447 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 Z3029 124)⟩,⟨⟨Z281,Z5022,Z281,Z281⟩,⟨Z1327,(R (R Z6341 u16 16) u80 80),Z1327,Z1327⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z7807 u104 104),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,Z3465⟩,⟨⟨Z497,(R (R Z5245 u62 62) u126 126),Z497,Z497⟩,⟨(R u93 Z1493 93),(R (R Z6782 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2502 49),Z3759⟩,⟨⟨(R Z694 u16 16),(R (R Z5606 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1760,(R Z7249 u104 104),Z1760,Z1760⟩,(R u84 Z2673 84),(R (R Z4184 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4836 u8 8) u62 62) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,Z6062,Z1148,Z1148⟩,⟨(R u109 Z2116 109),(R (R Z7478 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3100 124)⟩,⟨⟨Z300,Z5090,Z300,Z300⟩,⟨Z1375,Z6436,Z1375,Z1375⟩,(R u109 Z2319 109),Z3536⟩,⟨⟨Z519,(R (R Z5308 u62 62) u126 126),Z519,Z519⟩,⟨(R u93 Z1534 93),(R Z6848 u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2522,Z3843⟩,⟨⟨Z776,Z5657,Z776,Z776⟩,⟨Z1822,Z7309,Z1822,Z1822⟩,Z2773,(R (R Z4413 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R (R Z4892 u8 8) u62 62) u126 126),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u88 Z1231 88),Z6220,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u108 Z2176 108),Z7528,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u124 Z3309 124)⟩,⟨⟨(R u103 Z344 103),Z5129,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1425,Z6552,Z1425,Z1425⟩,(R u109 Z2357 109),Z3617⟩,⟨⟨Z551,(R (R Z5479 u62 62) u126 126),Z551,Z551⟩,⟨(R u93 Z1591 93),Z6949,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2558 113),Z3890⟩,⟨⟨Z927,Z5719,Z927,Z927⟩,⟨(R u108 Z1858 108),Z7364,(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R Z2835 u127 127),(R (R Z4548 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4584 u62 62) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z959 u20 20),Z5739,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 Z1906 109),(R Z7375 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2846⟩,⟨⟨Z176,Z4910,Z176,Z176⟩,⟨(R u88 Z1236 88),Z6244,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2209,Z7553,Z2209,Z2209⟩,Z3320⟩,⟨⟨(R u88 Z385 88),Z5139,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u124 Z1443 124),Z6584,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R Z2381 u126 126),Z3633⟩,⟨⟨Z558,(R (R Z5504 u62 62) u126 126),Z558,Z558⟩,⟨(R Z1629 u16 16),(R Z7060 u104 104),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u49 Z2578 49),(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4714 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R (R Z5845 u62 62) u126 126),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1967,(R (R Z7418 u16 16) u80 80),Z1967,Z1967⟩,(R Z2970 u60 60)⟩,⟨⟨(R u65 Z233 65),Z4992,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z7743 u104 104),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3427⟩,⟨⟨Z475,(R (R Z5185 u62 62) u126 126),Z475,Z475⟩,⟨(R u29 Z1477 29),Z6712,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2458 u16 16) u44 44),Z3716⟩,⟨⟨(R u108 Z601 108),(R (R Z5579 u62 62) u126 126),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1723,(R (R Z7188 u16 16) u80 80),Z1723,Z1723⟩,Z2628,(R (R Z4114 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4772 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1113,(R Z5998 u104 104),Z1113,Z1113⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z7455 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u124 Z3079 124)⟩,⟨⟨Z287,(R (R Z5045 u62 62) u126 126),Z287,Z287⟩,⟨Z1354,Z6360,Z1354,Z1354⟩,(R u45 Z2299 45),Z3493⟩,⟨⟨Z503,Z5264,Z503,Z503⟩,⟨(R u29 Z1501 29),(R (R Z6788 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2509 113),Z3765⟩,⟨⟨(R Z720 u80 80),Z5621,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1773,(R (R Z7293 u16 16) u80 80),Z1773,Z1773⟩,(R u113 Z2713 113),Z4231⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4850 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1172 u24 24),(R (R Z6110 u16 16) u80 80),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2156,(R (R Z7486 u16 16) u80 80),Z2156,Z2156⟩,(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨Z328,Z5106,Z328,Z328⟩,⟨Z1406,Z6500,Z1406,Z1406⟩,(R u109 Z2325 109),Z3578⟩,⟨⟨Z536,Z5436,Z536,Z536⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6862 u104 104),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u49 Z2529 49),Z3855⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5673,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1831,Z7316,Z1831,Z1831⟩,Z2783,(R (R Z4463 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4614 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z970 84),(R (R Z5759 u62 62) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1925,Z7387,Z1925,Z1925⟩,Z2867⟩,⟨⟨(R u84 Z181 84),Z4926,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R Z6262 u104 104),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2215,Z7691,Z2215,Z2215⟩,Z3326⟩,⟨⟨(R u1 Z408 1),(R (R Z5146 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 Z1449 124),Z6600,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u45 Z2386 45),Z3645⟩,⟨⟨Z563,(R (R Z5530 u62 62) u126 126),Z563,Z563⟩,⟨(R u88 Z1637 88),(R (R Z7080 u16 16) u80 80),(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R u49 Z2589 49),(R Z4036 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4738 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z5864 u62 62) u126 126),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R Z1972 u104 104),(R (R (R Z7436 u16 16) u80 80) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R Z2997 u126 126)⟩,⟨⟨Z256,Z5003,Z256,Z256⟩,⟨(R u93 Z1293 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2277 108),Z7762,(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3454⟩,⟨⟨Z483,Z5218,Z483,Z483⟩,⟨(R u93 Z1486 93),(R Z6756 u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u108 Z2467 108),Z3724⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5594,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1736,(R (R (R Z7194 u16 16) u80 80) u104 104),Z1736,Z1736⟩,(R (R Z2652 u20 20) u60 60),Z4143⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4800 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1119 u24 24),Z6016,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2044,(R (R (R Z7462 u16 16) u80 80) u104 104),Z2044,Z2044⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨Z291,Z5060,Z291,Z291⟩,⟨Z1358,Z6392,Z1358,Z1358⟩,(R (R u45 Z2312 45) u61 61),Z3501⟩,⟨⟨Z508,Z5278,Z508,Z508⟩,⟨(R u29 Z1506 29),Z6829,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2513 113),Z3797⟩,⟨⟨(R Z746 u16 16),(R (R Z5636 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u103 Z1796 103),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2734,(R (R Z4248 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4861 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1183 88),(R (R Z6176 u16 16) u80 80),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z2160 u44 44),Z7492,(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R u63 Z3272 63)⟩,⟨⟨Z332,(R (R Z5113 u62 62) u126 126),Z332,Z332⟩,⟨Z1410,Z6520,Z1410,Z1410⟩,(R u45 Z2330 45),Z3591⟩,⟨⟨Z543,Z5447,Z543,Z543⟩,⟨(R u29 Z1567 29),Z6907,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2549 113),Z3875⟩,⟨⟨Z883,(R (R Z5696 u62 62) u126 126),Z883,Z883⟩,⟨(R Z1840 u44 44),(R Z7324 u104 104),(R Z1840 u44 44),(R Z1840 u44 44)⟩,Z2787,(R (R Z4508 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4667 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,(R (R Z5781 u62 62) u126 126),Z988,Z988⟩,⟨Z1937,(R (R Z7402 u16 16) u80 80),Z1937,Z1937⟩,(R u88 Z2881 88)⟩,⟨⟨Z185,(R (R Z4964 u62 62) u126 126),Z185,Z185⟩,⟨(R u88 (R u84 Z1244 84) 88),Z6280,(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨(R u108 Z2223 108),(R Z7707 u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3352⟩,⟨⟨(R u65 Z441 65),Z5159,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z6624 u104 104),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u109 (R u103 Z2410 103) 109),Z3671⟩,⟨⟨Z568,Z5538,Z568,Z568⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7085,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2604 113),(R (R (R Z4044 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4755 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),Z5968,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2015 103),(R (R Z7443 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u63 Z3018 63)⟩,⟨⟨Z275,Z5014,Z275,Z275⟩,⟨Z1321,(R (R Z6330 u16 16) u80 80),Z1321,Z1321⟩,⟨(R u108 Z2283 108),Z7786,(R u108 Z2283 108),(R u108 Z2283 108)⟩,Z3462⟩,⟨⟨Z491,(R (R Z5233 u62 62) u126 126),Z491,Z491⟩,⟨(R u93 Z1490 93),Z6770,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2493 49),Z3741⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5601,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1755,Z7204,Z1755,Z1755⟩,(R u124 Z2665 124),Z4167⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4815 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1137 88),Z6036,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2107,(R (R (R Z7467 u16 16) u80 80) u104 104),Z2107,Z2107⟩,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨Z297,Z5067,Z297,Z297⟩,⟨Z1368,(R Z6420 u104 104),Z1368,Z1368⟩,(R u109 Z2316 109),Z3528⟩,⟨⟨Z512,(R (R Z5296 u62 62) u126 126),Z512,Z512⟩,⟨(R u93 Z1529 93),Z6842,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2517 113),Z3823⟩,⟨⟨(R Z772 u80 80),(R (R Z5648 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1818,(R (R Z7305 u16 16) u80 80),Z1818,Z1818⟩,Z2764,(R (R Z4363 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4874 u8 8) u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z6200,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z2171,Z7516,Z2171,Z2171⟩,(R (R Z3290 u60 60) u62 62)⟩,⟨⟨(R u103 Z336 103),Z5120,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1414,(R Z6538 u104 104),Z1414,Z1414⟩,(R u45 Z2336 45),Z3613⟩,⟨⟨Z547,Z5458,Z547,Z547⟩,⟨(R u93 Z1581 93),(R (R Z6944 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2555 113),Z3883⟩,⟨⟨(R u84 Z923 84),Z5711,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u108 Z1852 108),(R Z7354 u104 104),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u103 Z2816 103),(R (R Z4545 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4688 u62 62) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R (R Z5809 u62 62) u126 126),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1946,(R (R Z7408 u16 16) u80 80),Z1946,Z1946⟩,(R u113 Z2933 113)⟩,⟨⟨(R u1 Z195 1),Z4979,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1251 88),(R (R Z6294 u16 16) u80 80),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2235,Z7723,Z2235,Z2235⟩,Z3384⟩,⟨⟨Z465,Z5174,Z465,Z465⟩,⟨(R u29 Z1470 29),Z6680,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 (R u103 Z2423 103) 109),Z3699⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5557 u62 62) u126 126),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7092,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2615 113),Z4075⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4761 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),Z5980,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z7448 u16 16) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u124 Z3033 124)⟩,⟨⟨Z282,Z5023,Z282,Z282⟩,⟨Z1341,(R (R Z6342 u16 16) u80 80),Z1341,Z1341⟩,⟨(R u124 (R u108 Z2288 108) 124),Z7836,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,Z3467⟩,⟨⟨Z498,Z5248,Z498,Z498⟩,⟨(R u93 Z1494 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2505 49),Z3761⟩,⟨⟨(R Z695 u16 16),Z5610,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1761,Z7251,Z1761,Z1761⟩,(R u124 (R u84 Z2674 84) 124),Z4211⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4840 u8 8),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1160,Z6068,Z1160,Z1160⟩,⟨(R u109 Z2121 109),(R (R Z7481 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z314,Z5096,Z314,Z314⟩,⟨Z1376,Z6440,Z1376,Z1376⟩,(R u109 Z2320 109),Z3540⟩,⟨⟨Z522,Z5424,Z522,Z522⟩,⟨Z1553,Z6850,Z1553,Z1553⟩,(R u49 Z2523 49),Z3848⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5661 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1824,Z7310,Z1824,Z1824⟩,Z2776,(R (R Z4415 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4896 u8 8) u62 62) u126 126),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z6224,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨(R u108 Z2177 108),Z7529,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨(R u103 Z346 103),Z5131,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R Z1437 u20 20) u60 60),Z6556,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u109 Z2359 109),Z3618⟩,⟨⟨Z554,Z5488,Z554,Z554⟩,⟨(R u93 Z1593 93),Z6950,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2574,(R Z3976 u8 8)⟩,⟨⟨Z929,(R (R Z5723 u62 62) u126 126),Z929,Z929⟩,⟨(R u108 Z1859 108),(R Z7371 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2840,Z4556⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4595,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z960 u20 20),(R (R Z5741 u62 62) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7376 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2852⟩,⟨⟨(R u84 Z177 84),(R (R Z4919 u62 62) u126 126),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u88 Z1237 88),Z6252,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R Z2210 u44 44),Z7555,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3321⟩,⟨⟨(R u88 Z391 88),Z5141,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1445,Z6588,Z1445,Z1445⟩,Z2382,Z3639⟩,⟨⟨Z560,Z5517,Z560,Z560⟩,⟨(R (R Z1630 u16 16) u24 24),(R (R Z7068 u16 16) u80 80),(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,(R u49 Z2579 49),(R Z4024 u8 8)⟩⟩,⟨⟨⟨Z35,(R (R Z4715 u62 62) u126 126),Z35,Z35⟩,⟨(R u84 Z1031 84),(R (R Z5848 u62 62) u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1968,(R (R Z7421 u16 16) u80 80),Z1968,Z1968⟩,(R u124 Z2976 124)⟩,⟨⟨Z244,Z4998,Z244,Z244⟩,⟨(R u93 Z1286 93),(R (R Z6309 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2272 108),(R Z7746 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3434⟩,⟨⟨Z476,(R (R Z5188 u62 62) u126 126),Z476,Z476⟩,⟨(R (R u29 Z1483 29) u61 61),Z6748,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R Z2459 u16 16),Z3718⟩,⟨⟨(R u108 Z606 108),(R (R Z5582 u62 62) u126 126),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1729,(R (R Z7191 u16 16) u80 80),Z1729,Z1729⟩,(R Z2649 u60 60),(R (R Z4115 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4775 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,(R Z6000 u104 104),Z1114,Z1114⟩,⟨(R u103 Z2029 103),(R (R Z7456 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨Z288,(R (R Z5049 u62 62) u126 126),Z288,Z288⟩,⟨Z1355,Z6368,Z1355,Z1355⟩,(R u45 Z2301 45),Z3495⟩,⟨⟨Z504,(R (R Z5266 u62 62) u126 126),Z504,Z504⟩,⟨(R u29 Z1502 29),(R (R Z6791 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2510 113),Z3773⟩,⟨⟨(R Z721 u80 80),(R (R Z5623 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1774,(R (R Z7296 u16 16) u80 80),Z1774,Z1774⟩,(R u113 Z2719 113),Z4240⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4852 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1174,(R Z6140 u104 104),Z1174,Z1174⟩,⟨(R Z2157 u44 44),(R (R Z7487 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨Z329,Z5108,Z329,Z329⟩,⟨Z1407,(R Z6504 u104 104),Z1407,Z1407⟩,(R u109 Z2326 109),Z3581⟩,⟨⟨Z539,Z5439,Z539,Z539⟩,⟨(R u29 Z1564 29),Z6872,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2530 49),Z3861⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5678 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1834,Z7317,Z1834,Z1834⟩,(R Z2784 u126 126),Z4471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4615 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z971 84),(R (R Z5772 u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1927,(R (R Z7398 u16 16) u80 80),Z1927,Z1927⟩,Z2868⟩,⟨⟨Z182,Z4927,Z182,Z182⟩,⟨(R u88 Z1241 88),(R Z6264 u104 104),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u108 Z2217 108),(R Z7697 u104 104),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3333⟩,⟨⟨(R u1 Z414 1),Z5150,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1451,(R Z6612 u104 104),Z1451,Z1451⟩,(R u63 (R u45 Z2394 45) 63),Z3649⟩,⟨⟨Z564,Z5532,Z564,Z564⟩,⟨(R u88 Z1641 88),(R (R Z7081 u16 16) u80 80),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u49 Z2590 49),(R (R (R Z4041 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4749 u8 8) u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1035 84),Z5956,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1973 u104 104),(R (R Z7438 u16 16) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2999⟩,⟨⟨Z264,Z5005,Z264,Z264⟩,⟨Z1307,(R (R (R Z6320 u16 16) u80 80) u104 104),Z1307,Z1307⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z7774 u104 104),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3455⟩,⟨⟨Z486,(R (R Z5220 u62 62) u126 126),Z486,Z486⟩,⟨(R u93 Z1487 93),Z6758,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u108 Z2473 108),Z3733⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5596 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1749,(R (R Z7196 u16 16) u80 80),Z1749,Z1749⟩,(R (R Z2653 u20 20) u60 60),Z4147⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4802 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1133 88),Z6020,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2047,(R (R (R Z7463 u16 16) u80 80) u104 104),Z2047,Z2047⟩,(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨Z293,Z5061,Z293,Z293⟩,⟨Z1359,Z6408,Z1359,Z1359⟩,(R u109 Z2313 109),Z3503⟩,⟨⟨Z509,Z5281,Z509,Z509⟩,⟨(R u29 Z1508 29),Z6830,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2514 113),Z3799⟩,⟨⟨(R Z747 u16 16),Z5639,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 Z1808 103),(R (R Z7301 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2750,Z4334⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4864 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1184 88),Z6180,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z2162 u44 44),Z7495,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u103 Z333 103),Z5115,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1411,Z6524,Z1411,Z1411⟩,(R u45 Z2331 45),Z3593⟩,⟨⟨Z544,Z5448,Z544,Z544⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6918,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2551 113),Z3880⟩,⟨⟨(R Z906 u20 20),(R (R Z5700 u62 62) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u108 Z1846 108),Z7344,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u63 Z2796 63),Z4516⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4668 u62 62) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R (R Z5784 u62 62) u126 126),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1940,(R (R (R Z7403 u16 16) u80 80) u104 104),Z1940,Z1940⟩,(R Z2887 u104 104)⟩,⟨⟨(R u84 Z186 84),Z4970,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z6284,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R u108 Z2224 108),(R Z7708 u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3357⟩,⟨⟨(R u65 Z447 65),Z5161,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1455 124),Z6660,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u109 Z2412 109),Z3672⟩,⟨⟨Z573,(R (R Z5540 u62 62) u126 126),Z573,Z573⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7086,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2612 113),Z4051⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4756 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2016 103),(R (R Z7444 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z3023 u60 60)⟩,⟨⟨Z276,Z5015,Z276,Z276⟩,⟨Z1322,(R (R Z6332 u16 16) u80 80),Z1322,Z1322⟩,⟨(R u124 (R u108 Z2284 108) 124),Z7790,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3463⟩,⟨⟨Z492,Z5236,Z492,Z492⟩,⟨(R u93 Z1491 93),(R Z6771 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2496 49),Z3756⟩,⟨⟨Z671,Z5602,Z671,Z671⟩,⟨Z1756,(R Z7240 u104 104),Z1756,Z1756⟩,(R u124 Z2671 124),(R (R Z4182 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4819 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1140,(R (R Z6042 u16 16) u80 80),Z1140,Z1140⟩,⟨(R u109 Z2110 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨Z298,(R (R Z5071 u62 62) u126 126),Z298,Z298⟩,⟨Z1369,Z6428,Z1369,Z1369⟩,(R u109 Z2317 109),Z3531⟩,⟨⟨Z513,(R (R Z5301 u62 62) u126 126),Z513,Z513⟩,⟨(R u93 Z1531 93),Z6846,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2518 113),Z3826⟩,⟨⟨(R Z773 u80 80),Z5654,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1819,(R (R Z7306 u16 16) u80 80),Z1819,Z1819⟩,Z2770,(R (R Z4364 u62 62) u126 126)⟩⟩,⟨⟨⟨Z141,(R Z4885 u8 8),Z141,Z141⟩,⟨(R u88 Z1229 88),(R Z6202 u104 104),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u108 Z2173 108),Z7517,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u103 Z341 103),Z5121,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1416,(R Z6540 u104 104),Z1416,Z1416⟩,(R u45 Z2338 45),Z3614⟩,⟨⟨Z548,(R (R Z5462 u62 62) u126 126),Z548,Z548⟩,⟨(R u93 Z1582 93),(R (R Z6945 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2556 113),Z3885⟩,⟨⟨(R u84 Z924 84),(R (R Z5715 u62 62) u126 126),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u108 Z1853 108),Z7356,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u103 Z2819 103),(R (R Z4546 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4702 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1025 84),(R (R Z5812 u62 62) u126 126),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1947,(R (R Z7409 u16 16) u80 80),Z1947,Z1947⟩,Z2942⟩,⟨⟨(R u1 Z207 1),Z4981,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1254,(R (R Z6296 u16 16) u80 80),Z1254,Z1254⟩,⟨Z2241,Z7735,Z2241,Z2241⟩,Z3385⟩,⟨⟨Z466,(R (R Z5176 u62 62) u126 126),Z466,Z466⟩,⟨(R u29 Z1471 29),Z6692,(R u29 Z1471 29),(R u29 Z1471 29)⟩,Z2435,Z3707⟩,⟨⟨Z593,Z5566,Z593,Z593⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7093,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2616 113),Z4077⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4764 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1091,Z5988,Z1091,Z1091⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z7451 u16 16) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u124 Z3034 124)⟩,⟨⟨Z284,(R (R Z5027 u62 62) u126 126),Z284,Z284⟩,⟨Z1347,(R (R Z6344 u16 16) u80 80),Z1347,Z1347⟩,(R u108 Z2290 108),Z3488⟩,⟨⟨Z499,(R (R Z5256 u62 62) u126 126),Z499,Z499⟩,⟨(R u93 Z1495 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2506 113),Z3762⟩,⟨⟨Z696,Z5611,Z696,Z696⟩,⟨Z1762,(R Z7257 u104 104),Z1762,Z1762⟩,(R u49 Z2682 49),Z4212⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4842 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1167,(R Z6070 u104 104),Z1167,Z1167⟩,⟨(R u109 Z2122 109),(R (R Z7482 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z317,Z5098,Z317,Z317⟩,⟨Z1380,Z6444,Z1380,Z1380⟩,(R u109 Z2321 109),Z3559⟩,⟨⟨Z525,(R (R Z5429 u62 62) u126 126),Z525,Z525⟩,⟨(R u29 Z1554 29),Z6854,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2524 49),Z3849⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5666,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1825,Z7311,Z1825,Z1825⟩,Z2779,(R (R Z4416 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R (R Z4899 u8 8) u62 62) u126 126),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u88 (R u84 Z1233 84) 88),Z6228,(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z2180,Z7533,Z2180,Z2180⟩,Z3317⟩,⟨⟨Z347,Z5132,Z347,Z347⟩,⟨Z1440,Z6564,Z1440,Z1440⟩,(R u109 Z2360 109),Z3619⟩,⟨⟨Z555,(R (R Z5492 u62 62) u126 126),Z555,Z555⟩,⟨Z1606,Z6953,Z1606,Z1606⟩,Z2575,(R Z3979 u8 8)⟩,⟨⟨Z934,Z5732,Z934,Z934⟩,⟨(R Z1867 u104 104),(R Z7372 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2841,Z4576⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4596,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z962,(R (R Z5745 u62 62) u126 126),Z962,Z962⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7384,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2857⟩,⟨⟨Z178,Z4923,Z178,Z178⟩,⟨(R u88 (R u84 Z1238 84) 88),Z6256,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R Z2211 u44 44),Z7688,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3323⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z5142,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u124 Z1446 124),Z6592,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u45 Z2383 45),Z3642⟩,⟨⟨Z561,(R (R Z5519 u62 62) u126 126),Z561,Z561⟩,⟨(R (R Z1631 u16 16) u24 24),(R (R (R Z7074 u16 16) u80 80) u104 104),(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,(R u49 Z2587 49),(R Z4027 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4716 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R Z5855 u62 62) u126 126),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1969,(R (R Z7422 u16 16) u80 80),Z1969,Z1969⟩,(R u124 Z2987 124)⟩,⟨⟨Z247,(R (R Z5000 u62 62) u126 126),Z247,Z247⟩,⟨(R u93 Z1287 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z7747 u104 104),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3451⟩,⟨⟨Z477,Z5208,Z477,Z477⟩,⟨(R u93 Z1484 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2460 u16 16) u44 44),Z3719⟩,⟨⟨(R Z612 u80 80),Z5589,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1730,(R (R Z7192 u16 16) u80 80),Z1730,Z1730⟩,(R (R Z2650 u20 20) u60 60),(R (R Z4116 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4777 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1116 u24 24),Z6008,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2041,(R (R Z7459 u16 16) u80 80),Z2041,Z2041⟩,(R u124 (R u108 Z3084 108) 124)⟩,⟨⟨Z289,(R (R Z5052 u62 62) u126 126),Z289,Z289⟩,⟨Z1356,Z6378,Z1356,Z1356⟩,(R u45 Z2305 45),Z3498⟩,⟨⟨Z506,Z5271,Z506,Z506⟩,⟨(R u29 Z1503 29),(R (R Z6792 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2511 113),Z3793⟩,⟨⟨Z722,Z5632,Z722,Z722⟩,⟨(R Z1788 u39 39),(R (R Z7297 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u113 Z2720 113),(R (R Z4246 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4857 u8 8) u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1175 88),Z6172,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z2158 u44 44),(R (R Z7488 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u103 Z330 103),Z5109,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1408,Z6512,Z1408,Z1408⟩,(R u109 Z2328 109),Z3585⟩,⟨⟨Z541,(R (R Z5441 u62 62) u126 126),Z541,Z541⟩,⟨(R u29 Z1565 29),Z6873,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2531 49),Z3866⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5687,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1837,Z7318,Z1837,Z1837⟩,(R Z2785 u126 126),Z4487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4616 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,Z5775,Z979,Z979⟩,⟨Z1928,(R (R Z7400 u16 16) u80 80),Z1928,Z1928⟩,(R u88 Z2870 88)⟩,⟨⟨(R u84 Z183 84),(R (R Z4935 u62 62) u126 126),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 Z1242 88),Z6272,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u108 Z2219 108),Z7699,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3339⟩,⟨⟨(R u1 Z421 1),(R (R Z5155 u62 62) u126 126),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u124 Z1452 124),(R Z6616 u104 104),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u45 Z2395 45),Z3651⟩,⟨⟨Z565,Z5535,Z565,Z565⟩,⟨(R u88 Z1650 88),Z7082,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u49 Z2591 49),(R (R (R Z4042 u8 8) u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4753 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1039 84),Z5960,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1974 u104 104),(R (R Z7439 u16 16) u80 80),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u63 Z3011 63)⟩,⟨⟨Z267,Z5008,Z267,Z267⟩,⟨Z1309,(R (R Z6326 u16 16) u80 80),Z1309,Z1309⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z7775 u104 104),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3456⟩,⟨⟨Z488,Z5228,Z488,Z488⟩,⟨(R u93 Z1488 93),Z6766,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R (R Z2485 u80 80) u104 104),Z3735⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5598,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1751,(R (R Z7197 u16 16) u80 80),Z1751,Z1751⟩,(R (R Z2654 u20 20) u60 60),Z4156⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4806 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1134 88),Z6024,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2083,(R (R (R Z7464 u16 16) u80 80) u104 104),Z2083,Z2083⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨Z294,Z5062,Z294,Z294⟩,⟨Z1360,Z6412,Z1360,Z1360⟩,(R u109 Z2314 109),Z3505⟩,⟨⟨Z510,(R (R Z5283 u62 62) u126 126),Z510,Z510⟩,⟨(R u93 Z1527 93),(R Z6831 u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2515 113),Z3800⟩,⟨⟨(R Z748 u16 16),(R (R Z5641 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u103 Z1809 103),(R (R Z7302 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R Z2755 u62 62),(R (R Z4361 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4866 u8 8) u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1193,Z6184,Z1193,Z1193⟩,⟨(R u108 Z2164 108),Z7512,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u63 Z3274 63)⟩,⟨⟨Z334,Z5116,Z334,Z334⟩,⟨Z1412,Z6528,Z1412,Z1412⟩,(R u45 Z2333 45),Z3594⟩,⟨⟨Z545,(R (R Z5452 u62 62) u126 126),Z545,Z545⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6932 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2552 113),Z3881⟩,⟨⟨(R Z907 u20 20),(R (R Z5703 u62 62) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1847,(R Z7345 u104 104),Z1847,Z1847⟩,(R u63 Z2802 63),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4686 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R (R Z5800 u62 62) u126 126),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1943,(R (R Z7405 u16 16) u80 80),Z1943,Z1943⟩,(R u49 Z2895 49)⟩,⟨⟨(R u84 Z187 84),Z4972,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 (R u84 Z1246 84) 88),Z6288,(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨(R u108 Z2225 108),Z7718,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3359⟩,⟨⟨Z455,(R (R Z5163 u62 62) u126 126),Z455,Z455⟩,⟨(R u124 Z1458 124),Z6668,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u109 (R u103 Z2419 103) 109),Z3675⟩,⟨⟨Z579,Z5545,Z579,Z579⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7089,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2613 113),Z4065⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4757 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2021 103),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u124 Z3028 124)⟩,⟨⟨Z277,(R (R Z5019 u62 62) u126 126),Z277,Z277⟩,⟨Z1323,(R (R Z6340 u16 16) u80 80),Z1323,Z1323⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z7806 u104 104),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,Z3464⟩,⟨⟨Z496,Z5243,Z496,Z496⟩,⟨(R u93 Z1492 93),Z6773,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2497 49),Z3758⟩,⟨⟨(R Z693 u16 16),Z5604,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1759,Z7248,Z1759,Z1759⟩,(R u124 (R u84 Z2672 84) 124),(R (R Z4183 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4824 u8 8) u62 62) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1146,Z6060,Z1146,Z1146⟩,⟨(R u109 Z2115 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨Z299,Z5089,Z299,Z299⟩,⟨Z1370,Z6432,Z1370,Z1370⟩,(R u109 Z2318 109),Z3534⟩,⟨⟨Z518,(R (R Z5305 u62 62) u126 126),Z518,Z518⟩,⟨(R u93 Z1532 93),Z6847,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2521 113),Z3830⟩,⟨⟨(R Z774 u80 80),Z5656,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1821,Z7307,Z1821,Z1821⟩,Z2772,Z4406⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R (R Z4887 u8 8) u62 62) u126 126),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u88 Z1230 88),Z6216,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u108 Z2175 108),Z7522,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u124 Z3308 124)⟩,⟨⟨(R u103 Z342 103),(R (R Z5125 u62 62) u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1419,Z6548,Z1419,Z1419⟩,(R u109 Z2356 109),Z3615⟩,⟨⟨Z550,(R (R Z5471 u62 62) u126 126),Z550,Z550⟩,⟨(R u93 Z1590 93),Z6946,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2557 113),Z3886⟩,⟨⟨Z926,Z5718,Z926,Z926⟩,⟨Z1854,(R Z7362 u104 104),Z1854,Z1854⟩,(R u103 Z2823 103),(R (R Z4547 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4703 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z5839,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1950,(R (R Z7410 u16 16) u80 80),Z1950,Z1950⟩,Z2946⟩,⟨⟨(R u65 Z221 65),Z4985,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1255 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2269 108),Z7739,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3417⟩,⟨⟨Z471,Z5179,Z471,Z471⟩,⟨(R u29 Z1474 29),Z6696,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R Z2456 u44 44),Z3708⟩,⟨⟨(R u108 Z595 108),(R (R Z5570 u62 62) u126 126),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7179,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2617 113),Z4080⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4766 u8 8) u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,Z5992,Z1095,Z1095⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z7452 u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u124 Z3035 124)⟩,⟨⟨Z285,Z5038,Z285,Z285⟩,⟨Z1350,(R (R Z6346 u16 16) u80 80),Z1350,Z1350⟩,(R u45 Z2297 45),Z3489⟩,⟨⟨Z501,Z5261,Z501,Z501⟩,⟨(R u93 Z1498 93),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2507 113),Z3763⟩,⟨⟨(R Z718 u80 80),(R (R Z5615 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1763,Z7259,Z1763,Z1763⟩,(R u49 Z2693 49),Z4220⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4845 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1169 u24 24),Z6080,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2133,(R (R Z7484 u16 16) u80 80),Z2133,Z2133⟩,(R u63 Z3216 63)⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z5100 u62 62) u126 126),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1383,Z6448,Z1383,Z1383⟩,(R u109 Z2322 109),Z3572⟩,⟨⟨Z531,Z5431,Z531,Z531⟩,⟨(R u29 Z1555 29),Z6855,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2525 49),Z3852⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5668,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1828,Z7314,Z1828,Z1828⟩,(R Z2781 u126 126),Z4425⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z4904,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u88 (R u84 Z1234 84) 88),(R (R Z6234 u16 16) u80 80),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z2182,Z7535,Z2182,Z2182⟩,Z3318⟩,⟨⟨Z380,(R (R Z5136 u62 62) u126 126),Z380,Z380⟩,⟨(R u84 Z1441 84),(R Z6572 u104 104),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2362 109),Z3620⟩,⟨⟨Z556,(R (R Z5497 u62 62) u126 126),Z556,Z556⟩,⟨(R (R Z1627 u16 16) u24 24),Z7039,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2576 49),(R Z3984 u8 8)⟩,⟨⟨Z936,Z5734,Z936,Z936⟩,⟨Z1871,(R Z7373 u104 104),Z1871,Z1871⟩,Z2843,(R (R Z4582 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23034 ok23034)
