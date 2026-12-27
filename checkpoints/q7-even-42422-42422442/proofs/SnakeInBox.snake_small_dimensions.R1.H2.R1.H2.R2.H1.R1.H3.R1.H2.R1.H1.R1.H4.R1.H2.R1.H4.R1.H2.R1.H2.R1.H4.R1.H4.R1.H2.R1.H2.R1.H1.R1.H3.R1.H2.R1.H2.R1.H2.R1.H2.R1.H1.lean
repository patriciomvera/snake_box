import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s35396 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926084087873) (lf 91269868027942) (lf 57349)) (node (lf 6510092317) (lf 1080958476085649452) (lf 9076861016248450646038) (lf 6510092317)) (node (lf 1613893) (lf 783712101364776988) (lf 1613893) (lf 1613893)) (node (lf 15101296848) (lf 123157516910646) (lf 15101296848) (lf 15101296848))) (node (node (lf 13356032135) (lf 3522875) (lf 1130537660848177232) (lf 13356032135)) (node (lf 11611234443) (lf 13423370312) (lf 8560226090190170095654) (lf 11611234443)) (node (lf 936859236700815496) (lf 7895981169550786134046) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15503777959) (lf 131955086458956) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 3162479) (lf 738665114269679624) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 1144046257687216240) (lf 1044942874280263748) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 8264952087519248678956) (lf 14430134419) (lf 14430134419)) (node (lf 1144046262788341934) (lf 1071941932593037320) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7896026205551489900678) (lf 810737553593761820) (lf 8560181039900245147660) (lf 7896026205551489900678)) (node (lf 1564861) (lf 900803493190172696) (lf 1564861) (lf 1564861)) (node (lf 679963) (lf 112161863598126) (lf 679963) (lf 679963)) (node (lf 65427854778423) (lf 85222083985428) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 1597575) (lf 3211529) (lf 1130537659237564472) (lf 1597575)) (node (lf 3557072901) (lf 1080959579020197934) (lf 7305793448880598712356) (lf 3557072901)) (node (lf 8412670170696942895236) (lf 819740898383806492) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 1080973869248479296) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3391821) (lf 8590942296) (lf 11476787339)) (node (lf 130303739076749) (lf 1080976073842098252) (lf 882806687940509752) (lf 130303739076749)) (node (lf 59928820162629) (lf 7822230222052832739358) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 131955757547606) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108257235091) (lf 3219847) (lf 7305793433487435923464) (lf 117108257235091)) (node (lf 31339772796951) (lf 8855139800492854706200) (lf 9003056051943247773766) (lf 31339772796951)) (node (lf 121510330671253) (lf 7527172396562072010796) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584194641) (lf 828747552983023628) (lf 7584194641) (lf 7584194641))) (node (node (lf 48932092846101) (lf 774708756708950046) (lf 7231952417295469838350) (lf 48932092846101)) (node (lf 1548349) (lf 7822338305145354944536) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 9371909855430677545006) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140204310192311) (lf 1130511268676403222) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 78582687194285503361908741) (lf 3277077) (lf 1062957274601717828) (lf 78582687194285503361908741)) (node (lf 127005875364007) (lf 12214362166) (lf 8781587017975575740452) (lf 127005875364007)) (node (lf 1646665) (lf 1144000075715313692) (lf 1646665) (lf 1646665)) (node (lf 7852564517) (lf 1008922871206674496) (lf 7852564517) (lf 7852564517))) (node (node (lf 11610988677) (lf 3424599) (lf 138004548026476) (lf 11610988677)) (node (lf 855780147877691534) (lf 16107724912) (lf 936849886153408568) (lf 855780147877691534)) (node (lf 130306155323533) (lf 1144001175226941470) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 8855446079352376918102) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230220957885309074) (lf 1597475) (lf 8560226073697495678984) (lf 7822230220957885309074)) (node (lf 135801968418967) (lf 6715389545532692463640) (lf 9076861048134287851600) (lf 135801968418967)) (node (lf 103367511432038939215151126) (lf 8855392013067104190508) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577896691) (lf 1130537656284774412) (lf 16577896691) (lf 16577896691))) (node (node (lf 253979) (lf 954870333990141982) (lf 6789140490831622602772) (lf 253979)) (node (lf 16980091037) (lf 8855446045267516456984) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 1144013269854847028) (lf 16980353237) (lf 16980353237)) (node (lf 2056435) (lf 882795697320525860) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 1130531063107223622) (lf 4764803079)) (node (lf 7046750217) (lf 116561319460928) (lf 828753596807315494) (lf 7046750217)) (node (lf 57729259970569) (lf 7896161312436369653788) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 9371864833728054919240) (lf 7047274567) (lf 7047274567))) (node (node (lf 11745353871) (lf 3490145) (lf 7674512142180183867400) (lf 11745353871)) (node (lf 3691421747) (lf 1144030862041055299) (lf 891820484265033796) (lf 3691421747)) (node (lf 1513271053890756680) (lf 9298122870339612098590) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 9298240007367613317292) (lf 747682759421771784) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118207768879251) (lf 10201096216) (lf 6789140486433576091660) (lf 118207768879251)) (node (lf 35737953542169) (lf 7379508360984463310872) (lf 1062977063999078504) (lf 35737953542169)) (node (lf 48934106505241) (lf 8855256906177794457646) (lf 48934106505241) (lf 48934106505241)) (node (lf 16443662517) (lf 1044920335231418382) (lf 16443662517) (lf 16443662517))) (node (node (lf 1302559) (lf 810742495423397932) (lf 936830092259754004) (lf 1302559)) (node (lf 17114325167) (lf 9297870667660967264284) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 9372026952319524274228) (lf 14967038111) (lf 14967038111)) (node (lf 115457138711704186097745982) (lf 891803996086911014) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 90119) (lf 3195139) (lf 891813891691561016) (lf 90119)) (node (lf 1297089473536049176) (lf 1144021519279570988) (lf 747687704002871332) (lf 1297089473536049176)) (node (lf 97926681115943860034904130) (lf 7822203199355556839452) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 876647) (lf 8265105215404137693238) (lf 876647) (lf 876647))) (node (node (lf 9740205143286557491204) (lf 3195205) (lf 138002668978256) (lf 9740205143286557491204)) (node (lf 15771984011) (lf 963880284506996808) (lf 1062940778773020710) (lf 15771984011)) (node (lf 1044949476249731208) (lf 6715398556030482104350) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13282160193960349040712) (lf 9298113888429124780108) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 747672310840082440) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 1144052856904466556) (lf 1071964472044535876) (lf 103916265447589)) (node (lf 48933972254741) (lf 100067101294636) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926084202605) (lf 1107970729612066824) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 13745439023113) (lf 918841536836894748) (lf 1062926485121859596) (lf 13745439023113)) (node (lf 2056381) (lf 963853888912883736) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 8855355985369596788782) (lf 1810635) (lf 1810635)) (node (lf 16577880279) (lf 1062934734143586324) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1597587) (lf 3178765) (lf 138001058365496) (lf 1597587)) (node (lf 125906229502117) (lf 98960543318068) (lf 8707745998485074772004) (lf 125906229502117)) (node (lf 12027664485213765386246) (lf 8264961085922410414108) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925283) (lf 963882476215304256) (lf 1925283) (lf 1925283))) (node (node (lf 42334217674757) (lf 3539277) (lf 1071984265065775208) (lf 42334217674757)) (node (lf 1062952877763674252) (lf 1144026468625399884) (lf 9002893914660080746552) (lf 1062952877763674252)) (node (lf 100344827939109294114947140) (lf 819741997895434270) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 138553498501216) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657349) (lf 3441021) (lf 8707745983091911983112) (lf 86321931657349)) (node (lf 30239992635415) (lf 6420178589958019465240) (lf 9003074066341757288518) (lf 30239992635415)) (node (lf 1098999269653364884) (lf 112161729380396) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192107241) (lf 891797947766325260) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 48932092846089) (lf 810734798842003486) (lf 882783598196326414) (lf 48932092846089)) (node (lf 8389140541) (lf 116558433779736) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 9298239972726016966702) (lf 8389402717) (lf 8389402717)) (node (lf 16577798329) (lf 85222218203158) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 1098986071620747332) (lf 13221568645)) (node (lf 1035923583015338118) (lf 1080963977066709046) (lf 1044925280483475492) (lf 1035923583015338118)) (node (lf 40136939708425) (lf 8855337961075482624028) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 1008923970718318656) (lf 15638241477) (lf 15638241477))) (node (node (lf 13758734477) (lf 3227993) (lf 1108019659154571380) (lf 13758734477)) (node (lf 1071961176664227982) (lf 16913031292) (lf 1098979471933505592) (lf 1071961176664227982)) (node (lf 8117504253868195217548) (lf 8855355976573503766558) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823917) (lf 9372081014206750490710) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237015) (lf 711652308504789016) (lf 1071931485487562760) (lf 1237015)) (node (lf 9076653869361651925158) (lf 94568200896536) (lf 1062977062656868440) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 8855446056262632734764) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880243) (lf 137998105575436) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302683) (lf 1008895937332641822) (lf 7674593213570546450452) (lf 1302683)) (node (lf 4362592303) (lf 9372080980121890029592) (lf 4362592303) (lf 4362592303)) (node (lf 16980353181) (lf 9298077846437966217268) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672658419804) (lf 90170356072484) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2617434119) (lf 3522861) (lf 1098987171132375110) (lf 2617434119)) (node (lf 3825508361) (lf 123156241842240) (lf 7305793449980110340134) (lf 3825508361)) (node (lf 57730333745161) (lf 8855401011470265925660) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 139651399532616) (lf 7986798663) (lf 7986798663))) (node (node (lf 14026924169) (lf 3309923) (lf 675614716802023432) (lf 14026924169)) (node (lf 12282388627) (lf 1080981565829988419) (lf 9002902928456405270596) (lf 12282388627)) (node (lf 15101206733) (lf 9298239963929923944478) (lf 15101206733) (lf 15101206733)) (node (lf 13503521126143666995246) (lf 882790748243132424) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 100615582834823) (lf 963853888912908312) (lf 738667313292935180) (lf 100615582834823)) (node (lf 101717107974297) (lf 7896017195049270280216) (lf 9076897092324469669996) (lf 101717107974297)) (node (lf 53332287234073) (lf 963865983540789294) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980549845) (lf 1071941932995690510) (lf 16980549845) (lf 16980549845))) (node (node (lf 999886538786652302) (lf 918828887084204067) (lf 738672810851074070) (lf 999886538786652302)) (node (lf 8657575993) (lf 6715389547731715719196) (lf 8657575993) (lf 8657575993)) (node (lf 6510338137) (lf 954863182198341686) (lf 6510338137) (lf 6510338137)) (node (lf 1148555360443547838) (lf 91269867700262) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1106053) (lf 3293443) (lf 101160975794203) (lf 1106053)) (node (lf 352291) (lf 900815593925050414) (lf 7231952429390097743908) (lf 352291)) (node (lf 97926681115943859833552900) (lf 9297942725255005323292) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 9298167919530025418806) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10268778629) (lf 3342661) (lf 138004547862616) (lf 10268778629)) (node (lf 7315234853) (lf 13691543628) (lf 8707908129171172032550) (lf 7315234853)) (node (lf 15772262603) (lf 7895990176750040891422) (lf 15772262603) (lf 15772262603)) (node (lf 16175145189) (lf 9298167931624653324364) (lf 16175145189) (lf 16175145189))) (node (node (lf 46731190542357) (lf 3342709) (lf 747672313524437000) (lf 46731190542357)) (node (lf 134702322458773) (lf 6715317487938654404632) (lf 936857582734803014) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 918828887084367916) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913489) (lf 698136016963354636) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5972893719) (lf 954870333855924252) (lf 1062926486464200716) (lf 5972893719)) (node (lf 2056383) (lf 1143997876692058136) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 123156980039726) (lf 1827019) (lf 1827019)) (node (lf 17114783927) (lf 85222084313108) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1409359877) (lf 3293453) (lf 1130512371275055172) (lf 1409359877)) (node (lf 1026915284114751620) (lf 954862087988478004) (lf 7674737337554715590692) (lf 1026915284114751620)) (node (lf 127008023060679) (lf 900805692213428252) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 1144026463994478656) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270128132100) (lf 3375445) (lf 1108013062084804712) (lf 9887797121270128132100)) (node (lf 3154436111) (lf 14362632278) (lf 8560181064089500958776) (lf 3154436111)) (node (lf 100344827939107644646129676) (lf 900806791725056030) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722466349) (lf 139654889193596) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108257235077) (lf 3359103) (lf 7674737322161552801800) (lf 117108257235077)) (node (lf 93696104730989123407855638) (lf 7526983234382605828120) (lf 1071965571556163654) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 8855355984270085161004) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587536) (lf 85221547114508) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 101715094446217) (lf 86865915412510) (lf 8781587005880947834894) (lf 101715094446217)) (node (lf 4094009373) (lf 138548666662936) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 8855256909476329340980) (lf 6241820701) (lf 6241820701)) (node (lf 16510779576) (lf 1062934734277804054) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 11074183301) (lf 3522845) (lf 107760730013723) (lf 11074183301)) (node (lf 3825524773) (lf 109964249595968) (lf 1044925282094219300) (lf 3825524773)) (node (lf 57730333745223) (lf 8855355975473992138780) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906676901) (lf 1080987063388209216) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980775231620) (lf 3359067) (lf 138005219115126) (lf 7527046286980775231620)) (node (lf 532527) (lf 963886881576763476) (lf 9003074058645175894072) (lf 532527)) (node (lf 8707854109071898083468) (lf 123155906297886) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 9372081028500401651824) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832447049751) (lf 89620398735384) (lf 8781695088973470040072) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 8855211858086892765208) (lf 127551939608664) (lf 9076653868811560468630)) (node (lf 1108003719927611542) (lf 9372026947921477763116) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 68727329415221) (lf 747682759824424974) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1946329101) (lf 1080971123556745246) (lf 828743703887020052) (lf 1946329101)) (node (lf 8523341879) (lf 711654507326717980) (lf 8523341879) (lf 8523341879)) (node (lf 6510338079) (lf 138550545711156) (lf 6510338079) (lf 6510338079)) (node (lf 1139548161054703836) (lf 1098968479434702884) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10134560903) (lf 3522869) (lf 114359611883600) (lf 10134560903)) (node (lf 860217) (lf 131954482479168) (lf 8781532975879558823974) (lf 860217)) (node (lf 128107132035271) (lf 9371954881531346681884) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 9298113886230101524552) (lf 16577798375) (lf 16577798375))) (node (node (lf 114358739894408) (lf 3260777) (lf 6789140484234552836104) (lf 114358739894408)) (node (lf 1482805) (lf 1080987066810892384) (lf 936856483223175236) (lf 1482805)) (node (lf 16174948553) (lf 7527055302971760164908) (lf 16174948553) (lf 16174948553)) (node (lf 132507192058031) (lf 936833943771676680) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118208171532435) (lf 1134996726496591896) (lf 828739303156154380) (lf 118208171532435)) (node (lf 101717040857240) (lf 9371756720948718764056) (lf 101717040857240) (lf 101717040857240)) (node (lf 12691792317210304249880) (lf 1144009971319963694) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16443416757) (lf 1130494775867523092) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080612377) (lf 11543273516) (lf 828744803398647830) (lf 2080612377)) (node (lf 565315) (lf 94568469331996) (lf 565315) (lf 565315)) (node (lf 8657838169) (lf 1144014369366474806) (lf 8657838169) (lf 8657838169)) (node (lf 70927023841377) (lf 1062940781927301158) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1597573) (lf 3457285) (lf 1130531062167699512) (lf 1597573)) (node (lf 1400995) (lf 13087653934) (lf 8560118002699601379364) (lf 1400995)) (node (lf 117111747289221) (lf 7896017197248293535772) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 13422362688) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3260743) (lf 138005084799064) (lf 1006739467)) (node (lf 130303739125925) (lf 954875284275494988) (lf 1062940780115361830) (lf 130303739125925)) (node (lf 44535388921925) (lf 9371729702649489375262) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080992019110461640) (lf 117661971955796) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 83418980732527781374738436) (lf 3309943) (lf 8560117987306438590472) (lf 83418980732527781374738436)) (node (lf 9002839869819446395028) (lf 85772107743256) (lf 1098987168514900038) (lf 9002839869819446395028)) (node (lf 102762974726248130400518164) (lf 1008900880973955116) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 70926084186217) (lf 698140415009931276) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1677893641) (lf 1008913529384468508) (lf 7674584203072756809742) (lf 1677893641)) (node (lf 1400987) (lf 8265042148516679974936) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 7896161322331974303790) (lf 2056403) (lf 2056403)) (node (lf 140204310421719) (lf 1130494776001740822) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2483134469) (lf 3260687) (lf 107762542116932) (lf 2483134469)) (node (lf 3691372583) (lf 1080962877555081268) (lf 9002902910864219226148) (lf 3691372583)) (node (lf 963880284776317062) (lf 963856087936139292) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852630117) (lf 16107044928) (lf 7852630117) (lf 7852630117))) (node (node (lf 13758472331) (lf 3490133) (lf 1099008061853302892) (lf 13758472331)) (node (lf 131403384971431) (lf 15033172035) (lf 891813889879621688) (lf 131403384971431)) (node (lf 112713566560397) (lf 963857187447767070) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091627) (lf 9298167936022699835476) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117110136348821) (lf 3473791) (lf 8781541966586139164680) (lf 117110136348821)) (node (lf 101717107859607) (lf 8264852997332330070040) (lf 8707908152260916215888) (lf 101717107859607)) (node (lf 65426915254295) (lf 131952938975276) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507124957392) (lf 1062934733606715404) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 828746454143238280) (lf 10940039198) (lf 8781695092272004923406) (lf 828746454143238280)) (node (lf 12685058205) (lf 8265105198911463276568) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 963869282075672628) (lf 15101305037) (lf 15101305037)) (node (lf 1024123) (lf 1130537656955863062) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1105927) (lf 3211553) (lf 1130517868967493702) (lf 1105927)) (node (lf 319497) (lf 548928) (lf 1062939680603734052) (lf 319497)) (node (lf 57729796874309) (lf 123155772080156) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 1144046255204073536) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10671480971) (lf 3490139) (lf 6124985639985762959368) (lf 10671480971)) (node (lf 925741) (lf 1080980466318344259) (lf 1071957874974769208) (lf 925741)) (node (lf 62128917192781) (lf 8265096195010743402526) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167084) (lf 698139315229851656) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 84023517546404981246148614) (lf 900803493190197272) (lf 1062924287440945160) (lf 84023517546404981246148614)) (node (lf 31339772813337) (lf 95667712540696) (lf 130850474541144) (lf 31339772813337)) (node (lf 48934106603593) (lf 819750793988456494) (lf 48934106603593) (lf 48934106603593)) (node (lf 13724936101522781798484) (lf 882783600545136654) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 990878240020267148) (lf 1144003926154002462) (lf 8560172037099036901396) (lf 990878240020267148)) (node (lf 12819292335) (lf 7822131141761518780444) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 9298113875234985246772) (lf 15101321431) (lf 15101321431)) (node (lf 9335178535360133824700) (lf 828753601303609382) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208351879) (lf 3277113) (lf 1062963871671484496) (lf 11208351879)) (node (lf 3154485291) (lf 139648916504640) (lf 8781541983078813581350) (lf 3154485291)) (node (lf 114912455598217) (lf 774706001621647390) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 9298167929425630068808) (lf 16040911047) (lf 16040911047))) (node (node (lf 1204243) (lf 3244397) (lf 738665111585325064) (lf 1204243)) (node (lf 64325255864341) (lf 1144037461594194016) (lf 1098986069003272260) (lf 64325255864341)) (node (lf 14430150867) (lf 8855220876281263800364) (lf 14430150867) (lf 14430150867)) (node (lf 1144046262788374758) (lf 1044920334828765192) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 6715326495144419672198) (lf 878288799225069596) (lf 828739305840508940) (lf 6715326495144419672198)) (node (lf 516123) (lf 7896026202248525037592) (lf 516123) (lf 516123)) (node (lf 761883) (lf 8265042160611307880494) (lf 761883) (lf 761883)) (node (lf 134705544077493) (lf 1130512368053829652) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 6509813785) (lf 1008900885470511148) (lf 1071939182068957206) (lf 6509813785)) (node (lf 1614019) (lf 8855211860285916020764) (lf 1614019) (lf 1614019)) (node (lf 123709958095056) (lf 112162400469046) (lf 123709958095056) (lf 123709958095056)) (node (lf 70927023611969) (lf 1098969578946330662) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 90117) (lf 14167680482238421401664) (lf 137999850405926) (lf 90117)) (node (lf 6510092313) (lf 1080971124496269356) (lf 6789149506826970382372) (lf 6510092313)) (node (lf 46734412161093) (lf 7379481341585722294300) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 131953610063926) (lf 843877) (lf 843877))) (node (node (lf 7305658333200028598407) (lf 3350935) (lf 1130538760359821392) (lf 7305658333200028598407)) (node (lf 15772000427) (lf 954873077803057219) (lf 8781587019075087368230) (lf 15772000427)) (node (lf 8560226109437932765320) (lf 8264916051025648255006) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 138552156323916) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161191059) (lf 3244399) (lf 6789149491433807593480) (lf 14161191059)) (node (lf 93091568025198314593222676) (lf 1144046259834699888) (lf 8781713136357328388164) (lf 93091568025198314593222676)) (node (lf 8929188018558074372242) (lf 8855247897879028072492) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144045712696983726) (lf 1130534357481406472) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7896026205551422750854) (lf 89620667170844) (lf 8707754992490189996044) (lf 7896026205551422750854)) (node (lf 1548467) (lf 918817891968090136) (lf 1548467) (lf 1548467)) (node (lf 104576584825608356753915930) (lf 7822338317239982850094) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13798732086116386390102) (lf 137998642118676) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1204363) (lf 3227913) (lf 1107986673805738040) (lf 1204363)) (node (lf 29140078338053) (lf 1135002774548742190) (lf 7674728330355460833316) (lf 29140078338053)) (node (lf 8412670172895966150788) (lf 7527091322972686172188) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 1144024264971190336) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 3440973) (lf 16845373528) (lf 13624270987)) (node (lf 846771849111306380) (lf 1135019267223158860) (lf 8560172056890246201400) (lf 846771849111306380)) (node (lf 44535388872717) (lf 8264952079822667284510) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 138552827412566) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626131) (lf 3375485) (lf 7674728314962298044424) (lf 99516339626131)) (node (lf 31339772698647) (lf 9297861658262689251352) (lf 9076843028238220197958) (lf 31339772698647)) (node (lf 134704470204565) (lf 109962706092076) (lf 134704470204565) (lf 134704470204565)) (node (lf 8657969257) (lf 1130504670935449612) (lf 8657969257) (lf 8657969257))) (node (node (lf 3825410057) (lf 774706001822973982) (lf 8560117990604973473806) (lf 3825410057)) (node (lf 4362575925) (lf 7896125281440327368728) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 8855446057362144362542) (lf 1810525) (lf 1810525)) (node (lf 9372058511608756486326) (lf 891797948437413910) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 9463472261) (lf 3162391) (lf 1130533261996294212) (lf 9463472261)) (node (lf 127005338427527) (lf 13087719478) (lf 9002947946860493013028) (lf 127005338427527)) (node (lf 44535120453701) (lf 109961632350236) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 1080980466318344256) (lf 6778560549) (lf 6778560549))) (node (node (lf 13758472325) (lf 3490135) (lf 1099009161364930670) (lf 13758472325)) (node (lf 1071961176664260774) (lf 16912449571) (lf 1044936275599753272) (lf 1071961176664260774)) (node (lf 130306960629957) (lf 109961766567966) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 9371954913417183887446) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230218758660702340) (lf 734172511369134104) (lf 936823497874341896) (lf 7822230218758660702340)) (node (lf 105015642742935) (lf 774702703086764056) (lf 1062963869859545168) (lf 105015642742935)) (node (lf 135804116164807) (lf 9298113870836938735660) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662547) (lf 1107970729880502284) (lf 16443662547) (lf 16443662547))) (node (node (lf 221203) (lf 963859941058854942) (lf 7674584206371291693076) (lf 221203)) (node (lf 1135011022027194524) (lf 9298167903037351002136) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 14832803997) (lf 8265042163909842763828) (lf 14832803997) (lf 14832803997)) (node (lf 2056427) (lf 891802896575283236) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1543626759) (lf 3326245) (lf 1062958374113345606) (lf 1543626759)) (node (lf 466981) (lf 117658683621440) (lf 8560118003799113007142) (lf 466981)) (node (lf 57730333810761) (lf 8265096193911231774748) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047274535) (lf 123158724870216) (lf 7047274535) (lf 7047274535))) (node (node (lf 783713206178758790) (lf 3514795) (lf 666607517547266056) (lf 783713206178758790)) (node (lf 12282405043) (lf 1144030866671910996) (lf 8560181070686570725444) (lf 12282405043)) (node (lf 12396716473473078755400) (lf 8855446048566051340318) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1957999) (lf 1130494775062216712) (lf 1957999) (lf 1957999))) (node (node (lf 87421443301511) (lf 13087473688) (lf 7305649320498383061004) (lf 87421443301511)) (node (lf 3825639449) (lf 7527082313574408159256) (lf 1071984263253835880) (lf 3825639449)) (node (lf 53332287332425) (lf 918829986595995694) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664576213) (lf 1130531059349127182) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 2080563215) (lf 94562295316515) (lf 1044916484390453268) (lf 2080563215)) (node (lf 17114325151) (lf 9371657643955939688476) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 900819985864589366) (lf 17114587295) (lf 17114587295)) (node (lf 115457101795695841518534718) (lf 1130512369261789222) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 155655) (lf 3219847) (lf 1130512370469748792) (lf 155655)) (node (lf 1297089473536032792) (lf 95668450885678) (lf 8560036937906308562980) (lf 1297089473536032792)) (node (lf 97926090784102505085681668) (lf 7895990175650529263644) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942183) (lf 8855401025763917086774) (lf 942183) (lf 942183))) (node (node (lf 10268778631) (lf 3227973) (lf 127553751547992) (lf 10268778631)) (node (lf 8633859947400709554314) (lf 1008916278633300040) (lf 1071947978161979430) (lf 8633859947400709554314)) (node (lf 1663051) (lf 783713200876404766) (lf 1663051) (lf 1663051)) (node (lf 16175145191) (lf 8855401037858544992332) (lf 16175145191) (lf 16175145191))) (node (node (lf 1220629) (lf 3195253) (lf 8560036922513145774088) (lf 1220629)) (node (lf 101716973625493) (lf 5829873772398985314328) (lf 1098986069808808004) (lf 101716973625493)) (node (lf 64327403610133) (lf 7896026213243641315372) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856946257) (lf 1130538755527983112) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 48929945346069) (lf 10940022812) (lf 1044912087954685964) (lf 48929945346069)) (node (lf 1564851) (lf 1008889885857677336) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 9298077843139431333934) (lf 2056413) (lf 2056413)) (node (lf 16577880247) (lf 1130533258775068692) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 7158066364012550996100) (lf 3195149) (lf 891820483057057819) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 900818886352986164) (lf 8781532974780047196196) (lf 125905692565637)) (node (lf 12027736542807803314182) (lf 8855256896282189807644) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990819) (lf 1008918473160097856) (lf 1990819) (lf 1990819))) (node (node (lf 42334217805837) (lf 3178833) (lf 1130534363923857512) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 14228414548) (lf 882806690624864312) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 8264961087021922041886) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792478797) (lf 139653010145376) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 99516339658901) (lf 3473789) (lf 8781532959386884407304) (lf 99516339658901)) (node (lf 65424633159703) (lf 6641539518842936737816) (lf 9076861042636729712710) (lf 65424633159703)) (node (lf 1098995421161226388) (lf 7822338316140471222316) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507192107217) (lf 1130512367516958732) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 84122774184073) (lf 819744752982736926) (lf 8560172033800502018062) (lf 84122774184073)) (node (lf 4094074925) (lf 117657945423896) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 9372026949020989390894) (lf 6510321693) (lf 6510321693)) (node (lf 16443580601) (lf 137998776336406) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 1130537660042870852) (lf 10000375941)) (node (lf 1035927981061849222) (lf 1135007172595253302) (lf 1062939679261392932) (lf 1035927981061849222)) (node (lf 48933703852103) (lf 112160655638556) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241445) (lf 1080981565829988416) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293049477) (lf 3277145) (lf 1130538762775740532) (lf 95118293049477)) (node (lf 385069) (lf 17046986878) (lf 101163660410936) (lf 385069)) (node (lf 8707800064226900869260) (lf 9298077834343338311710) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091597) (lf 9298240000213807661152) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47830836387863) (lf 878288798956634136) (lf 1098953083654438920) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 7822194189957278826520) (lf 1071984262045827160) (lf 9076653869361651925142)) (node (lf 1108007568553951430) (lf 9298167914032467279916) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9224480056519836713138) (lf 698140415144149006) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 1008893184392585246) (lf 747678907909849108) (lf 1269907)) (node (lf 8523358271) (lf 6346391615862070296604) (lf 8523358271) (lf 8523358271)) (node (lf 1826911) (lf 117659824472116) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658288700) (lf 1044925283906158628) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4764917767) (lf 3375413) (lf 1130537660177088582) (lf 4764917767)) (node (lf 7046897701) (lf 123151745310784) (lf 882796792335859750) (lf 7046897701)) (node (lf 114912455614661) (lf 9371909845535072895004) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986798631) (lf 7896161336625625464904) (lf 7986798631) (lf 7986798631))) (node (node (lf 14026907785) (lf 3178857) (lf 8707538817509052563464) (lf 14026907785)) (node (lf 16308953267) (lf 1080981571400237142) (lf 891820486949388356) (lf 16308953267)) (node (lf 16174948557) (lf 9372026940224896368670) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735787) (lf 1130511267736879112) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118207768879239) (lf 1008895936929988632) (lf 747674509863337996) (lf 118207768879239)) (node (lf 12416639157) (lf 8264952076524132401176) (lf 1099008060041363564) (lf 12416639157)) (node (lf 12691792317210438565960) (lf 1008901980485582894) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16980549813) (lf 1130534357884059662) (lf 16980549813) (lf 16980549813))) (node (node (lf 999903581552459926) (lf 918828892922937388) (lf 8781397859094644441110) (lf 999903581552459926)) (node (lf 8657575993) (lf 774704902110019612) (lf 8657575993) (lf 8657575993)) (node (lf 6510321753) (lf 963870381587300406) (lf 6510321753) (lf 6510321753)) (node (lf 1148555359906676926) (lf 137999850078246) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 101165472350264) (lf 1138821)) (node (lf 417827) (lf 918829992434565166) (lf 7305739405685070168100) (lf 417827)) (node (lf 117111747322053) (lf 9371729701549977747484) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 9371954895824997842998) (lf 1892581) (lf 1892581))) (node (node (lf 13490004101) (lf 3162439) (lf 130849266401307) (lf 13490004101)) (node (lf 7315234829) (lf 13690830915) (lf 1044926381605847078) (lf 7315234829)) (node (lf 13758980235) (lf 8264925058224903012382) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 9371954907919625748556) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46732801155093) (lf 3162487) (lf 7231952413996934955016) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 702645109048705048) (lf 1044943972181147718) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 11543248940) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584211049) (lf 1130481581190922252) (lf 7584211049) (lf 7584211049))) (node (node (lf 31337759301641) (lf 963859940924637212) (lf 6124994650483552600078) (lf 31337759301641)) (node (lf 1466539) (lf 7527172385566955733016) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 131953073193006) (lf 2056415) (lf 2056415)) (node (lf 16577781975) (lf 137998642446356) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483101701) (lf 3162383) (lf 936856485035114564) (lf 2483101701)) (node (lf 1026919682161262724) (lf 963869282075697204) (lf 891802892078989348) (lf 1026919682161262724)) (node (lf 118210990497927) (lf 918820090991345692) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 14227767360) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887797121271134789636) (lf 3391829) (lf 1130538761970434152) (lf 9887797121271134789636)) (node (lf 7449468967) (lf 14362001475) (lf 8707755016679445807160) (lf 7449468967)) (node (lf 100344827939109294114897932) (lf 918821190502973470) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 8265105231896812109908) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136316053) (lf 3383707) (lf 891787498916200456) (lf 117110136316053)) (node (lf 93696104730988573316399126) (lf 86871619387416) (lf 1098987169320435782) (lf 93696104730988573316399126)) (node (lf 52232775720983) (lf 116559775957036) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507124990184) (lf 137998105247756) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 828746454143238280) (lf 107212987432990) (lf 1044913185855569934) (lf 828746454143238280)) (node (lf 8389107757) (lf 139648178307096) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 918833285130879028) (lf 8389369933) (lf 8389369933)) (node (lf 135256306679992) (lf 1071941933532561430) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13221666949) (lf 3359007) (lf 107762542444612) (lf 13221666949)) (node (lf 2617548809) (lf 112155286855744) (lf 8781713118765142343716) (lf 2617548809)) (node (lf 48933166964745) (lf 9298077833243826683932) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547845) (lf 1135030259721961536) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 3391835) (lf 630578723212591112) (lf 1171471)) (node (lf 925743) (lf 1008922871206674499) (lf 9076861034940148318264) (lf 925743)) (node (lf 1712209) (lf 131951999451166) (lf 1712209) (lf 1712209)) (node (lf 139104127590573) (lf 698134917183275016) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47832446984199) (lf 83567380529176) (lf 1044909888931430408) (lf 47832446984199)) (node (lf 1515577) (lf 9371720692151699734552) (lf 1071986461069115480) (lf 1515577)) (node (lf 1108007568553853078) (lf 9372080991117006307372) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329300565) (lf 1130494775464869902) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 85837127663780156267462668) (lf 1134996726899245086) (lf 7305793440084505690132) (lf 85837127663780156267462668)) (node (lf 4228243487) (lf 7379409283991684235292) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 139650057355316) (lf 8523604055) (lf 8523604055)) (node (lf 1139548161054703804) (lf 1107975678689460260) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 138002668650576) (lf 11208302727)) (node (lf 860169) (lf 138549404860480) (lf 882796795020214310) (lf 860169)) (node (lf 114912455614601) (lf 9298239962830412316700) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 8265105225299742343240) (lf 15638257863) (lf 15638257863))) (node (node (lf 13959807116) (lf 3309929) (lf 7231862342004387381256) (lf 13959807116)) (node (lf 29140480991253) (lf 1080987068958376032) (lf 1044942872669519940) (lf 29140480991253)) (node (lf 16175079633) (lf 95669054717996) (lf 16175079633) (lf 16175079633)) (node (lf 140203907735727) (lf 1130517864806744072) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615985488007) (lf 1144003925751349272) (lf 8560117989505461846028) (lf 100615985488007)) (node (lf 499763) (lf 819738699360550936) (lf 499763) (lf 499763)) (node (lf 778333) (lf 7527172397661583638574) (lf 778333) (lf 778333)) (node (lf 139104664461525) (lf 1130504671472320532) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 4362330141) (lf 13087637548) (lf 8707745990788493377558) (lf 4362330141)) (node (lf 581699) (lf 7822194192156302082076) (lf 581699) (lf 581699)) (node (lf 8657838161) (lf 109963377180726) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841345) (lf 1130533259983028262) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1062950677531951160) (lf 1138823)) (node (lf 1466531) (lf 954870335063883822) (lf 8707691955289546227748) (lf 1466531)) (node (lf 8412670172896167502018) (lf 8264952078723155656732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 954873077803057216) (lf 1876131) (lf 1876131))) (node (node (lf 9597722763) (lf 3293511) (lf 138005219033176) (lf 9597722763)) (node (lf 130303739125901) (lf 963882476215304259) (lf 1098969577134391334) (lf 130303739125901)) (node (lf 59928820162635) (lf 810734798640676894) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449976939) (lf 123159530176596) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840614172431630340) (lf 3342711) (lf 8707691939896383438856) (lf 83418980840614172431630340)) (node (lf 9002857884217955877012) (lf 7822122132363240767512) (lf 108860241805382) (lf 9002857884217955877012)) (node (lf 134704470319301) (lf 1080958476085624876) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129722695761) (lf 738675560435449868) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3825410069) (lf 1080953531236483100) (lf 738668412804562958) (lf 3825410069)) (node (lf 2056363) (lf 8855337958876459368472) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 8265096203806836424750) (lf 1728667) (lf 1728667)) (node (lf 140204310421687) (lf 828747553654112278) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630618117) (lf 3293455) (lf 138001863344196) (lf 4630618117)) (node (lf 56628540203047) (lf 1080962874132160564) (lf 891802894763343908) (lf 56628540203047)) (node (lf 1035937878814244998) (lf 1008892084880932892) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315693637) (lf 16912449600) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049483) (lf 3539285) (lf 1130537662727225452) (lf 95118293049483)) (node (lf 131403384971407) (lf 15033983072) (lf 936849883469054008) (lf 131403384971407)) (node (lf 130305886871693) (lf 1008893184392560670) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873101) (lf 9371954912317672259668) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117110136283269) (lf 3506559) (lf 9002902895471056437256) (lf 117110136283269)) (node (lf 135802102669479) (lf 8855148807692109463576) (lf 8781695128555888640080) (lf 135802102669479)) (node (lf 65426780905495) (lf 138550008840236) (lf 65426780905495) (lf 65426780905495)) (node (lf 132506990739664) (lf 1071941932861472780) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 101165338640520) (lf 10603749406) (lf 1044913187466313742) (lf 101165338640520)) (node (lf 16980091061) (lf 8855401009271242670104) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 1008905279020466228) (lf 16980386013) (lf 16980386013)) (node (lf 1040507) (lf 137998776664086) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1006706695) (lf 3277089) (lf 108862053744710) (lf 1006706695)) (node (lf 860199) (lf 1597504) (lf 1071946879858491428) (lf 860199)) (node (lf 44535120437257) (lf 131951865233436) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 1144052852273938496) (lf 1892455) (lf 1892455))) (node (node (lf 11745222795) (lf 3318163) (lf 6789068426640514777096) (lf 11745222795)) (node (lf 7583834157) (lf 1080980471888609364) (lf 1098979472739041336) (lf 7583834157)) (node (lf 62128917192777) (lf 8855392005370522796062) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855504637150434525356) (lf 1130484879457419272) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 84023517546408279848181766) (lf 918817891968114712) (lf 1071931486695702536) (lf 84023517546408279848181766)) (node (lf 4362543159) (lf 8264925054926368129048) (lf 134149009473624) (lf 4362543159)) (node (lf 48934106603545) (lf 100067235512366) (lf 48934106603545) (lf 48934106603545)) (node (lf 13724904574675183108148) (lf 1130511268139532302) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 990895282651873428) (lf 1144001175226966046) (lf 7674737328758622568468) (lf 990895282651873428)) (node (lf 12819292319) (lf 7895918118056491204636) (lf 12819292319) (lf 12819292319)) (node (lf 17114603743) (lf 8855401024664405458996) (lf 17114603743) (lf 17114603743)) (node (lf 2089087) (lf 1130504672680280102) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355835527) (lf 3359035) (lf 1130533262801600592) (lf 13355835527)) (node (lf 3020251147) (lf 139646432993344) (lf 9002902911963730853926) (lf 3020251147)) (node (lf 128106595131529) (lf 7527046288075924013086) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 9298239987019668127816) (lf 16040911015) (lf 16040911015))) (node (node (lf 1543675923) (lf 3260781) (lf 8560027915313891016712) (lf 1543675923)) (node (lf 64324987297813) (lf 1144037459110920259) (lf 107760730177604) (lf 64324987297813)) (node (lf 16309199059) (lf 810742495222071340) (lf 16309199059) (lf 16309199059)) (node (lf 9372026984762366017710) (lf 1130531058946473992) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7895918115861830975622) (lf 774708756574732316) (lf 7305793435686459179020) (lf 7895918115861830975622)) (node (lf 417835) (lf 8264961083723387158552) (lf 417835) (lf 417835)) (node (lf 778323) (lf 8855337970971087274030) (lf 778323) (lf 778323)) (node (lf 9298262528114529304756) (lf 936833944576983060) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 6510092319) (lf 1008900880973979692) (lf 8707908120375079010326) (lf 6510092319)) (node (lf 1630403) (lf 9297933718055750565916) (lf 1630403) (lf 1630403)) (node (lf 15101313244) (lf 7896125297933001785398) (lf 15101313244) (lf 15101313244)) (node (lf 70926889525345) (lf 1130537658029604902) (lf 70926889525345) (lf 70926889525345)))))) (node (node (node (node (node (lf 155653) (lf 3162371) (lf 882806692436803640) (lf 155653)) (node (lf 1297071879068287000) (lf 1135014320024813612) (lf 7231871364596804927524) (lf 1297071879068287000)) (node (lf 55531042086981) (lf 7527055294175667142684) (lf 55531042086981) (lf 55531042086981)) (node (lf 876645) (lf 139650191573046) (lf 876645) (lf 876645))) (node (node (lf 1122313) (lf 3547567) (lf 114357799878683) (lf 1122313)) (node (lf 11745452171) (lf 954873085252239432) (lf 936839990548758566) (lf 11745452171)) (node (lf 1044945627757707400) (lf 8855211861385427648542) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1908841) (lf 8265096220299510841420) (lf 1908841) (lf 1908841))) (node (node (lf 12013723795) (lf 3285391) (lf 7231871349203642138632) (lf 12013723795)) (node (lf 101716973740197) (lf 1144052854756982908) (lf 9076861041537218084932) (lf 101716973740197)) (node (lf 1744981) (lf 9297969755648862617644) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 1098963530357309448) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 85766403784732) (lf 891789700623810572) (lf 1253401)) (node (lf 1548459) (lf 10201071640) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 7896125293534955274286) (lf 1827037) (lf 1827037)) (node (lf 13798700558169410289718) (lf 1044920335634071572) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1597579) (lf 3260681) (lf 1130538758749208632) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 1144009973803499566) (lf 882795692824231972) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 100066027552796) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 13690830912) (lf 1990891) (lf 1990891))) (node (node (lf 7453250302387237781643) (lf 3457357) (lf 1062977065811017832) (lf 7453250302387237781643)) (node (lf 1062952877763674276) (lf 1135019264605519939) (lf 8707746009480191049784) (lf 1062952877763674276)) (node (lf 59928820162573) (lf 8855247890182446678046) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 139652339056726) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670547) (lf 3391869) (lf 882780299661443080) (lf 117108525670547)) (node (lf 65424767508519) (lf 9371648634557661675544) (lf 1044943973791891526) (lf 65424767508519)) (node (lf 1098999269653364932) (lf 7896107278036934131756) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7584161873) (lf 882790748511567884) (lf 7584161873) (lf 7584161873))) (node (node (lf 5972893705) (lf 878296495940796446) (lf 828740405352136718) (lf 5972893705)) (node (lf 4362575917) (lf 9298077831044803428376) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 9298167915131978907694) (lf 6510321749) (lf 6510321749)) (node (lf 16577896681) (lf 1130512368188047382) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 10000343173) (lf 3277079) (lf 1071964473856475204) (lf 10000343173)) (node (lf 819750800901554310) (lf 954863182198366262) (lf 9076734923155465437220) (lf 819750800901554310)) (node (lf 48933166964805) (lf 7896107269240841109532) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906709733) (lf 1135023662652096576) (lf 15906709733) (lf 15906709733))) (node (node (lf 11611119757) (lf 3178841) (lf 1130537662861443182) (lf 11611119757)) (node (lf 1071952929991475342) (lf 16912769148) (lf 1062950674377670712) (lf 1071952929991475342)) (node (lf 130305886822541) (lf 112160789856286) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091621) (lf 9298239994716249522262) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7822230220957683957892) (lf 878287699444989976) (lf 1044909887320686600) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 7379472332187444281368) (lf 1071971069114302544) (lf 135801968320663)) (node (lf 135804653068487) (lf 8265105209906579554348) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662515) (lf 1130538755796418572) (lf 16443662515) (lf 16443662515))) (node (node (lf 221195) (lf 963857187447791646) (lf 738671708655091732) (lf 221195)) (node (lf 1564735) (lf 9371954879332323426328) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 8855337974269622157364) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 1130512369127571492) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617368583) (lf 3162407) (lf 1130533262130511942) (lf 2617368583)) (node (lf 303113) (lf 117653516083264) (lf 9002839861568947552294) (lf 303113)) (node (lf 48933703852041) (lf 9371900838335818137628) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927751) (lf 131954818023496) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722761) (lf 3162467) (lf 8559955857719852957704) (lf 9597722761)) (node (lf 12148170899) (lf 1008923975214694486) (lf 8707755023276515573828) (lf 12148170899)) (node (lf 132505178579145) (lf 9298167906335885885470) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826572574827) (lf 828747552714588168) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 100615985504407) (lf 954846689523949592) (lf 7674584201973245181964) (lf 100615985504407)) (node (lf 4362543129) (lf 98966247473176) (lf 9076870070726705397868) (lf 4362543129)) (node (lf 53332287332377) (lf 11677466670) (lf 53332287332377) (lf 53332287332377)) (node (lf 139104664576181) (lf 1062934733740933134) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86441664369572064459407374) (lf 94568939257900) (lf 9076861015148939018260) (lf 86441664369572064459407374)) (node (lf 1144019320927797406) (lf 6420241642551826022428) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1144037465621446814) (lf 918834384642506806) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1148555360443678942) (lf 936839992360697894) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 155659) (lf 3260675) (lf 936849887965347896) (lf 155659)) (node (lf 303139) (lf 95662008434734) (lf 8707610890496253411364) (lf 303139)) (node (lf 97926681079912863791333380) (lf 8264925057125391384604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843811) (lf 9371909859828724056118) (lf 843811) (lf 843811))) (node (node (lf 13490004103) (lf 3260741) (lf 138004279394392) (lf 13490004103)) (node (lf 1417261) (lf 1008916280780783688) (lf 1098969576328855590) (lf 1417261)) (node (lf 7181279307) (lf 95668115193886) (lf 7181279307) (lf 7181279307)) (node (lf 132506789404873) (lf 9371909871923351961676) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 29138736029715) (lf 3277173) (lf 8707610875103090622472) (lf 29138736029715)) (node (lf 134702591025317) (lf 6346382606463792283672) (lf 936857580050448454) (lf 134702591025317)) (node (lf 64327135043605) (lf 8264961094718503436332) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211053) (lf 85221279006728) (lf 7584211053) (lf 7584211053))) (node (node (lf 1677910025) (lf 10469531676) (lf 8781713105571002810380) (lf 1677910025)) (node (lf 1564843) (lf 1080947480969347096) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 116559910174766) (lf 1810587) (lf 1810587)) (node (lf 17114783975) (lf 1130537656821645332) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1089541) (lf 3244301) (lf 891820488761327684) (lf 1089541)) (node (lf 810742502000967812) (lf 918833290969448500) (lf 9002893903664964468772) (lf 810742502000967812)) (node (lf 98531217821732469624815622) (lf 9297978754052024352796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1597603) (lf 1080976068271767616) (lf 1597603) (lf 1597603))) (node (node (lf 9887652997285959254020) (lf 3211601) (lf 1099005862830047336) (lf 9887652997285959254020)) (node (lf 1062952877763625100) (lf 14227767363) (lf 7674737348549831868472) (lf 1062952877763625100)) (node (lf 100344827885064449117683724) (lf 8855256897381701435422) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930637) (lf 138554572243056) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108525703317) (lf 3506557) (lf 9002893888271801679880) (lf 117108525703317)) (node (lf 93694038668630720082395158) (lf 711652308303462424) (lf 1062958372301406278) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 7896125292435443646508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192074449) (lf 936833944040112140) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 101715094462613) (lf 819741998096760862) (lf 891790797451083790) (lf 101715094462613)) (node (lf 4094074909) (lf 123155503644696) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 9372080992216517935150) (lf 6241820749) (lf 6241820749)) (node (lf 16510779624) (lf 1044920335768289302) (lf 16510779624) (lf 16510779624)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 1107993270875504708) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 1135007169977540662) (lf 1098968476817227812) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 7822338307344378200092) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443613413) (lf 1135024762163740736) (lf 16443613413) (lf 16443613413))) (node (node (lf 112710479093893) (lf 3293529) (lf 134149009473563) (lf 112710479093893)) (node (lf 4362461229) (lf 17046683715) (lf 1044936277210497080) (lf 4362461229)) (node (lf 8707854109071898132620) (lf 116558836432926) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091565) (lf 9372026976508780085344) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47832447000599) (lf 774708756306296856) (lf 74775381344264) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 7895981166252251250712) (lf 1099005860212703320) (lf 9076626847213796245654)) (node (lf 999917328870719638) (lf 9371954890327439704108) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007157) (lf 1130485979371716622) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 1008913529518686238) (lf 828743701202665492) (lf 1269899)) (node (lf 4228309039) (lf 6420178592157042720796) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 123157382692916) (lf 6510338135) (lf 6510338135)) (node (lf 114852675792889672121417788) (lf 1062939682415673380) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 1130538759688732742) (lf 4765048839)) (node (lf 7046733833) (lf 123158389325888) (lf 8560172046994641551398) (lf 7046733833)) (node (lf 128106595147973) (lf 8855446047466539712540) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 8265096218100487585864) (lf 6912794663) (lf 6912794663))) (node (node (lf 9530605704) (lf 3211625) (lf 9076473698983914684424) (lf 9530605704)) (node (lf 16308920467) (lf 1135024764781297750) (lf 936856480538820676) (lf 16308920467)) (node (lf 132506252353737) (lf 9372080983420424912926) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192090799) (lf 891797947497889800) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782161559) (lf 1008913529116033048) (lf 7231952416195958210572) (lf 118209782161559)) (node (lf 12416639129) (lf 8855247886883911794712) (lf 1099009159552991342) (lf 12416639129)) (node (lf 12691760790363645214744) (lf 1080959575597252654) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16443547861) (lf 1130538755930636302) (lf 16443547861) (lf 16443547861))) (node (node (lf 999903581552459918) (lf 918841537910636588) (lf 8560117995003019984918) (lf 999903581552459918)) (node (lf 1056833) (lf 7379472334386467536924) (lf 1056833) (lf 1056833)) (node (lf 70925010280529) (lf 1008906378532094006) (lf 70925010280529) (lf 70925010280529)) (node (lf 9408965512754617893054) (lf 1044926383417786406) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 138001058037816) (lf 1204357)) (node (lf 1351843) (lf 11678277678) (lf 7674674287159932289060) (lf 1351843)) (node (lf 112713432342661) (lf 810733699129049116) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 9372026953419035902006) (lf 1925349) (lf 1925349))) (node (node (lf 13490135177) (lf 3211591) (lf 138004682096728) (lf 13490135177)) (node (lf 90673421238057828838834188) (lf 13691805772) (lf 9003074048749571244070) (lf 90673421238057828838834188)) (node (lf 1053954476615417994) (lf 8855220868584682405918) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15638241481) (lf 9298239989218691383372) (lf 15638241481) (lf 15638241481))) (node (node (lf 46732801187861) (lf 3252619) (lf 7305739390291907379208) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 7379400274593406222360) (lf 1062958370959065158) (lf 9002857885867424759972)) (node (lf 102762974708232082422267924) (lf 954857684640202796) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8657969263) (lf 698139315498287116) (lf 8657969263) (lf 8657969263))) (node (node (lf 48929945346057) (lf 963856087936163868) (lf 8781325797102559870990) (lf 48929945346057)) (node (lf 1466523) (lf 109961363914776) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 138550143057966) (lf 1826971) (lf 1826971)) (node (lf 16577781943) (lf 738675561106538518) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630585349) (lf 3211535) (lf 1130517868833275972) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 1008905283517022260) (lf 8560181053094384680996) (lf 8412526040113556504708)) (node (lf 127008023044231) (lf 10469507100) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852597349) (lf 14362001472) (lf 7852597349) (lf 7852597349))) (node (node (lf 10537246859) (lf 3424597) (lf 138004279591016) (lf 10537246859)) (node (lf 7449468943) (lf 14362894422) (lf 8781541992974418231352) (lf 7449468943)) (node (lf 114912724082829) (lf 10603724830) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016824881924623630630956) (lf 8855401042256591503444) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 99516339626117) (lf 3408255) (lf 8560181037701221892104) (lf 99516339626117)) (node (lf 101717107957927) (lf 7822131139562495524888) (lf 1044949469739286608) (lf 101717107957927)) (node (lf 65426915254343) (lf 117659287601196) (lf 65426915254343) (lf 65426915254343)) (node (lf 1085498367919587536) (lf 1044920335097200652) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 84122707067016) (lf 918821190502998046) (lf 1071934784022446094) (lf 84122707067016)) (node (lf 8389107741) (lf 7896161310237346398232) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 12080119860) (lf 8389369885) (lf 8389369885)) (node (lf 16510681272) (lf 1130534358420930582) (lf 16510681272) (lf 16510681272)))) (node (node (node (lf 13221798021) (lf 3440927) (lf 138001863671876) (lf 13221798021)) (node (lf 7046750245) (lf 112163272884288) (lf 9003074047650059616292) (lf 7046750245)) (node (lf 57729259986953) (lf 116558702215196) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 1144037459110920256) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961448981879698046982) (lf 3440987) (lf 5534689829625983565832) (lf 9961448981879698046982)) (node (lf 7583834159) (lf 1008922877850550356) (lf 1062950675720011832) (lf 7583834159)) (node (lf 53331750395977) (lf 138549069316126) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127393965) (lf 1130480481410842632) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84022336846697872777953286) (lf 107212584779800) (lf 9003074032256896827400) (lf 84022336846697872777953286)) (node (lf 35737953558581) (lf 783709902341521432) (lf 1108015258624950360) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 98967723868206) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329300533) (lf 828747553117241358) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 103914386137229) (lf 1134993975838007326) (lf 7674728321559367811092) (lf 103914386137229)) (node (lf 8523341871) (lf 7526983236581629083676) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 7896161325630509187124) (lf 6376054815) (lf 6376054815)) (node (lf 1139548161054572732) (lf 90170356400164) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 1044949473161969744) (lf 13355786375)) (node (lf 7046897673) (lf 138546787147840) (lf 891803991590617126) (lf 7046897673)) (node (lf 128106595147913) (lf 9372080982320913285148) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 8855401035659521736776) (lf 15638257831) (lf 15638257831))) (node (node (lf 13959807112) (lf 3178861) (lf 7305649318299359805448) (lf 13959807112)) (node (lf 31339638464533) (lf 1135030262339436640) (lf 1062957271447437380) (lf 31339638464533)) (node (lf 1080987069898653896) (lf 7822203208151649861676) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 140203773485231) (lf 85221278679048) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118208171532423) (lf 1143997876692082712) (lf 8707691942095406694412) (lf 118208171532423)) (node (lf 499739) (lf 7527091320773662916632) (lf 499739) (lf 499739)) (node (lf 761939) (lf 109962840309806) (lf 761939) (lf 761939)) (node (lf 139104664461493) (lf 882790749048438804) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6509813789) (lf 954857684640227372) (lf 8560181045397803286550) (lf 6509813789)) (node (lf 614467) (lf 7895981168451274506268) (lf 614467) (lf 614467)) (node (lf 106390194929471084095537232) (lf 8265042165009354391606) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 70927023743073) (lf 1071947981182058534) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1130533261190987832) (lf 1204359)) (node (lf 1351717) (lf 1008901984982138926) (lf 9002839860469435924516) (lf 1351717)) (node (lf 7822338331541218279556) (lf 8855247889082935050268) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 963880277192015936) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3342663) (lf 8590655515) (lf 11476770955)) (node (lf 103915460010125) (lf 1008918473160097859) (lf 7305793459875714990136) (lf 103915460010125)) (node (lf 44535388921869) (lf 7527082316872943042590) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960235) (lf 131955623329876) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657363) (lf 3449251) (lf 9002839845076273135624) (lf 86321931657363)) (node (lf 9002857885867424645268) (lf 7895909108658213191704) (lf 8707908146763358076998) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 1135001672419377196) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584194665) (lf 747682759690207244) (lf 7584194665) (lf 7584194665))) (node (node (lf 5972893717) (lf 1080971123422527516) (lf 7674593210272011567118) (lf 5972893717)) (node (lf 2056347) (lf 9298059816646293913624) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 8855392014166615818286) (lf 2056395) (lf 2056395)) (node (lf 140204310323415) (lf 1130504671606538262) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 4630683653) (lf 3391763) (lf 1044942876092203076) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1144013269854871604) (lf 936838888352776228) (lf 88859811120685952352403462)) (node (lf 8486466154191170060422) (lf 1080949679992602652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693605) (lf 17046683712) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093899) (lf 3359063) (lf 1108015261108060268) (lf 112710479093899)) (node (lf 131404458746023) (lf 16107462768) (lf 8707800052675719594040) (lf 131404458746023)) (node (lf 130306155323589) (lf 1080950779504230430) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 9298239993616737894484) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 6641530511650192507012) (lf 3539327) (lf 891787501600555016) (lf 6641530511650192507012)) (node (lf 135802102669463) (lf 9297870665461944008728) (lf 1044949471350030416) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 139649520484396) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1990771) (lf 1130534357749841932) (lf 1990771) (lf 1990771))) (node (node (lf 101165338624136) (lf 13087522846) (lf 9076861011850404134926) (lf 101165338624136)) (node (lf 12684992669) (lf 9298122867041077215256) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 1080962874132135988) (lf 15101304989) (lf 15101304989)) (node (lf 2072827) (lf 747687708499165220) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1543577607) (lf 3326241) (lf 138001997561926) (lf 1543577607)) (node (lf 3825524745) (lf 116559171977280) (lf 1098968477622763556) (lf 3825524745)) (node (lf 57730333745221) (lf 138548935098396) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944167) (lf 112163608428616) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671480967) (lf 3375457) (lf 7231790284410349322248) (lf 10671480967)) (node (lf 925761) (lf 1135023662652096579) (lf 1107986671993798712) (lf 925761)) (node (lf 1513262256791060552) (lf 9298113863140357341214) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 9298240007368015970476) (lf 698140414741495816) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 87421443301523) (lf 918841536568459288) (lf 1098953084459974664) (lf 87421443301523)) (node (lf 3825655833) (lf 6715425574329711493144) (lf 8781713156148537688168) (lf 3825655833)) (node (lf 53332287348809) (lf 7896026214343152943150) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980549875) (lf 1130512367651176462) (lf 16980549875) (lf 16980549875))) (node (node (lf 990895282651873420) (lf 783720904101576748) (lf 891794095985967124) (lf 990895282651873420)) (node (lf 17114325175) (lf 8264852999531353325596) (lf 17114325175) (lf 17114325175)) (node (lf 15101321375) (lf 8855446060660679245876) (lf 15101321375) (lf 15101321375)) (node (lf 70927023792239) (lf 882796796832153638) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 11208417415) (lf 3391803) (lf 1130534362313244752) (lf 11208417415)) (node (lf 7181033515) (lf 918844288233209928) (lf 891803994274971686) (lf 7181033515)) (node (lf 128107132035209) (lf 94568603549726) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781959) (lf 9372026963314640552008) (lf 16577781959) (lf 16577781959))) (node (node (lf 82814444134824463330082835) (lf 3309933) (lf 8707601867903835865096) (lf 82814444134824463330082835)) (node (lf 93089501971846011145191444) (lf 1135039058432458864) (lf 8707908145663846449220) (lf 93089501971846011145191444)) (node (lf 14295916691) (lf 7527082324569524437036) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317913796782) (lf 1062934733338279944) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7896026205551489900690) (lf 878296495806578716) (lf 882782498684698636) (lf 7896026205551489900690)) (node (lf 417819) (lf 8855256894083166552088) (lf 417819) (lf 417819)) (node (lf 778315) (lf 9298059828740921819182) (lf 778315) (lf 778315)) (node (lf 2023543) (lf 936830094608564244) (lf 2023543) (lf 2023543))) (node (node (lf 4362313753) (lf 1008913530458210348) (lf 8781695096670051434518) (lf 4362313753)) (node (lf 1663171) (lf 9371720694350722990108) (lf 1663171) (lf 1663171)) (node (lf 123709958095056) (lf 8265060179407863906358) (lf 123709958095056) (lf 123709958095056)) (node (lf 70926889525313) (lf 1107976778201088038) (lf 70926889525313) (lf 70926889525313)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 1130511270958104632) (lf 286725)) (node (lf 1297089471254331416) (lf 1144008871808360492) (lf 7674593222366639472676) (lf 1297089471254331416)) (node (lf 46734412128261) (lf 95667980976156) (lf 46734412128261) (lf 46734412128261)) (node (lf 942181) (lf 8855392018564662329398) (lf 942181) (lf 942181))) (node (node (lf 4899151881) (lf 3178821) (lf 114359612211280) (lf 4899151881)) (node (lf 15772016811) (lf 963880282359513160) (lf 1044926379995103270) (lf 15772016811)) (node (lf 1044949476249747592) (lf 9297933719155262193694) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7584161865) (lf 8855392030659290234956) (lf 7584161865) (lf 7584161865))) (node (node (lf 14161207443) (lf 3309935) (lf 7305658325498614562824) (lf 14161207443)) (node (lf 134702322573461) (lf 1144052852273938499) (lf 1062957272789778500) (lf 134702322573461)) (node (lf 64327403610181) (lf 819749694476828716) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946281) (lf 1130537656016338952) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677910037) (lf 107212853215260) (lf 1044912086343942156) (lf 1677910037)) (node (lf 1548443) (lf 954846689523925016) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 8265060175009817395246) (lf 1810643) (lf 1810643)) (node (lf 17114783987) (lf 1130531059751780372) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1335443) (lf 3326217) (lf 101165472677944) (lf 1335443)) (node (lf 99517413499013) (lf 98966985769012) (lf 8560172045895129923620) (lf 99517413499013)) (node (lf 12027736550504451858498) (lf 7896026204447548293148) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1925315) (lf 954875276826345536) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3490125) (lf 1130533264412213352) (lf 1155085)) (node (lf 1062944631225090188) (lf 1144026463994478659) (lf 8781532985775163473976) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 9297969747952281223198) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 131956428636256) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283283) (lf 3416479) (lf 8560172030501967134728) (lf 117110136283283)) (node (lf 65424767508503) (lf 6346391613663047041048) (lf 8781713137456840015942) (lf 65424767508503)) (node (lf 990909030104334484) (lf 8855337969871575646252) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8657969233) (lf 1130511268005314572) (lf 8657969233) (lf 8657969233))) (node (node (lf 5973155865) (lf 783715955963707422) (lf 7305793436785970806798) (lf 5973155865)) (node (lf 4362575901) (lf 9371864807339775852568) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 9371954891426951331886) (lf 6510321741) (lf 6510321741)) (node (lf 16577896633) (lf 1130517865746268182) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 11074084997) (lf 3326231) (lf 1130534361507938372) (lf 11074084997)) (node (lf 1035927981531652258) (lf 1008906378532118582) (lf 936838891037130788) (lf 1035927981531652258)) (node (lf 57729259987013) (lf 8265042150715703230492) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 1144030862041055296) (lf 16443580645) (lf 16443580645))) (node (node (lf 13758603405) (lf 3211609) (lf 1130538762373087342) (lf 13758603405)) (node (lf 1071961176664260750) (lf 16912449603) (lf 1071957873766629432) (lf 1071961176664260750)) (node (lf 8707854109071898132676) (lf 8265060166213724373022) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823949) (lf 9372026971011221946454) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7822230220957885309060) (lf 734173610880778264) (lf 1062924286098604040) (lf 7822230220957885309060)) (node (lf 7010591510958326464662) (lf 7527046284777389129752) (lf 1098992666878574672) (lf 7010591510958326464662)) (node (lf 122609976533143) (lf 9371909854331165917228) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880275) (lf 85221547442188) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286299) (lf 963877533244899358) (lf 738671711339446292) (lf 1286299)) (node (lf 4362592311) (lf 9372026936926361485336) (lf 4362592311) (lf 4362592311)) (node (lf 14832738461) (lf 8855355988668131672116) (lf 14832738461) (lf 14832738461)) (node (lf 70926889558125) (lf 936838892849070116) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4764852231) (lf 3457325) (lf 1130534361642156102) (lf 4764852231)) (node (lf 860197) (lf 117660831105088) (lf 828753599491670054) (lf 860197)) (node (lf 57729796874249) (lf 8265105201110486532124) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 138551887888456) (lf 7449927719) (lf 7449927719))) (node (node (lf 14026924173) (lf 3195235) (lf 9002677715489687502856) (lf 14026924173)) (node (lf 16308936883) (lf 1008923977362178134) (lf 8781541999571487998020) (lf 16308936883)) (node (lf 14027432137) (lf 9371954882630858309662) (lf 14027432137) (lf 14027432137)) (node (lf 69826572574767) (lf 1130504670667014152) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118208171548823) (lf 963859940656201752) (lf 738667310608580620) (lf 118208171548823)) (node (lf 11511056563710617616408) (lf 7822230218754297856024) (lf 1071986462277091436) (lf 11511056563710617616408)) (node (lf 48933972287513) (lf 954858784151830574) (lf 48933972287513) (lf 48933972287513)) (node (lf 16980549861) (lf 1130533258372415502) (lf 16980549861) (lf 16980549861))) (node (node (lf 855771350710796430) (lf 94562496806956) (lf 7674584207470803320854) (lf 855771350710796430)) (node (lf 532537) (lf 6641602571436743295004) (lf 532537) (lf 532537)) (node (lf 1843297) (lf 12214337590) (lf 1843297) (lf 1843297)) (node (lf 1148555360443678910) (lf 1130517866820010022) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 1130517868027969592) (lf 77978150488493595035746308)) (node (lf 319523) (lf 107214061174830) (lf 747687706687225892) (lf 319523)) (node (lf 97926681115941660810297348) (lf 8855220867485170778140) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 8855446061760190873654) (lf 942187) (lf 942187))) (node (node (lf 110511187370119) (lf 3293509) (lf 129752774836312) (lf 110511187370119)) (node (lf 3020201997) (lf 1080973869248479267) (lf 91268055760934) (lf 3020201997)) (node (lf 5167996939) (lf 7822203200455068467230) (lf 5167996939) (lf 5167996939)) (node (lf 15638257865) (lf 8855446073854818779212) (lf 15638257865) (lf 15638257865))) (node (node (lf 29139004497941) (lf 3309941) (lf 9002758780282980319240) (lf 29139004497941)) (node (lf 134702591025301) (lf 6641530511643681980440) (lf 8560226107782356140102) (lf 134702591025301)) (node (lf 102762974726248130400632900) (lf 900814488306450476) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926084202601) (lf 137997837139976) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 3825410071) (lf 13087506460) (lf 9076861010750892507148) (lf 3825410071)) (node (lf 1564827) (lf 1134990677303099416) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 117659421818926) (lf 1827027) (lf 1827027)) (node (lf 17114783959) (lf 1130538756333289492) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 872488965) (lf 3260685) (lf 891820486613844036) (lf 872488965)) (node (lf 1026919682631049378) (lf 918833285130903604) (lf 882795695508586532) (lf 1026919682631049378)) (node (lf 12027736550504384708614) (lf 9371765730346996776988) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8929278100447367282850) (lf 1135019264605519936) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9887797112474035109892) (lf 3244369) (lf 1130537662458789992) (lf 9887797112474035109892)) (node (lf 1433647) (lf 14228676692) (lf 891813887195267128) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 9297978755151535980574) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 139654083887216) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516071190661) (lf 3539325) (lf 882780302345797640) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 7379409281792660979736) (lf 9076870049835984470086) (lf 93696104730989123407855654)) (node (lf 1098999269653250196) (lf 8265060173910305767468) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 132507057856721) (lf 1130517865075179532) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 101715094462601) (lf 89620801388574) (lf 8560181040999756775438) (lf 101715094462601)) (node (lf 8389107765) (lf 131951596797976) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 8264961099116549947444) (lf 8389369941) (lf 8389369941)) (node (lf 135256306679992) (lf 1130531059885998102) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 13221601413) (lf 3490077) (lf 1130538759554515012) (lf 13221601413)) (node (lf 319525) (lf 109955995164736) (lf 90168544133156) (lf 319525)) (node (lf 44535120453641) (lf 8265060165114212745244) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676933) (lf 1144031961552699456) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552966797) (lf 3342681) (lf 138005084897396) (lf 112711552966797)) (node (lf 7583686701) (lf 17047249022) (lf 8781713129760258621496) (lf 7583686701)) (node (lf 8707854107422429315212) (lf 117658348077086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 9372081019704308629600) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832446984211) (lf 774702703288090648) (lf 8707908112678497615880) (lf 47832446984211)) (node (lf 9076653869361651826838) (lf 8264916047727113371672) (lf 1108013059601662040) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 9298239971626505338924) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329415253) (lf 738675560569667598) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1286173) (lf 1080953531370700830) (lf 8560117993903508357140) (lf 1286173)) (node (lf 4228309023) (lf 6641539521041959993372) (lf 4228309023) (lf 4228309023)) (node (lf 8523620447) (lf 131953475846196) (lf 8523620447) (lf 8523620447)) (node (lf 114852565098911132447113276) (lf 1071946881670430756) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9597689991) (lf 3506485) (lf 138001997889606) (lf 9597689991)) (node (lf 466953) (lf 131952334995520) (lf 8707745999584586399782) (lf 466953)) (node (lf 110514274869385) (lf 9298167905236374257692) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 8855392028460266979400) (lf 16040927463) (lf 16040927463))) (node (node (lf 114358739894408) (lf 3228009) (lf 6125057697579801018376) (lf 114358739894408)) (node (lf 8929043885775664726162) (lf 1144031961552699459) (lf 8560226106682844512324) (lf 8929043885775664726162)) (node (lf 15101206729) (lf 783720897457799212) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735783) (lf 1130512367248523272) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 100615985488019) (lf 1080953530968047640) (lf 7305739392490930634764) (lf 100615985488019)) (node (lf 12416622745) (lf 9297969744653746339864) (lf 12416622745) (lf 12416622745)) (node (lf 12691792317210438467608) (lf 1135002771931004974) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16443547829) (lf 747682760227078164) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140077751713934) (lf 11544059948) (lf 8781478923887937257494) (lf 8191210140077751713934)) (node (lf 1597507) (lf 7527046286976412385308) (lf 1597507) (lf 1597507)) (node (lf 6510288977) (lf 1080963973643763766) (lf 6510288977) (lf 6510288977)) (node (lf 70927023841393) (lf 1130531060959739942) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1044936279022436408) (lf 1335429)) (node (lf 1368227) (lf 11677491246) (lf 828752497295687716) (lf 1368227)) (node (lf 117111478853765) (lf 98966515908636) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 918844280247222336) (lf 1990885) (lf 1990885))) (node (node (lf 900803497552822404) (lf 3227975) (lf 134150821412952) (lf 900803497552822404)) (node (lf 95119232770189) (lf 954875276826345539) (lf 9076861025044543668262) (lf 95119232770189)) (node (lf 1679437) (lf 9297942726354516951070) (lf 1679437) (lf 1679437)) (node (lf 16175145161) (lf 9372026965513663807564) (lf 16175145161) (lf 16175145161))) (node (node (lf 46732801122309) (lf 3277175) (lf 828737104132898824) (lf 46732801122309)) (node (lf 9002857885867424759956) (lf 7526974227183351070744) (lf 1071965570348023878) (lf 9002857885867424759956)) (node (lf 102762974726246480931749908) (lf 963864884029161516) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584211025) (lf 1130484879725854732) (lf 7584211025) (lf 7584211025))) (node (node (lf 48932092846103) (lf 1008895937198424092) (lf 6125057700878335901710) (lf 48932092846103)) (node (lf 2056371) (lf 7822320290746845429784) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 139649654702126) (lf 1728715) (lf 1728715)) (node (lf 16577650871) (lf 747682760361295894) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1409392645) (lf 3244303) (lf 107758045659163) (lf 1409392645)) (node (lf 1368103) (lf 1008905279020490804) (lf 8707755005684329529380) (lf 1368103)) (node (lf 1035945575462789314) (lf 954848888547180572) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047258181) (lf 15033172032) (lf 7047258181) (lf 7047258181))) (node (node (lf 11610988683) (lf 3473749) (lf 1130534364192292972) (lf 11610988683)) (node (lf 61026049777679) (lf 15033720928) (lf 9002902921859335503928) (lf 61026049777679)) (node (lf 130305886871749) (lf 954849988058808350) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016382146554406048989228) (lf 8855446078252865290324) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117108525670533) (lf 3441023) (lf 8707754990291166740488) (lf 117108525670533)) (node (lf 105015777091751) (lf 7895918115857467949080) (lf 114357799944272) (lf 105015777091751)) (node (lf 48934106488855) (lf 123156845821996) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507124990160) (lf 1130531059214909452) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 101165338640532) (lf 918841536971112478) (lf 8707908115977032499214) (lf 101165338640532)) (node (lf 12685058221) (lf 8855392002071987912728) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 954862082686713908) (lf 15101305045) (lf 15101305045)) (node (lf 16376463544) (lf 1098963531296833558) (lf 16376463544) (lf 16376463544)))) (node (node (node (lf 7231862348606289805445) (lf 3178785) (lf 936857584546742342) (lf 7231862348606289805445)) (node (lf 466983) (lf 1335360) (lf 9076861023945032040484) (lf 466983)) (node (lf 48933703852101) (lf 117658213859356) (lf 48933703852101) (lf 48933703852101)) (node (lf 15369543845) (lf 1135039055815114816) (lf 15369543845) (lf 15369543845))) (node (node (lf 1215997189164187654) (lf 3473755) (lf 6051198663690790535176) (lf 1215997189164187654)) (node (lf 532525) (lf 1080980469741125716) (lf 9076870042139403075640) (lf 532525)) (node (lf 62127843418185) (lf 139648580960286) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368016167116) (lf 698136016694919176) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 84023517438318590189256710) (lf 900809545872900120) (lf 9076861008551869251592) (lf 84023517438318590189256710)) (node (lf 3825655861) (lf 7527055291976643887128) (lf 129750962896984) (lf 3825655861)) (node (lf 53332287348821) (lf 8264952088618760306734) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329169461) (lf 882790748645785614) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 846763051944411276) (lf 1135014319085289502) (lf 882786896731209748) (lf 846763051944411276)) (node (lf 8523341855) (lf 86871887822876) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 8855392017465150701620) (lf 8523603999) (lf 8523603999)) (node (lf 1139548160517701820) (lf 137999716188196) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 10134610055) (lf 3506487) (lf 1130531063778312272) (lf 10134610055)) (node (lf 1400875) (lf 138551552344128) (lf 8560181054193896308774) (lf 1400875)) (node (lf 128107132035269) (lf 6420241643651337650206) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 8855446071655795523656) (lf 16577847527) (lf 16577847527))) (node (node (lf 13959790728) (lf 3195245) (lf 7674584199774221926408) (lf 13959790728)) (node (lf 64325255864357) (lf 1135030259721961539) (lf 1071964470836396100) (lf 64325255864357)) (node (lf 5839167571) (lf 8264925065921484406828) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 137997836812296) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782210711) (lf 734173611149213724) (lf 9002839847275296391180) (lf 118209782210711)) (node (lf 1007677) (lf 100065759117336) (lf 1007677) (lf 1007677)) (node (lf 761931) (lf 7822320302841473335342) (lf 761931) (lf 761931)) (node (lf 139104664330421) (lf 891797948303196180) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 4362330137) (lf 963864884029186092) (lf 1044917583902081046) (lf 4362330137)) (node (lf 680003) (lf 8264916049926136627228) (lf 680003) (lf 680003)) (node (lf 123709958095056) (lf 8855337975369133785142) (lf 123709958095056) (lf 123709958095056)) (node (lf 70927023743041) (lf 1130534359494672422) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 1071957876786708536) (lf 1335431)) (node (lf 3557138469) (lf 1008901980485607470) (lf 828752499980042276) (lf 3557138469)) (node (lf 8412634141899923931268) (lf 9371756723147742019612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 1008916274136809536) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3375437) (lf 10402922584) (lf 13624254603)) (node (lf 130304812884133) (lf 1080976071694614604) (lf 7674728341350577111096) (lf 130304812884133)) (node (lf 59928551710789) (lf 98966650126366) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 123159664394326) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190675) (lf 3187075) (lf 828737106817253384) (lf 99516071190675)) (node (lf 1499191) (lf 8264843990133075312664) (lf 8781695123058330501190) (lf 1499191)) (node (lf 134705007206597) (lf 1144008871808335916) (lf 134705007206597) (lf 134705007206597)) (node (lf 8657969261) (lf 1130494775330652172) (lf 8657969261) (lf 8657969261))) (node (node (lf 48929945329673) (lf 1134996726765027356) (lf 747675609374965774) (lf 48929945329673)) (node (lf 9224227824150015983770) (lf 112160387203096) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 9371900848231422787630) (lf 1663131) (lf 1663131)) (node (lf 140204310323383) (lf 882790749182656534) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 4630814725) (lf 3195157) (lf 1130531062973005892) (lf 4630814725)) (node (lf 100617059360903) (lf 100060054945846) (lf 8560226089090658467876) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 1134992876326354972) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 963886874261880896) (lf 7852564549) (lf 7852564549))) (node (node (lf 10537246853) (lf 3408215) (lf 1130538762238869612) (lf 10537246853)) (node (lf 131403384938639) (lf 16107044931) (lf 9002947957855609290808) (lf 131403384938639)) (node (lf 114912724033677) (lf 1134993975837982750) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639757) (lf 9372026969911710318676) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7822122132367603810436) (lf 3342721) (lf 936823495189987336) (lf 7822122132367603810436)) (node (lf 100617327796375) (lf 6641602569237720039448) (lf 8781713142954398154832) (lf 100617327796375)) (node (lf 103366625961301253300994070) (lf 8265096202707324796972) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913395) (lf 1098963530625744908) (lf 7986913395) (lf 7986913395))) (node (node (lf 237595) (lf 954849988058832926) (lf 675621313871790100) (lf 237595)) (node (lf 16980091053) (lf 9371909843336049639448) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 1135006070465888308) (lf 14832804045) (lf 14832804045)) (node (lf 2089211) (lf 828752501791981604) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617319431) (lf 3227941) (lf 1044943975603830854) (lf 2617319431)) (node (lf 7046897703) (lf 116553870237760) (lf 7231952430489609371686) (lf 7046897703)) (node (lf 48933166948361) (lf 139648446742556) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986815079) (lf 8855355999663247949896) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745222791) (lf 3408225) (lf 7305577260705321746440) (lf 11745222791)) (node (lf 1466419) (lf 1135023667417153620) (lf 7674737355146901635140) (lf 1466419)) (node (lf 1513271052884082760) (lf 8855401012569777553438) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 9298226494919463764140) (lf 738675560167014408) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 100615582834835) (lf 10939990040) (lf 6051198665889813790732) (lf 100615582834835)) (node (lf 4362543157) (lf 810731500105793560) (lf 9076861061328427384936) (lf 4362543157)) (node (lf 53332287348761) (lf 8264961095818015064110) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443662549) (lf 1130517865209397262) (lf 16443662549) (lf 16443662549))) (node (node (lf 8117414155484147122316) (lf 878297596391964716) (lf 8560181044298291658772) (lf 8117414155484147122316)) (node (lf 12819226783) (lf 8855148809891132719132) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 9298239976024551850036) (lf 17114587351) (lf 17114587351)) (node (lf 115457138711704186634616894) (lf 1130511269750145062) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13355901063) (lf 3506491) (lf 1098992668690514000) (lf 13355901063)) (node (lf 11745468587) (lf 13422362691) (lf 936839987864404006) (lf 11745468587)) (node (lf 1044949476249747652) (lf 7822194193255813709854) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16577781927) (lf 123158993305676) (lf 16577781927) (lf 16577781927))) (node (node (lf 10134659219) (lf 3342701) (lf 9002749773083725561864) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 1135039060579942512) (lf 8781695121958818873412) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 98967589650476) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788374702) (lf 1130533257969762312) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7896026202252887867526) (lf 783715955829489692) (lf 891789697939456012) (lf 7896026202252887867526)) (node (lf 94905178124558540946620442) (lf 9297978751853001097240) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 680011) (lf 9371846805035894243374) (lf 680011) (lf 680011)) (node (lf 69826975031351) (lf 1130517865612050452) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6509797401) (lf 1080958479508570156) (lf 9076843001849941131286) (lf 6509797401)) (node (lf 1728707) (lf 6715398554930970476572) (lf 1728707) (lf 1728707)) (node (lf 15101313232) (lf 8855355989767643299894) (lf 15101313232) (lf 15101313232)) (node (lf 70926889394241) (lf 1130538757541249062) (lf 70926889394241) (lf 70926889394241)))))))
set_option maxRecDepth 524288 in
private def p35396 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52ce30a86fca96300f428480fb081e05644438843923e210aa56d247295a4912a57c25d240d529e1fc804f294d223e44d888f0f0952b6a3985351126247c46294a0a9571a6c35b430f861e0502a54c6210c4600aaa53c4c5083d5296332842aa9470694a50c5f10add527e0b681baa93b1be4a4dc7870c5d525ea428784a8ff0184a395417a47e526c1379215282e096490354178f56490c91e9245042e19d412593eb063e479ca4b923107f651fc0ca805d282d525e0ca8669292d526e3d4826f2429239e49088e70c21223e46d89189027204c4474913923e244aa0bc035281e505c044549991361ba446d8906a92f01841f98537085a224c44c891f120a207c4229495811200140ac549380460342a48c69d0db5523e15986e8a91b0cec125548b87e200d420754898d3a1bf29edc1ad27b5521e394866f0df9521618f824aa9071ca437e5481850e0e7aa3fd22308da10eaa0bd417111151f60ea8144a8f700d4a0754798cea4faaa3bd2070cea51d610b824aa8e70fcc3348535085951c61f1946f8bc607aaa36d3b11129519e44d94670d1151ae2c884c6a8d31894381546791b623caa32c33d2489503e1f8863f0a0e103a2a9c3fb08de503a2a8c5510b1e154a9e3c081278d518e27c854ea8c31424207545fa8ba517c0ac470187f21c020abc3f3085a055ca2fd45111315176334853b0859516e0388096869f19f403a843c869b0d341c5834ea8b3018c0f18156a8af1fa43815455922a20daa29c01102f510de1fd8436a8a32414422544f80f610ea18ec78f0f2205f218cc31d07060c62a26c5b7289717642fc53af81024ebaa24c1670bc2153aa23c12d0b8614a21d2c3a907460e9468241818b1616141ee87e882fb060400e817ca88b1e449f45443842a0134116544181fe04f2276c4ed0bfd1b862db85f88dbb1b8430a86dca87f24ac433c90910cd21a64428868a87b195c11a543b8a3a1682a1cc7030e6950de1c383810bba07b2a17c0ff02f54e3607f8142927b07249c685a08c030494a1745ff8c0216142ff4881927a0dfc4428880a86b0cc4a19c93710eb247443a543187f2194c21185c30a464dc2a17c5c326e150b61a287b283bb071c0ee542b8bba17e2a14c4fb0e95509e44a94259242242aa11c219050200aaa10c01f0c5d507e336842b87e610aaa0ec3f300da10b2486c9051219506e10b867b0c5d506633d80730491505e4908820a82b502445554138a1e504649488b5923a22d2a07c0490841503631787c10e8e16829d5c20d275608923e4c5a90f9110361f8840ca8170fcc2135409923e224aa03c58d0b3e13225e9cc3117a607dc58a47c98f721f223a1c7c10e8550161f8863708b21032a01c1d116351d0e3a185a0a8031ddc3ea53ff81fe04fa9fec5e307c61faa472c3db11c91e862df841309911dce3df85df0f421fa23b1c7730ec618ba259c3b30d661f320f5c1c903d512b6256857709654fee2d285630be93b3e3de85c10ed21f623ebc7d71caa39443f78e528faf1f5c76687f31d951f5e3fb87fd1d9d1d062e287d6828f1ef43ea87d70e8219343174141828200540a353f9842a011c32a830d0465202e029841c9013003c4058808887f01fc21f53f78f7e1e1c3f4858f0e954fd649888dc887f0fec2a4867d087d4fce324841aa7e3192c34c53ef842e09229f5c21727d54fb610b868104914fae19c824aa7d30f743f3451f8a36147c2d053e78cea092a9f2c2170cea09229f1c2eb073d4f862df84cca7bf1dc43d953dd80a6050a407c80f119615b29edc0ff02fd1fb63df87ec90f3241443c53d9842e09129ebc3f9042a0154015490f89f21682438c46d172d002e13f82a28003002c0008870907f248441f4901923e2402409c813121d3da67b58f690b414f5632b8055083d4f4e46d888e90e3046c438856ca7a311c45cbc6732799218e2848b96902b205443140a5839a02929e7c905119510e61fd8438a79b0fec21d53cb8cf21a0416153c787f64f1a9e4c69d0df109363df824d0cf619fc3f653c78d0210ea9e2c67f04954f0e07f8178a7830ef40ed53bf892602929dec137024a00aa098c121026200aa9ddc27f058d076e2e181daa7730fec21f53b787f61a0421f53b5842e1a0412653a3911620b648a882c9083241442048f9922a23e2438d3a3107d207640e8870a7671ef43eb53b1924222229d7c68104954eb646e88bd926622f2461c8bd1266248a460c8e31185205e40b88c090ef230c4718876a73f071c9cf53ab911e236c43053a98b8a133a9d3c56d274b22249d1c921118d033e2e380cea73f17249cf47e78f7e1f9a9d0c889124223b29cfc3c103b94e7634e86d8a73721b448e8928a73309fc16153978c3e189437c53958c26185437c53939262248a9c8c21904360e7a9c7c27f05512196432891f110d4dee3dc937aa6fb0f1c9be484b924e212a9c6c10703d54e2e1fe83ff0b414e2627b8540a70f0fec33c807f08754e16171938384fe0edc1cf5381877204ac9b8537f83ba07641dc8142a6fb0b84198537b8b6a1f2a9bcc133037923960e4816503d51c0632984208dff1bfc30e8700900f201c4728610a6ef03fc0155375839207b29b9c4f90a512496493892490a724cc4294931926624c2067c1c7019e0ef40ee481b9036213a0edc1c7025a076a9b8c1c703b54dbe35383990b41) (ReplayFast.packedGroup 6 0x3e4344948d02b15196a5690f7042e07b49d7831f00e61a0448c924523ce14e402c81b12386519491194a788de4f329d2d40f274a15c2a4bc075277152163838688864f160c1bf832711b151b633e93cc869f07b41a790f700ea0164572809723860124911946587e218dc22e94b0869f0fec87b85310a720d3c922545984e24852a0cc03d28b14e1603a92478cf24f3243fc69d0dad07b6a5181ec909f193ca53478387b24e12303c84f06fe0c9e471887e83db481c1939465238607b4a4242bda1ee246492282bd248d07b687b807315ca0164342847f07f206140228fc728da07b48f342bda1ee01cc10b80590e461e0c34492410c0e19eca4b42b980e6085ca0c867b05720af4a575485864e52ec90a5465a97e0c9a9edc7130d112466039843a864f43dc19389190362528248cc059246248f4228866107e624648f3853729a5246648c8059246248f422890f7064e19841f9807101fe5194a694919a98643dc903807300b248c491e8451064e011433086851f8e528421d8097248a11fc29a947307f2226c46d88f3123207b42a8948527b61a22a42d0f700e610ec92286070f0a0c7ca4253db85ba2e220f6c217067203fc9ed93c3048a00ac2f080d907be07b2a50d4a1242952be1258335073d0c9e19394ada40e528e12d8058864f0c9c8e180592462198487b80730876491491e84510a6a51cc44d889911b624144798919108a521418f83390352479aa42d0f700e610ec922821700b2092c33d9241248e1e0e38787dd0d12181c3c14327a98a48c402c9215247a11448e1866107e643dc10b80732946479c07d8537064e10b492288990cfe5212a51d0f700e648c402c923d08a24f14a565485920a2114a4281a8a94309c402c549580e6025a9e2c217068a4f12193c3f3064d523642188eaa8ef078c5995461855e035aa2fc217067619fc12348939126247c40f80888877085c21d48b3924e22caa2cc3f10c6e51829dfc3f3277d4ede04093b6a877040c2d045218a4250ea207c3f1081d4f9e330842aa1ef016413990f6a487085c92153bf8a6e10b2921c339275d48fe04f85a0887719fca4644218d3e16820d4c0fb0316056202cc421247e016433983fb0352110412c843b21ed2b960d894c68a930fec03f85490879108691f80590ce60fec0d484410842481a481c5bf0a5123de339888f87f610ee03a843a8843020421d4059a47e48c41f9842100b223dc87b807100e6479c903866d111e48543d487ab247a491492185370656240a447c8f7111e43da481c73f0f0a245c4828899085d23de91881a908a648f2447c42100e6533243dc92111ed108691881a9088248fc21087a9247a491c9228453088a14d487b92230092025c0d7836d23ce15442ff85f11c122b9419593e7240d1086918923f242a108433a94cc884306a491e8445244648fc220845321ee48547e394cd07f219240248421083e085c124824b012e1a649df887b0f621d7c31786ed0d761cda43dc345036d20ce31f850d0eb519ae48f88328adf24544814155852618ec25394aa801b00340aa42f9926621ec1bf41a9a47e0be402c81a9010201fc03a920723ce43dc2b787a90f5648f49229243032a0cac33585390e7e1e1448b891b120a220c4128847292915be040920700ea43dc12e921483530be402c923f246206a42b7807100e6479c903866d0f521eac91e9245248614dca39873f0656223a0abc19102ad233e07d818b0a1200f408d456fa47e0be40d4923121ee1ea491e9247248a51fc29a8893123e2314a5141a9a4620fcc02c9215035201c4039806f23ce481c8cc83230cda48f40cb8537085a2264482884503c6056a0d4d21521ee52bc90a805900fa01e48f39199246248f429b90f70352491c467800528b217c442394c90add233e29b81a90112209c44188cf2941505e322869d0e521b6a214c3f30851387631286fc864f14ec193945e884f0fc40d0842685f3505c87b923f05f2242e1fd867308ea10ea466c217275d22263cb834c8a5f06ac04b42f9a82e43dc91f923105f21ea43d5923d248e491492186690a6a1cfc29791e7035e51e4903806d28e6225444d88931242236c48f8889121624644628783119a025c23d92230c7e141c3ac87f10ad523360168049281e488a297c66907e601aca2e889b11b624643c2831f065651da17cd231242a387491e81a705f248f490a92470bfe0fac2f88b8a8a5714ac2c3852e884f142401e856d118e233449088db1112246420786070f090be60c281ab247a109c90394d1248a025417c54d180da14d4a68947285f3470c91e92150f4a491c2ff9243063217c417c8dc2884f48f40c283f3042e19d41258345248a19a429a94d1084d387690a8e1d299b095c9034e1da99a48c48f38e1d247a14dc90a81970d1e085c12594c107ce2e22a69c42d29a3224c48f88c5299f15bc2f89246a99b025470e54cb81f614240ac856d108e532644188cea98f011404b4e1d9c3a531690394c384ae485270ec675042e092c91894c123ce48f429b921507ce3872a60c7970aa14efe1fc8649083e1084090802b050a02e406d93bea97f067491e546d832248f2a32c5310a6a51940bf4837a8da503a0abc06707e614dc0f1842d02ae225c0068915106e0352a5ec3f9084152ee0d3923ca97310aca5bc0d728aa225aa5ac5c303b1)) (q (ReplayFast.packedGroup 6 0x4d542f784570322078c0068857110e081ca79840f281e073c8f2850526d206c4187400d80c619ac421800d01a953de2c785f8a9eb134c982821d231e0a9c265828f09462d1aa79c509081d53c63b8852aa9df099c127826326be4a5c3b992d2a9db099c9af54eb84e24b4aa74c29d0459539e12d9296a9cb11d412d935ea9c714dc225842ca91b01bc138825b04ce4b4c94b9257122a4fe49b293690e265232a70c6750c96537ea3a93ef04661e0c11854dd8cae08caa6dc38d0551536632b8230a9af4efc29b880f901e2262a6ac0470459233e01e83f101f6003c46754d391ee4caa485c075121551962849465081d534609583b92747171c9b844d1807602642519241274602c2265c4cb0b121342205c03d0815533e3678734855b03fc156942e922b0afc48a54bb8c6e4e8492053bf80d64efa468c75d0c5d22ae39f940f0f0a2344446429b873e0a6c35094ba8c0700ec25184df115a22ac9d894090c0552de0339215056a52daa66c67f27dd23c6344878511a223c2a65c2870c5d181630284dea99323b434454c583c614ec66754c3a8ce10aa291c523084552fe03386610856225c4578725295d240630e86d68c0b197445588af120223bc37486050d1152ee04e828aa96b126441e53a1a7421a22a58c7710a4952be2f784e0a75f4ebc92054ad8c76026401d829301624e8c20654a58b1e149aa0ac509031615b226ed165282a1372205c50908154e5e9cb87a2a94716ec3e854a1870a0772a46c6350d1151fe319871b0d1151e633c93b8a8cb221ca2ed40922c951661f1944f8bc64dd2920c03b248150f631f840ea8530e041a8541f80925066324841ea80b0b940845401a492096c90453fd9b1e05446ad53f38f5614a248bc9172432096c90153eb8b8e07629eac5270b2e13229e2ce6326fe330a9dac5910bf14ebe457888aa6ff17740f447018a461c029bec0750871238e03a88e2a6f7178c0f7536f892602927e2cfc31f8a1682301c40d0c0610aa21ec6790879491633087250856505427052418946501291ec64f083d48c61ec8348972b09c491a4b21816a00aa58fcb951c32080c731493387b6249e2ee9374841719bc9e440af8132074401b80af0416216c41749218b7a076248fc5b90bf924762c78528922f09c412b920a922b19ec9f74841908248cc22192249083115c2259220801f2104007490997162ce40f98b1e920b2c841008b8c91d31a0421e48e38ce610f2470c06f2799236e0e3937e849b085c12648d98f864dba0adc3f902b50556386815491af0fcca2e44b38f7212ca46ac7bd28011f3e3dc87ce844b083411241d3837e074a204c3f10811102e1f8840a88230fc420848d386aa4df20f2c1c103c908f6107823c885b0fcc21647e38f761f8a3efc7bb0fbd1f2e3dc87ca885f0fcc21747cd8f721f323f0c7bb0fc1221622e941890a32214428481991c6206245cc8e311c1229e47188b89107238c453485d91062172413c883104d204646d88109137236c44d483b91b620ea418c8db106101064848040914b2424452486d923a21b2406c92710190dfe493837e81fb249c07e48a1924e228241ec933107921ce499887291a3241448b485b920a216a457c915115d20ae490882a900b247c402461191d218422c1c8d50b0521f646b8582907b23442c1481991b2160a406c8d30b050dfe43e837e81fb20f407e404190320102007c80d001d2016402800e902320440075223838e52d290ac0672949481e2de942aa3cf114ca3f51c387f6513a8ccc2152879465e3e09428a2cb01b4a0f47418f7a1d02405c3f9101543de1fc93f29f8f01f49f5491b8cea4fc2084c1cb02111d2e3e0874a8517086414547e58f7e1f923f4c7bf0fd11fae3df87ea848f085c123449587fa12520ebc1c703ad07660e381d883bf071c0ef4235842a08d2119c215046508be10a822e84630854118441d87f21072211c3f908451a9e3e186a68fab1ef43ea47d38f7a1f4a3e8c7bd0fa110f61fd843c85df086c177450387fe140a116c215045907a60e481e883df07240f741e78392079a3ecc7bd0fb1232e1da937a883f0fe420f441b87f2106a422c07d2789152633e85488ee701f4a3c42bd87ba1dca125c7bf27f9091604093b483db0fe49ea417d80ce01b48cb415b897e107a02cc05921ee056c03882bd246207b4033806d2332481c10b884504e2485419c824501c24f0c8e1923d033a0af491881ed00ce466487b80e522ca21140ad806d240e01641389215067201c410b824501c24f0c8e181d102f2041c125867b24821c4c0be93c50d0a3f1c2a5858503b21ce4590417d908a0af491881ed00da481c033919921ee056c038805902fa0ce4a2c417d842e05f40708244908f13e42a54845a1ee056c02c81af28b10d3e0ae802a857b528c903815b24865282156c0d90055056e0ad94a0854f0a9c1c282ac84931e5c3d9415ba47a479c0c8805923ce056c0319199295a43dc10b807300d648c43408249057e49043898919248a14e432f93cd088211bc91186370d1223c448288cb299d056e8f3819123ce43dca568919248a14e410b81ed275e0c7c03986810492519402c834f088211bc91194cb2386011432f8637291a46640f1815b108a211c482888311e2246c15e548d83da0fec87b94ad00e6085c8f38059057e036c920802b0e26) (q (ReplayFast.packedGroup 6 0x12bc452887ca6cb1924a3b4033801a455c01680330062495c8f2918f8c960c2c1194871810221c2449c07f172d19ae339866a90af1244353440b8ce61a6214bd365001a455c14b88570816463c026842e90af00348ab826524ae0154982845f26a9102ea32935f005a0044006915704b209bc132929725a6495c3b9805500a2480498291e500ba06240448821276200348ab84d108164caa335c4712385102e9e893410946102c9aa4297a6ca00348ab8297231e19aca46885724ae00348ab864b046608c4449826f25a5224e0069157188a096494b867506d6091a42bc00d22ae1104136825326be4a5c42b932b01022e5a42bc00d22ae114c9aa466b801a455c335946526be064c92b825304d24a5c9698773031a48020c9c00d22ae42fc85e864b0466064c9008893252e097442b92d2912701f4a704857801a455c18591e5033e4d520c9c00d22ae064c0c492d306164792335c00d22ae00bc449932b10ae46f402d8089103e19aca30948d84e64d7aa30c00d22ae026402d948d24ae094c94b808128c24f92a46c00d22ae42fc85e8259252e0204a70547788da107a42bd46510ae4d7aa32c00d04e6455a449c00d09a2455a42bc00d22ae42fc85e825904ca4a5c92b807929c10cde017833689a31994030802f112610aa19bc05b066d0a5e0069157052e10be1329256852f00348ab830925a60a5c12c9296861300341379156852f4d940069157217e42f4184827326be192ca708773046608c403c920106160c1414b91bd23ca0e7c15a818906de48045ac83df28ed0cde449921486130c24a74433581320744056429d916a160a08cc6550465003685f90bd001a495c023811900ea10bc19b9297119a0a7434093ef0f0608c432a87b302320a7419b929706d6233214ec337252e10bc9af811910ae11cc9a0846f260a01d40069257008e42fc85e822d051a0cd439a8915237a09c496982b9053a13448c74335885e003492b80470466195419b9297066a1eca19bc11929ca215a19ac11900ea003492b80470466184c9dc885708de4c149aa865526d2141c239822d061e10bc9af93410e4a42fc85e9243119a4fbc19a833704fe0e7c14e918f09463a1c27c8525280716142a74857823201d40069257008e215c11993c58c264f3242bc11900ea10bc9af800d24ae011c42b8096988b0edc9c7485784e2096c969929706d22332217c90b02310c3e06484ca82af0584084411982324d54995815726be114407280eb237a52fc9a04119861e003492b8047231e046411983b7085d04669aa932b02ae4d7c22886610232003492b80470cae195498293690f6600eca07888728124efc6929200885f0c3c9c782a902ae4d7c08c800d24ae011ca73838d072601cc9ec809727de0da41a5862102be508a0abc30f02324cac0069257008e4d5485f90bd0c9608cc1db88cf252e19b40368157088a112c982934103da03a407584e9237a463c9c782b10132035c6c894550aba225c2174157a17a42fc0069257119e4a5c023864b046604640ab91bd00de039404b8857231e0c3c1db81192656003492b9355061606bc8f281d7240215440e885371889055e99590bd217e003492b88cf252e19b4023811926aa0ac40ab825724024b4c692c071035e025a467c04700e65382417c64b04610c3e08c932b001a495c023822d0462192c32a830f012e0dbc3d9430f801a495c325935f0cc24d5432b9305088a01cc038806f252e48048de82b102ad0466995800d24ae011c9aa90bf217a110404a8119260a20bc9a080e901d611f48de918f26be00ec04c830f045a08c432a9369281e221ca04921526ca09c412d92d3252e0c2415c430f8cc24c148c7803b001a495c0239355051a0c3c119865526d2503c443888b281220b49df80ad2402073c0e8944123c90c3e8c79305001a495c9aa83b729d64fe4185936923ca14ac0eb850d061d20be9958119011a003492b8047217e42f4269847f29c2192c94b8233105e215e12b92d2905f04649828441001a495c9aa93f906164da48f2863f007a5192187c19d280504669aa8479268204648de80670bde215a08cc47b26be198423c93410e4a003492b80470cae08c411983b707f20234220935501ca463c1549423291a03e42f788ed11d623bc41f9409115e4efc2719201092e03fc21191e50a0a06740e8803702310036006830f08f653b2187d355061e03a49a0800d01ca0874153918f051e349441788ce9a4b01bc2379247172e4d049b2871726be1cd42318d26861f0c3c467d4ef24010c3e8de800d26aa018c18793410bde215c467935f1a4a112ca694d258bde078c0a493c4919f00348de8063061e4d049aa85ef10ae078c0a484632789215e220846f08f64cac922935e905f05249aa932b0aa214dc2258d24861f05248de800d043a4d540758479231e0a9c147819103c600e48f2830f0362098c969430f964e2d140f4937f0bc22d3c2ae8b4c8073078c04c828f0072018c0e880ad105220bc335885b01aa0b44102400d841a4d5498294ef2402099c127826326be4a5c9698073001a03a4075847d237a463c57287ab00c602648f2936905f6233a006d4ef24024d549828191049e4a5c039826726be19d4a3a831f27de0abc13192d3007e190c10e934108ae00348de80e5231e0a9c26594f5051e128c04a8d20801b) (ReplayFast.packedGroup 6 0x167c1fc84cf2bc20a444f695e32bca579e1338f34abcb16342cf83f9099e0a444f695e31e4a1284796872d14061c7c7a355e385220fe425384a52066099c81e872d14061c7c82955e18c320fe4af0829313da129c1188fc0abbf0e1c1cc82a903960734aef82170056099c30c95e184623c6aaefc25b1e39277e0e581cd13be277401555dd85223c6aaedc619046123562e083bb11a9203e29a880f28e55766186822e8d8f1bc49e646bb8d761b1c31755d787fe0fec2a655d58c9e193429255ad87821724ad693b30eba1dd2ae9c7c30d461682a78c5c30146026c2d0838903b904ee09d94f0aba34e7c0259592ab9f05c40ba802aab9b173c3dd81bf0b562032ae5c285058d1dd636286b90c5d1d963b287750c5d57261ed85e102ee07aaae3c5cd0b9e393aae2c3db02ca079aae1c5e102ce07a2ae0c5e102ce07aaadfc3db02e6079aadec43108fd56ee2cb85910a9d52463959490ab7307ec4a555b78b861da4ad655b58b5e1d5c3e794112b6713dc2ad8512ab271724ac955b182560c62ad7c5c92b5b0f043ea539ba7360c0aab5c5c92ad5565e2e49596ab5715fc24c8510ab530f84164c78f0bbe1fa2162c2c9071a0b12ad3c12d2445560e1dc95828967169ca9584b2ab4b1bccace55a3894e4aaaad0c0d303c9567e0968526ab3b0f843f5559b8b7a4e02accc9370fbd565e0959592ab2b031c9cf559387824dc2545ca8b1c320b5c6915591818e0762ac7c87310d5563633f8246ab17140408455898bb217ec2c3854eab0f16f4aab558580f24f628fdd1fb03c646daaa9d5531251560e09581d6925f0ec4a83875710a224bcab655818b661f32abfc7470a054f0e19c807d278555f63a49200aaf750cc3f1557980fa4f62abbc651045d55d63c887e885e70bcc0e955738b6e5422257c4af0afa17d2ab8c10b03ad55be32a86510fb11606180886b10de0be445385810a2555b635985b30f9d55ae1e093b2aad316cc25955678782076aab2c4f500b1558e3ab9554aac31bcca22555f8c9a5242aa9c8b50a25552636486bd0c5d54de1e587de99870ebc3ab87ca95172a2c6614e6d91821502545ca8b1c3137d61de80c503ae0474094808b2846550a6e1c3bf2aa5247e274891e988f03046234d798dce1f82623c0b700552a2e0f98a8b2abe311a5ccc4c9165f193ca5e4819903224b2545cb2f2a4e2a2a546c301103a22ea545c3bd03f607cc5469537173207749cf81d72782168c73c810b025604a408e8e6d1b861d5c1f6835f07521f2c494886d1516555418182e1043a37d4aa482d11af1557ea938c42aabb0efc2dd87d4aab753b42545559826614a2aabc5db0bf555561d7951f0f95215643a8854aaa716eca9655518ca6107aaa7c67b048d553603c82c6aa4f0ef4a93554b89fa0422aa4c27f07b20a8c05b802b047e037c160554789e617faa93c5bd28c9311ea938c3103f6311a546ca5103f62a32aa1c0c503ae550c1545545aa820a8aaa1c2a3025255063288232aa7f13e42a6553d818a4e7aa9dc239065d54e606281d6aa6f031462355238b6a548aa9ac5bb2a1154ce04580e2a76b4ed4266553182660c5aa97c079005554b636693b2aa5724b445c85f4965f06140fb81f9165d53d6185939780a208ca70fc0f301ee0a8c03794f497a71b3c06482a8965f2cbc5e985bd1c3d32c633b939697a72f4ca328b2e97a70ef4597cbd3196207f40f98b2e99632e040f88cb0aa531774472552783ea07cc70f550d8f761dfc170950caa070f7ca8155258cfa10daa91c2e12a430ebc3ab8115060221bc436881b1252074c3e780a70d520aa2a8fd39b060154761c682a4aa37029c0e95519a726232aa8bc13926e131ce3598c72aa2b1acc69c55138ed61f52a88c8b50a1d543e3b487d4aa1b22043f1550b8efe1f7aa84c5d90bf5541e1d585ad0156541608a81d2aa07038449355018b6e17eaa7fd3930fbd53f607082c6a9f74e5418454f98cea091aa7ac047012d2306460893aa9df19f444754ed910624b2a75d1b303c647daa5fc4950b41519606281dca87b14a4292942f80a648f29d3c05104594dde325822ea6d316f40ee535f80fe10e29aac1ab285d4cae0d08509007a4e9c20753058c964b4e023823091c711d4471529780ee4dda92bc1030055480608082eea3cb176c3f451bd80f6491a14bc50d287900cea2e881e801b00cc14b800d122b01e448a4e1d8c3e38728abc72d0d3120960268230885f195411743098cde1a620c9c657297d00ce019800da52e003412c9156806700348ab91bd00b6064ca32935f06124b4c01987730f5648049b4842f23ca062413292571236110404493551042209428593b1279e15b4a078537260910bea32935f06124b4c0069157085e463e028918e8e8b1d141775305a60a11b4995547d809651f2a74c65700aa537aa73c0510caa0c4411954e5917e14f29a0c04f0839151e2a393b8a17f195c02a842283271c140069157237a0a5ca32935f0e5a4d040c9842f217e42f400694e1107f0134078419386124b4c3b99201006600348ab805b00220204995844f04ca495c0c9864b231e08cc04491e505e20c34410882301f64da441f88af0236137c282850d092e108c982428b85160e7a352c6a50515534e1868232a97f0154a5e548d88d6056aa3bc64908ee056a380c0530e01056e027815aa8c3)))) (q (q (ReplayFast.packedGroup 6 0x20c4586880510c2043411248d983922a2a42fc2bf134a0cd477e885f0126491a42fc2bf134a0cd477e804710be3f3201cc1870071217e1cc838f049e099c7f890a50cea4fbc23a88e1058d0cd615f838707320aa419a863d84e6429219ac2651f9a192c12c826f045e3fc480d867506d651d217ac055009257a47e642bf934a0e1c1cc82a911b20afc17a80930b1a0124022859f099e277c1498335094e27f47c08f43248e3dda19ac59b0b1a01240228527052600b478890391eea0cd4af68d211a56159c0488b46866b18f41498267207a0cd4112826305f640143d59048866b217c41680e9066a3d5a17ac38707320aa44d288d9057e277c14980f71e2a28242538f111dd2014c79f84970b1a166c87b82f50a51282615f88d9134a0e1c1cc82a913be3c549238eed1dea0a4c7a18a089e8f02640584f438b3e16342008445099e348278ac9a511b20afc1c383990552277c07b859f0b1a3d0c20084a7099e3c527a1cf111dd211dc79fc2671df13c564d288d9057e0e1c1cc82a913be03dc14981c918f6071c5f784ef1f21282677480531db20a4c0e381d117e127f60e38a0893bf167c2c68ed30092011c02284cf2bba3c6c1338f3513be57b478a8f250b1a166c79885270a1234aa4efcf151e4a16342cd847d0e5a4f447948f471e62149c38f84450a1239ba15fc2bf11b209cc79a866f1e6a0e1c1cc82a904b209941378f1d1e363c84a3a864b06d608ba15fc8d9134a0e1c1cc82a913fa3d0c4ef8f3f04e63d84af882bf04b23fb279fc2731e7e40f402a8ff984ca3f2a79fc4491e7d277e4ef827320bd277e149859f038e16340e48679279a11ac26784ef13be129c5f78c7b1f2307d46974f43810a03da4fec26513f92816502905708ca416a502c44f08a641c217ac49721ee0e1c2ca838f0e5a1eac3b887a51d9e1fa450282f5204e1c7c6a78d1b0fe6354217acf4305ea3e427a1c71f07d2346a502cd030d5a34124fec9fd010a578c14989a5070e0e64154859f039616342cd81cd27ae014432584cf04de2814aec852d04b23f747b78ff9094e14346954a0584b23f624fec26f11b219bc14989a5070e0e6415481cb039a24549f79475140a4f5c9bb89fd0dda246c1b584411eaa401479fc4a7295928163379475070e0e6415485950b363efc3b9843b1f2a3f4c7e4854f0a7206541b68b4c93fb00641c3839500a2192c9bb941b13d21d8418b49e9872a166c21d8f4291b3269400b8019070e0e64154859f0b2a0e3c2c683950b3623644fe82c3140a0994139826f2bb627a47e790a91e7e407aaedc3950b363c6c79a8f211e7f192c33a843b2bb527a62c6859f134a16542cd88d907320e3c4fe82c3140a0994139826f1e7e133c163802d002e00641c382a9052627a4aef95ef094e57b4335902cabdf0a4c69455df838e3f2c81e8051094e28247c249e993d240f431d8155094e1124696c8fd27a610324f4c66507e60a4c34d86751a5a3efc802864b0c760554253862f11ea27a439e88069a5b19d41ca859b0ee610ec696864b2bb718bc7a1d5d90e9534b62ca84250b3615547e08f951fa6129c29d8d2c9e7f005c00c83950b3601547e58f431f7d28161cc838f13fa0b0c2c685950b3e166c46c89a5002e00641ca8f3f140a1004788826704c63be47728f438cea192421d862f0f561d2a502cf3f1da60a4c1c383990552167c2c684cf140a3ba279fc38707320aa44d2838f13fa0b1c2cf858d0092011c26795dd01d257b46944f119e2201540248ede9e233ba40238fc093fb27f47888f3f1dbe578c13993ef0cea3f2a79fcf1113fa578c132826727de19d477c4f3babe203b2788c9fd1e223c6c133824f1e6a4f9478e4f118b1a167c4d28049099e0e1c1cc82a913fa57740248f11140a3f02788c04904ce093c69484a7207a4f947ee4a0983a22fba4fec58d0b3e07340e593d7099e2694023838707320aa44fe8ed304b23c749f7867504e63cd24fec29313fa28162538d2893fb3ba412c8fdd27de19d44efc273207926961c38399055257acaed838707320aa40e58595071e16340e68f112bba57bc4ef82c70586085c01583f92bea57b44d28f3b2bbe3cd47a387eb2766282450287dd0f8e3d0c3d28f3e934b071c4be81c9134a129caf984f303ea27f2afac3f91e723f3482084a320f203a4af4c2651df9277eaee89df039a072407181cb039a3da410b95e8abe70fe4501870d20895776af995dd1e713c46aed838707320aa42cf81cb071e16340e684cf07f200ac10b82c32be23da44ef95f31e223ce2af9c28f05263f327b4cf69056a0ac47fa4f698b3e16542c6859b1ea20acc7b455f1839a07240714f119e3a3c4478d82b10522277aaf5c1cb039a57c2aedd5db070e0e6415481cb039a57ac14882931e3657c611882150c3200aaaf5c38707320aa4af555ef839607344f589ed005557b6af684a509423c92af6cf2d094e40caaf5c1cb039a27bcaf4c9f300555796af0847b2bc7578c12782651dc1578e7de82591dbd5786af0826704b63ef2af0cfcb049e3fb2aedc38707320aa40e581cd1e72576c01582151f9a0a3c4f755db870e0e6415495e11fe2576c1278fccabc3167c0e5858d039a085c01583f90c32133caf08f392bc608c47e655e387f2410430c867b051e27b4251907904ce429439682650d3211f477e55e18b1a) (ReplayFast.packedGroup 6 0x14b40e889910a1640e24c4c257200925760e381c90946110c4c489b714fa02540f8895c99eb0fec0e381c91e5240b42518989136e07cc52a48ad9fca3cb402d81cb038e16342cd81cd04b6093c12b907500b2403410a93d7008e463c9fc802b20663dec83f852d0a1a07444c84603808e57aa004c4430076137c30188ad001220ac0584a678e2e137a4fec75d0fa922ae3ae874a884f09bc80f42bf8c8a0e542cd869d0c5e1eac3d4874a80b7016c07b410d9fca3f747de84a3051e348202dcf11021a3be402d85950b3609641378a671fda405c340924313f9016e788810d1df23cd402d839903960e3c0e6905f057e0b0c21393d71ff1109e854905f0cca3be4017903d089201840e4842b04de227480b8827011206140cc818d1f0a4f0c7d6440b84de405a15fcf11021a3be402d90a91e6a07340e4908b08a63e440718f60821b016c0168399070e1914397810d05460afc769840b19ea3bb47808665039a072c9eb8ee900760e641c7869908823e4477a8ed72be20b0ca3a831f084e3c2442287a90f2e3b747868ee50a6e1c541f48e4a884f1a64220853511563c143d594e71dca109c76c440b9e0207340e593d707320e3c33a86730ce2217c77082c300a20acc76c8f091dda3ba42ca858d0b363bd42a585270a1214d46cc42bf88160afc02d8f430cea19cc79d4f4388160afc1cc805b071e0b1c016872f0c8a33d49f78f3b84b23c747fa8fe11f223d4267ac4710d31102e0e681cb070e0e6408682a327ae00b439786450882102c42142bf870e0e6408682a3005a1cbc02d838f057e110448d8309858657c215fc66b039a072c1c38399021a0a8c9eb8cf500b60e3caf882c30cea3cec15f806100ba3e8c7e3826f20110afe33a82bf103e50241849045205a40e43329473277e41344228f9e861319d415f881f281220849d8830928f63d0c834430990424ec484b8309231e09bc8094f43a8f651cc86190c90cca21149df8fb69e7719d4a3a81cb0b2a0e3c1ca859b03921eac3d294e70696152c0de817a99eb00bc01a8f24857f0224137818d034a3ea47e39012821b016c016810d09ce1cbc3228399071e3cec15f82c295d734644f4cbeb03ea31e21b3c3e707da409a086c02d0e5e0e1c2c686dd021a1f52184c29728f63e02086c02d0e5e1b74086830900b60e641c780ed2be20b0c1b387ab10f309941378fbe90631b6c30e8698821b1cbc322858d0b3612f423b942f021a106a184c05b005a191439783090dba1b6430e883086133ba4780872f0c8a0e641c7858d0b360c241b38ee105860acc43c95d9231e3c1476c852d0a1a33d416c8d9c90f31cbc1b38ee105663b94786871507d235b21b3c387072a19d49bb95eb28ea1dac028836b062d0c261c3858d1dbe098c77287ab0fa9016e016869d0e56016c1b383089087210c22984492071210e816845f20b50d9e32286d90cde0e1c2ca838f0b1a1be43ea87a50fd10c26016805b1e223be434e825904ca09bc7f68fcb202e085c33d86512bd627a400c862e80b700b43958f110732072c1c381cd054619449eb830906ce21e479a903d005e422c12c826f14ce3fb480b90b10cf62454a3a8fc71ec20c7c7d6805b032a14e40448821103e4ec4421940f035242b4a738f8494cf09641378fed0876405a530c66f0df121e6337802d0d3a1cac2ca838f1e8619bc016869d0e560e1c1cc82a30ca207340e593d70b1a0e542cd81c90f521e94292887904660c5c78a86f903761e3c3c8818290f319bc10a801929390d9e788802d0d3a1cac1c383990546194418481cd03964f5c10a858d0b363ba477c866f27a23bb477a8367005618bc02882271db2149c2848a611dc201b4a548ef51dda071c2ca859b1e12152c43c4a619dea3bb40e385950b3651d448a878b1dae3c242a5806710f314d44078dd5021e31821b3cef527a23bb433781cd03964f5c77486510e5616342cd801914ce3b84a3a8233122a0dac1788ed71dca019c1b387a51e1a149478283e90a0e29821b3cee5063e3bd477681cb0b2a0e3c1ca859b03923c242a5834b0a6a51cc0bd8aeb1132061416e887906cd299e77a8eed0e5616542cd94a91e12152c29a8aeb05ba299aa54c7a904ae3b92184c1cd03964f5c220924729520c2477c54a9888252a4224830920bd52a6220830920793c461398f3f1e22072c0e693d729523ba422e8ef4a95307340e593d708d2118481c4f1184e63c4477a4f91813252da7bbc06729713d0e3f486f89e23072c0e68f1104e63ba49eb8f3f84ce3b7a788c2731e213c560e581c700a204fa788c2710c6e3b4c772803b04ce096c76f8ee11e222214a078ed929ce3c12788c43b1e12197c2ca859b110e4ec4a0488ed0d121c4c780867b1f8e3b742a793bf27723bb2730c69d2835252e0e381c9128a252c0f98954968f193c4ef4a09887627f62a793b893bf12f420f49c98a0e203a4d2c9c903e629a242fc1cb039a52a2418c4e70d3120a63ee8e60900b0e641c781cd039219bc33a82c301c50cd62218a8a85eb187436f42bf8cea1a62106c72f0d31043636e87690a5100b64d2838707320aa42cf858d057e3ce417a84cf20820cd477e80472bba217c049802c815b099c852402da0c600b47b280e920f2128c2218d20805b418c0238fcd0c8608340228f8907e200b40e3809900ce074405680911052)) (q (ReplayFast.packedGroup 6 0x507c22690a49523128c221808d1cb926265f38efd09a6167c2c680a7099a072c0e381cd131241042518a9117e92626053839903960e1c0e381cd13124f5c4c58a91055602ac4f74bf5952a312c015804503a23e22504c7730cea16542cd808114112fce232908e97cf021406980a709a603ba42fc85f2799299e0e381c91433284c61a8bd703ee2c62509ca13196a07c45c24a1383fa07cc5994a119fe2098485249df8022038a4e6c1f51965267603c80e2876b16d41da87cc93230964800497d84b23fd24aec9b914ae07ec55b494b81024fb21b3c0810d020d9a4a2c43b0a9d23862269244900b09641398fec8eef35fc1688e22874b09bc7ec411b80b600441d28ed700f21ddc1c3839902360aa441795e282371ddc02d83a51dae01ec03c80771dc20e641c782571dca0afc78082c305661ea408d42bf803e008433782be8eef016c1d28ed700f23b8412d8ef882373b747708eed0b2a0e3c1ca859b1e120d442aa853b06563572007c00f02350e9606980ec827b191434c410d8f1e152a02dc02d00b604340be813c86130e94184844708ba416a1d2d02d207a114481c4309900a417a0bec64f009211e44ef413d82fa0c2402d8777008e04f40be83a500b607240498a8a874b0e94133845d1f9122b629b8ad08eef04f40e681cb005618641fd817d021a016c0168399070e0724470877709e213bc04a82a3115a252c0f881fd03fe32ea470c25b04e2217c0e4809715162514119895d088e3f74470900492bb3f844709008928b099c1d284471f8523861b494748eef189c30c84f109ce1b6a09ec05b0eee262409e477782fa0c2610a82172bc104f60be8f35021a016c016839903960e1c0e381cd06121cac0748f61027a22b41518fcb0eee0a3c7c2897d008a00aa456c1cb038e0734023802b133a0b744c34777abc23f2c33d82630072405c7e38fac827b072c0e681d11f0a011401583fb0c32417c022872b0d3a40f40e581c70b1a166c4568097027e04f427385250eee1b5a456c1c9012a2a2c402c44521150c260be805b005a0c24456817d21520e641c782c71ec20ad440248ad821a03a402d480582fa3cd402d8399070e4fbc42f804705463f2c1478cf2861342a481e839903960e3c2c6859b039a3fb416182b32bc2095c32880470466405c01593f9061642b42968f850a1a286a0bec10d00b600b41cc83870c8a1cbc23e86990cde19d442f804701d20a8c7b48399071e0b0c67982d905ae35b2086c10d02fa2454079417d82fa016c0868217039607341849075100a0fec015804704ce0162402c17d061241d402d810d042e262481981cb038e07340e49057088e2a2c0498095005620144bc894503ee261a184c05b021a085c0e581cd0612011c301c02b066b071c0e4898f137a07cc52d430980b604340be8309042e26241cc83870546167c2c684c91a520e942518334874b40f41338fc086130a3430188e1042e2624456830908b23cd41478fca8613085c1844367a4862822184c989115a0c2419ad5e71e350c2614784a31f963f3c9d78a6682fb016c086821713120e641c781c90cea4fbc163830906ce0a34982817d074a22b419a88e19e5a0a3c02c48ad939a3c921d2c1cb039a024c01582d714b50d9e086805b042e072c0e683670126025401583a5100b296c0fe894a8013128c00443a5838e263a1b3c399071e043433a805b27de0b1c2ca8217005a1914a3a83090b1a26243548387038e166c34c85fd100a0d9c3d5836d06d614943ea8e1f115a0e944708be717e62fd45868bfb022656d2470c1c903fa07cc59348ad99f62fac5a18d171a2a34741d6810f2b690d9e3228367115a1e2c52d81c7039218bc35e8aea915b072c1c78395039a07241a5817b0122296c01548058b2a166c23ac7970a950c2623a88e0821b0c24086417d8b3e16542c6859b1e520a3c7e2410d87322574016838f058204347b495e10d3a521a086c805071e0e64160817d070e2574151805b038e043431189dd12fe0a3c0558fc31426529ca03410d82fa257402d8989021a1104af0859f0b2a16342cd8b97115926260e581cd07f20124015410d900a0e640be838712ba0a8c02d859f0b2a16342cd84c92bc2043423a88ad915a3f82086d5e10b3e16542c6859b172e0434456c24f1f8920164ae899082fb25744c8838f07320c24160859f13120e1c4ae82a3115a016c016858d143228442648805094633d40be828f012634820becfbd02fa3d3c3368099056252e267ac1cb039a2a440154a11871e0e641608a1903960734024885f005618a45088f6929065782508d5e5142128660e581cd08862014024885f005618a450c94831ed22852402cfc11eae3f7414782b119e50c264ae8309100a578250cc44d0896422a402c02d070e0e644ae82a300b6191440294170e52501c23d869886130e641c7830893233c741278f1a931326441c3839912ba0a8c016859f0b1a0fe4264838f2be2262416149cd851e3f024c8c38707322574151802d0b3e16341fc84c9071e0b0450c8f691313505caf0496d856228624aec8ad039a072c9eb859f0b1a132410a805b008e00ac67a802d039225747928443151602540e385950b1a072479885f90bde25b44cc81f1139925760e681cb042a011c01593d70ca225747ee8047038e16342cd898927f24124119830b1eea) (q (ReplayFast.packedGroup 6 0x16c1d28081066e110448d872f14090cde2cf85fd00b60cd408d82bf074a01e4040847104de0cda15fc7a900bf11c42cf85fd00b600443228233066a046c02f826f04b2408c7fe82bf0cea0dac41b4471866a167c2fe805b00ee03b202fc3350b3e17f408d805b00be3c6413782591f363e5c15f808100f23ecc7d18f4b1f52114c7c8405f80be0e3c2ca866f0fda167c32285fd00b600441198335023619d41d2830d231e19bc4be8399071e0b0c339858d0b361a3c2948b2f1322210c3ee877680bf167c2fe805b002220bc322823300420cd408d82150b1a0e542cd8727231e0afc18685290e9618bc35e86c3027a42fc1b5836f106e11c403d825900bd11c602d808308e203c241bc399071e01e416382468e4f19142cf85fd00b600441198021066a046c10a8399071e0e542cd834b074a01e412382c70d3a18bc3b0874a874b09641d245fd809a17f22cfc3352bc619d42cf8edf04c63b943b9833504c63b947868edd0b2a0e3c2c6859b0f561ea42a78ef51e0a3c243f485390e4e1cbc3948ef10bee3c042f687dd1d851c9e19a8ef50a723c342ca858d027a20dc3938ef0906f110423884771dda3ba403588d7007e20da2cfc3352bc619d42cf85950b1a166c13288790ee63e5402e87ab0f52153c7e48fd11fa6065429c895d027a11044b6847108ee3f144e48fc092db3f247ea85950b1a0164393c5f70e4e17b4760495d9f923f542ca858d0e5e1a5c02c85f708ca17b473948d987320e3ca2f954d08750cde7cd8f552012404c7908195066d20ce486875a9027204c4194335866a022c53345fd8ca20a84118433580b6010c0e585950b1a07340e48335005603ac2fe895c915b22b40f981fb133122b64c381f514d9207e1b694748c070adc0c5d3fd191902ce2868d8c815b14ec6c7408f8cee1bf202fc59b0b1a149c2ca81490a9a3fa47f08fdd1ede14dc284818b176900b602f9079016600b47e6808f1dfa11f4056408fa11e023c83180610c0641040168fcd007e02cc22088ad1f62065404480b3010a023c301848520c641042208821103e4ec4a04947b23ce2fd2456c0b3010a023c3018485005a3f3412982691fe21dcc80d408f92da00b60478011009a00b2047c8ad29ce02cc220808f214a017c83c908f08e2418c23e8efd00c222b47c4819f0c06410428487a5101e0032456c05f20f202cc04790a508fa3bf423890630c064104847864b08820e1c1ca90b928f6221ca0491e7217a22b411987a9062d22b6059805f20f2423c238906308fa3bf42208603208242e4a3d88872812479c85e888d279e141c2cd858d0a4a463c78a901b030a09742b68ff10a6e2622047c2150c064104059805f20f2072c2ca858d0b36073446c8efd08e6423c8318a09217214942838a111e2a023c0d5802b1f62575c4564a1180be41e405988d91dfa423c5048603208211cc83186610c6e085422081cb070e0e540e681c91f1200f4a79888728124efc7d88071005618641198317035e0dac0bc4a098166017c83c88d91dfa11cc831908f0c06410431b844127f2406ca738f892656097c29a85371fe242f44c4c8451f61236634288d920c60fec5f98a1091b3180c042868501661094242463d8caa534a301c0b300be41e423b84790c0502ce05988d913123d9403d806f0c79262646c80b313123ec4038807f0c7926260698a091fe2262482080b30022017c83c8399070e0e3c0e48a911dfa03ac16082a9056253640f195dd18ed2a465488a0991b202cc04080730c7b418c31e8efc9313072454589891dfa117c8474989816601d48318445211d02ce01680b3214a017c83c839903960e1c0e381cd039203ac77e8a8b08c241049eb804f097e282242fc449085502ce02f907901663bf49e8906303922a2c31ec453211d02ce075802c80bf18f45f380b31f9a072402f8a8b08f602b202fc98917ce017c79c804f0c7a11bc03a885e97eb42e43d290bc8c7b18f426980f497e7072c0e68217010200aa5f3c0b31f9a017c79c84d30b3e163426395e907320e1c0e381cd0086282615280d092db3f34129826d04d23fc48528a09203518f60598fcd00be3ce407295e88167017c79c80b31fe218f40728cf48c7b017c79c81cd009a072c31e8215005602cc7f88399071e3d94160896c8c7b18f46908fb08c7b2fcc31e80b31fe205245f38bf51ec92f9e0378be69a4302cc7f8807119eb096477e4bf587320e3c06982b101060b040468d7497e701d45f3cefd01662a4612c8ff08c7b2f9c31e80751313418c225908e8c7b017c79c804d042a072c0e693d700560fec820844320c502ce02f8f39009a02cc039808100fa3bf4301864b046618f4137901a8c7b3ec483185950b1a166c8c7830d1f1242e4294908f0a9a14dc2858e988c0718f477e40b3839a072c10a805f1e720134301405f814e26247b28bf319ea2a4477e805f046e2fd401789891eca0974508901b231e3e24059807b00ee418c7d881890112207ca0488d70f5242f2059cbf5231e3e243258a911dfa00bc0e581cd27ae410425181d10332022441093b110560a5c05990b9051a57625fac9891eca029c5fa8cf59fe201e402d4bf59f9a2a441298efc97e72a445f3cbf31df92a464c48f65014e01bc016498997ce3bf4269859f0b1a029c266898900ea418c548904100ea418c0e4808d1516) (ReplayFast.packedGroup 6 0x1f629e1c3b9275d42b6856804706254ebe09588252b054e2625694ed2ad13f567ea8ded06ba2e2a9c1c25f22214dee78387c71dfd3a3e3598e8ea6ab193436c524580fa0b128ccc219042e0b0a42ac855065942b618990ad046143bea1f82948fc71dfc3f1424185c61dbc3b08240a1db1f0ca4050c982e605bc01550c3a17a01f41604f318f823cc285ec2c7058219eca3a50b98b8a3f3a487c5bf121d1a9605086a4a0d317240e3956b20d21a741254fe187b63f82412d0ad104a0c4a858c3dd2ae942b61898655062d42a61ed83489e130b8c78450a58216564a579c3150ca22bca84bc6970f6d423e2df84c6a11717840bb81ee9f2f3e5c1a5426ba20643bc135910aa0ff1bbc3f350798b32162c29350178cde405a83ac67f0f5d41c647c88eea0d31ef44e4824b0bc619dc7de50338542077a182c3b7060a40ca831c423217e013c151505f80364f6282bc26f04e60964931504d84ae441279fc4ff0f121d8479f50498efe0534876504582ce1542820d15304ce440281ed11104b6454a1a3c2e3068d40ce14c839ea05b07ac03b9374a0470edc09a80cb03ad407e49189311521406e77382711df5405e33887ec9f2f19fc7cb5013926a2a42806c7c722394026933911104d2483a802c5032ba54006038817e9ffb553cac687e69ff30b1c160867b1feb01cca3a4ff18f2227227f6c50725553fa62e98d789db31b2476c4fe58ab64e227f0c79702ee0d2a7eec5b3094a1f327ecc01127b10916ac6824527b201f42a84fc985c608a43c187c11f9105d60ba81e89fab0d941ad8b7a9fa724541a44fd18ed656ba7e7c3bb2a253f361dd8fb29f971b344c34fc985c61e0c1ec87c304813f163b88fc382660c627e0c697090d06063c881810fa93efe36782a690f3092c37588789f7b4e2c0a3424d87c6178c1264fb7871a0aaa7d9c6cb0e813ec602785269f5b23342a84fa982d610cc2a84fa3880612b27cfc5870b2e133a7cdc21b1e213e5e03c93ee9f2b1f0c141839e84530edc114876f06290d3e0b1834e9f130574aa54f8589f2511a7c0c1cb05ca4e0a7bdc21d06253dd627294ce9edf1cfc4094f698bc623927b2c123026a00aa7b0ccf50a553d5e46c878d0de651141f0827f1e7109361268079289d3d5630994b29ea30e4c1c283149e9f047c0154f4b890e12f42424f4383d624f40bf4f3f85ce1d2a409c813052d2bce18a831700a208c2578caf115e618ba697c6af1a5d3c46172802a9e0b16fc2098f050a491e7e3cf8f109e730b0c79c82c69e774e44a65839e9e7301e4a3a4f358d2e1ce2798c2e7073d3b96772831a9e5b0a0c3174f29809e108a792c02302fd1d1e3a3862e9e431224a4b847e9e3b01cc9ec4f1b9392023c1254f198bc60f8c3f64f158dee18ba788c79b0c5d2d1e2e18b469e1b1d342954f0987b60e7a690c3b91a413c162cb84c69e031ab4ac04efd826614aa77ac78b1dad3bc667a8231008e1222774c4130a550906317879504820d22772c39305553b863a788e68f2b1e2c3ca862e9dbf0b7c18b4edd87724dc276cc3b7045209fc1524ed78dda1bc43174df594ce37d241ac47d10690cd622f83349da7071ca7845778aee56aa6bcc3d51af128162e68a0490bf197442f4b0b89f2567a268c44f09a1070e03594e2807b00f4a7940fd838603f22ebc5d716152a461e88a90930f0eec4c34cc38b5e330a761c45f28f50a5e01e82968a8f19e42a34e7380e24d5270fc3b32ad936661de94649a43170ca8b48d78b76555a3a2c06b11ad1ba63868665056a1a6c3744307860e1d12291c6530a4533d602a94d897eb11eca0f48e9810223a25f9c05523312f9e2ee85fa976b07b442782a2968f4dc40ee809b27792c2e1eb87de9523174ca854a718bb60f743f44a6d8ee214a2533c0c52b05284606395a694131bcc12540379e663cc42d0400f813200dc0074a058aae4e224e4c5e307c61fa24ccc5850b1e26463b89558931305941ed8346930f1dac3e9497da6ea2a2a4b6c2c3058e026ca97495d8f1e1ec247bc5c703b91b5636a874091b30f8437987e690fb1e34a4d487987c6178c12587e90dde526a261c3e326f512de25b84c30b410dde1bb837510f9075602581d5292651f23a2c1010e89218e328829f0461148e029852290bf18cca42483788f623da41ac675104713ac34c480580e203fc0d5817e8eef01cc33f94e88e4f12f436b46c380ee038a306c1f31c55167e2cf905b20ae115c816459f8b3e40e422590328b3f111422190708b37032436b4471856a364a213c3e914e1102e0109420874b11dc5a34395840207ec585433783ea2c4a19ac19f10c50afe31b840c831311ac5a3411b88d602b625e81ec805b00b402fc05f0236201419a85fd00b6020402f811b066a17f402d82bf100a01e403e83990b2a0e3c2cd827320be3eb47b0818911b20b1c854855521620ad4056433584e63fe208dc05f066a046c77c85fd1e7d062634e805f072a166c402867b057e3f1c139826520be3d847d68fcb07e6018432885fd00b63cd40108011005e0264a0d823304620c2c186828d1f0a1d2c0c480fb28be0abc06b883528aa20ac404889710463d1c306885f0112125c81e844103d90afe139840a80bf19142cf82150bfa016c010805f0ce20afc34e872929390afe2cf85fd066a046c15f8427066a167c2fe811b057e))))) (q (q (q (ReplayFast.packedGroup 6 0x9a496253d7803a4f5ab30d3570a0e4c1ab2fd5291515597697c92fb0f8e4bd2b2dd147229a1f1c8a556598b6e59622fbc5b928d617dab2cc5250b1e17eab2bd23b088a48baaeac5b726e51086aea86d70f861082a8bc2e12a2d54c617183692a61591e3b59646acab1b2ca6c555387c21f9aaa1c21f00b15486339843691031eec13c88811af1543666187572aa540ce03c93e4860b071c182858b206541a61e0906891c3019c47046d3877e1b4aa27c3cf289d3e260908f888a8f16dc5f3439980fe151a016c399005a1aa41c382a8a33316bca90496da33225b2a58c3d12a19507e1de9542855b01dc156528b87a23562940c267049e4a0292bc771283e04eca5892570a55049e3b88417024e14a24d9c1f9136546d689284592289467e945919f056646d2a60c16d29813d8609987711ec23f12456c5e7115926beab48bea92ef25dc4d74a8992f22a242ab8a8480af089c02b4fc586de3f1292fc01b002203424bcc55d0ac62b420abc11f02ad22b645689b3040225e2826d04d24be0964889504d84de4132b29c5231ea15946340862e9e53013c20f44c5898a3ca2b27d113088e4452b26d2a308924ac2772cee5083940ce1db830b2065592eb1a9637a24a58dc8a256498b2e1624294564787761f62b22c38b07020c52b21c12b037958ee10a963aac8317243ec563f88c24bb2784c1c91e11406e80d826f04e64062b1ecf6526e158d6b1a92f308924c4ab1dc219054958e6b1a91252c6f111c899563588aa118497056338b4e169471356318ca21b7ab17c1930995055e2808156ac5b343c2018d14ac5755a4608562983da106c40586530631589eb13826f04e24512b13d11704e64b0a881d103083958962d485a51c89588eb118b870abe38fab11c5650aae2e22626c5ab0b4e16946264ee580aa3b92b10c5a70b4a2a623b2c3bb0eca1f62881c3b9026a013c0eb5057a0ae588412d82712205588682b910b04ae4462884d6212212093c87c562184ca0964904561fa80e0342b0ec0c30055583e30d86290dbd0b9632892d282af0b940ab42f58c260bd2188c1ed062148662d485ab0b4e314a188c52706221492093c12700553d3e78c83e30a9207aa4d7c9af03ea260a4bbc1fb040225da5eac3810fd92f460258f4e939b4c3499a8455227d0e561ca89cd18650e560fd820117a90cde1ca8337072a2cb40ff8bd0872b080c1ca433783f20cda905c64f08353ca63278f28a40701147a78096a1e331dcb07426d82be0d1a02bc12f00ad09ae905920321e20954136826aa407482c13a825f04d543c687882612405482e905921904a209a41355219a4c6094c88c520ba432482c12e90faac37586cb0e825504da4422b0ed0f904c24822b0dd249228a094c9434ee5876e013c0298ee4ac330b9408f8108ac2f059c2a6561580ee01e41a34e2f8b52169c71756138772071c788d3911e220e7ab08c07501e94a2e15a82b1251523de06388f6ac1f322c1658c78a4c3498415992c69d1316a42d385a51d1131de16882d718ed58362e6853c9e4b006c792560b8b863662b04c01d00220512a27c5d502a207923afc75f289d53662e094d8a39f0e043f45173a2e607448e7555fab5e557cab556078c9a1b6ab02ccf52aee510c26556039af24e4c780560185c25782affc21f1b7557f6a2193a703ad57ee322864d0f5d2c2e2e18b0aabf30d041cf55f78b86149aafac3e3038e1efc1e0939120d154ee065812903ad1d261f18ff1059205fa1a0c3410e914e2e3c3887d0816009c0bf4747a7161d1c2d054b38cde52ca369c6d328671d9c3e94749820a1d2417747e387a21dfc3f194332a753a3ea878e8eaa0b0eb42d89504abe74f6478e807d036557c62e08524819b171c09480ccabdf1dc4a9855ed87a21f8a6a4c21f1a9157ae21795770fa557a600e814287470e8c18055e780a20a8a066c0cd03b157961d487ccaa3f547caef55e38a0204241cb85a0a81b19f4a0655b3822656caaa6c6132a99578613c83ab06fd577e1d787cea8d3187ca3455dd8026008c0a145e58bca1682747d5932ba2050a697cd2f1d22352c3588eca9a5f3a3c3568d2e9d1f3a3c6a446d5877e1b524fec3bf13f9534e1df839e9c23534c70855db8d3a576632886d6abaf106402b55b58f1e518aad5c3590661567e366943f0fa5560617082feaaf71cac1534ce58fe63392a1ac3d10fc61dfc0a6943486670f44abd8332aaeb149c294876d083d55b63ab85af022655523f1c5d30fc555661d78f00aa9b1854381552f8f2e1ed2a87c5c12a1d545e0a68f96aa171b2c3e854f18b8a53c2a79c7690f6153c636894ed8ece1f42468c5c50e821f5435f86d111a1538e339862ea9bb13dc28854d98ed21f42845c3db2115534e6f687fd1c1d1a961cf82bb85761a927cbc3d10efe50d45484989ab8a05947cb8988a9970a8ca5cc651292d52de11f82c0a95b0ba41cf54a984fe4e3c152804d294f192c119549d85d6526e3af9196a92f011c11954938f2e05b4444894b0aa1521e32582a6a90b16d408a9562a90713e4a2454818f1a1a62a3ec6710f4551ee02a94dca8cb213443682fc9b5f51946d7835f1bd951961ab835b1b75513e3b6862ea87f0aa41529421809a0462a0fc3ff07f21492a03c04d00960c4a9fec59126e93c5637a8f14a7db19ec37c53d7802204fa579c3bb15e6) (ReplayFast.packedGroup 6 0x1c4039834682732db43d287a90c8a192434a864b0d2207548b88e97242e08843be8e21027239bc60e93470fe639dc73a8e7d2cea485c2ad8b9b2b6231241e38c1d0fe639f42ed84f70b5e0ea418c810b0a0e4b4424f891f1cbd127e0df87b90d66127c2538d2703a608a442482df10e620f42998330983b3fb496d4b6d8f4a1ea432586950d22192432281d522e2485c3388b6d2d0a59f25b6d2ab11a7111422f967882731924110813b0f4a1ea4325831902723f1432286950d2207548b8921716da4aa460e844508be4adc469911c96db1924110813b0f4a1ea4325831902723f1432286950d2207548b8921725922db4b428c1c96db2db460ecb9b03fa31225b6c44508be4ae488f88d380ea025a110c7a50d2219241108dbd1a822db46d888d296db14ac1b28b6d025a307410096591bb936c63d286491a8259cc3488695044237143d4864b0c8a07548b8921725925a1422b845f25aa4b04908911f01d6371c2df84ce9a831a441108dbd0f4a1ea434a864b0c8a19240ea91711bae35046d892170a0e4b226d8cdd71b8a0d6c6d887970f22376cb3785590fe63526131924e9a831a4434a82211b8a36f43d287a90c96191432481d522e2234c1ad8db10f2e1e446ed8d491bc1234e3488695044259fc6e242218f4a1ea434a864b0d22191432481d522e218c43be83af1a8238841af9217044239bc3ab92a9243a4b6c28487f31cfa39d43c8878f1bee0f1c170830110d621cc469832f0a6e094c95b88e3261508861af9217075e1df4282852b02163a2c954921d25b608843ff87f3081e39f473a888d0f224f3c6fb857105c20534180958f11a53a2e282835f242e5a1c88d87c7243e0884a07888d279e3a2c2b582030ad93a2e2958e8b0abe2e6c09682011891446e1af92d50ffe3a2eb2c8e769a831e943d486950c961a44322864903aa45c46a096831d165a1cb3d911b06ae0bdc6f7924b0f2e5a2a88dd2172436115c22f821f257a446c68d968981d60a9ab3dc7a90c96191432487a50d2a1a440ea91712d0e19c43e396892cf6485ab44c7a50f521a5432586910c8a19240ea917106ae0bdc6f787972d015a1e96482f7245e1f1c9144e8b9d160d5c6f787970f22392c72c968926b61fc4b43568b9c965a262ae9687acb23942745d673242e3a2c9548e2d08be16fc847911d01d6133ab41c7a50f5219241af967d0f4a1ea432286950c961a4432481d522e20d7c90b86712d065a163d287a90c8a1a5432586910c9207548b892170ce21f1c952844508be4acc447911aad074aac96a967b888a117cb3d56818c921914325924f245e595c92c845f11c659dab3fc6490f521e94b3ed2a90f4a1ea432286950c961a4432481d522e2485c222845f2cf935262ac87f326b535066a487a50f521a5432586910c8a19240ea91710ce23504b3f8e430eae5a041ab8def0f2e1e447258e590ab24d6c3f885f71ca15a0690b844508be4adc447930aacff1e943d486910c8a192434a864b03aa45c46a0867106be485c222845f2cfa59ec96a92b322361fcc471878f2cdd59f63d287a90d2a19c495b888f223959ee3e39679a23e599644792b89a833504721835f1d2f4b249544d498f4a1ea434a864b0d22191432481d522e235247218e8706be3a2c90b8e9725934aac3e392a4a42f59949624e978f4a1ea432286491d161a54325869103aa45c422b844508be484496a92b322361fcc471878f1d2d48463e384a7223e4b048bbc0eb22f13a2e96892c92552115c22f84a7257e447407591769a931d5c7458d41080638b41af87f325923a5c2ac96789a831d5cb2e92a90ab20d7c1ab8e4b0f2e37ba0ead56b130e536436987d329e21f442dd81d51ca238b46de8d1b1c42390c201821f0ac648920eacd41189237147378d271cbe0d7c08a821f015647040ea91609a8335041af835b1bba375c6d8967d0ac61e4497d87f91bc135066a092112cf635242b18dd6a423487490f92110a0e17c475b4d41a542485cb3e821f1a82100c698567d9bae100c6e34d499a92377274bce9708063afa6ffce07080637fab3dc21f1a92158c6a0530ba226141c88e51718d223ab288ac4a1094e4aec0759170a20f16dc29250f584a243d2882d113088a445287ad107088a4412879d0f3088a43d294dc44924494936926825125193a2e9ad925d25b64c2c2ac825108061114745929b2cd24cca9a3c5570fe239d2916d3470f8e44b49168269255159e63c78e8aa68f4d1c8974e759cfa1e3c73a48e991d259dc128900da01a447ab3bd1010f8e43fa474d6770f8e402489788e9088a44f2b3bd12d221e1114474913aaceb1e446fb56738b2e162429256719a821acc743566f9bc21d5c75f536b8bb254fa94ad66126d5495694a92548bdb17b402c566da49617c492c4861807e0944b36929b10c2141c9e9d3d3082159b6112825105ee4a6a93ed65724fa094495c45f789d217da9d5c03f0a0e0bdc9d55347a45e09a4955529980b24bc49a39299007e141c9d5d3ab08214a6602c934705ee4b0294ad2d104a24a52937d2a504a249ba886c07327dd43f696a925904a24a62875d15922aa44a487e911b0ff600fc128910d108a43ac0cb93a5088a44dcb35c8e92cd31e5c46653a58a0e4e92b33d665249a09a4b2d524da49a1f1c9275665a5961f1c964528da51e1f1c9465663a496)) (q (ReplayFast.packedGroup 6 0x6248d28429112e226444e945528a2209c0448003000a035c0ac8259055e0c7c1a3d58d24cd06263d4803f204e40a4338825924ce01e4a748265243d00be3d4803f0f4a021401992cb23e20654236834726ca125c02e8069078e4b04a4681890cd645e496a91a5005e0264044882110560a4c05843c78ce21e943d48069007e00cc2368085259647c40ca834726ca134c1e394bd204e40a425b84b90a66148225bc03f00d211b43d287a9010a00cc96591f1032a0d1ca5e867126ca0f1c28e85bf204e40a426e84b70a67151421b44dd80d219c42669525172e12443c4840a878f021496591f1032a0d1ca5e85bf26e610da1a3d2db00a6015418c81b923a2487c17d8b6084d3141428594bd00a64742019c03f0f5200cc95c846d0a9100ce01f87a90f4a4b6c9658069108a499c01985050a1647440298423297a125c23b92c1259617bc26e40338f522114933803328ba2312019c7a9108a499c01f87a9259600cc03081a50ae217bc960947722f200bc0444221832a14dc2b6403f8f524aac96587a525b600fc88f8ec31122209c01a826904b2499c1a3805d04410d1e0448195044321148f8403f8f524b2c1a392c10bde00fa0e1c66d283900fe3d287a92596307496d92ab0c7e09a41a392c1007e45e42518409111a4f3c44588af007601a433893a50ad6138c0c285310e0a1c8438b88e325aa4b6495c869d0a6e1be48f88791271600a4800403f8f520d1c96082690f4a4aac965804303864b5496d85fd243e00fc1279267108a47c42f781912749070e3d48347258209a43d292db255618fc9658c1d0e421284204888b111a23e448683c70d6e183c3ad82f10386529c90f41c38f4a1ea49658c1d25b64aac31f8269068e4b042508409111623e439083c70d6e182444394090ce2093c93388451fea47c43cb81c304410f1e1468291260a487a1a3c2690f521e9496d92ab0c7e01a4338847d0d321cbc39692d525b245dc191c4a7007634b40aa42698f524aac96586710882234a11ed2b9088a4aaa0ead2ad088a4a7a09cd2f1088a4c42034c1d502721924322864b0d2a1ea43d283470a6601a4134823d08be43ac1319676847b599cb31965a80d314cc1a381390c8a192c3d2867100d208f41918ff50f220bda191d24d2496094494442f78ffa1fbc71e423d80d214cc3258d4880d314cc324864b05ee01a4131922e80d30d1c09c85430d5e1ab417b853303aa192432586950c621ea43d2867108ae111494c85f70f2e3fd493e8861241e152403a80eb0cd6491c1e39169233647a4034925b00760c8c15b86670822219411e45f7888a18c4471968127564cca2a1c2f703aa1924322864b0f5219c498390fd088a01cca3a932d0f2e238a17bc34702721924322864b0f5219c43f787fd05ee1c7c914926f108a01cca3a91f30f2e1e4472788e30a6e4b9217bc1390e3e075422286450c961ea43d282f7265217dc92a42f783aa11141a381390ffa1fbc3fd853305ee191432585070a86098c91b45438c921a443d288e30f1e150c3eb91071c8d14ce1a381d502721924322864b0d2a1ea43d292171d2e117c474853303aa1e943d48645242e192474b84450d2a19c4b3245338f4a1ea434a864b0c8a192409c8347242e075474b845f11d2111422b86710a66223c95945338f8e4afc29992b691d34034875434785ee0d1c71d4225807e08922fbd66911c514ce03a93d0878f48bc92e8507249d0bde0ea81390c921914348864b0d2a1ea43d2898729b21b4ca7887d10b760b7417b435d8ac64bea17bc35d19f6345468c8d110ac6100c97c92a105ee48921aec35d1b6e3904713821f0d6259b21aec35d0d6236cc715821f09b655921aec35d080636cc715821f0ac6492a1aed2f52452158caff434785ba04e2114c3e303d5088647192b883ab04e434a82dd1c3104eea8186fc82731a4432586950f521e941108139027638841b2835b173637dcad88c490402597c73b413b827208843d287a90d2a192c34886450c9207548b8835d2cba0d1c09d836506b614cc2fb855d04522edcb2c8bc084531e9432286490f521a54325869103aa45c41ae965d04420d1c09c813b06ca0d6c29985f70aba3f147038eb7078e1e441718ebf04521fccb3893068bef3ad47e28bba8a67158c2ac8ec11776382cad8952918d207cc66f413b8276156472543478f4a1ea432586910c921a5432281d522e2088409c835d2cba09a47a883190c3618643cb83470276158c2b38e51171a17640d585fb0bfe161c2c4854d00ea19ac07580a524050d1eb22835b068e56c461595c103e632b2134d22d245209a4894435d82721ea432587a50d2a1a44322864903aa45c41ae8533088a117c28385f72276455487f88e904a21e5c466910e8bef17dc039807524f6094491c45f7972e098c91c45338f4a1ea432586710d2a1a44322864903aa45c409c835d1c7214cc3c88d490fe63aba299c35b0a0a37fc299935b2cc2493cb3382511fea4a32299c7ff0fe6384470a849f8b72555a1e3c6490c8a17da1aec7a50f521a5432586910c8a19240ea9171044204e409d835b06ba381c7e2834686bb1e943d486950c961a44322864903aa45c4110813902760d943cb879106ba1fcc75f8fc5178d0d761319680868f0d945be413bac8a390c7e2813b171a021c1ae8def0f2e392c2b0965b012e) (q (ReplayFast.packedGroup 6 0x11c08d844107360e2400783f90c321884118845901d60aa4299820d211a4184222903e801f0e6c2ce800f0bee03ac07480a4801f011c2208097030a046c1cd838907220e5c2cc8215005603e42fb80eb01d2150c1789203021206bc0af90ad217a0aa4af9817d001e405412b8fea801f1cf47f18f2b1eba40c47bc820f00ca0fc4284800e8e7b11147ef8257200d17de2208047012e046c2c5859908b251ec4c8819288b311642fb905d088641ca2fbc457088a416222cd031206a112c81d411b888217dc08d804700ea025c1fd839b0b3a085422c80eb01d20294015854302ae4df22a1c39b071208b4119865105511166220873d0bee046c415845908821cf42fb811b1056011c03a80970eee0fec3e1859d073a164c2c58599042a195ca3d84e30aa607b4355940d0cf204cc29493f90a86118c413482b808e01d404b877707360e241c88215207e33d432b947b09c6154c0f68a670d5619e409980c917a63fbc8558f871e6e0b0c15482b302fa41dc38b81d1181d18f63bb82150cae1aac307c2591fdd17de2fb87770e7a40fc10a86570d563fbc220819303da51ec307863d215d183e186860e8c7b16643a689030616183e12e90188bef1cf4220846708d2183c343827504c217dc9e38fde8bef0fec21287c30b3a0e742c9858b042a015467a865728f6138c0f68193051a1aaca0682f10cf2125c28285f71fb63ffc7fb863d29563fec47d873f106518e634d87070d6d183e39e8425088240eca3d81930ee2183a08dc73d1dd611043bb8efb0c723bcc67a865707360e2408d882382b60aa239ec73d10461174415483784b63b8a415c2150d56209e12d8fea90471cf422e846108824f1403a8ef68e7b1ddc220873d1df601d49e287770e7a3bec2208075008e0fec10a86ab04663fbc410907708ae4232410c20f05e2025c0c283f10736167407480eb1ec63cdc05280650056480c07c8f87001e14248464777842a192c304473d88be4232393cb9d17261acc5a246ab8f861f041fd96508d2b14d4a0540078d56001c473466d888e0a5a333c7c30f7a1c14392871d1de61c9c77f463988c63bda318c63708c2522a307c6330c6a42ec840811b20d518263e187c107f6538a2fbcfe71fbe3f8c08d8ff28ae3423422a8ef68ad70cac29d856a8adb15b477b905d089240ea2b6c56d1dd6114c818456d888a117c77744598ada40ec22c90728adb117423190348ad70acc6ae4545866e24242a281f703e230ea2a2ccbb03fa2f722a1c39b07220b0c1cb834921063f9c807907d064a1c4c1598d61299e4f7c11a45338a66111c228903a8a67417422e90308a5f3f9c03690588a3b06ac9c644e38f861f0410a83f90cae18ba26fc6390a0e128420444dd8cc2198c7f144b98c6e18d482544b7896e111c228917c896f45ec22e917e88db019c9f344298522459a1e3c6532ba90e963fc953684d3141c31f875a84a307ac5454195877616eca894159861a50820aad4d70a6e182c2b6875b284a231a01fc071008a14ba019c03304a244f2002c44100d21e943388699000a00640088017007e014c02481592cd64fbca3a81550f2a1cbc396828710ae1a9cb2490f682b3000c002803f00921ea402a813882ab05540ac931b089e4cda0acc45308ca4c420aad14d2286112c89e4139a01209740ac408982724c449758457263500fe002803f0882011c008800302aa098c04441558ce24f3201fc671088200140088033032a4f34128400580d219c4220800502aa1e94001803f0f520654128966b209a117c12c928e84a34bac22f931a832b000c89e93c70313095c888415580d219c43d28003000a00fc0aa826f000505560aa913c82b30944880415590e2444412b8002807f110434c870500660fe4a5e841f0a0a125c01f844b08a645748a19477074a1cb4869915922b60a4c31c869b0d6e23ec486826322020854a53823105e20edc3ad82a90e7a3cb201fc26f229900ce019914d08924bea019c44508a644ba002c003000a00cc01f844520aa414c1318257245e233c939413982724bec22193368273109422581388113595c927405d818e132a019c0050ce21104019888f25d64c6c22b80eb027100ce00280690ce2110434c87a500664bac98d9333230a18fc22b8507007604e4397872d265a4cc40aa84a727a623f2019c6710882223a002c0690ce2110434c800307f252f420f80050112017427585bf00d219c436784cd0e6e0a9c2488215006503ee07d800e811300142208069083e000c064805da60a098c41b923a800b000c002803fa13e428c12b8263251e233c927403390fa529c6228702800b11042258005210e4224001826300b21ddc12b9284805f13342cb8990800b01a420f86711045000e03487a90ce24b2c01f800308821a64002841f005e447c41b92b9089613ac960402f88a64ae4438825924cd001696580110092447c232845325824f4495c4003807e1ea43d292db259601a43388003223e11ec134800523e201c45fa849708f6012434c80970e0a13ac0c292c10bde15c427188af119100163d4803f0006447c41b92b900d24b2c3d292db08f609a45fa849700920fe433885370d321c14002807324ce070c44b88af09d6137c9604005812e0614a6b866d0cca499c96c82171fea3bd4a6640038f524b2c01991f1005e4ae429b805d032a) (ReplayFast.packedGroup 6 0x19441a84197808e0e242c581ab27fe03ac0ee4155a032141c31f84250b2616640a48537032e15340aa835f1c7d1c3e31f800f0e7a3e1c01e888d279e1c3c7d7853728291c3e02383890b260e442c58071035e025c07480eb09de4dd40ee85448813046c007839b0722198425c840920961d649df8fb90ea61c3c430c25b1ff51d4e20487528eb3003c44a93b1007a3e3439e875384e2408239ed4f5061619441a893a6881312e4330811b001e102439e93bf113623cc344825b0e46400a39ec4090e7a1d1612d82711fb51cf639e825b1f311cf6023800f07360e443df8071035e025c27880e901d60b0437f825b1e3e3d4c7c88ff68e3314d47ff4409881200943d6470f80e60ce407490bd1e39102608d89190cc2003c318866d0a0e1022336c271200d18c6422891904e23e72204c19129ad046e204811b04e2405228ec25d1fdd102628e8025084a423484d866108121e9c84c903b211a18dc00790a30c623e0c14b93b111da1c8c3444631a11a003c3de94f506164e9c32890910e321f1c73d83510909102684684f10e1e40ec007858b0b32011c9fc8525213210247c18ae5061606c4af444098e0a18dc204440f802a004419c817e88134e8414b40078c6e1cfc34488ed27625094318840f08121d640038efe8bef519c3a2451d8bee1c14012908d0cda1474387c2731ded1c26476885e8cdb1df401287b48bef046c33685f7001e164c1c8897d01d2164c1c8800f12fa425477b891504c23faa336c5f7004a109400787bf211a40ec84a8485008e19b49fc90990e7e4e54a7a82331f060bc4409466d8f861efc80a825f27da3faa28ec047207618dc334800f0b1616649fc852521321a2447688eb2762502433687451f063eac185851c8c073d9c82180670c6e530a2fbc425004a046c3be800f0f7e428c3ee870f1cfa12143d693f90f69046e84680258f861f043df82150c96046c2fb84f109ce13bc032868f0c5e1be40129091212a180c84d90a30fba1c2458146038f7a1e9485190990e121f1c57f4025842a1f043e1864b0c5e0094205858b0032529c92b87bf0df201843de873d10c221943018aff16062b6c57885070dcb1fc482a46038cca0fcc00787bd0c061b942158ac9155e250444a87531dc121963de9047216e141c54c8adb0d5a2b7a430c861218e1e948624861842a1f043e1864b0c5e1ef43df88610f4a433c85d870915fe2c0c3f88af090c30034865904f29ce3e3c86885090e122b6a39ec4250b2616643be85350a962ad2301c7bd0f7e2aa45848ae30d5a410c84885090a0e3e2ca7390ba8bef192c263811b0bee039c39e86750c0620ce12c8ff68c07003c3df88330e5e180c42bce690dce3992419c5f7001e039c1cd83890552180c1658d228e7b192c3e1839b0f820e2410a862f041a006415482308c0717dc0078a8b01c235d22fbc00f0b260e444be411b801e164c1c8811b08fa15c6074897c8237192c08d80650e5e139c325800f07360e443de87bf098e246c7818ee305860acc6bf8d7b1afa1fbc787411b8a66046c77f4533a60a0d461cd838906a1046e775863b02363c1c775864b0f861f042c587bd0b3208542998f0b0ce218bc78785251dee4dec2838ade8a673c1c775864b084a003c3e187c10b26162c2cc82150efa149477b854b0a0e14d47358ad108b31a3c317411b9dd6003ca738edb1dee1eac3d28ee71e1614d499540658f861ef439786d6801f019429984e30ce219d4a3d84410326003c08d859307220e5c2cc8459231e04cc1a4854b0ae217dc7858453213517de2fb8ef71dce3b8c29a81a7064a2de22fbc453202a09747f545719dde3f8c12e900a8a67003c08d856c898f19bc8ab44718b3a162c26485fd098d11662c5859914d90196032800f02363bec83084530ae1019608d800f00ca3bbc2288ef680cb1154234905c801f046c0238065294e51ec007853320c10d4607582a8801f0194a3d8047294e003c03983510ad640fa1a8c447088a4232032c11b00ca1164220811b001e019467a84e303da0e441cd806f00e60b0403883890f7e022c5e986ff08e241647ae8fe306a2419a238c39107360b043df86ff0bee052c7cc8fa71e9a3ed41a8c7170562364a0a5c39107360b043df86ff02963f9c7a98ff70e2e11c20a5c5930f7e1bfc1c881ef02963d7c7b5818b8e2e0acc6c9414b8f7e1bfc2c98391072e1664158814b215619c41a885550315052e15885930b3232345ac8d9304ae052c38b900f1b1e41dc3d485548bef113407cc25b1fcd0196007806f00e201cc08d839b071203e407585f700ca111c2b58cf502fa0aa22b5c25b1fbd019608d800f00de01cc03880f901d617dc1cd8021071201947d79305055205f47d084451f5501962fb83910b2607bc3e187c10b3208540328fef1ea6192c31786710aaa53147ff40658bee0e441cd82c10f861f042c983970b3208540328f630c9618bc338866f06a215547b6856b1ed501960f182b107220e6c160859303de2ca41c8859303de162c1c481dd179a095c3018f3700ca07441858f868c071efc1c8859303de32643e187c1072e166410a864b0c5e19c41a88555191232443018329286917de2c5838903ba0e441cd82c10b2607bc7ae8fe31f4a3cac15881e3179a2ca40e8818f04b63de4805918f20c103e6045800e80cb3fbc12b9018801f)))) (q (q (ReplayFast.packedGroup 6 0x482c877720ee1f043de82150caa539c35583511fce097c80740798f861ef4b184025800241643bb822120ed002631b829710264ec430594c8800300940d08009000241dc03c908102aa02ca110c271201d055600785fd0ca209cc138825b1de6403c7f38047123253d42a1908309c23dfa059c009004a41ec0009077016641f4383869b084a068403c90810c6e19841f9800f0e6a09cc138825b1de6403c7f3891921061cfc42f88ed11ce11fc54740b38012009483d81a1000241dc31b8661001e09cc138825b0e3a3bcc8078fe7123219ec8418fc70bee3e9a03cc27304e23bcc9fc900e800300240d08025001e192c03c94e700023dfa03cc0250012003c238864b01660cd483e85fd1e5e3e447af87c30f7a1b5c3e0821502aa19d403c94750c5e0064119836b07d242220aac009004a4204238864b01660cd483e90890d520684007839b0722162c3df85991fce0b0c1598257201e463c7bf852d0a1a367c6bb8a1b0fba0552059c64b0012068401287c307361f041c8858b0b320854110907d084e18bc33a8fe705860acc12c82571de6403c9fc918f21023dfc29680b288b3129c54a4427801200948448009004a41ec110907d0e1a0064417839b07120aa422c8737084e403a110c009004a41ec325800f0f860e6c3e08389042a19bc3178019105e0884154908908b20fa680783e90d2e294222cc009034200942c587bd0b32463c0ac8f7f0a5a420428687c715bd08863e1866f0f7e1be2004c00f0f861f043df821500120884325866f08da18ba19ac7c30f7a1ca436b422183420cd425084a30442429c2fe8f36844300240d0833509461f0c3e087bd0f7e11642b785fd0ca20884789941b1e92238456487f1159d15be00481a1066a128c22c8661094215bc382800f0c0515be01284710236429c22c87c307360e443df86f90dfe19ec1604459922a088412d827301ca3b8a110c25b1e3d062e7b1825b1ea500260d0802508e2003c3e187bd042a00240c58705044242dc2fe86510dbe3cf4251845921561984a5d44598f8210ac345954888571a5c53e422183421284354818b004a11c439a8705001e1f0c3e082150c9612e20c5c009004a0684238800f0f861f0410a811b216e12840c590ab0c961c8455084591cbd062e0d08009004a11c408d90b709421c6c7404009804a11c40d084250316002400782210236429c388847f1cc9046e3e187bd2bb100260128471034210940c5800f0f861f042c587bd0b320854382842b0bfa194436f828d001215bcaa48a81152a120c25182711e4653d49fc852d02363d042868aae8adf06842fe802508e21f0c3de86510dbe0a34004800f066a128c138827304b63c8c76a8f1f29ea4fe4023867f02363d041198f4509c30bc47b74335804a11c4212800f066900260048f368857009423881a103161cd219ac47f1cb9062e00787c30f820854325818b0c5e2a0434b87171581062e32587c30f7a19d434586d704420e6c1c882c303150886250870b1d01062e0c58ff283430094238800f0f861f043de87bf042a068481f864b0442410c36b8729208e415419a862f0ce21a3482787dd1cd108860d0903f004a40d43e187bf04421c143858a61208d088631890470cca009411081a1207e192c81a8471001e1f0c3e082150972138425289071e4e226c21580610add18c611086a9034240fc32587c307361f041c482150cde18bc00c8231055224547ef82590adf039477544e1834240fc325800f042a138432d866f0cea411c7ef869b291d13863e187c10c5e2a0434b8ac089733a0472e8a950d1a18ba110c1a1207e192c0129035001e08547ad84b90442225a25cc0670f861f043df9165085648547ef865b208e506c236c6f9066b1a5c54042218f861f043de87bf115e15bc27086e9208e19bc3178ac90dca2b3a0d0c025206a003c33081a11eb611b444d88f3001e09c41398725200e3bac9fc84b90d1106863308025206a003c138827304b61c948038eeb1fbe01bc9fc843b0972413c34488eb2812502c29a903a800341e43e087bd0ef61e943d582f120e6420c8078509000100de84885fd006d05563e187c10f7a0854325862f0ce21a3436b800c823712842518f8b0bfa3c5a012c11b004a109400787c10f7a055424281a1207e3bec03082210caa539c83c8f870ef60cd40cf8509061a06e44079019216609744228fee844300940d0903f02aa3bec08d800f215e141c7618887111a50249e791e7044242cc7d788450c1d06860aa81a104e63baa0d0c02502aa1f043de901b0342102632a94e706a30c3483c877a8343009408d8155084a1214330901b0c6e003c3e0858b0b3214940d0865129ea09cc7838edb0a0e096c14b8a851dc64ec473088ed27b63c0a0d0c11b0b32162c292802502aa1094242800f034209cc78341a1832e1ef42838e710f8e09cc787419784e63bfa0aac11b004a0554a7393f9032e0d440d082711ee50d46012811b02aa539c9fc866d032d0686007802502360554a7393f9032e1984442888728124efc0d083510c62096c7ed43518d2a40920d0c02502360554a7393f904e2065e83c903f1f0e14240cb4001834214d4000880e832f40642c9858b216a17ec2f883eb1c810556023811b004a003c1c4858b072e16642928409207e42bc38781551f5e065c18b8233045a) (ReplayFast.packedGroup 6 0xdc0408efb106e109401b802501023bec38d80010d52134c32b83f9001e1f0c3e0941b0e6a121c7324081800233d4354839b07120aa4a3d83f90b16166410a80c9016e07b40468127217d01e62858e9c806f000467a86a907360e24154802509c6196c00787770cde19d4390803701922fd201bceef1e063b8c34d82b32932459201ad3df28f50096354802509a6000427180350eee19e439a40358002138c345800119ea0e6c1c482a9010a134c24380c903d9009604286a909a6000427182730c7a1c8401a8487004900d6338867504b2164c2cc854b1fc63fac38c8ea0804b000432b859d0b1616640f68193099a406c0ac8009a9ea240a003d4f50a51000600484d3000e02140008777004a12249e34025800e00043bb82730c1d0006000802520c209cc0034025800e00048188035010a00242698471001e1f0c3e082150c9600dc832863b0942103444588f9004a0a3403c90670cde18bc2408a7c80f31c2ca554025800240c4004803720ca12840038035001e18ec20688870c960fc43e187c1042a4ddc41780190c5e19d41a88fe320d60974186900a800f002426984710002003c3e187c1042a001c32587772062009401b9065094212e201bc0010eee40c4325800909a611c400787c30f821efc10a85fd02360cd47959067094641bc215862f0ce21a34414906c804b000400387770012134c23887050e42046c83240078002001c777800120c206840009061067600240009031004a419400782e5123241ac836865f01664172012c001206218dc00484d308e2003c2fe811b00f23cac382828d0076128c920888b276220b44768f471eba068448a90670cba1a22003c215000e009401b8eff0ca201963558836806f00242698075006e019485b867904b63fcc138901d02aa3c8421e406587f61f0c3e082150ca21aac3178679010100de10a803720861944355856a806f19740048711001e18dc34488ed27624904032859d0b26162c2cc803680cb003c32e80090e2218dc34488ef115e52ba012c00707f600242698471001e1f0c1cd87c10722162c2cc8215214e40fc77d85fd0ca23cdc355862f09463fbc33c90ab05860acc6b98431012a095c8468d8516ae40642ad82e50a4a360a003c3fb0012134c23887c30f82162c2cc8215000e009407c903f2156128433c862f0caa42bc84685250a0e423426985930b1617e403240f981f2411c2b582150f821f0c1fd86790c5e195481d904b00121c6c3198075001e233418f866d248610ec7d0904f0cbe1cfc29c88f081f303e403a82150d5619544668681277209240aac5930b32490c4a240f98012128438d86a907f6134c23887c30f82162c2cc8215010219e4317865504b63fec7f585250a0e1cec74340b38166137a040c25b1fed009600383fb0012003c3e187c1042a3bec7818eeb0cf218bc32a8f07004a51fc47693b109be3bda012cefb0cc6197c7718f0b010210ec80d40078012009477584a107e23bec32e86330e161b8c35483fb09a611c4007839b07221ef41cb859902aa0c8c39a8d891daa3a540c582c3009a406c03d9243087625b417281091e163c1c18580070eae371a012c0090e161b8c35484d308e2003c01286330e6a088425083230316039407c8f330caa065c7a0418b8dc60e6c1c882c71296362415a818a84431c2c371839b0722088407282c7129615aa110c6a907360e241548f27094a0a4c69841978442137a059d3b1016503e60238231051a18cc004800f01f23c9c252885f20e218e207cc04704620a3432e86330012003c250863910f602ce476947e804b002438586a9207e128401240658bde3a12012d03f0dc6002426984710b16166439a908d004a195485785250a0e3a1a012c00f0012134c2388e5f0dc60e4410a86ab1de23fbc9cc82b31b110026000802500121aa403280f9032e41840598efa832f1ddc2998eee81f3019401280090002003c3e187c10b161ef42cc821501f240c483083f10c76192c0cb918f05ca3de4296906b052e143444383510c5e0afc56f43518cb619bc338867520ce41b47f1869b0e7e083c4034197800209bc80540f980ca1ddc042901b04b2065c7f74065804a0024139871d0d0a000403280f9067709c480540f98166406a032c065032e03e2032c0090c6600040078eef00ca4ec447686890cbe137448c906c85cb1f043de8408857f1f1c8374221a7621c22059c00f0b260e4405941978b2616641b34155855e0acc4a58ee280cb0004818800f27f241ac14b873d1ef10026000800f02aa40c4832865100ca41840cb8eef008e08cc178822120ce1c4c138900b27f20c2c83580091ef108860cb8eef05ca0a342fe8f2b00760194830800f0e56046c24b82bf111620b47a38f5d122a068612d8fe2832f0194139906080cb1944032872f032e3bbc12c8fe309ce246a0cbc00f07360e4423e8835098e3f8c83382c3056635ec38a906e82ab08541fd877702aa40fc85386510d563fbc12c8efb008e01d423988210465055610a80f90d5619449e38473032d03e600785930722096c1398ee3016711cc2b840258002085482c877720ee009483d86510d5603e2012c025000241643bb90770166420481a8637001e05547f388cd24860c7c19d8fa721061cfc32f871d0d1223ac48987850a7241ca0aac00120b21ddc12d90768167)) (q (ReplayFast.packedGroup 6 0x96493540d5811a01541fd83f9253648ca046c05508be114c1fc83fb0102210c2b6802100320964132926929c24882040d63508a611a422f92e280ab02343e280d50e0a015430c802900320fe40938081224a046c397872d2ad6261c8a391490466051431d869b21f2438c14886b511fe2054112826305f6445c3d5914a810302341fd83f901aa015430c8019021a1cbc040898704661eac8798263220904361fd83f9021a02b62228451224d0206056808d024e02cc06a80550c4218641fd802100320fe41ff872f130e1f44119858521e6152c04087a928ea43d488241278ed2049a046c0ad157602341fd83f900661ffc52d408d94ee0fec1fc83ed0065015602a808c82370fec1fc963681ab035408d412787f20ffcaf8411b8c32188422083f907f658e434c914481ab1864310844107f6046c22280d482370fe41fd84410c421864890912508a21a6489340b392f22b9c2ac8ad480cb177c03240ad87f211043108619015a02cc222845108a6449c34c80ad09e60152086d12101f3117489a40b3815a015427980ad07f20fec22086210c3202cc89080d588ba1a6489a40b3815a0fe41fd84410c421864234845f0d324b8a056c3f907f611043108619011a02cc056963481670fec1fc9639228a023422086210c3202b62798698811b0fec1fc808d224a44cc221913e811b0fec1fc808d089e116c970408d87f60fe49768449261902161fd83f90d2e0254242408187f60ffc23a407987be4dd202ac05507f60fe403c91210896448a03cc457088a44c202ac45f00a901be108821306fd01961fd83ff0219018e42688b50a21018654a84d9158101561fd83f908ca114c96f403f919e1cbc15340398d3a1a8416340378c26187436d403580e62b92012c3b30d5e16a43e6400f905a222c2084009830a46cc04c94eb23ee018c06a883910b6081c10481d107ce478c0d892c2800f01cc8d98009012e0114003838103ad00268c3958301220024a0f822d2492098c9618ae5035e478c01c91f680130e1413f81d72bfa06c492482632585001e03991872366011c022924923c6075c1318039070a4b0c8fb8339217900060038009001e403c000827120ed000600480070002003c80784e30cea095c7f3400f800e0024839800128f60bc4271865719ea003c2c58599061a53d484085291efe42fc285802520ee18d401a907d0e26533c1b7819d176d00d633c867b0cee4164297805521050096000947b061a195ca7a858b0b3214a40c9868f09c50026012800128f6002425e8771217d0096000947b001233d41cd83890ee242fc25f82a8801b51ec3b8819280130004004865729ea162c2cc85290326139c85f40098002138c006819308f211dc00490191df641d428e4009800200340c9847708f2138c0048ee704be41d47714009800200340c9847709c609d400487b2801b0004271947b05e2003c282802508f211dc235800d1dce406480a9021201618d4030805500124092006c001004a11dc23c84e3006a19fc01b8275001900de00084e30cfe147477d40358002009423b8034804b00041c4865719ea0e6c0568822801b097c77140098cfe09847ed4007801200042718007001a19fc3a2400d800e00340048685006a0002003c00d006e000432b858b0b324fe4003400d8b26000432b80370aa61664271800d0cfe152c67a819300121a1485f87c307f21f04a0d8f750e4a3a840129067218e14d484a40258012000432b90bf001a1f0c1fc87c128361c9467a81930d0a3dd424b800f004a0abc30240259b260b4471c400d800233d40c980090d0a42fc0068f750e4a195c01b825b0e8a3fac9fc94f51ff601e47b8400d8012209c000865709c619dc0048685001a01bc01f94e729ea1eca006c5930002195c01b85530b32138c33b854b217e0024012865b19ea003c032800c80df00dc004850b10c201969fc8744807f096c7b8400d801a42ec367803e801b18d4392803f0d121b3c47590651fe60034a04806d28e5015639f9473284e1d6a01fc7251d6a096c38c8fe2801300dc012800109c651ec32b8cf50b260e442c5859900ca002423d90a720c242342fe8f37007e4fe4a7a8305215e14a47c390bf0a161b3c02a806f0cee42cc2a5853503a23182037cfef07360e4416190ab0e2e0acc6ce4055a11a41842c985990cfe42cc2a585351d3100fe01b8001001211ec846806520c2134c271947b0cae33d41fc87c30f82164c2cc901904ae3fbca0d867f215642cc2a587170a6a3a84a6793df217d002601b80650002138ca3d8cf500aa07b40c9800909a60e6c1c48081026600fc04b806f00e62f4c0a58f9904ae3e72040c389072e1dc418b40098002064c0f680370cae16649fc800880cb0004200846f105500de000803700ca020431e800109c6418433a82591fc502061398065800200dc32b82151dde1ddc0324037884a134c00084e328f6195c2c58599006e19d4243819320360c3400340378002138c32b80370102199c38b8efb0cde3c0a040c0370e4a1c5c4198001011a138a01bc00f0002138c01b8081010a0236337860e810b009412c8fef1fe63fdc2fe826f1e3e3f6c268918f1ee2067c7f5408187360e447718efb0cde0b0c78182b31aea1a346c9403784e620da012c0010cae08540128037010201940428eee80cb019477d4085804a) (q (ReplayFast.packedGroup 6 0xe442a48251069a42d4851867d28da1f0c3e0807508163c3c324845f20a90d3633e8273111e3c3a185d3c720050b0e814800104c63f5a114c0011fae08a41319028845300047eb8265049e3c3c01a9002841b040c49e838126e1073600383d904fe0b8c3c18f81039a00b4a03802b2c2a52da103c02915d62fdc0f98c8283ab001c05c961c8343001c05f8b2080c3588c030414b800e19447304085802a514a030ce411c92156c5c5403f872a331c3068c4e805300a40fa81fb17d500a65e5820118f100860d787b4800f00fc55d82c314b6001c0ea83e902962ad401483e9000e0c2c52d862100422b3c1d28a910efa290c1b695c502ca03849f7834c8053001c10681a1040e24ec45c802907d20c2cb10808500c217d42ab8aae80530fa4003814b061608340d082072c4200a454485f4841b296c01f82291575081e106820688130384ae243ff916a228a0d0c1a107d10afe07083df277500a62698029057d0ff629d90d087f70f7ca7e43f989b602cc6bc43ef8bc201e21f5c5db0fc90fa601f8abb12c6080c52d439b87ba1faa1b3c5cf1af10d4606282a2867713c479a43358fe255a2191c91704c6099c1279262862f0f54440430d835e1542185c5cf159d0c162d784f702265432177c265049e099c88542e587820b9215fca9509aa2a02104d25104b6483a0eac7f9159d01968978065227901e6070807880530ff41fc802880cb111c8a940298b8e0822003c0290042001c03285e3060905e6070945880cb001c03295b912a9019610189b2800f001c1858a8b00ca05e4313861907f60fe404a848109ce22b41778a5b034207540fd82bf0dae27444e389c10ff61ab42ab9356861705e4a2c86270c420384184c6fd04950756313861903a90bbe52a81fb136d0afe4eb81fb14ed081e063939f040d05e60bc8a5b045308044c7417994b618b41068179010a068403282bf0bc641a44e482290efa052417787ff15910bbe5408a95156a2abc26a85cd140a4eb49fd417982f20bba182c74904510bbe014802105de42c40bf8305045226f2182c1fb14b50bbe2f182c285cb3f4474741df87c2077a161ca5b057f07ec4de42b987c60b2214bc7a90e750a3600094de84bf1dc477e424991ee0756a9e81d4834304b40d0423d8d9a55aa110c6cb2ad5052e1fd83ff0295084e1df86cd0fa508461df952c82f30b241f1817882ab0554b26911882f30fec014802107fe0af42ef878f02f21552107c2ef0d4908361fe83f90b8e13ac104c0c70991081e313861907fa0fe42e380c7099e366436c41df8de60b1a0eac6db2ad506861fc83ff2bed067e1e081de832f0f8cae0418b8b8e56420accf010d5a24ac45284ac82ab593c22a84612539052e2f09616824f1a5c39d410d8b9e0e92059d3f50be900fe2ff84ef007d0156133824f250d00fe0038a808033095c936400794b60fb401f8007024e00641f3810c8033110402a802115ca006469280070c4218641fd83f90d321eac3d484f30a561544059412787da0fe4093844508a24c02093c3fb07f24bac22e9324821b0fec1fc823c81f71774046c5bd0bf500fe003803f08ba0fec2228457261e0fe404480fb07d64ab201fc3fb07f20224003808d01f60fac01f40fb8032008402a8441000e0fec1fc8d2515ca1eac3d485510a5617fc059408d87f60fe404692e308c64b7a046c45108964bba01fc3fb07f20754225929c80130f7cae0400780aa1104310861907f6008400c8097000e0004119836f0012416c95794df04ae49d2004c6190032001c119802100aa110404b862100120dbc34c8231076e000404680fb01d6131c10684eb00b600fc9c7810d04ae4b2c93083ed141d04368b58459251103ee22080190042015404b80070c3208cc310836f011a110c00083fb07f2167c95d94df04ae49fa046c61900321884000802107f240e495094df04ae49aa004c0070002006401086210c320fec1fc830929be0024979825b24d5002602a8019004211041fc8009011a03a407580070002186431083fb0612537c04b823305e206141f78447250e461c8d9820f00da095c96181af27f20c2c8fb934d23c6143407d40d5a9d606ac8f140098032001c00080210c3218841fc83fb0612537c989825b24e9001e22083fb000e48cc00c802100aa025c31083fb0042093c1319275103e4aba003c4410c42186406a8007041a049a003c0550032008422083f9011a03a407580970c4204349249187049e098c94392c328ea4fbc0d795c5055e001c456800881ab006401080550882025c31083fb07fa0fe406a814b0612023407580e9054e0554086908d25e649249a49187049e098c2539287258627b4a3a93ef05720da49d48007078505561fd83f902aa111c25b829325e9055692482912691052e06a84410c32131c093c0190042015422080970c420fec1fc8127088621040a5824f06da51d493541278c42008402c824f04c649fc40f92ba81ab015406a873701d60a9c093414ba44a098c9504127824e492c8b3829313e5049e4f9829102370a3c8c440d587f2043402a84410c42186434c808d2d120352086c44704ce489206ad24926924d2c148870d1405023604692ed088e4cd2046c44d08864bca02ac055011a099406a408d87f20fec02a86190c420234421856d00420064a6f810d0892096493a410d87f2) (ReplayFast.packedGroup 6 0x1fcc33085b5074e086410d8215076e0c54189874d02161f2c496881b2a360a8a330d5470cc2540c34dc2dd139d1a564ec95032a8e289416a8b008d1f262c0fe895e8d1307f40f989470bba07aa32dc94d03fa25ea310c6210cb607f4357899a8c5f068c31789428d0b0b84ab646818b8a542a336c21704320f7c31946678b9e1f82332c7f91601067e2e4819e8cc319844ee8a0b05b62882330c66113ca0b544ff4661859a0b3c537465f8fde35e2303c6072a0d197632e8afd0d622a8a32ec6b30d5e2a7a319c0e10581095610b82150411069690d828f22e9066e0cd81bd0c6a06940c68942834b063432e419b8336095431a87ab034a18cc0d1865d8cca25aa319c635033609543d581a51286265c31985650cc1069610b82150cba586c4cb81a512ed197608a865e84ab18d432e419b8c6a066c12a865f12d6250c332c20112a1197e32f866392ee26944cb465f956e19842ab81b502ce197a330d0e3042e08548e282532395197e53182011325095631a82550cbb260451a8201144d095608a898a834b155c0da81671325068e0d1820303fe260a0d1c99703fa29a20cdc6330c6a186c00b82150346066c87390d721c615942838a3521ba087c3ab842313f21b5457a41a3842e43640d291ca8337069412991c4833306740d290d721ca095486c418d831a06740d281a721b506360c691170336438a0c6c1a3033247320c3c65d030e06340cc91be830f1974871818721d119760ce81a50322435232bc41f0a4d007e10b801f004e086c0bd90a902fd18d631a8a570cae551c55e4657aa4e0b6c4f746358cae18d232dca7303fa267a32bc98b03fa295a31ac63512bd190e10f92588c8316e49da463f8c52186c06783bd0dae58ea31ec217043648c231aca570c6a130456246358c7a551c31a89b90982551ca8195290bba18a4311861b002e18ac2ff8605011a151c27786fd0dae107c3bd863f15564a543568a2d0eae4a54386936c8c7f28e44cd8a4915ae0b841aa94848c6b18a431187fd0c6a273c184c179061118f60f9954705ba266c16b952713fd18e62db95568c6f27fcab48a9e8c331dfc30c46358fe61ff458046338222044c4c04443888618cc8ed845b23a518ce224844f23a9110e86f90dd08864382260c5bb0c660f04ab585ff03ba1304ab586290c3654f4aa386da8c6718cc52b81f3131518ce2dd8be7137105b60b688888c63177cada462f840225aa316c017004e086c10a831506261dc409f4627838e1ef41e093908c4325bc35789708c330b84ad5460f8f1a1e1c1fe94d88c1b1ae430687eb0b0a16449d983850d4d18361c0838d27661624353443b88764fa2305cbaf09b22e7a215c2c708560b02304c0ad2241097e12f81ed1f8915fe255857f0a2118162ee891e8c070f7c07081e68bef1e3437b9552800f0364003459f8f3a1e6417d414b84fe052a2cec27f2776052e160938f02960a8a2ccc36f036d16362ef87e48ae31724ab595af0a5e581a2b7c5bd2a1115b627785fe853f0a6414f839e8ad7176c37f45558faa16142c687e9272210b22a9c09b0096001a2a4d3750a870e040ee45338b7617741e0937126d2574449381eb0136001a297c3bf13fa1b4c9d986c105f5147e3c88a708a3b1a7433c82fa8a1b1d0c28f877a8a17132c5f9805889c7543ca6c838307024fdc3f386ef07f9138627b85cd0a7d137e2ec884689bb2474a8044d182be05a40ea44bf809e131421184b98ca61f6225bc69f013e1252003c007252d1296003963c8947001c3b244a1800e3e6a23fc0071e2111ee003961288f3001c5e84477800e3d9223ac0070ebd11c600390c8869f001c1a7446f800e2342120c007048111b60038f1488d7001c79d4459800e21e221ec0071f9110ee003879e8863001c5a3442d800e21f2215c0071cc1109e0039548884b001c76b4411800e1e52206c0072b9d04c600381308817001cad643fd800e1dd21f4c0070d750e9600393bc872f001c623434d800e37d2156c00705590cae00394228617001c3b14147800e051a17dc0070c5d00ae003802a8587177c3c787e484d313dc128c5af2a1908a6024841c844b53341a593d8838712f4a1741a9a9de1532036c06d035233f43568d0283531acc3578dc680db372468286b11bbd01ae33a8ff4807b215c6ba400380023f5c161822520de094485a82291f2601ac82a86432146111401e88872812000c80182fb0385000e161822520de094485a90a304523e4c0008fd700d641543218445007a221ca0480031e1e14242cc858b0a4e1dcc13489191f760ff4735400386a6479c00190d080d7001c112906f04a242d416186490f52434433482291f2600047eb87c30f82164c2cc90a30a9614d4185806b150e226431794510cea400c129806d1e1e01246928fbb065606a2185d0a304a242d43248229044a41bc161858b0b32114c787804927e652f217dc7a921a214d485142698b2616643b9854c80d7070c216900300d61dcc7dd42518002099c7eb422580023f5c11290b504aa0c2a112c2291f26094486882c300023f5c1c4858b0f7a0e5c2cc86730f56433c18d82fb069a4154296850d1bb228c430486452182428c39f864104d2244434888151bae1abc112434d800e3e4c0008fd7219e0bec1cb838906361f0c3e0858b0b32192431790a30a52142c51842518b26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a4c06685f88b731ca43af85b915251d7e3ad942b131a07cc4dd472592c21d7c39247638e6e1d74212475f92c21d6c90381f713751d6e39484e915251d6621b84390c26004420f475387e20fdc66187478eae504a3a2d4490a9a1e4c8e147298e52551c55f47438e0e539239ec29d0a211ca639e8721158e1ca4ab586a92b5e1d3439e83f107ee0fd4adb8aad0b5a12a445188b5214a145a390c3f107ea1c82394c7291376540c16a8a168e7f16ec2fd473d8ada135c53f472983e62632392c1fd13191c861d485b30d5a1ff4aad8f008e3755a4359892b114a12c238cc5bb17cd1c5e54d959513291c464a98a5f2ace2612387c0950369160ea8885828aeb1784a9f45158a2a15d428c418187761dac0c0405580aa500212ed2cd22a60974949470b8e164c0422493248e17118422a92ea8e1309fca1f470787ea0fdc40646fb8b7e1da4b398525211e13ec35f82fa8dcb16ec3ec46df8342528405246c1823a068235dc5dd0d6b11c40f546ab897a482a106c1c7041a1682353c6cd0e6d1a9614280a48d430144a53469b877a077234ac5af06ae1a3e17095628d130f849cc466daa7a565401b956a8ccb038416246378c9a1a7c17d4005800a18da316c0050c59138e00284e2847f001411f401f800a007a003c005000d154e00285528877001421d44d1800a134228ec0050a3914be002852e8ae300142b841cd800a07320d0c0050341075600281d484ab001412a44a3800a128a31ec0050e8d11e6002847888ef001423b4475800a11d2238c00508e10d3e002834e88df00142374241800a0902236c00508d9116600284588493001412443a7800a0e9a218c005086110b6002842c884f00142134425800a1092208c00508211036002840c82630014098440b800a102a1fec00507f90fa600283e8874b00141d24397800a0e5a156c00505590c2e002830a828f00140a342fb800a0bea015c005005517e62dc85f90b2228440638b990c79198e0eb81d9070216140f5466184ca444232fc2592201001652b82d7000919763c78f188cb7139c07b447f87ca11fa129c3b911ed04e609c9267243e094c88f46418b5254ac661463788ea18da31fccf500a214aa31bc5c3074a4dca31ad54f2b1a1f92317c7390d3a1cea1a1c073008e1954146433f86860cfc1cf46258c4a1b6a2d8c5b1022a144a316c5c10ed2536436286b90faa1eb41c1868b232e0bea315c011087118a635993888c4f0f04b2046238c8e19143e8454383d2079c2c285428c430054008817e8c37011ca4a460f8ff21fc45c7459da8f6132a11fc3d904fe0b0411f87bd077e16741cb81cb295916761df87bd07b209fc01693e30b39167e3b8909704bd138e307876909c5166e1ec839305d610aa120c36b04811386533941e853f155c270400180020a7a056c453015914ce1ac951689db0004a7043678fea0d9a0b6c36d02d9130631385328977000446744b7897612da252c64b292d11ce2399384804b1fec012443da05a3d0a1d3c7bd1f7909061ec824086a3174ca584309a4163b9212ac3b9094909261b5843c8433178c7a742159a42440a0cdc36f2bdd009e1b6952e803f177c2cf87e8800f51bc0039458802f13f429340058336001412a8016800b09240cd801f004e0ef400240278432085415180c5000b001433695470cc5007e124819b004e18fc1db80050c7e19b431a8662800b25fc5058201000a287200bc3bf003e005a12ac3bf074d086e0648fbe802f086410d801684930b4452b4017802e085e3de94d283470ef41a8419b93ca0b7416889ff13ba19b44d0954703f627e2013c6290c36086410a82a30b3658ea00bc381049213040d186230c360c2410b950f0d32092410d8215012a095400b876b06de0c5200bc017004e066a12aca5d05ba2b5a10bc21704aa0d2612782672525068e31781a312a10c2631085e706920c2427683c10cc513b631085e7061213b21a4c3490c4318842608a688c43188455e43098c52188c18446218c52188c40087f709822be418486210c4e198a310c38109db0924331419b828a066a124c6290c3609221d1c35505c20e8a1d3c6cd2c750d261a4866514dd0d2640087f514f1074e39582c482770db4a49405f8fe22a42002c98b03fa257c4c581f3137218d41b7800502ce570c0dd80e90bfd00164c580052a8e07cc34d4005aa8e0014311824b0c5204ea00fc05f2c75001633081d3000a0d944b84005874e0d243f986350cc20d4c0e9862d076e0e044c586290c4607f40f9868909da251c00f89570c0a540c27980052c1e50e21d3c3490fe60f2c31a866106a6074c31683b70702262c0fe86890cb618844b3801f076a174c3be94fe869319840e9836512e5074e565898b0cc22b141a98635074e0f2c3f981f3069218ac49a954703a50d264c5866106a62b140f983490fe618d41d395472a06074c49a8ab1142a3fa455e41d38b6a086c10a884b124a1f2c1da874d0d520c6418a810b076e074c053863d0c6e197478089ea8c7b13a432043498fe60d4c31a8217043608544e185d32a8e273c34783490c7a59144d3874d2a32197a347c35b135518ae311862b0efa1e8c3ef95290ba6270a330c635131618a4311862b0d1e0dbc0f9866115da2c144e995292a06551c3d18a4b14461bec57e877f0dce4b5a330c98b0c6a1a3c1b781f30d2a) (ReplayFast.packedGroup 6 0x15941a58aac882f1594556434b83f21f141a583890406293a1c4c5e11a4213e42e181c70aea4dcc9b8852703b21db41c08389082e14340f5809f081915d62f084f9024a04dc1c88ed3081a00ac21985748723178427c85c3038e07a49ba8549081a0e4491f434b840626c2193c6b30e510a761a5898d0baa1d6c39e8ab3064e0a72331c3bd2a710a7614e8961031616a43f885cf0f760fdc1fa86630e3607040fd883d12461c841d083bd0f9a279c3598a528e43198c38d85a907ea0fdc2e787bb038220f444f81fb0316075c05380c50f811c6e0c585a90fe21c840eb80a7018a1c6a390c18b07721c844d48753137d198e0b395c12b86198c1c583810f3d0a763f885cf0f76042c3d280530fba1e0c3a9829d03822584095811d0ebe26a23eec5c3024a04b43ee47a582161e943c185c31616049409b87dd92a607ec4a487438bc21f0c0f487430a911e961f8903705391e0e52f896503f604a408e89bf0ebf1f0cae143278fe207e455987db064e1d4c10189b1145217841dc817111ee294c3af81dd03ae162409a87828ebf16a405380c50fba279a193c3270406297a193c7bb0b5207e40c28ab30b9e0fdc1fa82031a4226c451495c907de582c1d78a3f141a279c1e8835905c209e4193837120211cf63af85d50eb626341a58ab30f4a2034096810b0b9e1eec0e0873d15592036ac98ac68f4b173c3dd83f10f0a2754ac995672b2a042c4df84bf206e1cf23c2c1672b82570c1c583810f0a198c3cfd371017e161c08487c28f0b04a408e87c28f071f0c2a19375081a0e34052429d87ee0fd42d7829d07e20fdc2d785108e8702d420647218b8616a4b0581d9014e1c6a2eac34b159a29642dc8ab903f62acc3c789c91375166626c87208b07059c095859882e314040b88123280914f637782c289631df44e4434b931a0d2c3af85b90a7a559c9e081db2b4e0e0c1c080bf016a15cc2588583154a169c57b45838b7216a42d98a9c8963029c2dc83f107ee0fd42c18af7153a272c4fd87b903821754359883d113e12c22c1c0a707ee0fd42e6858303821e943dc81fb107a227c3e0416982be05a40d04583901a27522b9cf890f860d3c0f3453d8ebe0d2c3cf85732b26574408e85830a7a1e0c4df95f50f8e2b8452287bb14be1dfc3fc87428f07564c08583f107ee0fcc28888b1117a58344dd8777ab260474ae895f50f8e2b343bf8a408a7b564c08e810b2ba216e41f883f707e62b4c4e585112bea1f1c4588afb148e22f42e9877f0a79160e2dc87d915a616b454e45738b721ddc2d185730af23a249c0858315ed1dde2dc83f107ee0fcc407810b025204743bb89d515ee2b743e187c70a22516452688b1160e22f43bf960c8eef203c08e812902160fc41fb83f50f721e0c28888b1116e22ec45e88a5103a1e1405380c5102a26d43bb89a2902b0314053880d102a1f023c2c12b023a04a408585b90f0a272c51b87c70eae291c1d18a6a8f0b04ac08e812902160fcc14f81490f0a150e3e185428f0716e456989bf0f861f1ca2c8a450f062b843bf8742901f16e41fb83f3101e2b4c56e89bf152e173440681d70cc6297c1de81490ffe27d429f88c32ad1203e2dc880f15ee2a744e58821102a29aa410c5b907e20fdcac181d7146e0ef43ab89fb103f143ca088e1e902b16e405f80b5018a0d3c4fd8603059a287a407cac70b9a0fdc1f9880d2b06075c1de880f117e14fc0a48663136226a43ff8752901f0fc41fb88b3124a143c3ab8a2f145227843ff9568901b029c05f80b5018a1c6c1a79471152627c43eec3f107ea1acc25888a5125655a419a87ff14f51c6e1f883f51362268c4da87ff0e351e7e1a5875f0fba1e7c3ecc5a50b4e2a5a3cfc75f06961f743cf81850fb222c456383f107ee564c085851103f61c423ecc7dd0f3e17540e083f707e60fd445e883d0a7e1f649cf87a48fb31f64ac987a48fb31b043ec84bf158d1f661f883f30fb11f763cf85d5038216e41f883f707e60fd457b8ad3153a4e7cac984bf0b5a1b040858511116222f441e853f0fb340bc0f1807b1eb11e7e2ea81c10b720fc41fb83f50f721e7c9c0958314ce168c053883d113e1f040fd89fb0eee2a723e0c3f107ea279c3bb8a528f3f17540e0879f0b0716e45698583146d0d2e3af85c71422031c9c081dd273e062c0668383070204743b2875b02161f041a5878593621ffc3c2476583ba0e043e181e70a92058c3b2834e8f8703743e147c7ab8a1e543e1c0d900551e161fb89bf04a226a21a5c5cd02160fc41fb83f313aa2b7453a80070b4a1444583878511621eec3a188bd0efa1dfc29f8a4d02920db41a547c18b9a1e7c3d2c1fb14e91e7e0e081fb14be160c51447538b5e1d4a2c1c7b907e20fdc1fa85af0eae160a39ec3f107ee0fd42d2873c8f3b0d3ca38475f8ebe25823ccc79507b6170c0f3937502de16440d086df0ee51e5606e95be8e8717341fb83f32c1a1d0c40b83792b311e163ff87f9160d1e0e56e87f115c11dde35984b08eeb1c94a2c4773874a488a3b2c5910dbd1c9606e8724897f0f042e484bf033e014c29184230c9e189a3afc75b040629623adc5b915711d0e1fb83f30e850ffe25583ff0a211ca61f883f50b66556cab445b98b72296210cd459237a0862392c0d9074a062a2fcc1310056106429345b98e5215b439285b90eb6)) (q (ReplayFast.packedGroup 6 0x32fa3afc4d527f51a160b0802a86ef1e3c1bb855084a315ec128466186b21a12313c7f11c751896330920e8c2f0c1c90086270c2e18923adc01d0022050a145c02302020a2a39ec4250e6d1c861df950e8aab15541604709877e1b3438482128c1b1bcc30695a50b0a23643c687870e2e0ff4a76471b8da610b238bc42d2aa5032e065802a8a5f1b4c1258717139111b6369852f13fa11b43c695528e2f1e1c236471190023a82383c67f0f451aee1709484882b10542654601877a54ea086c601021909d613a93828d3f1a8c21e4693821200aa308c7f30ffa3b1a086c10d0c2118fe08688068c03043440845eb821a20222eac10f022237522dcc5af0eae577a2c1d341101624822b8c3b90ae10bae3f887ff1c9d00069c782a302960bac000457385c626222b8c5bd26d24dc402583db0d76026c49343158d520c5410e82948aab041403e817e8a2f19dca4489868a1b08b4217863e883316fc0ea841927a9105e33e8416898713fc17d44ab877e1b5420d920b0ca61f4a086c10d0eb6080452c44338d261cea20bd3b9087e01ec26143f788ea1ebc348949d05f50fd617588aa87e73cfc4c3876b06de0ff43c987b087e31ef47e7898707761dac2c385850d8a1ae42aa842d07161d2c3f286ef07f90f7631686c50d720df63c9878905f50dd6142847086971f0c9ba432787ba1e6c3f642ab8d3e4eca14ec6eb0c1907be2f0840d03dd04362dc8ab9131a0aac5638327053a043420b8960821b0c9c14e810d069604342e49381273e564c0c28327053a0fc41f9953d2b2a1b0425f93a70e2228a44f38563043e293c2199220821b0c9c14e810d0baa564c9cf87850d82145c286410d86ea173c3dd8327053a0fc41fb83f307ea15c49cf9595014e1f6425f902b0e0e20f42f781fb126a227c255837d021a1ddc38b4571a73e029c1e085eb0bde07ec47b85cf0f760fc41fb83f307ea12fc8158707107a24d444f810d09561df482289b486eb2b3414e82ab064e2b1c1ba85d506ef0b0cab5867906ed145e2b1843315150dde1e082c308de102c34e857086eb55ac1f883f3273e13142f892ea865b06849cf432785560a7456383272ace2582193c3c10b86157c10181f92ba21804532874313610bfe20984e72ce61322155c29d065a0aac17f841712ea254c4b2855712d20ae40fd894885ff17c43e285ef05fe15a42af820303f2293c532838913610bfe4ba895303f62524b058775129e0c9c4ad42ab865a16a43dc829d07ee0fd42f485f105560ddc491883d038215cc1ba94d10a2e158c2ba8a8b012a0bfa2b9c5a907ea0fdc3dc829d0bd20cb41bb8923107a070415585050ae50dde15585f10b520ddc0ed812d07421f2c3a68f850b06294c5328ee90aba293a2c1c3770a0a0aac0fd857394221cf21bbc2ab0be21c6c0fd837529a2145c66183771479145e2ba89be86ef155c6618a33032e26a21bacaa7136a2a5c0cb855715350aae2f785f10bd216a43dc83f107ee0fd424b832706ee1aa43b2879f055620f444f84ab014e569cac190bf0a2e1e0c2ab8cc31466278416483bd1f6d0aae3cf85e90be217bc3b285a906ee1ab43548327092e07042b987a50b0607042b990bf0be20aac02780bb084619241ba879d137d0dd62d485f106ea1f2c3a6855719861c84095875e8f4b27d450389a30aae065c4fb479f8bd217c42f785a90f720fc41fb83f50f3e029c255889f0f4a20f22c1cae113b6155c6618aef0b0628f23d2c3f120a11e7e2f485f10bde1d942d483770d5a0c9c1f895a72b06145c3c18563198628ac51d84f125e11e0ead389f5077a075c52f812903f626fc003c3e3000d1d962d483770d5a1aa419384970f720fc41fb83f5124624ac41e88a50956029cad395830a2e4144155d5a7217e0aaa28bcae1147a145c50342abab0607042d482ab0eca268c4d48517877a55c428b47658aae0f8cae08a3315d211643ab865321990aaead389f5137e0ef4155947103ae0a04094834e8ebf0dbc18c4753809e50c228bc3f107ee1d5c66194110a2d1c86519878f0f591c6e1a58a7b032e1c6c2e889b08e37065c2ef85a90f720fc41fb83f514be294c4d885c729a20704514883d0f1e1d5c45885170216473c9b84599869e07aa196c29d065a16622eacab30aae2ab22cccab30baa1c6c2ae85570fe217bc39081fb0b321cf41938573150627d4062809509e203da2b9d3c103b6569c2b989a28e7b2a5c4da872983b6569c2b9c383070202fc05a85728b331fc454983270b322804b058ad88e43297c52993c1064e279a38dc55f12c11756559855d0aae157c063871b0baa07ec52f95a712a51c6e47b8381018e15d44b289590e4a139c9fe87a08aeb062c06385c70ae917561be95a7129115d6066811d0ec90dde1f883f707ea12a4452892b06ee1f321bec9c50aae26fa1a5ca650aae297a196c34b0fe2173c2d487b907ee0fd419681db1f0a0e041d0874d2b820df43e5432d86960a74556878506590df6491883d038226ea1bcc12b02ae560c0d0816b011606d2196c56315160254196812b02ae560c0da816b03410cb63f885cf0b521ee41fb83f505fe20f44918cc3145207ec4d442ff87e20fdc1bc837503820df44d48cc30eae248c494887310da22d428b810b037a06d41a9836d02920bfc4d6824f065914360fd8785137d0d2e14e89610ad2) (q (ReplayFast.packedGroup 6 0xef4062960b1b32075c2c2831301ba036423b876e862707a440280ec85eb181c3ce81c707b60bd43de83c1081654f449e42f58f3a181c4a080d90f2a083471a855f2b8e252448e8d651a2638ec49183d5096624c426988950fc21a5c371873505ea4ee44a58e33060a36d41dc836b05c611dc18985fd03ad252e3b980e5090d25264a080d90f2a0f6c1de80c52c1636640eb858508ee07ac9c6804501ee134c2b2494187b64dd40f385851281251e0708945a186180a4a1ca911849244e1e0891292831e543cc816f0342236c076804503b124461e08fd12a1e5744488493d85ca564c30e828a923b38ecab48d12922f2a446f349139fa2543c488d38d2b25109679884248c5f1b1435c8410873b17347524249824e1a3431786c507fa0df43ae87ac839b09241ce81cc921b1fe47574909921220043fa8b9092132f1c3fc8b8c92070ae438448ff8d62395a477c5cf1c79083647785e100f20832477c8ff11de2cca480c1fb170923fe0fd887a915713fc45548fd91fa347c4008d5091fb1fe43fa8d1a91f7238c3ff8c7491f332143598ce88d1b1bc434648f383f223a2121c243058923c61de827f018a20d20d1c27f034523be101879c91db071c1de827f018a09240d18835272e075a475c0db01be00aa000c3d9038e0ef413f80c500024eea474c8e90ff2200467548e9997a1fd466047658eca1fe43ff8cec91cf1fe44008eae91c730fc3f88c4091c32fa4ab48c2c839b0dac0e646f9924a0cd2143c2870df1234e089821f238d234626c84b2910703cc07a804301a112be2d388b9110612ba467c5630c8123261658b48918f13542fa48c58d6231ca45fc4d51ccd22be1ea87bb2c0114ae3bc852a915b1aa409348a3a71a075a439c873056a0acc8ce489da4be03b244dc6ad0d62321a346c68d0e7121ce94182b1236120863f7960281770cac05d47d78396578a17fc5bf05fd10163fe84048f1721cc12243058ab60c1226ec3d109b91c2641087d68c333f2c38443f58f160fd226ec14d0c3109662db84dc839b0edc0e6420d841a0964206c203071307ec599420d84b208341018b9e841b0964106820104062c641c485a7081a2d621c4c7f90ffe0ae4758420d84b20804101820d1631096612c83891133389444ac4d51c310e2643d889504b217cc5c281ff2b9230d40b883890edd0e9e1d382c2912b389412c84d5112a134c5c28e190c0e0f7434b840b097e56f244bcb8103fe30c244ac259112338e426c8e24911b1fe45d943a78a7a1bac1d344058d5a5792086c407080a0432445c5d1196922261668b50896f09e425b48379ade1fc46b84111822236da1eec3dd29b1049e278812684b309640fd8203166609641018b5904b2080c444820d111620dc206c5e1176222341c880dd01b210c43b98381017e10340f5488d82e257244468b7706aa2d92446c2cd16ee2d945d48b490eae0b841de80c52ae25552445c7f90ffe0ae45e4488984b2221e101888584022c62440c5e109f20e4476980dd01ce1dca2a4c39701e5096612c887a8723170c2f08391017e15223b7ce3b1c66379c3308db484b338943b7874305722e1412c82b91c7a173c440960b0712179c71d8d13163e15a4259488182e2173c2b2ce3b1c6636d42b2864084b31dbc31341718bc205c412c80bf016a1f0c20681e890fb1ee43ab835905c2044c2c042598bc205c409a8543081a1f0c12c476f8ede21ee5c2879d83f232d23b7c20d0e872e14303c1ff186912de1d881bf05c2181a059c0b30fc104d61dc813503ad08362f087bd2ad617249cf95d1096e08343a1426f8dce38e212cd375071a1e742a442359e7e1dbc17d419f846a0144026819e83df56140f741898312499c12c911e831309bc0c448798bbe0af431a48739296517c19c855090e34a0402c41efa116417c0f7486583da2ed4152427384e60964949426584e609949284861848e553c33a873290bf1914a43485b8b0a51aa42bd54d0465211e1c9810906550986a4482609087539c15347d9a17e594a0f7d08b1fb207ba37ec281014909d602480450a4d09863ec86fc84bb097413a911f04c2499a420c613120120e641c93390e264cfa41cc70d0e3a4cea32bc76d0cad20de2d485a7174920d61548651054502ee01580bb0149009e013869702d9189e3138e3c906711a422e9122905b14f414e82fa88eb1ffc3fc8eb0874f11d41d34821904220043fc87ff1da120ae40088298ffe3ab2413ce3910471fd471e482190421fc43fa8e56904339643fd8e5a902b37a46f284031bc518c614182fa8613106c32983088b1b13e42a5807f28c50e9e3c787ad0d2e1632155c2ab074d163627c85df0f1e18c42c693870a9520462d585a5186d203e2d585a518a920362a7854b02d6491a404c68b0e5a3ce2403c193054d1d160b385e10e891fb63bd87ac804300842a847dd8092014c0da47d985060aa2135c1ed0c9209aa351c2a9054e014419542ed85da562a051c6a30146125200fc3e30d7a1b2400f416da9824f1c0b647a58f4a2c2a3e0c58728051e96aa88f848f47108c242427584ea097218dc31b0f4e0c4a3cfc3cb07aa4a2a385c32b014908ae11582a68a4b51ec08c852480cb1c2c032479d8b1202923cdd3c7237a4e62342c0230a0252fa065c16b0d0902ee05d80ca8f07100c70c47778f4e56ba3b2ccc10fe2) (ReplayFast.packedGroup 6 0x10b483f82fa92ff497c4bf46d78dae4f324bfc0d102623ec24bec0db2b9525d617481212a950ff635c86c507fa0df4455496d92da38da3b1c5c50d9613aca7887630fa1166e275897488570f64a6c950f0d721b142cd83850822526c215497587b61e540f3897501e525eea2194d501d925e6457893492ef0db4a4f46bf8d7e3aaa4bac16f03a91f9e2738f048d7f1b9c6c8408f9392092c3c3808f0d7e4012267cbf32aee133a38bc09509ce03ba193ce1d064d1afea78950f0ed253641c1838127ee1afc21682fb0fce19bc3d646f78c3a1bdc38b436785c60d9a4b9c1fd18b1067e1e085c92ade067a2b9c36907b615ca390c96d12be1b344a78721024e084410985870b0a168c3a6897303e625dc74d81151c0233441d1886f114e25d43a2c7452b8525de4728cd092eb398c74f840309ee15642874973aa7a316242bc8570e6925c6a83811528c925ae2e483c126e24e7c20586c10de2037c121437b92d631c218ac2df06f60eec18a87d292df0a7446c95a50b0a051a4b6c2d71a6d25ae0f98ce692d30b5c5fb4967826206d2317c36d29b218bca7944e184fe138234dc27f0d35150e06287c30a86058c05d4965825207624b1c0b7072e032c04581ba92bf257c71b4169ab4e04b40b481b68d37102434d496186b632aa4afc2dd1d4d256e1f392d492b3022c015495785c64f0a4aac0952c8511b61f0846c8a3b15443e0851d27650d061df81c90681254e1b6816903751c6e0f98cd08deb135c7d1411f823e04bc015446d88da1614ace87e90dea1c6a1fad0b10f2251141b6858f0b0a1bdc37a83f505f61d9cafd87d0903334640558c3a893b3f7424e8818929f2eb4aa3894e92a3407cab4494f970a2ebc4a78bad12a2540c16a8b5892a3549c5098b18929f2ebc5c282db169122264a788891719253e16a82cf1685252e588877f163914a62db8528923b0e5c15349138d221b2439d412387723b7409188f3834207722bbc1710aed085e2aa821690fb4bbc99a845f228121de9e691c32c211826b2580810c111e665898b87022a2d7a36bc679278e0b12240c4890ce612022d9c6450dae187409e447b8f1e0faa202c5b3080905363df83e30bc60ab4a38902d28b23c94310847b0576092a09ad4710f2a51640b781a1026a1f0a086ca91029a04323a4c1f9040600060008cb28a5f080c0008e24878b080c00081ff18650416142802a8003080c0008105047a181c1e295f50b920f047e7950f2b2657449c68e390fea54f43018d1f0a2f0b3c6b843418a5e0f8c12589c928e2145c04783411f29160642488bd140908f608285a7041a08f419b83c5078255acad7874d0c9a07e4ac98cb92a7a042c63c86db0d3a3f44a879445193632dc65483ab2b660d641708a8c878b00041e284dd8ff638ea1e2c1051c7108f600088f3020b08f43ce81052bea181a082c23d0f3a00044e4877d049628242f183e303921efc2d3820d03fe17c4a2c9471205a028c0a48ff10e9210f47928621020a30d415685c3057611ec1cf83a1078a13744588db51c76252c71944dd917a281471943c59ad2345c7268db91bd638fc1e6827910f90b962f88054847b0004303895104790a2e0a6877f1fc908f63cc823d0c0e1e740e38001041a189c3de83c1081656bcadb95932ba20b9430e874d2c46042c489860305160f146da8e3d0f76169c48e84dd0756379c71985811ac9137626e8877129d247668b8deb1c7e35a41d5858186b216023ccc23d0c0e1e7448e840b0c3a0f043de83db038e24f4ac9828b05c910c63ca879901b210c43b983a5070602fc0d084712a9525467e886268b030b8413c8580929f341c68a877f029a281226ecd0709ba33ea4a6c21f09570d8c8e0423d800207fc2f8891d0d9a08f43908fcb182a050461b81270226225c255840323ad252e3ab95b285eb212442682f5107915de1de80c50aee04d40eb8d99024616143e1831292930bac726491d8c4e00061018000855b0ef406282ac922f0b545fc476fac562f9221dc29d0422084c2c286d30e361d743f286ef05f5000600081ff10f610ecafa8c348877000443d945901b2083421d86070bc60f8c81694710f7e092c05182bb2162188421e847b0b861dba451d6711d7917564d78c3e8acb175460c811318c110ee21d80010c0e408c1db81f9018a075c0038cb4887707e430383bd00020834062960b2a7a075c3ad891728e2228c00380ff008a10ec4488e350b9a159221dc6a301ee1b2435e872b0875245e64d8cb9196e0c1465f42ada8e2516431082ad03ad228e06283bd28e2582c31088a28003080c000469b87be251a2c5c0e100f21e5430185850b2205bc36f82548aef03141de90230d36075c3ca858b02460cac784437586ea3c221b3c76b06d62bca196c92512390bd645a8576821b1dfc7364001800238f207ec0fd0219000630382f50b4e08342e78001065a136471a855f0bea23744988916865b380c7258a910efe14cc0a689371b7a205c6908fe51c8500062e7860705ea169c106879d0f2a224471c8e350abe17d446e88df126224941b38d6501c2180c000816f065a247249ec0e112812256498894288ef2a446ad42f59c7a08343038e350f3a0bd407080790c0625042c286211b32244c44a42f5841a181c71a879d05ea11dc7e88de70a6636d223bc477112b247480f8de688ef)))) (q (q (ReplayFast.packedGroup 6 0x1f9211ec1fb03f207844e882532b2e34845c18b91041a2e1c1b3823d16e627660a8877093a307ec4c944db89b6310a4c1c08b094242b24abc36912ad251668a85571a2d23ee37989832aa506e627881b891c7013caa84609919a1824a3a407780ee491212ed0c3070a0972470c60302c6057420480e107be0244082425da1860974076483f91c2308a414cb3d0ffe2cb23d0cbbf0ff22e2239ecb350aae2cda313c9d9105102e614280db092602e4052460f89ce1e82304c67f0aa10d267fa82c484130d24104447591f61fe447140f988ea189a056c60f17650206b258609010202b407c439d8b9e0e72227c44f26251a362438489119a33d488444e587be2512143c0e107be1994160866f050d0996132904084e709cc81e442593a22e421f4c3df039209fc76c83b7084a0afa194c4e50d1a0fa4194873c904b011c41f4105820a42f2121c6f1048509761c98824827309744178138920324043868713269124069a9871d269515561c98554829703841ef81c904fe0edc15f80c91e62052a0b8c07f02e1000609a8001120200044f3c40d1659000610181f90bce105c00049e58b5216ac59149e199b6009463f43678b920d9a4efc27913bb55a41d986b30529219e048895885bf0b7c66b45538aa606ea373c7370e721a2c1f442df8dce334a14ac92312560be443382df1ef60a5211ec23d171110fe3ff8ea283731a5c04a84870f6a10fc0dc49d393a632d24edc4eb0192196c4df4829905238e24ecc7fb100238ea4e7c1fb03ea30e24e2c20117b523464688135199e07ec71a48d1826a23444e281fb139e274e1008bd6939f0de410649c583f608041298bd6937b16a42d28cdc91a304d465a88d1041a0de44c9c1f51869234609a8cb503ea274a454c52f171114461668c848063101c0188510902f04d440b465b812a196a434c5630865205e64681fb1ac9181e3fd88d089371a5c4d642358a7a257416186eb046910ce2d4802509b654aa20bc2530a890ed65f282db181d04d609a89bd1ac9064e0c98f50811f178c0e4808e876351c4a2c80d9069e02440ae85e307c640b427581d501ed066e27589c4824b10c4392812503ce40040774135826a26f46da41358336264c09a4171882e51e478c4135833626f45c28171026a181a0b8c1710c0d0d1e26d8e1886531394219419b937a066c4e743219a120b3c701419b833638f218acc3d059e2faa0cdc8c103360c5437f8e351c7238cc3fa86e70aae4d6218ace3d10d22304190819b13b20f543dd81bf06de189c7198d130ed63f344c383b104f2425c71286a91c3222640558314864322a443488c12b8e15cc0cd8321044e3f2c2d58de71c66389471d8a9109ee155c49a893b2b9a249445c83b5093617d2190c36f0ae60f543dd81bf1bce38cc689877f15220ec413c8935126e0dfc40b8a0506520c841a392dc9153230471a486988f230d218ac403095a227c45482f910d20c524eccfcb0c4d275e2ae85f493ab155c2ae8e1a939f26f44e78b850a5e274e1298c3493a32a445b949cf937a07fc5c249cb968600945c649c79bce2706ae48e34937b26f44e08d54938b031c0c58007008a03da047c5c5011d270e1e182ba938327044de8201182e150c1668cfe8a87198c6cc8601023a16242a1441981ba03647c4813108321f0a37cc6f9126927064de820316c926fe06486cf2c5e086a4dec2d1137a270423c89be93270dbc1f185e328b251c481680d902ba047c4c9802a938314bc5ac49bf8402301a0cdcf61076e066a4dec2d10402094c60348858b9e317a0a6c3c5110904d609a814c922f0b3448b441589ce03743e181d5082926ee62b855718a926e64a18c56844f03241db86cf044d26de28087c2936b080462f498d859a2d2223cd3812b0602fc05a847891832634097898d02ce02440da47718efe2a444608a04866b0cd49c9805e85cf3b7c17c419b86de1dc40cd95310f6e1ec4173947c93671ffc6e8459d89d60324367859d043526aea20804b8096011407642bb83921efc1f1824b1392516415d947081a303d407684eb01a10bce2da87b9075602ac4d59569124624b417c881b05e526c627580c701e526be2788488935b13c424345f98b7e17e2268c4d112ea07524d5c6b3015643bcab449a989d65812349c09103621a4a4d3d57726ee1cca267d443099d26966618757022a4e6a285c0592aee142a4d1d4890c264e72263d4b3098d21560a88855289d0bfe20987a10922132c9aa82fe87231c941c846b587b61ad24d0c7211d51262e419898a933f0e0ca14499b802a00440c142bb857657e2419c99b106621f24cdc45708c611948934997a28227342289130931746d489f497380a6107a4b6ce1d1eaa1dea4afc78f0f69229e641821f194521be00989de85170a2c46095ec8a2b145416e82d11b4514566b582d31ca10c0618084030ace21bc45385148e4338dc390898b12e51c864b686d512da257c7e58720844f0a9c1548227071a0a041a781eb03ce163c06e811f108d1c8671b8dcd0e4239fa4cad4e70466264e04881bc9323184c9ca8f38931f01f40dd498dab86055c3e14479869e161c2c281eb03d20e2c06e87c308f204224c5d53d12d90a2e2e9828a930b06142a2498392de19fc162430789e203d214dc307053526061b68988853b171436587d10eba3ecc1c094f1053a) (ReplayFast.packedGroup 6 0x1d12054c03100821bfc09a8575015203f408b85ab1849045e2e68e051be615741fc8e0281fb03f42bc85ab122e310425b897917d503f62e680fd022e347c68d8d0f0aba0fe208bc1170aba386208bc279075638f4137909306a103f62e682cd01fa15741b340fd84020d9c5fe83f917f102a601880410aea3594054820117c902e63b480950fce104c27384810da21bea054c2db0402303a020c0790c0602e42c7816302ba17e2018c031008238cc1668d32808303f41e58d8d006300c402081970152363c71a82cd1a6902a607e803128e20574a2c87c30122065c0b88041026a15d40a495f50b9a155c0548117029e330c49188bd096228120a7c4d31d0622fc26c8fc11d59045e3208d3b059a38ea054c5570b9a03f4018947102ba51643e18091032e05c41f185e3205a068402081350aea57d40548cf31b2a181c3208d9309a613547e08d748153155c2e68d8b0c82134c07b404182f200c62b48e330ad2344c2b480fd0f0a38d42b480fd05d219a46f384f70aae16941e581350aea073c0f081850dea38f45488771126a24e40a9814f1166249445782051986071442c8ac31d0617ac1118117080e02a401880408deb13dc2ab85a52b26042c71e8a91126a22cc289874d2b5d19a62b480fd079635922b4c56905ae34ca2b4c0fd0ad20f2c1688cf28ad303f42b482cd07961e146c74569859a0ba41e585750ad2365c6c08d5b1b2a1be4548456989ee155c2d282e9079604d4ac995af02161d3428988bb103a0e8c6ad42e9879623943ca83db06da16144c4838305d223ca1e5c0790c0603842c2859102c605740d086df12ca00aa1e4c3c90796304a25bcc4115223082143c3db050d0bd613c83cd05e503f607e82f5040205e4250cd130596359217ac0fd02f215a207ec2f5040203f471942f598aa03f607e8c4d0942080417a44998112372a17ac2f51c7a12644e08089091a3894689879f0f76379c25b8d648933002471a448d826a00246dc42f5891a02246da81150f7613dc2ab85cd037e12647128d1305ea541a24cc5f511be3894689884b2a0d123627b85570b9a14c40df80891c62347c6e09507022a2124426884b116a237c24685f50932428441e44a1894215a2305c4f12109162e1668c348ad32fc461a82cd180d150660282cd1865128607e800911c203842048c57110a31342ab80f509a617d446e89311286317a143c1650376262404882e90f8d03f607e8287040212846b2453f9c7609a471a44af9cb6393c134c55704d11286100848f8596344a107ce1d041d123672394dd1c9d0eee6f38e35115e404a1dacd651a260b3c71c439585d20f6c4c04287986a03f416882d717c9097616883b481fb238430180e102c605740ea80ec811302242d585a50b4e03f412e852f162e34845d0425d84ba348407e80890b5616a414389e5040630fa143c8d504bb03f404482530b4a16ac58d8203102103f617880fd026a02242d193810b4a16ac12e8f610112168c9c0881084bb07ec12e40fd811203f42d193810b4a16ac12e81fb1ec2204212ecf6117b103f62d1938100f22664407408984ba03f41ca852f13ce0bc412e800100f21614070860301120e5410682870772162c9b88123100a01dc03e80f50e5a09ca143c25d072a095629780c2811309741ca820d0a5e03f42f38089164e2cec59b8b310a8a13642e68d210e7a12cc7e88b3c811309741ca852f05e20004044858b0187221c5c2408984ba0e542978b8505e209740008603072a0834792862100f21614297860b02f2179c4438d2104aa01f403f80c3011201fc03e807100ee0a1c9ca87a281131b7410a84f501121c9c9a140c385e2000403c858502f2591c01b93c90cc9024e06184e7012603ba1cac25d04a6221c3a143798ad215745c443359c9a0094725425d866a0bc409a83df0c0603840ae816308120974097810484bb0f7c30188e101c20dbc204825c86e701e42c28fce86cf2fb41008d0e866b0cd4ac180bf016a04ac1dc836f1306590a13dc27b19810cd607e89d284f708045f141e597be080465e4181997e08045f04139938a32e207ec1f903f62e140fd85d103c227441298d21030203f468a8e272ad20de414f892d1c7e2a2c45c855d118d03f61b7818113a2560c9c085850256078412983b903ca07ec2e880fd12ae02fc05a829f1516158c434813904f638b214fc36f12a909ee2e88891096508f672586071c5103f61b7818113a2560c05393810b0a04ac6908253077207940fd82f113c634444ab80bf016a0de46838d17128a03f468d8139ab4a57cc09c93ae81fb054427b87b90ba2070426c86ad0bea12bca3088dd11be24b4247848d10a622f44508f010f92513c502853f0dea12b41b9874f10261e0403380fc8303060411e41398942022c09c423d83f638ea0f2c1fb03f22e144e88d2104a606040fd81e512ae0de411e8d151c4e39146f483351c7d08f64e8818103ca0de44ab81fb1c6a27646f341e5ab06029c1b7812b1a42094c1dc81fb0ba2070472d8d1f1c62391c3dc895706f255a46f88e4f124624b41e781510aae13dc42988bd1172277c4ee81e5053e15043af827b0cd23dda0c0cfd103c208f41dd81fb03ea17442f385450ed63f3ca8790b907e206044c3836f0b0a30dc4ae8395187a308461c84d902a2155c2fa88dd117a28143be87af282e)) (q (ReplayFast.packedGroup 6 0x71c30683f507c21bdc23586172b250cb628185e482d30db40b442ab843e329a143c3572b0101761968d1304465654508832d2c4a062c085808900ba13ac1438db5055617bc1b384011c661d5c66194110a310d9e06380cd0316047427585c70992124c015808b01ed0aae11180c701120aaa143c223065a565471d405d84465654508832d2c4a004c445818b023a042c06680c70b8e02241b38e3b1c660a1c6da8757198624a445a837f0bde1464200805d0992124c248802b0db2022c03d864509060d1e1a38e3886ff088c508832d1c66004c44588cf06fe2a2a143c4d309ce2a2c467828686cf0cb40098223111623dc1c2818b023a0334aca80c714221c5c1978a8b09a60a1c71d88cf1c650cb611188f7070a062c08e80cd018e0cb4275832f11d6004c0fd8c76865b07ec0098c7d0446004c508959503f626f447b83a10316042c0448331065a333449488b5193e1d5c1b3857b0bd2144a1b3c0130446284466680c706ce196c545437f8446031c32d436790d2334a198c1fb19a90cbe9b7895901dd0b7e16f8c8c865b022401287cb13c21d5c6524321837603fc0a2431f8d2e589c1b6868c862f13ac37988d90f0e1b9a18ac21f183d0c1e0098cb485eb004c63e41df83be0e1447d42f3812a0c1a174c1f519690aae10f850a840f08ec2f382072c0a550a143c0891b6e36fc6de886919f509f60a281cb287504e64e781388477054c0fd8201179d088e009820f82a607160fd89d282a730d40fa89d2822f0b841aa8f9680df04b42e194470a4e1db4794403182f21ca40374013802605e40188729011201bea38815d07c63da4a2c87bf039201bc08b83c3041e092a08bc24b1e361a74a6c406f89c6270a01ec55d0865004e0e28117002601bc01e803101721ca40828dfb1c1a342c613815304f9071608b803101721ca41008c56822f088c0378117002600f408281c5047637e4683827d826a06fc3cf827d1ab108ee100822380de004c01e80310f8a1ca40828c2f107e22544914117822e054e20480130402379a08bc01302a600c2009c031017200f40378117002604d43948c57044608ec1008d1684770f440df8135040238a417982791ad1088e0df8d471d1a0bd46d04117822e04d4037823b152224d411182e107a20a1c3e2832c850f01bc3dc813500621ca401e8925050e06fc68895e11ac50a1e3e285d5186509f613c82f2822f045c11dce3d044701bc3e2803d00621ca40098223152224d4100892504760b443b7423b8a822fba111c20117fa0b34609401380620c7c01e872907be01e430180e111c2163c2c2816302ba004a05cd5c301ba036409881670e1e03f2037c0b9047608040378031017204143948c27185a0a1c1ee825c80df02e40378223040208ee0828de6844700c4082872904462fa2082c4090209088e018872902a604d4082823b17fd054e3948409184901be05c80310e5201bc1578105038a30ba05cc03102a602e41118d1d05d2345a111c20100621ca45f840b982a6088c2e7827d05c20f4401883ab017206fc100831505560c5c45789350fbe1df4a418e4d0c5a392a155cd692b820aac6b7431587de38d205cc15300621ca405c8c3f18720ba6ae082ab8702543a05cc15300620a1c16680b8850f1ca414340b98e52072460580b918210a1e1f78c5684fb04d41f784988447054c01881c90446351c05c8d52844700c40a98223050e01bc13e8e4f07ba396a143c03102a60804111c729039231ac63a80b98bc257040b384f90a9a51243de85c1070202e42d0415380621ca40a98223050e0804689428785a22faa111c223152224d43dd80310e52054c157813505c20f34af082cd037e0a1c84e855d0bde182c618428780621ca40a983cd055e04d41708223152224d43dd95e1037e0b3418a422380620594111427d84020b3c72c42238e52317a0a9c06f022e054c5f2820119dd054e037811702a601bc10081171ac9054e16b8c00822f045c1708a91126e21d43bf83d10c0605241ab8330822f022409a83cb182e08046da410586da0a1a037c03100de36b4ab38d7101530804609401381da25fc009810480df0f2c0b28c5e807b02a42ba8031007a01bc69a8117029f080471a4117859a30e2054c03100de00f40208d8e80df03f4273814e807b022401881170152010409a857502a6088c01e806f1a1208ee61281bf0a6208041dd406f8e0a0f541d785a90f72125c170877f152224d449b892510ea1f343e587550ea20aac5f881bf00de0dfc13e86b711ea18fc11d8357065d0aae5488935115e06fc2c5403d844600f40188089022e0c8201ec0310aea02240208117015204d41d7815304460aac0df85cd0b520b845488935124a22bc46587cd0e9a1aa43f382e90aba00f41ab87e285d3348c1fc8d388557173429885a9137224d449d892511721f343e586a90e9a1f9c62d84db004a275c5f64223806201042ba8c07040235920a9c16502a507161008df082cb080471e41538aea317a08bc5bf11ca57143ca81650b2203642688975099e00ac09880912bad02e633e82aa815315d401880a90172045c71d414fab82570c1c58418822f08041668bfa817301046ca40a98062010409a85752caa02e405480fd1b1e045c61382011bd5045e1ce82e1022e393c68b8c391c960eac0df8316822f080448b40fd89f2) (q (ReplayFast.packedGroup 6 0x41465a435d84020032187c20119690c261378d6484a3059c0da422b869e1b0a113c1cf03ea079205dc0ed054e0244119400d845617441138013001a4f0406280bb069a03dc27884d32a7a299c2a1825115150bce3c7880d0585094671d8e33119e36d2115c227002600342a18cb4844f004c05d800d069a031407b81fb077a23dc9e081d709e2202c53385431516089c64e835d1941089e009800d0a8654f406283bd03ae4f0447b80bb069a03dc278880b09a607ec085822704a2004c00681fb0a864f04666422799960d7466e41c58472071210dc6cf043610a44ed80c909d60eec9f0822701e603dc2499532801b003461a41c585c20d5c1e7400d802602ec00681c502ab1164a2c947101ba0364364815d069e0e5c115412184be0c22006c01301760f44006809500ba0bcc2788697093603dc03d80c9018202dc1cb80e302ba06d409080fd884613143098615287102ce1f38154801b0f3461a80bb07a2004c00682fd0166312c90c888518ba317c62184d5119e04144428c5501fa26e449d88b90bea15741688c0a801b1b3c10d842913b60324275830f27c200340999648879b0f345eb43d1986a07ec1e843c99ff203b21ddc6cf043610a40648c44816702ec00986cd024e221400986cd077e1f4c3ae93b30b0a161c76786d30daa31347e5861907ea0a0c17d868b0e761ccc26986e30cee02cc1dd83d50fc224ec45c85f5101a26ea1ddc2d1188102ce6008c1307760f2405943d180261a6c5eb40bb802612741e884a9069a54f40628a67077a075c9e0810b096236d425980bb1c86395c1348e4b0d2a12da05dc0132a7a031453384e11b320ef40eb811d1b6a042c7128d6507a613642e885a30b1216142c380132782180471d83af2ab22084491892d10a622e42fa8e331c7a158c29f8a8b0f1e153c7d481492b4202ea259c3d1196a12c62548013018a0ef40eb810b2782299ca9e834d07a207ec25884b319d2336c661875704d224a466f886d074612de4bb8e028967004ca9e80c514ce13849e083bd03ae042c1a684b3096109462b18250896707ec16a8c8f192e330c3ab826912523244436897707463222258c1fb193d12a661a81c507a3004c2a183d0893b004c0678c350026033c0e28013019e0f420acc5cd02b10f3e1e7885488671fec2194499841a22a2241c3ad134904362e9810c868310ec1a043d78b5e1a3a156c5430559006e00d83d6874328441d0448189d626fa214c59d13511066204857288271e244554407902e355a000c2f10001100617888d087ff0bc440b43f9830a14ba1e2c18507890fd61df959e8397072c34243d780461b7a1e8cc3518b6004c34d82d5180d0f360fd8c34877730242b18c0286cf0bf411d430783f6060217ec69b02690bd60748ff8807b173401e425184a2190208dc11b052610a208dc11b24950a1e9d394d5037908f62a981bc84470454134401380260bd4689415989aa0c1a02ec697135d004e111805d050e0e8417a8e33050e05641fc82f50026022411e95690d6624ac49688a511720f44545809509e21a5c4d68977135e2fcc466961b0bde016410f8db4850f056411183f905ea004c044823d2ad21acc49588a505fa0a1c04a84f10d2e26bc2008bf3063e17bc02c84ad014e569c10f8db6863f0254278831e850f0ddcab4892910da2a2c26a83670966157471f812d02d2488c6f580a70c520a1c2008f0c86ef17342e88cb886cf135464d8db90ba20c1e2ae84b285fb0fe411e9569125a22e449588a50d66056417a801301120f44545809509e21a5c4d7840117e6067c17e85ef2a850bf62d383f509ee38d20cfc09509e236e42ab831e82b3088c02e815907420bd41fc819f05f2004c04482fd1b7a390c72b87572ad224a4495892d10da229445c83d1151602544bb82871bdd0bf6111805d02b20e8417a83f90026022411e8e33111621a4545809512ee55a4494886d1b6a1d5c1438de6847b067c17a8e3a82b3067c02e86dd04460fe417a808902b204b4911944305f20b643218dbc82b3067c1fc82f500ba004c044836705fa32e471f8e4d1b72392c2e883b3047a13640ac85090a7d0bf617a8e330b9a0bd41fc819f0b4e004c044855709ee0bf40e083071b7a395c1fa87b92ad212cca5a892286cf0bd471a82f51c66173417a83f9033e169c00980890aae13dc17e81c1060e36f472b83ab0f721274259430785ea0fe40cf86071c750bf665e8607197d0be635988fe833f088c9cf80a72b26042cae895670112067c1fc82f5002602d4360808b060e07041b3897701960ddc0dd835307762a2c26a83cd1b6e391c6f483ab05c21eec1eb821f00b20bf4073886b12620be433385d704f21b8c3be8d671f5a0b121b3c3670446564c9cf86c105ea022c4a98de686cf088cac9939f0d82022c053810b00ba559c25f83f905ea004c1b3840b12d61a2c4d78a8b079a0b2c6b34367860e088c02e956701120bd41ff8e3d06ce38e41678d6487ff38d44ec82d91c850c1e17a8306850f0eac10f828687f30bd402e8e2485eb07ec16b82f487eb1d1cab443d189aa169c201875f0afa12a21e6c5a709aa100c2b183cd11be17d42be857b07fd0f3645088b30afd0d76201835c87771ddc7d443a1825a2c2c911804f016a1e94065870e873b557c161437f8d82564a1b3c5c907821f543b3875d0f7e) (ReplayFast.packedGroup 6 0x1f3c256874d05ce227a05fc5f10a6202fc04a849b0d2e01749db947b2c3502fe2f887bf02a2071c54581592782170c0ed81692b4e01bc1c080b5017e510c2c7859709fa1fac3f48ffd00561bbc375863d03bf022c348961a82b317c47178e3b1b6a38947198757080613dc28788b1116a214c4948e1f1a260d346cc80c50b0a03b485880d3289e379a0a8c21702a256540ac956b2b5e19341e083e10f7e071c7e885f708da1d74235955f2aa65114abe959282b30f0446c86f303be25bc338873901ce4e7a0a8c1510ffe0564198415182a2088e26e8e3882a3085c0ac8151062e1d245c24151842e56942c885850b1e23643be86f302b213849c082231c7636d465a8e251a261accab0833b1bce01bc0a88e33140a230c2dc4223818e13ac50880cd0cb61324597873680df01bcad3421782b2088c10b81fb11d1085e07c82230ff2085c4b58bb2844703e410b822312d62e12111d56b2b5e0f042e487bd042e05640e385310bce24240ed875d0cda564c31b811d0659085e1018223042e1fc471e4223ab2a0fe210bc33f02b3179c1e581790c0605641fc8911015905660bc82fd2b2a1c220a5c31517f9030e00180c3026a2d94006814b0111030e006800304aa030c10b87750316042c0ac4217818605e412a83bb042e088c0018ba8842f00342df80c307c6178c3df80c90a62000c10b8ff10185085e21e84911e35030e0018b8504aa030c006818b021609a447b8381019e0324298800304fa079c0a4821705b62d2c2188236842f2edc21882168777000c58c4255801a000c12a80c28193032419983bb001a07e410183cd04a6326a1e6c003066d0eee0068333026a0eec04482fd0192080c1c4c1ff18290cce19980c9060a14c40fc8203071232d400684eb000638cc092c8f70702062c0638124871303241aec1ff040630d219fc1f9040632fa199c0c9001a080c19982211c750cce0ff8203001a000c1788c3f0daa59545f58141186e10a4469430bab2a003217ec0e1136103be0018b84819303bc00680030bce032420b8b2b03f62d7a064c00d09d6000c09a80e1136203cc17e80c901110afe001840c81df003406184eb01de000c5c2800307110a0659a81fb170d03be00688f7070a0e040c5810b018e14c4001825504d209f49b781e701de2014022847084fb1c945d44255ab2a2ec2061c003018509465c781fb167901f659381fb16850036001800d03f600961fc8b84801b003400183f9166500360128003041a01f40bc807901c2180c2c28149001a25046cc862101124e34ac98281041a0fe45b38b6916e21dc45ae407d804a01f400642438bc60e6a03ec00307f208345d5800307f2094403e827d00060fe4331810b176205661348ba880fb54f413e402584aa01f400183f916660fe400181790c0605240ac800d2c1634842188b65041a0fe41218237042e0094491893105b60afa10bcbbb171a2f1c08b8e0282b301e42c885850c0603841ef81790392000c106821701120034218801b0782564c30b83a521da01dc9ca86db1d9d02765c48201163901f612a8003041a0fe42f3807d0de605e42a28b31166e582cadb8b27167a056419d8a8a80fb000c1fc85e700fa1514596960b05ae2c9a03ec255000608341fc81c900f20f7c07086030b0a16440a4807d2c163484218801b0aaa02741408b6f16c62dc45b48b3f12a22d72140c00307f20834121828117462e9c5c1811716e90a0600183f9041a08dcab4892312620a0415fc42509310a0600183f9041a0b5c11b424396fe2f245c78117177908de5a98b4d1686045c5a0409d8782564c87683a504860c2c3ea407d80f2164c30180e107be0724001820d050201f404483c3046e13c40798883013a3c9419f82c0846f0fe411b8201170612645c78b4302b2225a11bc20d07f22c5c58e8b0d1646056458a407d8c06052403c85cb01c20f7c1fc800304fe0fa415f82c10dc608dc03e835d02de0bf410683f9079a08045c8849916e61dfc19943cd964a2c444a5833385c20cca1aec3970a9203b4278872b061f186c15342818c0603841ef81c9000608341fc82170502022417ecb0f04022d7a140c003041a07241ef80e10c06085c03c85850b1e0bc44d582810c423c9444180d10ed253640be852c85030384215421784fe08fc10b425584aa09f600183f911922d6212ad60b0019094600081351655003612a8003800607d400640f18902025406486cf0d2e126c078873500f651e429884010b39073e1df8fcb0d9a1a9c10986d30e7651a4a1f868b0c6100be2df80c90d9e00bc2ce41b98b2e162432b964880bf17bc9ac401384de38f2001c01300061a6c02f400380060d746b282d31c7103f607e90968007000c009815500bd03f604a805d0a4606e2001c00300260bc417e805f861e0032001c0130b3a0f34140835d196a004c001809500ba1a5c27880f7079e030407e4003801a000c04883d100bd000e0018013001a073c128805f913223bc2d5805f0bea38642ae8e3480bf2374498805e84a31d14ae095c30bc202e412885870b2e14041c0838d01ba09f41cb95e680bf38f471d8e3500be379a1e8c745136e570a1e7c0f501ee036406e80c1069e259a140c3cd06ba32d400982110b0a0a0400982130eba1b3436983f510c20a0c17d868b04e50a0604883f5071a0a042cc43cd86ba))))) (q (q (q (ReplayFast.packedGroup 6 0x53c0a980f11f660e04ae0812a81e306fc018813b005e053c0a980f1037e00c409d802f029e054c16589e8837f00bc018813b029e054c1ee8135091e33bc6b18c011ab2359c0b2c3ab029b087c0a641538f7a071c3c283c12b5e55ac9cf959307ca0a6a0a7c02f01f100c6000802f01fa1fe401881c100bb0804635403185d625243fc8ec8805f00bc00095a90c1a0172017c001005e00c414e814f1152080c0fd809d2bea2cda018c02f0bce00c410682b905920e04047c8f70a8900c6000805c805f0004200802f00620004200802f136636d2018c14f1b9500be0008031005e023c09c814f8a7a0b241c5838108260ff4a19882c811f00bc018808f0ffe0c1a095c4eb0be6081a047c03102a600be0188001005e54f4205853d21e207ec04740fd800238d2017c031000200bc15e8e350ffe07ec670402f8062000420080fd09d600bc47b9605070204ac164808e81fb00c40a785f1000210043ff81fb192e32bc670878f0a7a0b2407e87c1048e0e046cc82392bfa0594643414f8be20004200814f069a366406285870b0a03dc27882f31c69053e3df808f0bbe1e3c29e82c305921bac1c095fd01fa1f042a788790396077427f82fb03be068207ec2c90702177c0b0816b034207740eb8587035a03f4179408f9ad20b2c68b4031800210043df81c9057205541d885e31392092ca2c803128e2028c0ae957f0b42053c02e85c918ad017621f8e3480030174000880110450006000805d121a38e202ec08f02f201740df880105d106fe047817900ba0004113405d80ba20040e2414b82822c94632814b022612aa0b2c21f24110176000805d18b5023e04781650002017429885e70a8a06fc40087f5039e07fc4848b55068222220e7c7bd162631041e28ff10bc6092c1f18f1b0b8a1a7a0dfc90503fe080c61e419f9002316a047c00100ba023c400820118b503c660081f51915023e02e8993196a067c3fa8165011e0d0471e408f8002067c3fa816500ba38f409a82f10a6251c4018815d011e04d417880f11869067e0008e3882cb0004313414d85c20d5c4b84025a17e53540404001804a0534000819f02ca1fe40fa8cb500b30bc402c419f80ba067c3fc8c34833f0534012805d0002310417881fb04f601661b98134804b00943fc800100ba26d2012c059029a067cb2a802482231e6405f8110833f14c42f3805900c201740a085f303024784275802483031e6405f838880c710e49af807b03cd01660a680590b820844317806309e21a5c04a84870a1a23342f8961a80c701640a685c1042214c4000862f0c5a5954a6c8769287a13ec383850d0d72163c36287bd2a1e0e1c2cb863d0d160b9202cc14d00b2171436587d10daa13ac02e85310ec653c41178c3503021a5c04a8063090e1cc42ab819f28f20454b0485f323c1060640885cd13aa38cc27b81bf0e9a17cc0e781150b6222c445d88512a0a029c26584cd0e02122c7be883c80c713c46db8d15043e17b418f405980b213c4000814d030217c418f405980b207140fa81bf13aa0534000805d00c61b4c10986cd04220d9c1fa874d0eba16141d6827705060bec34587330dc619ec0ed84f7022a16c445d8851103a541405380bb054e03a410e830306a6415a0edce47196e0d444728de880c7344c02e81c513aa38cc70c881100c6389202cc1c5029a00040c08058839f04d411d40598be6275402e88111c663864689853100c636cc08a821f00b22fcca6a93a7045a18ac221406389ee100c6da811500c6541a0e2c05d1869060630c81ce82d30dbc2cf414d800203e205fc10f022630da000c0bf00ba00040f08336800302fc02e81c500020a740a64001838a1ffc05f805d030200040b482050b3a0f0c0ed81fd105108160e2805d017e1ffc102416996462f840b483c4840b0f145d841c5817e071414e8024838b017405f8181000207142ce83c3196a076e2ce82ba838b02fc012418194120c5c3a4882882d316744e140bf817e01744e840bf87da1f6c38280bf0f8a200c49f885d09c60a7421d83f1030a0814078ce25196a344c7198db5139251c4a83877d02921602017c31709d600bc07840bf817e07ec02e8993017f02fc504805d196a1ffc0c04159a6fa10e40a8c07b01d902fe02e80bf196a1ffc66a40bf826a055417889c280bb017405f953d02a2056447e81c510021fe40b48daa838b38e43fa851682b357d41da880103f6144464a405d817e08840ac83f900ba223405f8221004a01760ac80bf02a201740e0c7f91b2e1fe42e4821102d30b3469e405d82a2359405f95930442559c9cf86c10116042c05385c9042256bc1e087532ad61aa43a6805d113258cc0b482cb1a2105a64ea8e3309ee144c45b88a50f0612b20acc0bf0b9208440a8815903f612820acc0bf02a257d42e4821121e102fe05f882b044602fe05f80f881a71d5c40f40bf82b21ffc05f80d3033633540fc8bb082b3034c05f819b10f5034e05f819b09d6171c0638151019a53446cc88f7031610a41c18381070a047419780d302b204ac65a8d651bce07146da415986da51143c88fd2817f02fc1f6802482571ffc2f981fb00b20aac64340bf87da054405f8543094102fe65a81c11c5e05442f980bf2b06348453383b902560a7c1ff836f014e2a2c1e98e3b1c4a38cc68987b9080609e41d986b3052a) (ReplayFast.packedGroup 6 0x3b2c748859d05ae352a020c0010272032c3908177020a01047608ddd0e123b34707811705a205243018da280830004168814b0436010416b8cf6829700040a58d8682ff07cc67141778196054e0a6814f8002032c38d414d8002316209cc0cb026a04e4082849702960b44006414b87be038403c88e10d36251c076858f0b0a0a144bf41438002268209cc1f3006104d600080cb18b104ae6c0950319890496aa38ea081fb4d7c21c937d2c1206d207cc0eb2995032e16e80ca81e33fa423b40cb8196540caa382d11b25032e065954703e6334a067c2d1181d033627485fe81970b74aa38c5a8127000404940bd825a3e14ad38b0b11c603340da93eb017a032a064c98b1066032443e845b25e50326233963e818f0004aff8d188187000445340ad8002398a054c11d02c206d204ed1fd03c646e2049cce519cd023e3718076811300041d78d0d1a7e35343ab85af00fb407c3e540618002373202fd6710d5e1ab4695405d80023a6a02cc0011a6d00f60008e0080630004668402f8d5e1ab4688402980023aa2006c0011b21000e71b800180060804101808f163200a40478003040607ec0548001001a033c0478003040626345ac4029800200340478003040607ec2f380c901862cec2a282530052031c0c580cf1656042c02e807c8007000c0ff8058800730d402f803100b20fe417e805f00620fbc71a800100b20fe406780891b6a000c02c83f9019e031c018805f07de01e42c8818b021600bc30180ff01c200041828533007a10c430780f8807b0004044808f0006390c68a8143007a024c70d402f800202243e2802f1cb202b468f803d0c1e388a02fc08f000600040188135001a016402f80c909d602747198661138d017e02c80610062000c6b2802f00021bfc137805f026a00041ea800d04de199c49a8925198624ec45c802f0dfe1f1447780cf0b524d142fa80fd1102157c07840fd9a2a390c1678d66800703f400080030e8503f60148e3a81f3378c6f7803d1a0d03c619a8d1681df0ef49c740ad805e000472384af1b8102a659983ef175502761c8812480c338f4017c02f013a018400085e70006105c0064061805e018404ec179026901860008003005e01840fd8203165501860008003005e326c0fc8b5e805f0184017835c80c300bc0008061011e030c15c809c811f00040014061841e00be000802f000600340638203031600a406780610bc601e4a38819b0186516400380ff00a62eac3c7865d134610547cf82190a9501860178001057d0176000800304a20034134803d0502023c545402f805e0ae401840058f1e177c0e387bf09f2243c2a584910926163400283a50cf22f549d140318f3a0162017c001001a171c0638003038e0bc43df85e7005e178c1f195f50eea01e4a389459205a033c0cd8061031605c407f938d02fe4f7402280510f22090c19389a30a061054ae994570236405c0408d0e805f000400680c700060ddc01895b700ba00bc067808f15160d1c1bc85a9000217d446f8925139607e465e843318f1023e27382fe80bb00041998e3480b3000407740318002003400180290316042c017803103f232e41348cb6806300041408269171100be19f8b8e80530004185402586da10443da402185861bac29e85df0d2e1a4426182f28003008401288e70052000415c8021100200940179595006100be01480010042200401282b9005e089c0cf403183f60792010c025104e00042f382b905920e04010808f0419008600082c907021e3c01482c3004a00c40b0816b00b2075436a846f0e8219e433780211e9603dc25e80811c420b646874059800200a4012802f186a0ae4174403185920e2c20983810f1e0b0c28e87c10ece1f52017c5c91b320e72000c001004a1c4407e40298c4e0096018814f0c321d8c01287f9005e00a4106896b04020b5c5fe4029805e00c40a7876307f200943fc80010f4225ac02e4025806200040568025029e1d8c24c802907e6123411d40299b72016409c4025806200040a78763093200c40a786190ec602b407e83dd01e200941f78028804b009c17883ab186a02a49bb822d134e004436380251c2e378c0a68e1a81e313c434b8248815338cc0788de3102a087c2b180a881e30eac0fa83ef029a32ca056c0310002053c3b1896b093102a6912920b2682046a018c02f0002100407c87f91ba603c407c87f90002100401880a9041a167401785e7015a0f747d98681085e054c1b88201029502b605681fd08e903e60548031041a03c409580f90bce3ecc0a9c54507061e5c0bb8fe10f16267a095c0f1005e11d4054802f03fe02b207cc0310152083401780f9106e2d5411081ff180103e605485e701e21514078802f0002100401880a9041a167409a80f907ba3ecc3408141070210bc0f7837102562dcc68380bf129904ae0a084eb0be6060411c91c881f302b40ff847481e300bc01880a9041a088407c40a98002100401880a9005e04ac07c40a9805e03c43fc80310276054c05481fb04f502a612281530ff2000420081352b820e0405487f9037e08045fe41bf837e57ac10f87f90be208049048239185d06fe100847482a71e140a981fb0ec903c601880010802053c078812b84261b3410886d3024e1d742c3858507ea0a0c17d837d0d16203439940f18002100401780310276)) (q (ReplayFast.packedGroup 6 0xc2418a830b063e44ca0d3c11b034e01f219ad3cb27990cce20f841d0ca60962193c141031908f61938095047a03d2198c603108a18ca197c5bb05390446312824f0cbd02fe08880bf1829095612a91d323be11748ee425584aa478c22291d884ab114412a432d8836482c25c4255888e475a101c1f904060884330822c84a30954128821e85570aac1224301875e1d5c089830085b70b6c382829e800f001c33142db85b60164001869b00f200ca16dc2db00050c9e04a84ef01ed0c7e18a844d22890c5e1cd8634862b0c241858463089644d2185c46708ca113a184c997139a11a4229930e860f0a54181c00303ee00c2015c02b00050bfe2b6948107d507c662581f103fa32ca16fca1317ae07dc61a418f831e0b7c0fb8012831f0bfc0d3818f23f10bfe963819123dd0bf63568e248517161ca7b41998332586a13ec5350a6e47fa0a7c14f03fa07c465e4277845a062c14582208497077c00142438bb2152c10cc5872a1105165cb8893003a00440dd81b506de05120ffc6530dc907962dd81952a1201020f0c1530005077e0f9814c80270c240098d7083ab07cc60741938f82512a0afc15f08fd05e6045809101d603a4385886682e30fb44ad4155ab360a52097c2dd05b20772095c0e928b1001e028800681ff07fc0aa8277043214cc0ef40d983fa067a069c203048a07f40f24033833e00ae0fe814c80134c9c38e931e8003034c382800102f20a7a000c705021a034c14e80330012059cae187451206000437f80dd01b214049ac88670056456c3ee845f261100ce382810d01a60a74384803300c2150c2ba827d0dba13d408a93428067034c382829d0e1204341b7812b02e206f49bc81bb01fe04bc0b1935f069e1f0c0ea803326de1c040c941718e0a238414f412b8e0a034c14e870906de043427a8115266e04340698705022a13d414e870902564cf422e825f2c524bc2095c10d01a61c1408a84f5053a1c24a7d85b3268a4d0c000869b04f9045626b8242821b034c056407980f216146cc40f1a416201a069c2d30a8e0bf4078829501a60454a81824a81a7034c2b795031b1d034e08a80f12a0613dc0868b590ab615b42ee83e3205a540c5ac81e11aea127c09585ad080607f460385bd2a4e57d40918cf31b2a034c6aa410d822a05c43fe84f701e2540c5ac8d970ab60c140868d551ab615c4125c1fd180d05c608a95031b2e03c414a855b09ee1fdc08695031b2a356c1ed81fd0982301a08ad5031ac903c608a95031b2e181412595292a06356ca8181711aca1fdc0788d8f0f0a23046038d5506aa0b84a4282fe81e3540c6b287f72a5203c449a8925080a0bfe38c8d9485fb540c6c64115822a540c2b68d74849707840954115822a0784302812a822b04540b8d5030bba54046c64115892e1104382871928e20574a2c80d910ce065c0b895030a0a100c6ca86ad04963c6c30a869d08364b9408a92f485f713cc68d423d81ca08f2179cff5131e51d2178c6ad1a510bae02f8d4285d30ba467c86b31b110ba635786ad19e10b9e5f786af18a50b9644d8c7b0d5e332a167c8f919910b365fc88c518a10afe1ac82e10eae547a128c2510476198420340578182015a00cc019254508e60d2823904590a96280958b108e0e0c15242bb81d61404048808b2b16211c1c180f9055106fe4398839037d08760d786928337066c201821c8557076c3f981ce8003000435f429f8002145214ec0010e410a6e0008960852b00044a7428380022062140c0011b5d09f60008d2e84f700047ea40af800202ba13cc001167109de0008b4e84df000467b42698002324a12ac00116b509460008da4849300047484245800231ba121c0011cfd08ee0008d5e846f0004614422d800237b2113c0011c25088e0008cd884430004720421f8002366a10ec0011d71086e0008eba843300046a242178002319a109c0011c9108460008bdc841f0004663420d800232aa103c001194508160008b8a840700047294201800238aa0ffc0011a0107ee0008b6a83f300046dd41f580022ee20f7c00116f5079e0008bc483cb00045e141df800234320eec0011a31076e0008c3a839f000463841cb8002306a0e3c00118c507160008d868383000460641bf8002368a0d2c0011ad5067e0008bac8337000473c418b800239520c0c0011d2505fe0008da682ab00046a6414f987a07dc5ef4139a6a24bec223931a826b38ec0fb81fd17c104562299128820b1c8c38f871525e64bd497b864510fd030e72687ef1c95029e1f091e481130e04a6d407d834a0a44149916080c3000c020c2dd0002032c62c814f000200fc0658721008201760008ea6808305544e1403f8002032c3908089027200041d480890082032c390803f00ba31b47608ddd0e123b3475b85b50eae01f40828e0e80bb0004065806100ba3a4c2ce82d71a99017606587f3026a017408a8757198624a4496886d10360e8ca8280a7018613ac07b80f3012223843e183950079030e00080cb020a37f2030c0010196373201fc001019600fc0bf8c6c807f0004065837b0196022402087f300c2053402e803f03e616741af80c30905022606581430002032c0208153020a36bc75580010fe601840a680891d661aec704408980021fcc02e8115125e0f5c04482d10d36357a0bbc0b31515052e00089688273) (q (ReplayFast.packedGroup 6 0x418c06441138292001400183a70742065c16a805c800b0af40c382b9041a000c13c8149040e0d841d48173053a177c164838f022602cc0fe86610422088c06285c309f20014210808882270ae40a4820705c20e9c2ce8223041e16bc0898301057e22b400f4187800607dc14a417382c6069416581dc829305040a4836f05720c1a0b1c2d705a209ba0a4c149028208d40a5c2dd00b90526001814188f61e3ca8482430ada4e1c3e041018ace007a059c0b300b903e613e91f70a764d3a063d1f5262614e499140bf85ca0b3a047c1ed2c523f0c28d8779083e09d49bc4051853a031c2778051011e54d49be408f818e014407480eb053a023c09c80bf0bba249c1ed8312817f0efca87808f00a204e4739829d018e235c1df84e909de02fc07480eb003e549c6e1832f0246164437e93b30282022c0d88179023e040407c80cb071a09fc00982250ad638947198403254e095c9384141853a023ca938195028104e6a9a829c811f0a74a9a808e821f0b4416e8d9c82073a041698d62811f040c14e80c700a2235c1df84e909de02fc00f95271b860cbc9d987d50bf6163c047810f035e04e413f82990ad6032c0098e251c66100c9538263245504e602880c7053a0cbc1df93b3032a03e2087c08b012206dc423810e811f0a740638051065e17ec2ee83bf0faa4ecc46b80e91b860a5409c814b011e01ac3d5814904160b12047c29d018e13a414a8051077e040c27780bf003e549c047414b82720a7406384e9052a014419785fb0bba0efc3ea810311ae13bc05f80e9003e549c6e1823f02921eac047c195011d04e614e80c700a20cbc2fd85dd09de0a82047c2550aca023c2b083ed0271052637f818e82070a740638051077e0cbc08140bf809202fa083c071200224cc0bd4103a76617ec0be94a480a30efca87805081fb23ac162405180a20a74a9383bf02461774068804b032a0c8418540d1837a063414a4051853a0144aae40818206041c08b4051877e543c040404b80a203440254081865e0a7406384ef077e13a419695270246176400f81950f56020421c935f01fa049e9eb818682471cfc14e4117836a061a087c0eb27f20a8a07fc015003a025a070c39711d603ca069c023003a038a068c0c1001621ba064c0c90912007a063c5ff053902fe91e81ff083d02ce0a187fd0005023e0c280be810f021c8b182912305021e1478293246d019600f806503da099203cc087003d01de2438309003d010ea8182db00ba038402195c5055a01e2021d50305b6017403c83e907de038430180c71e4a1884021808f018e0f7c070950305b6017430183ef00f20b8c09393750b2616140e4825307723b746908123073e20143ec807f00ee03d439684f10166007a047c0c700f20f7c07093750b0a0fbca2c86032a06081410980d11a42048c047827681a30384a8180c707de180c3108f2505b6017403c83e9008703444028042818f540c16d805d052a0c7c03c83e90652031a02cc2d700b1031ea81800280f3049c301950305b6017407083df01fe01e418f817302de26ac14a834101a607e40ed810f022e25ec06391c0822f4eec13f83970a921cac16080ed09e20c3a069d50300f203fc0708295063e516414e8149022e1fcc069414983fa073a08bd50300f203fc14a831f022e07f40e5411781fe540c03c8295063e0a7408b81fd0489045e07f950305b601740708079052a0c7c09383ef07be07f410b8305038e052c9dd827f0dda1bc419883f680f303fc301814907de0384a2c9503028601e40fd820503ce07bc0fa87f3022d03fe1f786032a060384470815d02c60c9c0304079aa06000c1f69503030a0384301814907de516410a807905ae03fa10ac215046e07ec10281e703de045c0fa423783fa07e41098315031508560e581db039e08dc08b8216824f0f7c070937528b2180ca8182db00ba0a7419d8127063e0dac2cd833913560a543328633073209fc142897b110611c4278872d042a03ac10482ab03fa07e40638283021e457a10ac01f01da013c0404127aa060cec1ef80e126ea16141f7860305b601741b8812704a63b74091880500fe01dc07a872d09e2007c10a80808087180c03888e107de540c16d805d012e13c41ef80e105b6017419d82e30392010c1c283fb21860b04376836b02e609041a28319104a13b43d9432983fa0c6e16b8bf085c70b8c2aa404385b601741f480e107be4dd407a80f30b0a164c02190ad00e2048c1ba812785b6017407083df21860e1419d86210aaa3c941f4937501a2163c4028d2509e203cc4418127065217f43b0831b0e950cee16d805d01c20f7cae295c111c2180c076815d02c6068403082ad86de0cea086c081003d02b6201801f803e2a2c0868e64803f551c0564007818a0ab400f8007054d09a620d920b04d1061e0c38294868f16442fd434186ca0d8c0fc42a1810a516a0e1c76929b20964b2c81c30bfd09a63b394a28383107c1e3841c837f0b6c2a24197834a070402081f3032e09a208ac4a5297208cc1508f5500ba06fc08a8a8a85430a84a538856867f5514044423d89de08f2141c28304010cee23c869b11c2038427280f501da0e4c1c2828509d6587a19bc089058105d62f080dd02e90c3604a888f06190c9e0d080ec863f102449e43158a6608b2185c32705290876045821c8613) (ReplayFast.packedGroup 6 0x198cb058143000e1d6c9ec83710682042c01081eb02fe08840fc82390eae0ebc15f92650d52210a0bfc7f305a205fa0f5c22d0fe6089a010c02105a209420dfc263012e001496241af84ae098c90641578cde06ba097c15708fa1cb4337812f035f1a64a7d8069041104be0ab866f08fa1cb407593f1054e04ba0abc47301e6025427884ef035d011e447861326fa01d402392d30466025c0ab81eb02f106be02e812f053e03bc0df412f825e0172079c21901e606bc0e592e484334bd49a481bd2629085e386935926620694984421587025472106d353264e0694981420b841a082a108c211039e007c9754211a27a0694897420d841a44b40d2913a841f071c98d420d839e007c974420ba5f24c640e3914a811b1764046889c84130fac0538f54824b16f46cc8d3505b204920e0c1c11d061ac469d420785ee38ec3fb8eb0840b4e7c36e4203821a48f40fd4201a5ee4b9c0e7912a83f707ec10081cb03b6451a100d137032e4c520ffc1c304d107ee8a79349039e4c720e9c1d3228e44a40f7914e83a7074c97a819725f9074e0fa801f2691070635782f083733a04a8a8eac836306c489b9147034a44a20d8c1b125ea073c97241b1803e071c98a411d823a24820d7c0f325f9064e11481310149059605f81f3059a2fc435882e682a738ec0178d1b0d5e0be47404115a68208a407b4113826614aa084c1c7223d03e611080ad040102ae0a680f90156054a07cc14d03fa067c02095c902a503ce0f781a52639039661b80ad186503668a981ef225d002e00583812775034e0e9827f066d033606691a9235a06f48d940cd819a469c0f791ae819b06940e591aa818f031c8be81bd22fd031e0e581ef22f5027e04f80c68197032c71940b3823e06dc0da83690165032e0568e24818f12d424a408f847a023a061c0c3056a0ac48f540c3a3260acc8ca40b5816a030c3fb8112816b3b243088e4e8157106406c40a580921074036c5b72ae9017e9249235034a489a002c0b501c20dbc00280cb012a03341b6954700da0cbc02881c3014a017c6dc8c391c5237ac71f81651a2d02963d586231062528a02fc0e1000a017c1b6954700da01442ff80e9012a02d406580f9035e02940fd8e38814b4df4063891919620b14009809d21e101b607085ff01c2551c1b6805f016a0dbc00280cb0122025406680f9035e06c407580e900da06e4052886702f21a947128e3900261bfc0558c34814b16dc199801680db03a40758e3b04520294072806d005e07ec06940e581e609fc1e440d3a6fa03941628cb129f64e54063887f01a5039648c806b1fea031c42080d3a3f632e2052d37d01d638ec78e86ff1c72004c71286ad014a0424aa081fb01a601540d280e4821324049ae81ef260502ae71d86ad0dba344c055918c814b16cc25282a7231a494c1478d1280bf0dbc04a80e111ae551c08a8639014a017c3d483eb014e131a052c7a707d6029c4b6405f812206c404a80cd01c20cccaab85890b0e18e428f811501d203ac05a836f0196235c71d95470bb603e40d787ad12321e34052810907060e2c1c987eb05820984a44805f03f601b67408c5b1b9e346c4978e4280bf43c48fd802f00da017c16681031a3605946f740a581d203ac4338179014a535436e82890cb210b208ac5ff01c10016002809501c206bc0c981c1012a03840d885d9011603e40d780e927a253bc9e386d72b761f043eb8179022a43c20e0c0e10bb206bc10c854c83530edc1544115835e038404a819301d203ac2798867019a06c404881c1011602d4add8551061a05e408a92470c2608c40d4801300aa02740f7826704b648120d4c1f304b9064e2ec828b0352064a0f5c589068d045647586a4819b033407040b581c206c42de93710706248407580b50516087207cc1b1035e03842ee81eb07164dfc04880e90f860a2c08440f3871a0e0419f40e186da02ca069d277049e48d2059c09503fe0d34001836f008202cc280874501a502ce04581af03fe0d34001836f00821824002809106560e5c07085510f521e4c3c480b30c2a20d41c080f310c603e4399891305ea1c0a07cc991053d03ce10182a6816708cc1be82a704121af405940e183fe022c1cb81af069a000c1b780410c12024404a890b29de223cadd861302f208cc070805510e20a9c07c802901ca48f42ce829e81cb49b4127922681a7022c0d781ff069a000c1b78041053a024404a81b12b160bb415d838b07260394485887729de0cd430987c101a608cc07982a50fda213c00b40e5836207fc1a6800306de01040d7958b07260e2c1c182bb0a02022c3048005012202542a8854d0f521e4c102947b297208cc42d8297055226440728114840b0bb415282038412109c05941ff80b2000a00fc45f003d07ee343801e83eb118400f41ef88ba007a0f3c561003d07762ac801e83b7115400f41cf88a6007a0e5c451003d0726225801e838f112400f41bd888e007a0d2c445003d065e234801e81f3118c00f40c781f2031a0cac2fb03b903c69a080f0831f567418b40ef818a03ba0c6c32f0945061e0608962829319544ca41418b7a248402288da82271844762400582820012014c457003d0016ad480048043080c1024005853a00a40b9800502260a7c0a4878f0a7a167401082c30592257c3d68381071a0c34a1f86c90e56)))) (q (q (ReplayFast.packedGroup 6 0x3a0200cc06700b200a40a8800b01d203ac07c80b9065e0f9c0458095000a08a402d81a503960064055809502ae098c12b809703ba01ac162920524e2192c0ae801280d701ac48d818f02da02d491740198f6a1edc02f80190cfe0d0a032c17f09f206ac03640598116024404a802900ce03ac02d806502a20164005803702fa09c412b805f24ee1944146405980520544033806501d60254074800b023a0334079811300b2017c002828725a6184c30a8655031a09c4971918126420a4c28382ea80b30f9c04a805101de022471d810900b2078c13891f503564b8c8c091df03a20392089c15101d6019408e80950122044c153819302320186030967309fa05e20c9c0d7012a04cc18880170b2e05e2089c00500be0a1c08992d280bf098c138805e823b02540f682631729000e08e800282af055c0014047808e000a046c08d0005062e10480028313064c0014125824a000a0c0c1ff000505fe9b5800282ef5624001406d80da000a052c0a50005029e0538002811f023c00141418282000a083c107000505d6294800282e7070c00141698c72000a0b1c1e5000505560aa800282bb0bfc0014151923e000a0a6c5830005052ea51800282872f9c001413d89be000a09dc259000504deb2c80028243151c001410dab36000a085d36900050426493800281f755cc00140f9aa02000a077d52700050386490800281bb50dc00140d98bb2000a06bc5b70005034e2ed8002818f177400140c589de000a05dc4e9000502e62fd8002816716f400140658006247c001809509e602ac075809101d20f9c032825f294e0a9c0438d1280cb000c04a80ab02ae0244a0c809700ca20bc0438d11015a098c9104065800602540558157000a0244a0c808b00b6217c153808901761a6417f84bb27760194338801325ce49e499783251029025e72182d905a634546b380892775019e2ff80028053000c48f8005012a019c04b86e1255a0454014929c812f000c27980eb22de025c94e8bf503da4ac41339212812f000c0f792b102ae4ad405580972565019e001891f000a02540e481cb034a02cc27980e901d602e4951916d2342055c0338099254e0ad406b883b120e1ba405592a48173000c0e5822902fa2fd40f695a700fa468c1538bf122e606ac9bf936b23da078c29b8c808167000c00280950dc2045494f40ab806e04f204bc4a701271c347404075836e00140da4037806e01444204073a89a000a031c673278e470c1624061800616dc292405daaae000a02cccb30d5a32f202bd587000500ce242810c80631a84a7387b6804f19e4011d3cd00ea0542001c0230066000c01381f3029a138402c4023804600c2019c023006205cc01980270016092c062834d01ed00ce0a58002804f067c18180238086008c0b9402586de0342011c03305b601740058043004a009c01180f701ea02dc06e822b023e0dbc0d9402385b601740058033004a009c045805700460574059405780161f0c2a440278122009c02b40258066010c07d8143000e05341408061017257041c0838d00c60b4401284072332087a031c0fb028608b4719952303f100ce00180070065009e02480268037006c433404b832e007c980403d81b24532016c0c7230d009e02780f6804b08ec1708406801713cc001800b09e60162010c5c301d6569c0ec8137012d003607483488017002c01080251eae009a005c021004a003427980e901d60384048802d001612ec01e8c4502321eda015c02b259900f6075802d001a0094074800b0976008404884f301c201cc364828d0cfe1ed2015d2ab037a4ae2005d57b0015008601584f30a8a009413f802b09e200349e384eb09e60ef407781a309c223b4049960b10ca1cbc13d861b004205dc07c4025801a13c402580eb00e600941de834d298e075a012c4f300561514279802b001a012c88686130c3a01cc9f280250079012e279800d005600f4025903301da0314055404b89e613c4006802b0096151403184f309e213ac006802b007a012c090813b00c1018e278800d278e0432025d3c7018a0ef4b0581d701da012c4ce80a1106a018a01ed5851e3a03b406281e0805713c400693c709e613ac07d8043000e0934a7c958d2af24f641238f1d002205d4309841f0056034c14a825f06de00f4001835b02160082069c14d03fa01e4116818b2092084a015c061005501961db82a9011209b4195400d80ca13cc00684f302d1019603280e901d6034a032c10900ca010c2798027052a415c049898482131bcc3444093818a0ef40d188f129ea075a032c72f0e5a4e6416280e70111009e27980270005014e13f879b0581009e27984eb00860a74278802702fe0a6c049810900a601949e3827282130dbc0908163278e04220bfc4f309c2077a029c27f0e5e014c404402789c21c140e68027007d05a6168800282c70dbc0b481210312058c826410b85a2042a015c02b0529058e0b187f302fd042695c8109255505fe0cd824882c7086c056818082170714056821e815702ac00140fb8006001c0554063a97a0432029c38129510086889929d03b64a8a003c0fb0006001c0218162800f03ec1de960b0cc6366406285430b0a168c14a85770eb6577400382db00ba0f6cae486b5002a011402986a301ee1cbc27880630219001e16d805d0aee010c2a180c5053a) (ReplayFast.packedGroup 6 0x184c062803d083625cc06b80d10172163c023403d8082018200fc01f002603140058699003a192c01e80ed20660fb4088403d818a002c34c86470c9200f471c80070016000c62d81fd052900f6062800b0026000c14a80ff026e05040a7401f803a0314031800b00261a64324885f0c8e007c1628013008603b47fa83d9058e0e14085800b0006053c14a401f818a002c05d80ab0296010c00980e901be036c10581b102ca1dcc16b88a31a9e1d5c02681551b9d00760058e388027002c06280eb007e007406980d9007a548403083ed002638e438f871503624f2400f404b8e2a007a009c0c5003a00fc07580d9007a548403083ed01a6039c005866f0cea007c1628012807b007406c803f01d602ec00580c5006600f41f68437006e01ac0e9401d8172035c059803f01d6031400e804b00e60182025c0b9003a035c05980eb018a012c039cb9711260514093404b809600fc075800b018a01cc0d8404b803a0cbc05d800b018a16ca00ec0d701660cbc01f80eb0176002c0628033007a01d401b86dd086e4f34060801d00fe045c09f960906de061a01ec03d00964d440fa92fa80eb031401f80eb03a6002c039c3ed00d71c7c71c404187da38e200fc01f04020694020404f83fa316a026c0bb0016013407781f1029e1ab409a403fa8ee031405d9341007e019414a815b01ae213c027865301d6080c035871d017201be05d800b018e053c3e880ef009901b600580c50396079c0ce8eed1dde437c29080c701b204940a7406b81d6031405d9477007e4d040ad8615013e019414a8079228a3be477d81e7033a439429080c701b2049416f403f807e4d02032c0bb018a0012030c21125f6083c8a640459ce6201402283db02de0d2a02fcccd03ee390a02dc101015a49ac15992f680b3021408b405381de0812026c0bf03ee054a023c7ab02e901060e39148803f4c5c100801f227100c60f78713260500be94891b7056e4d7200cc0d90031003600280d9003200c49e3800b248e00bc9e680ef001a02a405e80370342053407081d302a604a407e82d105ba00e61748da8805f001400593cd006e00e407d816702c2001403f8003005e002c02093c7279a184c01b8233045e0134076808900a621ba020c00b279a184c01b841b03a6247409c8040807300e400293cd0cfa05da01cc16b00ea00e4b04404182ca054a01cc003000a01d401c804703a6002c096813301f610e40ac804124be014471d82fd1c71011e405803f81f61d6201cc005000603d407b80c900f6026c0988114806301cc017c115019100ae4cd8183083a0204036401b83f6240438e870d263e073c8a84005800a000c0c08032800b000c019800501a206ec4b987010c2609aca1682f2800b006c0028003006603c409080fb0406005400887dd06da060a002c0030066006c07880f901a6163c0f6807700161aa4153821501ce056c02780b70ca64e540368005277606b4041945f0f59006e001807700161b740fd801b02a606e400081648037000c03b8033029a569c096815b0ca604ea006c37f273d002687881f30635000e0018066800b04c40364003803216442c2800501d603a4001801a800b003400480050032002c05d808b012a036421c80d30b0a38e401f808f07da0f9c015400d8176002c0048e81000a03ac0488095283202ac71c817107da0f9cad1917880130014004800d0c8e01a43d8400d812a006405d80910012506400581570156001407580e90b1e1a6430f86750ce21ec4006810d00de55ac3bd400d858a0034028816305b20b4c677400d81a60b1416e8e3b0026163c0068e25133201b43568031035e4b3a006c2dd002638ec04b8e25015a1ab49814009800a0064075809101d2002c05d808b018e034c2ca85930b22163c0048037279200bc006910d06464b4ca5c8863053205e437e815f2c31003600580bb006e00341ec803927761b6a017c0050c9a1eda004c005003203ac048809501d2002c05d808b01b210e406380d30b2216142c7802d045207b420f808f014a0624ad382a7272a01040d586a521e22404009809d03960022016c0f30e3e1c74014d32526a206949804019800a0254045801900ce4f449e3804706450066033801902a2001404a8059005e00b41f38028805b002c01692c302fa1c749624029812a054403380eb003200a40be81ed054e046c6894029805e025402c802901220544033800505b2344c02f819302920182017c09500b200a403380eb001600640a880050122022ca0c80ab005a05cc12f83e71c76529c153802f037e492a02cc091012a0544014806500ce03acad380d70016006402c80eb0016001404a802d02fa07b4047807d054e01040ca405987ce38e2014c123012a00140a8801900ce002c1148029005b4abc95081bd2586055c05592c7258a44540494029812a0544114801900b200a413892f2805302540a8822900b20f9c00c806701d600b407480cd00160614014800100b601ac0578cb304e20352035c4a701e6576c02f40298052390a02dc09500320164035815104520f9c03380eb005a03a400580011202016c36e81d101de0392035d34b037a4c5a02dc71323c606aca758cb480b302540a8822900ce03ac074800b0032055c02c92fb07ce041471c405981560f9c04b80ad1d02040c16c82c51a22246c1534029815a)) (q (ReplayFast.packedGroup 5 0xc0c587eb0702002419781468013002c001818b0026034c3f5838d070220d400e80c500d2001405d86dd0011007630980bb018a470c4479525011a4f32004c02d21ee08a400d4003800e00240058f550086029c02b80690066000c50c400980163d5402180bb018a43dc114880b083a0044923818b00ca0c7408b40058012001405d800b018a00740248229083e007e0b49394803b00840028007018a02ec00980ed01460024032829503da245403c819905de0154405806d21f5005e005801e801303140058005001200740218157002d0076004801d000a002c06286ff004a04ac01140258012008400b402387da0182010c00b000a007e062815680130014003c013018a009a002c00b1c720fb40028009003e002c0068065052a008401180431c7207f400380ce8047002c00f8009001a019414a80bb018a07b4009814f01de0384029939f021605341d2804d070225f40fd80e9004606540fb8c84804707ec043811b034e072c01a802f1b25008606280bb0022107406b841f0ca648f40328295017201bc9b0932d03964d5a002c009001a007c00980bb001603140028033052a03a401c80178016031405d8005052a004c00b8053029d003600980c500450026004867f018a4f1c00580bb006e184c00f8005001a005c20d8973083e04f40248058802f002c06280bb000a0a54009804101e5003600580c500124f1c00f80bb000a0a5433f8613002638e4006841b006603a40fe80dd0216316a006c0c5278e02ec002813d001a00cc4b9841f022e103c068400d81ae031c05d80c501d207a40228107002a107c00b40098016007c00980c5004a0abc0048295001a03a48cf81010322030c010803981ba38e4085804e804301c40058295018a053c010805e801b02ec00f8025055e002430980c5001a1a0c019841b12e6107c07d811701a20cf4310400d8176004c005801f004a0abc00482950c263a04062815901f6106c02d8e9c8013002c05d8037002603140c280050006056421a80ed001a23040aa80e3014206a4004801c804b002c05d801f0026031401c8185000a056421a800d118205540128d6d03aa3252012c0bb0026000c07680c5000a056421a800d01b6047c0124039801602ec01b8613003e004c0628295007a03a401c804301be036c023841b0ee6053a023c013001603140e98041829e4e7c026403981d2002c05d80370c26004c0628d6d0082074c0fe8c0f01de4e7c01c404181d202ec062803f92e607b40cc403d80160b146c9401f8016007c33a80c5007a03a41628003052a364c07f82c5233e04040c880c3020e03ec0878e42807b007c00580bb0ce6) (q (ReplayFast.packedGroup 4 0x34408b801500020db40154015817603144b98003083e004400a80fb022e035c0a1817a800f004c07680bb001603140038157122a019414a8021007e000c06b800b00ba4e52010c00b000e03140ab80328007002c062802102ae000c00580bb018a02ac010402780960182001c0c50176000c20d8005004e00a6014802d0e2a0832016d32d260e06949ab40298e3e085a013c0210026242c33580ec804300a40138021000a001c0044029804e031405d8003083600b40024027801602ec01b800d0006009c01080c50176106c00280290e2a4c7c97f81a5269500a606280bb0006106c0148021818a02ec001841b000a002c0128037004e1c8c00687130041009e05d800b10fe0144a484025818a0094013812f03a5009e38e8004804b001438e8005018a00c448040238e461c4c9b34009803a4d8438a935c800700140058003272a002400e80bb018a008c391871526ba1aac97f83ed0195008e002800b00064e54004801d0c26031401193610d5600340144023800a1c4c002800b00064e54004801d0c2603149b386ab001a008698481bd2661007638e871f0e1a4d8a004c0bb0026217c3228647029600240e0800480131914323814b018a004c42f864b0c92000c00280bb040e49649839191051e0b74b168d1080071854309800b01a6) (ReplayFast.packedGroup 3 0x33800301ae004c0628001000a0564a77801901b213e4a31827528b500160008003000a02ec00580c5000e2fd4024817d083e007c0044007800a031400380290176002c06280ab0006035c0a1800b00ca0a5405d801300a60b7a003c0070006000405d800b025e00dc0b493c8800f00040748005000e1c7c0064007802e001a006c6a9000614140098025231646ec98080990526129c01d863b001e02c2003c6a9000a03140144001800a03140038001004e000c00980c501f60562000c007000a031400086130c92193c006801a8013002400e80228003031405d841f002225cc001800501f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35396 : (runProg 6 (evenMask 217) (s35396,get4 s35396 0) p35396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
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
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h39 h72 h80 h84 h88 h96 h103 h108 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35396 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3284,(R Z6446 u128 128),(R u1 Z3 1)⟩,⟨(R u16 Z793 16),Z4355,Z7390,(R u16 Z793 16)⟩,⟨Z1712,(R Z5104 u96 96),Z1712,Z1712⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R Z5682 u39 39) u103 103),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z130 65),Z3596,Z6620,(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),(R (R Z4560 u39 39) u103 103),Z7606,(R u93 Z1076 93)⟩,⟨(R Z1866 u108 108),Z5216,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2617 113),(R (R Z5792 u39 39) u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3818,(R Z6805 u128 128),(R u65 Z440 65)⟩,⟨Z1330,Z4718,(R Z7758 u128 128),Z1330⟩,⟨(R u109 Z2122 109),Z5438,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2838 u103 103),Z6014,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z563,Z4138,Z7003,Z563⟩,⟨(R u93 Z1484 93),(R Z5002 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2308 45),(R (R Z5551 u39 39) u103 103),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3019,(R Z6206 u108 108),Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3352,Z6524,(R u65 Z27 65)⟩,⟨(R u20 Z897 20),Z4406,Z7522,(R u20 Z897 20)⟩,⟨Z1762,(R Z5127 u96 96),Z1762,Z1762⟩,⟨(R u113 Z2513 113),(R Z5713 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3672,(R (R Z6651 u108 108) u128 128),(R u65 Z232 65)⟩,⟨Z1140,Z4608,(R Z7690 u108 108),Z1140⟩,⟨Z1936,Z5240,Z1936,Z1936⟩,⟨(R u113 Z2714 113),(R (R Z5824 u39 39) u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z489,Z3868,Z6839,Z489⟩,⟨Z1363,Z4917,Z7784,Z1363⟩,⟨Z2180,Z5464,Z2180,Z2180⟩,⟨(R u24 Z2856 24),Z6058,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z581,Z4194,Z7118,Z581⟩,⟨Z1500,Z5022,Z1500,Z1500⟩,⟨(R u109 Z2328 109),Z5576,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3044,Z6256,Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z61,Z3417,Z6550,Z61⟩,⟨Z980,(R (R Z4483 u39 39) u103 103),Z7542,Z980⟩,⟨Z1818,(R Z5147 u96 96),Z1818,Z1818⟩,⟨(R u49 Z2531 49),(R Z5733 u96 96),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3719,(R Z6688 u128 128),(R u72 Z285 72)⟩,⟨(R Z1195 u88 88),(R (R Z4636 u39 39) u103 103),(R Z7711 u128 128),(R Z1195 u88 88)⟩,⟨Z1966,(R Z5267 u96 96),Z1966,Z1966⟩,⟨Z2769,Z5853,Z2769,Z2769⟩⟩,⟨⟨Z508,(R (R Z3942 u39 39) u103 103),Z6857,Z508⟩,⟨Z1402,Z4954,Z7810,Z1402⟩,⟨Z2212,Z5490,Z2212,Z2212⟩,⟨(R u113 Z2921 113),Z6092,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4228,Z7204,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1536 93),Z5047,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2361 109),(R Z5607 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6362,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,Z6580,(R u1 Z92 1)⟩,⟨(R u20 Z999 20),(R Z4528 u96 96),(R Z7581 u108 108),(R u20 Z999 20)⟩,⟨Z1834,Z5172,Z1834,Z1834⟩,⟨(R u49 Z2578 49),Z5760,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3762,Z6756,(R u72 Z334 72)⟩,⟨(R u29 Z1255 29),Z4671,(R Z7734 u108 108),(R u29 Z1255 29)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5301,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2786,Z5978,Z2786,Z2786⟩⟩,⟨⟨Z542,(R (R Z4091 u39 39) u103 103),Z6948,Z542⟩,⟨Z1425,Z4981,(R Z7836 u128 128),Z1425⟩,⟨Z2251,Z5528,Z2251,Z2251⟩,⟨(R u124 Z2976 124),Z6146,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z724,Z4319,(R Z7265 u108 108),Z724⟩,⟨(R u93 Z1594 93),Z5071,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2421 109),Z5649,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3235,Z6414,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3319,Z6498,(R u1 Z8 1)⟩,⟨(R u16 (R Z802 u8 8) 16),Z4368,(R Z7494 u108 108),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1733,Z5108,Z1733,Z1733⟩,⟨(R u49 Z2495 49),Z5693,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z163 u8 8),Z3633,(R Z6628 u128 128),(R Z163 u8 8)⟩,⟨(R u93 Z1088 93),Z4568,(R Z7613 u108 108),(R u93 Z1088 93)⟩,⟨(R Z1870 u108 108),Z5223,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2649 u60 60),Z5800,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z455,Z3830,(R Z6811 u108 108),Z455⟩,⟨Z1344,Z4732,(R Z7765 u128 128),Z1344⟩,⟨Z2151,(R (R Z5446 u39 39) u103 103),Z2151,Z2151⟩,⟨Z2842,Z6022,Z2842,Z2842⟩⟩,⟨⟨Z567,Z4156,(R Z7017 u108 108),Z567⟩,⟨(R u93 Z1488 93),(R Z5006 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z5555,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3028 124),Z6214,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3372,(R Z6532 u128 128),(R u65 Z32 65)⟩,⟨Z927,(R Z4427 u96 96),Z7526,Z927⟩,⟨(R Z1787 u39 39),Z5133,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2517 113),(R Z5719 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z266,Z3679,Z6658,Z266⟩,⟨(R Z1145 u88 88),Z4620,Z7694,(R Z1145 u88 88)⟩,⟨Z1945,(R Z5247 u96 96),Z1945,Z1945⟩,⟨Z2734,(R (R Z5830 u39 39) u103 103),Z2734,Z2734⟩⟩,⟨⟨Z496,Z3876,Z6843,Z496⟩,⟨Z1374,Z4923,Z7788,Z1374⟩,⟨(R Z2185 u108 108),(R (R Z5473 u39 39) u103 103),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2867,Z6066,Z2867,Z2867⟩⟩,⟨⟨Z585,Z4203,(R Z7130 u108 108),Z585⟩,⟨(R u29 Z1504 29),(R (R Z5029 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),Z5582,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3087 124),(R Z6266 u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,Z6558,(R u65 Z65 65)⟩,⟨(R Z985 u84 84),Z4498,(R Z7546 u108 108),(R Z985 u84 84)⟩,⟨Z1822,Z5153,Z1822,Z1822⟩,⟨(R u113 Z2551 113),(R Z5738 u96 96),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3727,Z6702,(R u72 Z289 72)⟩,⟨(R Z1199 u88 88),(R (R Z4644 u39 39) u103 103),(R Z7715 u108 108),(R Z1199 u88 88)⟩,⟨Z1972,Z5281,Z1972,Z1972⟩,⟨Z2773,Z5862,Z2773,Z2773⟩⟩,⟨⟨Z512,Z4055,(R Z6865 u108 108),Z512⟩,⟨Z1408,(R (R Z4958 u39 39) u103 103),(R Z7818 u108 108),Z1408⟩,⟨Z2235,Z5499,Z2235,Z2235⟩,⟨(R u113 Z2934 113),(R Z6100 u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4234,Z7219,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1555 29),Z5056,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2365 109),Z5623,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3179,(R Z6374 u108 108),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3534,Z6590,(R u1 Z102 1)⟩,⟨(R u20 Z1003 20),(R Z4534 u96 96),Z7588,(R u20 Z1003 20)⟩,⟨Z1838,Z5179,Z1838,Z1838⟩,⟨(R u49 Z2589 49),(R (R Z5767 u39 39) u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z386 72),Z3773,(R Z6772 u108 108),(R u72 Z386 72)⟩,⟨(R u93 Z1292 93),Z4679,Z7738,(R u93 Z1292 93)⟩,⟨(R u72 Z2071 72),Z5308,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R Z2810 u39 39),Z5990,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z546,Z4099,(R Z6958 u128 128),Z546⟩,⟨Z1442,Z4985,Z7846,Z1442⟩,⟨Z2260,(R Z5536 u96 96),Z2260,Z2260⟩,⟨(R u124 Z2984 124),Z6154,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z772 u80 80),Z4333,(R Z7319 u128 128),(R Z772 u80 80)⟩,⟨(R u24 Z1624 24),Z5090,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u16 Z2442 16),(R Z5656 u96 96),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨(R Z3260 u128 128),(R Z6422 u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3325,(R Z6505 u108 108),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4382,Z7512,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1737,Z5113,Z1737,Z1737⟩,⟨(R u49 Z2505 49),Z5700,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3641,(R Z6636 u108 108),(R u72 Z178 72)⟩,⟨(R u24 Z1108 24),(R (R Z4590 u39 39) u103 103),Z7618,(R u24 Z1108 24)⟩,⟨(R u109 Z1905 109),Z5229,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2665 124),Z5809,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z472,Z3849,(R Z6817 u128 128),Z472⟩,⟨Z1353,Z4909,(R Z7775 u128 128),Z1353⟩,⟨Z2158,(R Z5455 u96 96),Z2158,Z2158⟩,⟨Z2846,Z6030,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z572 16),Z4164,(R Z7030 u128 128),(R u16 Z572 16)⟩,⟨(R u93 Z1492 93),(R Z5011 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),(R (R Z5561 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3032 124),(R Z6230 u128 128),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3378,Z6536,(R u1 Z37 1)⟩,⟨(R Z932 u84 84),Z4442,Z7531,(R Z932 u84 84)⟩,⟨Z1799,(R Z5138 u96 96),Z1799,Z1799⟩,⟨Z2522,(R Z5724 u96 96),Z2522,Z2522⟩⟩,⟨⟨(R Z270 u8 8),Z3707,Z6666,(R Z270 u8 8)⟩,⟨(R u24 Z1154 24),(R (R Z4626 u39 39) u103 103),Z7699,(R u24 Z1154 24)⟩,⟨Z1949,(R Z5258 u96 96),Z1949,Z1949⟩,⟨Z2750,(R (R Z5837 u39 39) u103 103),Z2750,Z2750⟩⟩,⟨⟨Z500,Z3880,Z6848,Z500⟩,⟨Z1383,Z4928,(R Z7793 u128 128),Z1383⟩,⟨Z2189,Z5477,Z2189,Z2189⟩,⟨(R Z2887 u128 128),(R Z6074 u108 108),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z605,(R Z4211 u96 96),Z7148,Z605⟩,⟨(R u29 Z1508 29),(R (R Z5034 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),Z5594,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6274,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3458,(R Z6565 u128 128),(R u65 Z69 65)⟩,⟨(R u20 Z991 20),(R Z4516 u96 96),(R Z7556 u128 128),(R u20 Z991 20)⟩,⟨Z1826,Z5161,Z1826,Z1826⟩,⟨(R u113 Z2555 113),(R Z5743 u96 96),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z298,Z3733,(R Z6712 u128 128),Z298⟩,⟨(R u24 (R u20 Z1206 20) 24),Z4652,Z7724,(R u24 (R u20 Z1206 20) 24)⟩,⟨Z1976,(R (R Z5287 u39 39) u103 103),Z1976,Z1976⟩,⟨Z2777,Z5871,Z2777,Z2777⟩⟩,⟨⟨Z531,(R Z4078 u96 96),Z6870,Z531⟩,⟨Z1412,Z4962,(R (R Z7822 u108 108) u128 128),Z1412⟩,⟨(R Z2239 u108 108),Z5505,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2953,Z6118,Z2953,Z2953⟩⟩,⟨⟨(R u16 Z682 16),Z4240,(R Z7247 u128 128),(R u16 Z682 16)⟩,⟨(R u29 Z1566 29),(R Z5062 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2386 45),(R (R Z5630 u39 39) u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3205 u128 128),Z6390,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3570,(R Z6602 u108 108),(R u65 Z116 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),(R Z4540 u96 96),Z7593,(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1850,Z5186,Z1850,Z1850⟩,⟨(R u113 Z2603 113),Z5772,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3797,Z6795,(R (R u72 Z402 72) u88 88)⟩,⟨Z1307,Z4694,(R Z7747 u128 128),Z1307⟩,⟨(R u72 Z2075 72),Z5422,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2820,Z5998,Z2820,Z2820⟩⟩,⟨⟨Z551,Z4114,(R Z6985 u108 108),Z551⟩,⟨(R (R Z1460 u84 84) u96 96),Z4990,(R (R Z1460 u84 84) u96 96),(R (R Z1460 u84 84) u96 96)⟩,⟨(R Z2268 u60 60),(R Z5541 u96 96),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z2988 124),Z6184,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4339 u39 39) u103 103),(R Z7352 u128 128),(R u16 Z778 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5094 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u16 Z2454 16),(R Z5662 u96 96),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3267,Z6430,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3334,Z6512,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4392 u39 39) u103 103),Z7516,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,Z5121,Z1756,Z1756⟩,⟨(R u113 Z2509 113),(R (R (R Z5709 u39 39) u96 96) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3647,(R Z6644 u108 108),(R u1 Z195 1)⟩,⟨Z1128,Z4596,(R Z7626 u128 128),Z1128⟩,⟨Z1925,Z5234,Z1925,Z1925⟩,⟨(R Z2677 u84 84),(R (R Z5817 u39 39) u103 103),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z481,Z3856,Z6833,Z481⟩,⟨Z1357,(R (R Z4913 u39 39) u103 103),(R Z7779 u108 108),Z1357⟩,⟨Z2162,(R Z5459 u96 96),Z2162,Z2162⟩,⟨Z2851,Z6038,Z2851,Z2851⟩⟩,⟨⟨(R u16 Z576 16),Z4172,Z7087,(R u16 Z576 16)⟩,⟨(R u93 Z1496 93),Z5016,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),Z5566,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3037,Z6244,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3386,(R Z6542 u108 108),(R u1 Z41 1)⟩,⟨(R u20 Z941 20),Z4454,Z7536,(R u20 Z941 20)⟩,⟨(R Z1813 u103 103),(R Z5142 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2527 49),(R (R (R Z5728 u39 39) u96 96) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3713,Z6678,(R u72 Z277 72)⟩,⟨Z1187,(R (R Z4631 u39 39) u103 103),(R Z7704 u128 128),Z1187⟩,⟨Z1957,(R Z5262 u96 96),Z1957,Z1957⟩,⟨Z2762,Z5845,Z2762,Z2762⟩⟩,⟨⟨Z504,Z3884,Z6852,Z504⟩,⟨Z1394,Z4932,Z7803,Z1394⟩,⟨Z2199,(R (R Z5484 u39 39) u103 103),Z2199,Z2199⟩,⟨(R (R Z2891 u88 88) u128 128),Z6082,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4222 u39 39) u103 103),Z7159,(R Z615 u108 108)⟩,⟨(R u93 Z1532 93),Z5042,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2357 109),(R Z5602 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6284,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨Z88,Z3470,Z6572,Z88⟩,⟨(R u24 (R u20 Z995 20) 24),(R (R (R Z4523 u39 39) u96 96) u103 103),(R Z7560 u128 128),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1830,(R (R Z5167 u39 39) u103 103),Z1830,Z1830⟩,⟨Z2574,(R Z5749 u96 96),Z2574,Z2574⟩⟩,⟨⟨(R u72 Z328 72),Z3739,Z6751,(R u72 Z328 72)⟩,⟨(R u24 (R u20 Z1214 20) 24),Z4659,(R Z7729 u128 128),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2044,Z5293,Z2044,Z2044⟩,⟨Z2782,Z5962,Z2782,Z2782⟩⟩,⟨⟨Z536,Z4083,(R Z6877 u128 128),Z536⟩,⟨Z1416,(R (R Z4971 u39 39) u103 103),(R (R Z7829 u108 108) u128 128),Z1416⟩,⟨Z2244,(R Z5521 u96 96),Z2244,Z2244⟩,⟨(R Z2967 u60 60),Z6131,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z719 u80 80),Z4250,Z7251,(R Z719 u80 80)⟩,⟨(R u93 Z1590 93),Z5066,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),Z5636,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3209,Z6406,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3585,Z6610,(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),(R Z4550 u96 96),Z7601,(R u29 Z1044 29)⟩,⟨Z1857,(R Z5211 u96 96),Z1857,Z1857⟩,⟨(R u113 Z2613 113),Z5781,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z406,Z3813,(R Z6799 u108 108),Z406⟩,⟨Z1323,Z4706,(R Z7751 u108 108),Z1323⟩,⟨(R u109 Z2110 109),Z5427,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2834 u103 103),Z6006,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z559,Z4124,(R Z6991 u128 128),Z559⟩,⟨(R u29 Z1475 29),Z4996,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2301 45),Z5546,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2992,Z6200,Z2992,Z2992⟩⟩,⟨⟨(R u16 Z784 16),Z4350,(R Z7379 u108 108),(R u16 Z784 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5098,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z5672 u39 39) u103 103),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3274,Z6438,Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3286 u60 60),(R Z6448 u128 128),(R u1 Z4 1)⟩,⟨(R u16 Z796 16),Z4356,Z7490,(R u16 Z796 16)⟩,⟨Z1723,Z5105,Z1723,Z1723⟩,⟨(R u49 Z2490 49),(R (R Z5683 u39 39) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z139,Z3613,Z6624,Z139⟩,⟨(R u93 Z1077 93),Z4563,Z7608,(R u93 Z1077 93)⟩,⟨Z1867,Z5217,Z1867,Z1867⟩,⟨Z2626,(R (R Z5794 u39 39) u103 103),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z441 65),Z3821,Z6807,(R u65 Z441 65)⟩,⟨Z1333,Z4720,Z7759,Z1333⟩,⟨Z2133,Z5439,Z2133,Z2133⟩,⟨(R Z2839 u103 103),Z6016,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z564,(R Z4146 u96 96),Z7004,Z564⟩,⟨(R u93 Z1485 93),(R Z5003 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2312 45),Z5552,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3020 u60 60),(R Z6208 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3353,Z6526,(R u65 Z28 65)⟩,⟨Z900,Z4414,Z7523,Z900⟩,⟨Z1763,Z5129,Z1763,Z1763⟩,⟨(R u113 Z2514 113),(R Z5716 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3674,(R (R Z6652 u108 108) u128 128),(R u65 Z233 65)⟩,⟨(R Z1142 u88 88),Z4614,Z7691,(R Z1142 u88 88)⟩,⟨Z1937,Z5242,Z1937,Z1937⟩,⟨(R u113 Z2719 113),(R (R Z5826 u39 39) u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z491,Z3873,Z6840,Z491⟩,⟨Z1368,Z4919,Z7785,Z1368⟩,⟨Z2182,(R (R Z5465 u39 39) u103 103),Z2182,Z2182⟩,⟨(R u24 Z2858 24),Z6060,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨(R u16 Z582 16),Z4195,Z7122,(R u16 Z582 16)⟩,⟨(R u29 Z1501 29),Z5023,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,Z5577,Z2329,Z2329⟩,⟨Z3051,Z6258,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3422,Z6552,(R u65 Z62 65)⟩,⟨Z981,(R (R Z4484 u39 39) u103 103),Z7543,Z981⟩,⟨Z1819,(R (R Z5149 u39 39) u103 103),Z1819,Z1819⟩,⟨(R u49 Z2532 49),(R Z5734 u96 96),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3722,Z6690,(R u72 Z286 72)⟩,⟨(R Z1196 u88 88),(R (R Z4641 u39 39) u103 103),(R Z7712 u108 108),(R Z1196 u88 88)⟩,⟨Z1967,(R (R Z5269 u39 39) u103 103),Z1967,Z1967⟩,⟨Z2770,Z5856,Z2770,Z2770⟩⟩,⟨⟨Z509,Z4050,(R Z6862 u128 128),Z509⟩,⟨Z1403,(R Z4955 u96 96),(R Z7811 u128 128),Z1403⟩,⟨Z2229,Z5492,Z2229,Z2229⟩,⟨(R u113 Z2927 113),Z6094,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4230,Z7207,(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1552 u96 96),Z5049,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2362 109),Z5612,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6366,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3496,Z6582,(R u1 Z99 1)⟩,⟨(R u24 (R u20 Z1000 20) 24),(R Z4530 u96 96),Z7582,(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1835,Z5173,Z1835,Z1835⟩,⟨(R u49 Z2579 49),(R (R Z5763 u39 39) u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3763,(R Z6757 u108 108),(R Z352 u103 103)⟩,⟨(R u93 Z1281 93),Z4672,Z7735,(R u93 Z1281 93)⟩,⟨(R Z2056 u8 8),Z5303,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2787,Z5980,Z2787,Z2787⟩⟩,⟨⟨Z543,(R (R Z4092 u39 39) u103 103),Z6950,Z543⟩,⟨(R u20 Z1427 20),Z4982,(R Z7839 u128 128),(R u20 Z1427 20)⟩,⟨Z2253,(R Z5533 u96 96),Z2253,Z2253⟩,⟨Z2978,Z6148,Z2978,Z2978⟩⟩,⟨⟨(R u16 Z729 16),(R Z4325 u96 96),(R Z7272 u108 108),(R u16 Z729 16)⟩,⟨(R u93 Z1595 93),Z5072,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2424 109),(R Z5653 u96 96),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3237,Z6416,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3320,Z6500,(R u1 Z9 1)⟩,⟨(R u16 (R Z803 u8 8) 16),(R Z4378 u96 96),Z7495,(R u16 (R Z803 u8 8) 16)⟩,⟨Z1734,Z5109,Z1734,Z1734⟩,⟨(R u49 Z2496 49),Z5694,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u72 Z172 72),Z3635,(R Z6630 u108 108),(R u72 Z172 72)⟩,⟨Z1091,Z4570,(R Z7614 u108 108),Z1091⟩,⟨Z1871,(R Z5224 u96 96),Z1871,Z1871⟩,⟨(R u124 Z2659 124),Z5803,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z459,Z3843,Z6812,Z459⟩,⟨Z1347,Z4904,(R Z7767 u128 128),Z1347⟩,⟨Z2152,Z5448,Z2152,Z2152⟩,⟨Z2843,Z6024,Z2843,Z2843⟩⟩,⟨⟨Z569,(R (R Z4158 u39 39) u103 103),(R Z7026 u128 128),Z569⟩,⟨(R u93 Z1489 93),(R Z5007 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z5557,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3029 124),Z6216,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3373,Z6533,(R u65 Z34 65)⟩,⟨Z928,Z4431,Z7527,Z928⟩,⟨(R Z1788 u39 39),Z5134,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2519 113),(R Z5720 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z267,Z3689,Z6660,Z267⟩,⟨Z1146,(R (R Z4622 u39 39) u103 103),(R Z7696 u128 128),Z1146⟩,⟨Z1946,Z5253,Z1946,Z1946⟩,⟨Z2742,(R (R Z5831 u39 39) u103 103),Z2742,Z2742⟩⟩,⟨⟨Z497,Z3877,Z6844,Z497⟩,⟨Z1380,Z4924,Z7789,Z1380⟩,⟨(R Z2186 u108 108),Z5474,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2869,Z6068,Z2869,Z2869⟩⟩,⟨⟨Z593,Z4206,Z7131,Z593⟩,⟨(R u29 Z1505 29),(R (R Z5030 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),Z5583,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3093 124),(R Z6268 u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,Z6560,(R u65 Z66 65)⟩,⟨(R Z986 u84 84),Z4506,(R Z7547 u108 108),(R Z986 u84 84)⟩,⟨Z1823,(R (R Z5157 u39 39) u103 103),Z1823,Z1823⟩,⟨(R u113 Z2552 113),(R Z5739 u96 96),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z290,Z3729,Z6704,Z290⟩,⟨(R u24 (R u20 Z1202 20) 24),(R (R Z4646 u39 39) u103 103),(R (R Z7717 u108 108) u128 128),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z1973,Z5283,Z1973,Z1973⟩,⟨Z2774,Z5864,Z2774,Z2774⟩⟩,⟨⟨Z519,Z4056,(R Z6866 u108 108),Z519⟩,⟨Z1409,Z4959,(R Z7819 u108 108),Z1409⟩,⟨(R Z2236 u108 108),Z5501,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2942,Z6106,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4235,(R Z7220 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),Z5058,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2382,(R (R Z5626 u39 39) u103 103),Z2382,Z2382⟩,⟨Z3181,Z6378,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3563,Z6592,(R u1 Z103 1)⟩,⟨(R u20 Z1004 20),(R Z4535 u96 96),(R Z7590 u108 108),(R u20 Z1004 20)⟩,⟨Z1845,Z5182,Z1845,Z1845⟩,⟨(R u49 Z2590 49),Z5768,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u72 Z392 72),Z3793,Z6774,(R u72 Z392 72)⟩,⟨(R u93 Z1293 93),Z4680,(R Z7740 u128 128),(R u93 Z1293 93)⟩,⟨(R u72 Z2072 72),Z5309,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2815,Z5992,Z2815,Z2815⟩⟩,⟨⟨Z547,Z4102,(R Z6964 u108 108),Z547⟩,⟨(R u124 Z1443 124),Z4986,(R Z7847 u128 128),(R u124 Z1443 124)⟩,⟨(R Z2263 u60 60),(R Z5537 u96 96),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z2985 124),Z6156,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z773 u80 80),Z4334,Z7328,(R Z773 u80 80)⟩,⟨(R u16 Z1625 16),(R Z5091 u96 96),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u16 Z2448 16),(R Z5657 u96 96),(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨(R Z3261 u128 128),(R Z6424 u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3326,(R Z6506 u108 108),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4386,Z7513,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1749,Z5114,Z1749,Z1749⟩,⟨(R u113 Z2506 113),Z5701,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3642,(R Z6637 u108 108),(R u72 Z180 72)⟩,⟨(R u24 Z1111 24),(R (R Z4591 u39 39) u103 103),(R Z7622 u128 128),(R u24 Z1111 24)⟩,⟨(R u109 Z1906 109),Z5230,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2666,Z5810,Z2666,Z2666⟩⟩,⟨⟨Z475,Z3850,Z6829,Z475⟩,⟨Z1354,(R Z4910 u96 96),(R Z7776 u108 108),Z1354⟩,⟨Z2159,(R (R (R Z5456 u39 39) u96 96) u103 103),Z2159,Z2159⟩,⟨(R u24 Z2847 24),Z6032,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z573,Z4166,Z7055,Z573⟩,⟨(R u93 Z1493 93),Z5012,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),(R (R Z5562 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3033 124),(R Z6232 u128 128),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,Z6538,(R u1 Z38 1)⟩,⟨(R Z933 u84 84),Z4447,(R Z7532 u108 108),(R Z933 u84 84)⟩,⟨Z1800,(R Z5139 u96 96),Z1800,Z1800⟩,⟨(R u49 Z2523 49),(R (R (R Z5725 u39 39) u96 96) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z273 u8 8),Z3708,Z6668,(R Z273 u8 8)⟩,⟨(R u24 Z1155 24),(R (R Z4627 u39 39) u103 103),Z7700,(R u24 Z1155 24)⟩,⟨Z1950,(R Z5259 u96 96),Z1950,Z1950⟩,⟨Z2754,Z5838,Z2754,Z2754⟩⟩,⟨⟨Z501,Z3881,(R Z6849 u108 108),Z501⟩,⟨Z1386,(R (R Z4929 u39 39) u103 103),(R Z7795 u128 128),Z1386⟩,⟨Z2196,(R (R Z5481 u39 39) u103 103),Z2196,Z2196⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z6076 u108 108),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4212 u96 96),(R Z7152 u108 108),(R Z612 u80 80)⟩,⟨(R u29 Z1509 29),(R (R Z5035 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),(R Z5599 u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6278,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3460,(R Z6566 u128 128),(R u65 Z70 65)⟩,⟨(R u20 Z992 20),(R Z4519 u96 96),Z7557,(R u20 Z992 20)⟩,⟨Z1827,Z5163,Z1827,Z1827⟩,⟨(R u113 Z2556 113),(R Z5745 u96 96),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z3735,(R Z6730 u128 128),Z300⟩,⟨(R u24 (R u20 Z1208 20) 24),Z4655,Z7725,(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2030,(R (R Z5288 u39 39) u103 103),Z2030,Z2030⟩,⟨Z2778,Z5954,Z2778,Z2778⟩⟩,⟨⟨Z532,(R Z4079 u96 96),(R Z6873 u128 128),Z532⟩,⟨Z1413,Z4965,(R Z7823 u108 108),Z1413⟩,⟨(R Z2240 u108 108),Z5508,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2963,Z6120,Z2963,Z2963⟩⟩,⟨⟨Z696,Z4246,Z7248,Z696⟩,⟨(R u29 Z1567 29),Z5063,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2394 45),(R (R Z5631 u39 39) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3206 u128 128),Z6394,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R Z6604 u108 108),(R u65 Z117 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R Z4546 u96 96),(R Z7596 u128 128),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1851,Z5188,Z1851,Z1851⟩,⟨(R u113 Z2604 113),Z5774,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3799,Z6796,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1315,Z4696,(R Z7748 u108 108),Z1315⟩,⟨(R u72 Z2076 72),(R (R Z5423 u39 39) u103 103),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2822,Z6000,Z2822,Z2822⟩⟩,⟨⟨Z555,Z4118,Z6986,Z555⟩,⟨(R u29 Z1469 29),(R Z4991 u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2297 45),Z5542,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2989,Z6192,Z2989,Z2989⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4340 u39 39) u103 103),Z7357,(R u16 Z780 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5095,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u16 Z2455 16),(R (R Z5664 u39 39) u103 103),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3268,Z6432,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,Z6514,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4396,Z7517,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1759,Z5122,Z1759,Z1759⟩,⟨(R u113 Z2510 113),(R Z5710 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,(R Z6648 u108 108),(R u65 Z221 65)⟩,⟨Z1131,Z4599,(R Z7631 u128 128),Z1131⟩,⟨Z1927,(R Z5236 u96 96),Z1927,Z1927⟩,⟨(R u49 Z2682 49),(R (R Z5818 u39 39) u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z483,Z3857,Z6834,Z483⟩,⟨Z1358,Z4914,(R (R Z7781 u108 108) u128 128),Z1358⟩,⟨Z2170,(R Z5460 u96 96),Z2170,Z2170⟩,⟨Z2852,Z6046,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z577 16),Z4174,(R Z7094 u128 128),(R u16 Z577 16)⟩,⟨(R u93 Z1497 93),Z5017,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),Z5567,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3038,Z6250,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3388,(R Z6544 u108 108),(R u1 Z42 1)⟩,⟨Z954,Z4455,(R Z7538 u128 128),Z954⟩,⟨(R Z1814 u103 103),(R Z5143 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2528 49),(R (R (R Z5730 u39 39) u96 96) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z281,Z3715,Z6680,Z281⟩,⟨Z1190,(R (R Z4632 u39 39) u103 103),(R Z7705 u108 108),Z1190⟩,⟨Z1960,(R Z5263 u96 96),Z1960,Z1960⟩,⟨Z2763,Z5846,Z2763,Z2763⟩⟩,⟨⟨Z505,Z3885,Z6853,Z505⟩,⟨Z1395,Z4933,Z7804,Z1395⟩,⟨Z2209,(R (R Z5486 u39 39) u103 103),Z2209,Z2209⟩,⟨(R (R Z2892 u88 88) u128 128),Z6086,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4223 u39 39) u103 103),(R Z7162 u128 128),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1533 93),Z5043,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),(R Z5603 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6292 u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3472,(R Z6574 u108 108),(R u1 Z89 1)⟩,⟨(R u24 (R u20 Z996 20) 24),(R (R (R Z4524 u39 39) u96 96) u103 103),(R Z7563 u128 128),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1831,(R (R Z5168 u39 39) u103 103),Z1831,Z1831⟩,⟨Z2575,(R Z5752 u96 96),Z2575,Z2575⟩⟩,⟨⟨(R u72 Z329 72),Z3756,Z6753,(R u72 Z329 72)⟩,⟨(R u24 Z1216 24),Z4660,(R Z7731 u128 128),(R u24 Z1216 24)⟩,⟨Z2047,Z5294,Z2047,Z2047⟩,⟨Z2783,Z5964,Z2783,Z2783⟩⟩,⟨⟨Z537,Z4087,(R Z6880 u128 128),Z537⟩,⟨(R u20 Z1418 20),Z4974,(R (R Z7831 u108 108) u128 128),(R u20 Z1418 20)⟩,⟨Z2246,(R (R Z5524 u39 39) u103 103),Z2246,Z2246⟩,⟨(R Z2970 u60 60),Z6132,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4251,Z7257,(R Z720 u80 80)⟩,⟨(R u93 Z1591 93),Z5067,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2411 109),Z5639,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3211,Z6408,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,Z6612,(R u65 Z127 65)⟩,⟨(R u29 Z1050 29),(R Z4551 u96 96),Z7602,(R u29 Z1050 29)⟩,⟨Z1860,Z5213,Z1860,Z1860⟩,⟨(R u113 Z2614 113),Z5784,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3814,Z6800,(R u1 Z408 1)⟩,⟨Z1327,Z4707,(R (R Z7753 u108 108) u128 128),Z1327⟩,⟨(R u109 Z2115 109),(R Z5432 u96 96),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2835,Z6008,Z2835,Z2835⟩⟩,⟨⟨Z560,Z4130,Z6992,Z560⟩,⟨(R u29 Z1477 29),Z4997,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2302 45),Z5547,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2997,Z6202,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z787 16),Z4351,Z7383,(R u16 Z787 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5100,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z5674,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3278,Z6440,Z3278,Z3278⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,Z6494,(R u1 Z5 1)⟩,⟨(R u16 (R Z798 u8 8) 16),Z4364,Z7491,(R u16 (R Z798 u8 8) 16)⟩,⟨Z1729,Z5106,Z1729,Z1729⟩,⟨(R u49 Z2491 49),(R (R Z5686 u39 39) u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z141,Z3620,(R Z6625 u128 128),Z141⟩,⟨(R u93 Z1082 93),Z4564,(R Z7611 u128 128),(R u93 Z1082 93)⟩,⟨(R Z1868 u108 108),Z5218,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2628,Z5797,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z446 65),Z3823,Z6808,(R u65 Z446 65)⟩,⟨Z1335,Z4730,Z7761,Z1335⟩,⟨Z2136,Z5441,Z2136,Z2136⟩,⟨Z2840,Z6018,Z2840,Z2840⟩⟩,⟨⟨Z565,(R Z4147 u96 96),(R Z7008 u128 128),Z565⟩,⟨(R u93 Z1486 93),(R (R (R Z5004 u39 39) u96 96) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z5553,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3023 u60 60),Z6210,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3355,Z6528,(R u65 Z30 65)⟩,⟨Z908,Z4418,(R Z7524 u108 108),Z908⟩,⟨Z1765,(R (R Z5130 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2515 113),(R (R (R Z5717 u39 39) u96 96) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z244,Z3675,Z6654,Z244⟩,⟨(R Z1143 u88 88),Z4615,Z7692,(R Z1143 u88 88)⟩,⟨Z1940,Z5243,Z1940,Z1940⟩,⟨(R u113 Z2720 113),(R (R Z5827 u39 39) u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z492,Z3874,(R Z6841 u108 108),Z492⟩,⟨Z1369,Z4920,(R Z7786 u128 128),Z1369⟩,⟨(R Z2183 u108 108),Z5467,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u24 Z2859 24),Z6062,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u16 Z583 16),Z4196,(R Z7127 u128 128),(R u16 Z583 16)⟩,⟨(R u29 Z1502 29),Z5027,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),Z5579,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3080 124),Z6260,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3427,Z6554,(R u65 Z63 65)⟩,⟨(R Z983 u84 84),Z4487,Z7544,(R Z983 u84 84)⟩,⟨Z1820,Z5151,Z1820,Z1820⟩,⟨(R u113 Z2549 113),(R Z5736 u96 96),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3725,Z6692,(R u72 Z287 72)⟩,⟨(R Z1197 u88 88),(R (R Z4642 u39 39) u103 103),(R Z7713 u108 108),(R Z1197 u88 88)⟩,⟨Z1969,(R (R Z5277 u39 39) u103 103),Z1969,Z1969⟩,⟨Z2771,Z5858,Z2771,Z2771⟩⟩,⟨⟨Z510,Z4052,(R Z6863 u108 108),Z510⟩,⟨Z1406,Z4956,(R Z7814 u128 128),Z1406⟩,⟨Z2232,Z5494,Z2232,Z2232⟩,⟨(R u113 Z2928 113),Z6096,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4231,(R Z7208 u108 108),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1553,Z5050,Z1553,Z1553⟩,⟨(R u109 Z2363 109),Z5613,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3158,Z6368,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,Z6584,(R u1 Z100 1)⟩,⟨(R u24 (R u20 Z1001 20) 24),(R Z4531 u96 96),Z7585,(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1836,Z5177,Z1836,Z1836⟩,⟨(R u49 Z2587 49),(R (R Z5764 u39 39) u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3765,Z6758,(R u72 Z380 72)⟩,⟨(R u93 Z1286 93),Z4674,Z7736,(R u93 Z1286 93)⟩,⟨Z2068,Z5305,Z2068,Z2068⟩,⟨Z2789,Z5986,Z2789,Z2789⟩⟩,⟨⟨Z544,Z4095,Z6951,Z544⟩,⟨(R u20 Z1430 20),(R (R Z4983 u39 39) u103 103),Z7844,(R u20 Z1430 20)⟩,⟨Z2255,(R (R (R Z5534 u39 39) u96 96) u103 103),Z2255,Z2255⟩,⟨Z2979,Z6150,Z2979,Z2979⟩⟩,⟨⟨Z750,(R Z4326 u96 96),Z7285,Z750⟩,⟨(R Z1604 u96 96),Z5088,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2433 u103 103),(R Z5654 u96 96),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R Z3258 u128 128),Z6418,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3323,Z6502,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4379 u96 96),Z7496,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z5110,Z1735,Z1735⟩,⟨(R u49 Z2498 49),Z5697,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u72 Z174 72),Z3637,(R Z6632 u108 108),(R u72 Z174 72)⟩,⟨Z1095,Z4572,(R Z7615 u108 108),Z1095⟩,⟨(R u45 Z1879 45),(R (R Z5227 u39 39) u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2660,Z5806,Z2660,Z2660⟩⟩,⟨⟨Z462,Z3847,Z6813,Z462⟩,⟨Z1348,Z4906,(R Z7769 u108 108),Z1348⟩,⟨Z2156,Z5449,Z2156,Z2156⟩,⟨(R u24 Z2844 24),(R Z6026 u128 128),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4159 u39 39) u103 103),Z7027,(R u16 Z570 16)⟩,⟨(R u93 Z1490 93),(R Z5008 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),(R (R Z5559 u39 39) u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3030 124),Z6224,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨Z35,Z3375,Z6534,Z35⟩,⟨(R Z930 u84 84),Z4434,Z7528,(R Z930 u84 84)⟩,⟨Z1789,Z5136,Z1789,Z1789⟩,⟨(R u113 Z2520 113),(R Z5721 u96 96),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3690,Z6662,(R Z268 u8 8)⟩,⟨(R Z1147 u88 88),(R (R Z4623 u39 39) u103 103),Z7697,(R Z1147 u88 88)⟩,⟨Z1947,Z5254,Z1947,Z1947⟩,⟨Z2748,(R (R Z5833 u39 39) u103 103),Z2748,Z2748⟩⟩,⟨⟨Z498,Z3878,Z6845,Z498⟩,⟨Z1381,(R Z4926 u96 96),(R Z7790 u128 128),Z1381⟩,⟨Z2187,Z5475,Z2187,Z2187⟩,⟨Z2872,Z6070,Z2872,Z2872⟩⟩,⟨⟨Z594,Z4207,(R Z7138 u108 108),Z594⟩,⟨(R u29 Z1506 29),(R (R Z5031 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),Z5586,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6270,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,Z6562,(R u65 Z67 65)⟩,⟨Z988,Z4507,(R Z7549 u108 108),Z988⟩,⟨Z1824,Z5158,Z1824,Z1824⟩,⟨(R u113 Z2553 113),(R Z5741 u96 96),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z291,Z3730,(R Z6705 u128 128),Z291⟩,⟨(R u24 Z1203 24),(R (R Z4647 u39 39) u103 103),(R Z7722 u128 128),(R u24 Z1203 24)⟩,⟨Z1974,(R (R Z5285 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2775,Z5865,Z2775,Z2775⟩⟩,⟨⟨Z522,Z4062,(R (R Z6868 u108 108) u128 128),Z522⟩,⟨Z1410,Z4960,(R Z7820 u108 108),Z1410⟩,⟨(R Z2237 u108 108),Z5502,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2946,Z6108,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4236,(R Z7241 u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z5059,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),(R (R Z5627 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3182,Z6382,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,Z6596,(R u1 Z104 1)⟩,⟨(R u20 Z1005 20),(R Z4536 u96 96),Z7591,(R u20 Z1005 20)⟩,⟨Z1847,Z5183,Z1847,Z1847⟩,⟨(R u49 Z2591 49),Z5769,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3794,Z6777,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u93 Z1299 93),Z4686,(R Z7741 u108 108),(R u93 Z1299 93)⟩,⟨Z2073,Z5312,Z2073,Z2073⟩,⟨Z2817,Z5994,Z2817,Z2817⟩⟩,⟨⟨Z548,Z4104,Z6982,Z548⟩,⟨(R u124 Z1449 124),Z4987,(R Z7850 u128 128),(R u124 Z1449 124)⟩,⟨(R Z2266 u60 60),(R Z5538 u96 96),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z2986 124),Z6164,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4336,Z7347,(R Z774 u80 80)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5092,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨Z2452,(R Z5658 u96 96),Z2452,Z2452⟩,⟨Z3263,Z6426,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R Z6508 u108 108),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4390 u39 39) u103 103),Z7514,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1751,(R Z5116 u96 96),Z1751,Z1751⟩,⟨(R u113 Z2507 113),Z5704,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z185 72),Z3644,(R Z6640 u108 108),(R u72 Z185 72)⟩,⟨Z1120,(R (R Z4592 u39 39) u103 103),Z7624,Z1120⟩,⟨(R Z1920 u103 103),Z5231,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 Z2668 124),Z5812,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z478,Z3854,Z6830,Z478⟩,⟨Z1355,Z4911,(R Z7777 u108 108),Z1355⟩,⟨Z2160,(R Z5457 u96 96),Z2160,Z2160⟩,⟨(R u24 Z2849 24),Z6034,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨Z574,Z4167,Z7064,Z574⟩,⟨(R u93 Z1494 93),(R (R Z5013 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),(R (R Z5564 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3034 124),Z6238,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3384,Z6540,(R u1 Z39 1)⟩,⟨Z934,Z4450,Z7533,Z934⟩,⟨Z1811,(R (R (R Z5140 u39 39) u96 96) u103 103),Z1811,Z1811⟩,⟨(R u49 Z2524 49),(R (R (R Z5726 u39 39) u96 96) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z275 72),Z3710,(R Z6672 u128 128),(R u72 Z275 72)⟩,⟨(R u24 Z1158 24),(R (R Z4628 u39 39) u103 103),Z7701,(R u24 Z1158 24)⟩,⟨Z1954,(R (R (R Z5260 u39 39) u96 96) u103 103),Z1954,Z1954⟩,⟨Z2756,Z5839,Z2756,Z2756⟩⟩,⟨⟨Z502,Z3882,Z6850,Z502⟩,⟨Z1388,Z4930,(R Z7797 u108 108),Z1388⟩,⟨Z2197,(R (R Z5482 u39 39) u103 103),Z2197,Z2197⟩,⟨(R Z2889 u88 88),Z6078,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4219,(R Z7154 u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1510 29),Z5036,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2339 45),(R (R (R Z5600 u39 39) u96 96) u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6280,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3463,(R Z6568 u128 128),(R u65 Z71 65)⟩,⟨(R u20 Z993 20),(R Z4520 u96 96),Z7558,(R u20 Z993 20)⟩,⟨Z1828,(R (R Z5165 u39 39) u103 103),Z1828,Z1828⟩,⟨(R u113 Z2557 113),(R Z5746 u96 96),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3737,Z6748,(R Z321 u8 8)⟩,⟨(R u24 Z1210 24),Z4656,(R Z7726 u128 128),(R u24 Z1210 24)⟩,⟨Z2041,(R (R Z5290 u39 39) u103 103),Z2041,Z2041⟩,⟨Z2780,Z5956,Z2780,Z2780⟩⟩,⟨⟨Z533,(R Z4080 u96 96),Z6875,Z533⟩,⟨Z1414,(R Z4968 u96 96),(R Z7825 u108 108),Z1414⟩,⟨Z2241,(R (R Z5513 u39 39) u103 103),Z2241,Z2241⟩,⟨Z2964,Z6126,Z2964,Z2964⟩⟩,⟨⟨Z714,Z4247,Z7249,Z714⟩,⟨(R u29 Z1568 29),Z5064,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2395 45),Z5632,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3207 u128 128),(R Z6398 u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,Z6606,(R u65 Z118 65)⟩,⟨(R u20 Z1009 20),(R Z4547 u96 96),(R Z7598 u108 108),(R u20 Z1009 20)⟩,⟨Z1854,Z5192,Z1854,Z1854⟩,⟨(R u113 Z2605 113),Z5775,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3810,Z6797,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1321,Z4702,(R Z7749 u108 108),Z1321⟩,⟨(R Z2077 u103 103),Z5424,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2828,(R Z6002 u108 108),Z2828,Z2828⟩⟩,⟨⟨Z556,Z4119,Z6987,Z556⟩,⟨(R u29 Z1471 29),Z4993,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2298 45),(R (R Z5543 u39 39) u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2990,Z6194,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z781 16),Z4343,Z7364,(R u16 Z781 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5096,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2456,Z5667,Z2456,Z2456⟩,⟨Z3272,Z6434,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,Z6516,(R u65 Z25 65)⟩,⟨Z883,Z4402,Z7519,Z883⟩,⟨Z1760,Z5123,Z1760,Z1760⟩,⟨(R u113 Z2511 113),(R Z5711 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3651,(R (R Z6649 u108 108) u128 128),(R u65 Z226 65)⟩,⟨Z1138,Z4603,Z7688,Z1138⟩,⟨Z1928,Z5238,Z1928,Z1928⟩,⟨(R u113 Z2708 113),(R (R Z5819 u39 39) u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z486,Z3861,Z6836,Z486⟩,⟨Z1359,Z4915,Z7782,Z1359⟩,⟨Z2171,(R Z5462 u96 96),Z2171,Z2171⟩,⟨(R u24 Z2853 24),Z6050,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u16 Z578 16),Z4176,Z7099,(R u16 Z578 16)⟩,⟨(R u93 Z1498 93),Z5019,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),Z5568,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3042,Z6252,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3403,Z6546,(R u1 Z44 1)⟩,⟨Z962,Z4467,(R Z7539 u108 108),Z962⟩,⟨Z1815,(R Z5144 u96 96),Z1815,Z1815⟩,⟨(R u49 Z2529 49),(R (R (R Z5731 u39 39) u96 96) u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z282,Z3716,Z6682,Z282⟩,⟨Z1192,(R (R Z4634 u39 39) u103 103),Z7707,Z1192⟩,⟨Z1962,(R Z5264 u96 96),Z1962,Z1962⟩,⟨Z2764,Z5848,Z2764,Z2764⟩⟩,⟨⟨Z506,Z3886,(R Z6855 u128 128),Z506⟩,⟨Z1396,Z4935,(R Z7807 u128 128),Z1396⟩,⟨Z2210,(R (R Z5487 u39 39) u103 103),Z2210,Z2210⟩,⟨Z2893,Z6088,Z2893,Z2893⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4224 u39 39) u103 103),Z7165,(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1534 93),Z5045,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2359 109),(R Z5604 u96 96),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6350,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3475,(R Z6576 u108 108),(R u1 Z90 1)⟩,⟨(R u20 Z997 20),(R Z4526 u96 96),(R Z7565 u128 128),(R u20 Z997 20)⟩,⟨Z1832,(R (R Z5170 u39 39) u103 103),Z1832,Z1832⟩,⟨(R u49 Z2576 49),(R (R Z5753 u39 39) u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z331 72),Z3758,Z6754,(R u72 Z331 72)⟩,⟨(R u24 (R u20 Z1219 20) 24),Z4667,(R Z7732 u128 128),(R u24 (R u20 Z1219 20) 24)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5296,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2784,Z5966,Z2784,Z2784⟩⟩,⟨⟨Z539,Z4088,(R Z6882 u128 128),Z539⟩,⟨(R u20 Z1421 20),Z4979,Z7833,(R u20 Z1421 20)⟩,⟨Z2247,Z5526,Z2247,Z2247⟩,⟨(R u124 Z2973 124),Z6136,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4314,(R Z7258 u108 108),(R Z721 u80 80)⟩,⟨(R u93 Z1592 93),Z5068,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2412 109),Z5643,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3216,Z6410,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3591,Z6616,(R u65 Z128 65)⟩,⟨(R u29 Z1057 29),Z4556,(R Z7604 u128 128),(R u29 Z1057 29)⟩,⟨Z1863,(R (R Z5214 u39 39) u103 103),Z1863,Z1863⟩,⟨(R u113 Z2615 113),Z5785,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z429,Z3816,Z6801,Z429⟩,⟨Z1328,Z4714,Z7754,Z1328⟩,⟨(R u109 Z2116 109),Z5434,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2836 u103 103),Z6010,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z561,Z4132,(R Z6994 u108 108),Z561⟩,⟨(R u29 Z1478 29),Z4998,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2303 45),Z5549,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2999,Z6203,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z789 16),Z4352,Z7384,(R u16 Z789 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5101,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2485 u80 80) u128 128),Z5675,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3279,Z6442,Z3279,Z3279⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3318,Z6496,(R u1 Z6 1)⟩,⟨(R u16 (R Z799 u8 8) 16),Z4367,Z7493,(R u16 (R Z799 u8 8) 16)⟩,⟨Z1730,(R (R Z5107 u39 39) u103 103),Z1730,Z1730⟩,⟨(R u49 Z2492 49),Z5689,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u20 Z161 20),Z3632,(R Z6626 u128 128),(R u20 Z161 20)⟩,⟨(R u93 Z1083 93),Z4566,(R Z7612 u108 108),(R u93 Z1083 93)⟩,⟨(R Z1869 u108 108),Z5220,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u20 Z2647 20),Z5798,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u65 Z447 65),Z3824,Z6809,(R u65 Z447 65)⟩,⟨Z1343,Z4731,(R Z7762 u128 128),Z1343⟩,⟨Z2150,(R Z5443 u96 96),Z2150,Z2150⟩,⟨Z2841,Z6020,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z566 16),(R Z4148 u96 96),(R Z7016 u108 108),(R u16 Z566 16)⟩,⟨(R u93 Z1487 93),(R Z5005 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z5554,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3026 124),Z6212,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3359,(R Z6530 u128 128),(R u65 Z31 65)⟩,⟨Z926,(R Z4426 u96 96),Z7525,Z926⟩,⟨(R Z1786 u39 39),Z5132,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2516 113),(R Z5718 u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3677,Z6656,Z247⟩,⟨(R Z1144 u88 88),Z4619,Z7693,(R Z1144 u88 88)⟩,⟨Z1943,Z5245,Z1943,Z1943⟩,⟨Z2731,(R (R Z5828 u39 39) u103 103),Z2731,Z2731⟩⟩,⟨⟨Z495,Z3875,Z6842,Z495⟩,⟨Z1370,Z4922,Z7787,Z1370⟩,⟨(R Z2184 u108 108),Z5469,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u24 Z2860 24),Z6064,(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩,⟨⟨(R u16 Z584 16),Z4198,Z7128,(R u16 Z584 16)⟩,⟨(R u29 Z1503 29),Z5028,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2331 45),Z5580,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3082 124),Z6264,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3430,Z6556,(R u65 Z64 65)⟩,⟨(R Z984 u84 84),Z4495,(R Z7545 u128 128),(R Z984 u84 84)⟩,⟨Z1821,Z5152,Z1821,Z1821⟩,⟨(R u113 Z2550 113),(R Z5737 u96 96),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z288 72),Z3726,Z6696,(R u72 Z288 72)⟩,⟨(R Z1198 u88 88),(R (R Z4643 u39 39) u103 103),(R Z7714 u108 108),(R Z1198 u88 88)⟩,⟨Z1971,Z5280,Z1971,Z1971⟩,⟨Z2772,Z5859,Z2772,Z2772⟩⟩,⟨⟨Z511,Z4054,(R Z6864 u108 108),Z511⟩,⟨Z1407,Z4957,(R Z7816 u128 128),Z1407⟩,⟨Z2233,Z5498,Z2233,Z2233⟩,⟨(R u113 Z2933 113),(R Z6098 u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4232,(R Z7214 u128 128),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1554 29),Z5053,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2364 109),Z5621,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3169,Z6370,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3531,Z6588,(R u1 Z101 1)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R Z4532 u96 96),(R Z7587 u128 128),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1837,Z5178,Z1837,Z1837⟩,⟨(R u49 Z2588 49),(R (R Z5766 u39 39) u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z383 72),Z3767,Z6761,(R u72 Z383 72)⟩,⟨(R u93 Z1287 93),Z4676,Z7737,(R u93 Z1287 93)⟩,⟨(R u72 Z2069 72),Z5306,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2796,Z5988,Z2796,Z2796⟩⟩,⟨⟨Z545,Z4098,(R Z6952 u108 108),Z545⟩,⟨(R Z1436 u60 60),Z4984,(R Z7845 u128 128),(R Z1436 u60 60)⟩,⟨Z2257,(R Z5535 u96 96),Z2257,Z2257⟩,⟨(R u124 Z2983 124),Z6152,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4327 u96 96),Z7312,(R Z771 u80 80)⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5089,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨Z2435,(R (R (R Z5655 u39 39) u96 96) u103 103),Z2435,Z2435⟩,⟨(R Z3259 u128 128),Z6420,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3324,Z6504,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4380 u96 96),(R Z7500 u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,Z5111,Z1736,Z1736⟩,⟨(R u49 Z2499 49),Z5698,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z176,Z3639,(R Z6634 u108 108),Z176⟩,⟨(R u24 Z1107 24),Z4573,(R (R Z7617 u108 108) u128 128),(R u24 Z1107 24)⟩,⟨(R u45 Z1880 45),Z5228,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u124 Z2662 124),Z5807,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z471,Z3848,Z6815,Z471⟩,⟨Z1349,Z4908,Z7770,Z1349⟩,⟨Z2157,(R Z5454 u96 96),Z2157,Z2157⟩,⟨Z2845,(R Z6028 u128 128),Z2845,Z2845⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4160 u39 39) u103 103),Z7029,(R u16 Z571 16)⟩,⟨(R u93 Z1491 93),(R Z5010 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),(R (R Z5560 u39 39) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3031 124),Z6228,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3376,Z6535,(R u1 Z36 1)⟩,⟨(R Z931 u84 84),Z4435,(R Z7530 u128 128),(R Z931 u84 84)⟩,⟨(R Z1791 u39 39),Z5137,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2521 113),(R Z5723 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3691,Z6664,(R Z269 u8 8)⟩,⟨Z1148,(R (R Z4624 u39 39) u103 103),(R Z7698 u108 108),Z1148⟩,⟨Z1948,Z5256,Z1948,Z1948⟩,⟨Z2749,(R (R Z5834 u39 39) u103 103),Z2749,Z2749⟩⟩,⟨⟨Z499,Z3879,(R Z6847 u128 128),Z499⟩,⟨Z1382,Z4927,Z7792,Z1382⟩,⟨(R Z2188 u108 108),Z5476,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2878,Z6072,Z2878,Z2878⟩⟩,⟨⟨Z599,(R Z4210 u96 96),Z7139,Z599⟩,⟨(R u29 Z1507 29),(R (R Z5032 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),Z5593,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6272,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3456,Z6564,(R u65 Z68 65)⟩,⟨(R u24 (R u20 Z990 20) 24),(R Z4515 u96 96),(R (R Z7551 u108 108) u128 128),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1825,Z5160,Z1825,Z1825⟩,⟨(R u113 Z2554 113),(R Z5742 u96 96),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z293,Z3732,(R Z6708 u128 128),Z293⟩,⟨(R u24 Z1205 24),(R (R Z4648 u39 39) u103 103),Z7723,(R u24 Z1205 24)⟩,⟨Z1975,(R (R Z5286 u39 39) u103 103),Z1975,Z1975⟩,⟨Z2776,Z5868,Z2776,Z2776⟩⟩,⟨⟨Z528,Z4063,Z6869,Z528⟩,⟨Z1411,Z4961,(R Z7821 u108 108),Z1411⟩,⟨(R Z2238 u108 108),Z5504,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2952,Z6114,Z2952,Z2952⟩⟩,⟨⟨Z671,Z4238,Z7242,Z671⟩,⟨(R u29 Z1565 29),Z5060,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2385 45),(R (R Z5628 u39 39) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3183,Z6386,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3569,(R Z6600 u128 128),(R u65 Z115 65)⟩,⟨(R u24 (R u20 Z1006 20) 24),(R Z4538 u96 96),Z7592,(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1848,Z5185,Z1848,Z1848⟩,⟨(R u113 Z2602 113),Z5770,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3795,Z6793,(R (R u72 Z401 72) u80 80)⟩,⟨Z1304,Z4691,Z7742,Z1304⟩,⟨(R u72 Z2074 72),(R Z5420 u96 96),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2818,Z5996,Z2818,Z2818⟩⟩,⟨⟨Z550,Z4106,Z6983,Z550⟩,⟨(R u124 Z1455 124),Z4989,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2267 u60 60),(R Z5540 u96 96),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z2987 124),Z6182,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z776,(R (R Z4338 u39 39) u103 103),Z7349,Z776⟩,⟨Z1659,Z5093,Z1659,Z1659⟩,⟨(R u16 Z2453 16),(R Z5659 u96 96),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3266,Z6428,Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,Z6510,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4391 u39 39) u103 103),(R Z7515 u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1753,(R (R Z5119 u39 39) u103 103),Z1753,Z1753⟩,⟨(R u113 Z2508 113),(R Z5708 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3645,(R Z6642 u108 108),(R Z191 u84 84)⟩,⟨Z1127,Z4595,Z7625,Z1127⟩,⟨Z1924,Z5233,Z1924,Z1924⟩,⟨(R u124 Z2671 124),Z5813,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z479,Z3855,(R Z6832 u108 108),Z479⟩,⟨Z1356,Z4912,(R Z7778 u108 108),Z1356⟩,⟨Z2161,(R Z5458 u96 96),Z2161,Z2161⟩,⟨(R u24 Z2850 24),Z6036,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z575,Z4170,Z7082,Z575⟩,⟨(R u93 Z1495 93),Z5014,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),(R (R Z5565 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3035 124),Z6242,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3385,(R Z6541 u108 108),(R u1 Z40 1)⟩,⟨Z936,Z4451,Z7534,Z936⟩,⟨(R Z1812 u103 103),(R Z5141 u96 96),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2525 49),(R (R (R Z5727 u39 39) u96 96) u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3712,Z6676,(R u72 Z276 72)⟩,⟨Z1167,(R (R Z4630 u39 39) u103 103),Z7702,Z1167⟩,⟨Z1956,(R Z5261 u96 96),Z1956,Z1956⟩,⟨Z2757,Z5843,Z2757,Z2757⟩⟩,⟨⟨Z503,Z3883,Z6851,Z503⟩,⟨Z1391,Z4931,(R (R Z7802 u108 108) u128 128),Z1391⟩,⟨Z2198,(R (R Z5483 u39 39) u103 103),Z2198,Z2198⟩,⟨(R (R Z2890 u88 88) u128 128),Z6080,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4220,Z7158,(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),Z5038,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),(R Z5601 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6282,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3469,Z6570,Z87⟩,⟨(R u24 (R u20 Z994 20) 24),(R (R (R Z4522 u39 39) u96 96) u103 103),Z7559,(R u24 (R u20 Z994 20) 24)⟩,⟨Z1829,(R (R Z5166 u39 39) u103 103),Z1829,Z1829⟩,⟨(R u113 Z2558 113),(R Z5748 u96 96),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3738,Z6750,(R (R Z323 u8 8) u39 39)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z4658,Z7728,(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2042,(R (R Z5291 u39 39) u103 103),Z2042,Z2042⟩,⟨Z2781,Z5958,Z2781,Z2781⟩⟩,⟨⟨Z534,Z4082,Z6876,Z534⟩,⟨(R u20 Z1415 20),Z4970,(R (R Z7826 u108 108) u128 128),(R u20 Z1415 20)⟩,⟨Z2243,Z5516,Z2243,Z2243⟩,⟨Z2965,Z6130,Z2965,Z2965⟩⟩,⟨⟨(R Z718 u80 80),Z4248,(R Z7250 u108 108),(R Z718 u80 80)⟩,⟨(R u29 Z1569 29),(R (R Z5065 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2398 45),Z5634,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3208 u128 128),(R Z6400 u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3578,Z6608,(R u65 Z125 65)⟩,⟨Z1042,(R Z4548 u96 96),Z7599,Z1042⟩,⟨Z1856,Z5208,Z1856,Z1856⟩,⟨(R u113 Z2612 113),Z5779,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z3811,Z6798,(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1322,Z4703,(R Z7750 u108 108),Z1322⟩,⟨(R u45 Z2084 45),Z5426,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2831,(R Z6004 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z557,Z4122,Z6989,Z557⟩,⟨(R u29 Z1472 29),(R (R Z4994 u39 39) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2299 45),Z5544,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2991,Z6198,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z783 16),Z4347,(R Z7377 u108 108),(R u16 Z783 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5097,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5668,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3273,Z6436,Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,Z6518,(R u65 Z26 65)⟩,⟨(R u20 Z894 20),Z4403,(R Z7521 u128 128),(R u20 Z894 20)⟩,⟨Z1761,Z5126,Z1761,Z1761⟩,⟨(R u113 Z2512 113),(R Z5712 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3671,(R (R Z6650 u108 108) u128 128),(R u65 Z227 65)⟩,⟨Z1139,Z4606,Z7689,Z1139⟩,⟨Z1930,(R (R Z5239 u39 39) u103 103),Z1930,Z1930⟩,⟨(R u113 Z2713 113),(R (R Z5823 u39 39) u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z488,Z3866,(R Z6838 u128 128),Z488⟩,⟨Z1360,Z4916,Z7783,Z1360⟩,⟨Z2179,(R Z5463 u96 96),Z2179,Z2179⟩,⟨(R u24 Z2855 24),Z6052,(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨Z580,Z4182,(R Z7100 u108 108),Z580⟩,⟨(R u93 Z1499 93),(R (R Z5021 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),Z5571,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3043,Z6254,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3413,Z6548,(R u1 Z45 1)⟩,⟨Z979,(R Z4471 u96 96),Z7540,Z979⟩,⟨(R Z1817 u103 103),(R Z5146 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2530 49),(R Z5732 u96 96),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3718,Z6684,(R u72 Z284 72)⟩,⟨Z1193,(R (R Z4635 u39 39) u103 103),Z7709,Z1193⟩,⟨Z1963,(R Z5266 u96 96),Z1963,Z1963⟩,⟨Z2768,Z5849,Z2768,Z2768⟩⟩,⟨⟨Z507,Z3892,(R Z6856 u108 108),Z507⟩,⟨Z1400,Z4953,Z7808,Z1400⟩,⟨Z2211,Z5489,Z2211,Z2211⟩,⟨(R u49 Z2895 49),Z6090,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4227,(R Z7181 u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1535 93),Z5046,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2360 109),(R Z5606 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6358,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3491,Z6578,(R u1 Z91 1)⟩,⟨(R u20 Z998 20),(R Z4527 u96 96),Z7578,(R u20 Z998 20)⟩,⟨Z1833,(R (R Z5171 u39 39) u103 103),Z1833,Z1833⟩,⟨(R u49 Z2577 49),Z5757,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z332 72),Z3759,Z6755,(R u72 Z332 72)⟩,⟨Z1254,Z4668,Z7733,Z1254⟩,⟨(R (R Z2053 u8 8) u39 39),Z5299,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2785,Z5974,Z2785,Z2785⟩⟩,⟨⟨Z541,(R (R Z4090 u39 39) u103 103),Z6903,Z541⟩,⟨(R u20 Z1424 20),(R Z4980 u96 96),Z7835,(R u20 Z1424 20)⟩,⟨Z2249,Z5527,Z2249,Z2249⟩,⟨(R u124 Z2975 124),Z6140,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z722,Z4316,Z7259,Z722⟩,⟨(R u93 Z1593 93),Z5069,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2420 109),Z5648,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3234,Z6412,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,Z6618,(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),(R (R Z4559 u39 39) u103 103),(R Z7605 u108 108),(R u93 Z1070 93)⟩,⟨(R Z1865 u108 108),Z5215,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2616 113),(R (R Z5791 u39 39) u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3817,Z6803,(R u65 Z434 65)⟩,⟨Z1329,Z4716,Z7755,Z1329⟩,⟨(R u109 Z2121 109),(R (R Z5435 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2837 u103 103),Z6012,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z562,Z4134,(R Z7002 u108 108),Z562⟩,⟨(R u29 Z1483 29),Z5000,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2306 45),Z5550,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3018,Z6204,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z790 16),Z4354,Z7386,(R u16 Z790 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5103,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z5676,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3280,Z6444,Z3280,Z3280⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35396 ok35396)
