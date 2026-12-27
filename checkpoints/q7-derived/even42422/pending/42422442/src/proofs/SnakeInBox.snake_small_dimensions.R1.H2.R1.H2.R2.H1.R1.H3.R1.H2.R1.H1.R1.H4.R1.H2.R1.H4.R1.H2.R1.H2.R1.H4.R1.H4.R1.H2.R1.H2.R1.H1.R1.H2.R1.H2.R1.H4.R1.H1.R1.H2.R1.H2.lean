import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s44265 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248919785) (lf 7305577262904345001996) (lf 57349)) (node (lf 972861642219094152) (lf 3228009) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 135802102669479) (lf 819754097892048948) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510599237781) (lf 900815588220796974) (lf 121510599237781) (lf 121510599237781))) (node (node (lf 1188989885655097350) (lf 1693418338862825528) (lf 9002839852772854530070) (lf 1188989885655097350)) (node (lf 127005875314855) (lf 918817891968114712) (lf 127005875314855) (lf 127005875314855)) (node (lf 4094074925) (lf 774702704026288152) (lf 4094074925) (lf 4094074925)) (node (lf 123709622493385) (lf 8265096220299510841420) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 43433863536651) (lf 3244303) (lf 1153049060304551992) (lf 43433863536651)) (node (lf 130304812884133) (lf 1008900880973791267) (lf 130304812884133) (lf 130304812884133)) (node (lf 98531217821732469624815622) (lf 7822194192156302082076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179345) (lf 738675560972320788) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 117110136283269) (lf 3522875) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953460881) (lf 963886874261880899) (lf 12953460881) (lf 12953460881)) (node (lf 14027432077) (lf 900818892795478068) (lf 14027432077) (lf 14027432077)) (node (lf 16040911015) (lf 1044943975603830854) (lf 16040911015) (lf 16040911015)))) (node (node (node (lf 1204363) (lf 1990771) (lf 9076861010750892507148) (lf 1204363)) (node (lf 8117414155484147122316) (lf 3375485) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 3825655861) (lf 105562780581952) (lf 3825655861) (lf 3825655861)) (node (lf 103366625961301253300994070) (lf 9298023803242437673012) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 6198790635083801870468) (lf 1153060609204125884) (lf 7674674287159932289060) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 819744752848519196) (lf 101716168335497) (lf 101716168335497)) (node (lf 9298023808193998979228) (lf 8264952076524132401176) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 12765696389844770111562) (lf 698140414741495816) (lf 12765696389844770111562) (lf 12765696389844770111562))) (node (node (lf 114910844559503) (lf 3522847) (lf 9002983999846767853648) (lf 114910844559503)) (node (lf 25841409253391) (lf 98966985883700) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933703852041) (lf 8264952078723155656732) (lf 48933703852041) (lf 48933703852041)) (node (lf 843843) (lf 1062934734277804054) (lf 843843) (lf 843843))) (node (node (lf 3691175943) (lf 3457353) (lf 3691175943) (lf 3691175943)) (node (lf 31339638464533) (lf 918817896531591192) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929465358) (lf 112161460961356) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 1044953871208480856) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 11074117765) (lf 134706483601589) (lf 9002902898769591320590) (lf 11074117765)) (node (lf 1368227) (lf 95668451541038) (lf 1368227) (lf 1368227)) (node (lf 101716973658265) (lf 116557896908878) (lf 101716973658265) (lf 101716973658265)) (node (lf 135804116066455) (lf 1008906378532208694) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 24740957888523) (lf 17248821441) (lf 1153018272770555942) (lf 24740957888523)) (node (lf 8560118005452542083208) (lf 1008892084880957468) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 11806208975238779568176) (lf 9298059816646293913624) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6510321693) (lf 738675560435449868) (lf 6510321693) (lf 6510321693))) (node (node (lf 12013707411) (lf 3457325) (lf 9076897092324469669996) (lf 12013707411)) (node (lf 131404458746023) (lf 900825483422752832) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027399305) (lf 7822320292945868685340) (lf 14027399305) (lf 14027399305)) (node (lf 7852597349) (lf 792724804284579878) (lf 7852597349) (lf 7852597349))) (node (node (lf 963870385950048390) (lf 3342675) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916265447573) (lf 963856091828633628) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206729) (lf 8264961094718503436332) (lf 15101206729) (lf 15101206729)) (node (lf 16980484325) (lf 140753461534830) (lf 16980484325) (lf 16980484325)))) (node (node (node (lf 9597689991) (lf 135805995245751) (lf 9002803822876323872788) (lf 9597689991)) (node (lf 99517413499013) (lf 123154966773827) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564861) (lf 7526974227183351070744) (lf 1564861) (lf 1564861)) (node (lf 48934106505241) (lf 963875879145553984) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 112709673787525) (lf 3547567) (lf 1153049059767681072) (lf 112709673787525)) (node (lf 59926403964965) (lf 138549740724348) (lf 59926403964965) (lf 59926403964965)) (node (lf 15369674953) (lf 810740302372831260) (lf 15369674953) (lf 15369674953)) (node (lf 16980353181) (lf 747682759824424974) (lf 16980353181) (lf 16980353181))) (node (node (lf 83418980840616371656237060) (lf 3424565) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 97318524526737) (lf 954873077803057219) (lf 97318524526737) (lf 97318524526737)) (node (lf 59928820162635) (lf 9298122869240100470812) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449944167) (lf 1071953478740197424) (lf 7449944167) (lf 7449944167))) (node (node (lf 48929945329673) (lf 3473755) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772796951) (lf 864785696119324716) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327403610195) (lf 8265096202707324796972) (lf 64327403610195) (lf 64327403610195)) (node (lf 16040943791) (lf 1153022668803866632) (lf 16040943791) (lf 16040943791))))) (node (node (node (node (lf 548869) (lf 17248919729) (lf 8707601870102859120652) (lf 548869)) (node (lf 1286299) (lf 3162479) (lf 1286299) (lf 1286299)) (node (lf 135801968418967) (lf 98965710815284) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443482325) (lf 8265096203806836424750) (lf 16443482325) (lf 16443482325))) (node (node (lf 110510650499207) (lf 1693417238545760312) (lf 1153035863883120662) (lf 110510650499207)) (node (lf 6715398561535624495238) (lf 963859940656201752) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8389107757) (lf 9297933715856727310360) (lf 8389107757) (lf 8389107757)) (node (lf 1008925627905638600) (lf 1008922871206674510) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 96216999387271) (lf 3293461) (lf 9076897063737167347768) (lf 96216999387271)) (node (lf 8707709976289488486564) (lf 1135001672419401772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 117661167575174) (lf 6641611578635998052380) (lf 117661167575174) (lf 117661167575174)) (node (lf 9445746397716005191888) (lf 936833944576983060) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7822230218758660702340) (lf 3440961) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557187603) (lf 1008923970718318659) (lf 3557187603) (lf 3557187603)) (node (lf 15906480269) (lf 900819992307105846) (lf 15906480269) (lf 15906480269)) (node (lf 1908841) (lf 1107994370387132486) (lf 1908841) (lf 1908841)))) (node (node (node (lf 1089541) (lf 16443662515) (lf 6789077437138304417806) (lf 1089541)) (node (lf 532509) (lf 3473789) (lf 532509) (lf 532509)) (node (lf 4362543157) (lf 1135012668878323776) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038389123694614) (lf 1008905279020580916) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 7379454317793767399558) (lf 17249001695) (lf 7674737337554715590692) (lf 7379454317793767399558)) (node (lf 97318121808009) (lf 864776894858919964) (lf 97318121808009) (lf 97318121808009)) (node (lf 4228309039) (lf 8264961083723387158552) (lf 4228309039) (lf 4228309039)) (node (lf 1810587) (lf 891797947497889800) (lf 1810587) (lf 1810587))) (node (node (lf 114910844559497) (lf 3260709) (lf 1153051260938453072) (lf 114910844559497)) (node (lf 91277957943850287122169870) (lf 1008905283517022260) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027399367) (lf 7822239228152575868956) (lf 14027399367) (lf 14027399367)) (node (lf 1925349) (lf 792723704772952100) (lf 1925349) (lf 1925349))) (node (node (lf 100615582834835) (lf 3457357) (lf 100615582834835) (lf 100615582834835)) (node (lf 64324987297813) (lf 1008889889079164952) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412365) (lf 1008922876038611028) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941613) (lf 1062977065811017832) (lf 1941613) (lf 1941613)))) (node (node (node (lf 1351813) (lf 134705544077493) (lf 1153040261392826382) (lf 1351813)) (node (lf 29140078338053) (lf 105564056191040) (lf 29140078338053) (lf 29140078338053)) (node (lf 864792845495992472) (lf 1008922874427998292) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 9076770979996205891734) (lf 7527172407557188288576) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 42334217805837) (lf 17248821441) (lf 1153055656166457382) (lf 42334217805837)) (node (lf 3154485291) (lf 95668787241006) (lf 3154485291) (lf 3154485291)) (node (lf 141300197695665) (lf 8265060162915189489688) (lf 141300197695665) (lf 141300197695665)) (node (lf 8389369933) (lf 891797947766325260) (lf 8389369933) (lf 8389369933))) (node (node (lf 1220629) (lf 3408175) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 954868685058244672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311039013001) (lf 7822338307344378200092) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852564517) (lf 1044926383417786406) (lf 7852564517) (lf 7852564517))) (node (node (lf 31337759301653) (lf 3473749) (lf 31337759301653) (lf 31337759301653)) (node (lf 134702591025301) (lf 95668787085358) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728595) (lf 7822284272944942678060) (lf 1728595) (lf 1728595)) (node (lf 16980484269) (lf 7969660047360073564168) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 10134610055) (lf 1112522164304265398) (lf 9002947938064399990804) (lf 10134610055)) (node (lf 8412490009117514285188) (lf 702645109250031640) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564851) (lf 8264843990133075312664) (lf 1564851) (lf 1564851)) (node (lf 53332287332377) (lf 8265096213702441074752) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 95118293049477) (lf 3227913) (lf 1153055656837546032) (lf 95118293049477)) (node (lf 33538124849165) (lf 810742501865848876) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295867525) (lf 92369446354972) (lf 14295867525) (lf 14295867525)) (node (lf 794719) (lf 828740405016592398) (lf 794719) (lf 794719))) (node (node (lf 99516339626131) (lf 3359031) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783057) (lf 1135017065582231619) (lf 106114751783057) (lf 106114751783057)) (node (lf 12249052440094493458444) (lf 864785697729937452) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7986864231) (lf 140749300785200) (lf 7986864231) (lf 7986864231))) (node (node (lf 48932092846089) (lf 3375457) (lf 48932092846089) (lf 48932092846089)) (node (lf 30239992635415) (lf 954857688666898476) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544200349672429731860) (lf 7084360467899201519662) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16040943791) (lf 1153030365385375752) (lf 16040943791) (lf 16040943791))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15638077617) (lf 8707610877302113878028) (lf 77978150488493595035746308)) (node (lf 1946329101) (lf 3252619) (lf 1946329101) (lf 1946329101)) (node (lf 9076653869361651925158) (lf 1135006071808557108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 7379517383576880857140) (lf 1761367) (lf 1761367))) (node (node (lf 84122371432581) (lf 14020088513050675347516) (lf 9076861016248450646038) (lf 84122371432581)) (node (lf 8486322024707295297670) (lf 1134996726496591896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559197) (lf 8264925054926368129048) (lf 12953559197) (lf 12953559197)) (node (lf 1008925627771322520) (lf 9298167936022699835476) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 95667176464522) (lf 3473693) (lf 9002947965552190685254) (lf 95667176464522)) (node (lf 8707709976289488437388) (lf 918829986595848227) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646665) (lf 7895990175650529263644) (lf 1646665) (lf 1646665)) (node (lf 1153045214564909264) (lf 1098963531162615828) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1677910035) (lf 3547567) (lf 1677910035) (lf 1677910035)) (node (lf 12148170899) (lf 702645114417414168) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806791) (lf 918839888374759488) (lf 61028331806791) (lf 61028331806791)) (node (lf 15638241481) (lf 1044949473161969744) (lf 15638241481) (lf 15638241481)))) (node (node (node (lf 1409392645) (lf 2007157) (lf 1153012773601722382) (lf 1409392645)) (node (lf 794689) (lf 109962102112323) (lf 794689) (lf 794689)) (node (lf 106115288719541) (lf 963880281084444744) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610110881991) (lf 7379562420672666271798) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 9814001136676590682123) (lf 140753998954686) (lf 8781587017975575740452) (lf 9814001136676590682123)) (node (lf 128104447385737) (lf 918820090991370268) (lf 128104447385737) (lf 128104447385737)) (node (lf 12953575599) (lf 7822284261949826400280) (lf 12953575599) (lf 12953575599)) (node (lf 1728715) (lf 1062934733338279944) (lf 1728715) (lf 1728715))) (node (node (lf 936845489248256140) (lf 3211559) (lf 9003074076237361938520) (lf 936845489248256140)) (node (lf 105015240155303) (lf 864791194952532022) (lf 105015240155303) (lf 105015240155303)) (node (lf 119311039013063) (lf 7527136358968959959068) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990887) (lf 936838890701586468) (lf 1990887) (lf 1990887))) (node (node (lf 118209782161559) (lf 3408207) (lf 118209782161559) (lf 118209782161559)) (node (lf 93091568025198314593222676) (lf 783712106733486108) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1513254010252525640) (lf 6641611587432091074604) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 59930162339885) (lf 140753058881640) (lf 59930162339885) (lf 59930162339885)))) (node (node (node (lf 2617319431) (lf 1103514964915290292) (lf 1153051256509267982) (lf 2617319431)) (node (lf 10773348923200854310916) (lf 112159850332227) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 499763) (lf 1135030261064368224) (lf 499763) (lf 499763)) (node (lf 53332287348821) (lf 8265042170506912530496) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 9887797121271134789636) (lf 3219847) (lf 1153022671488221232) (lf 9887797121271134789636)) (node (lf 15772000427) (lf 105564391891008) (lf 15772000427) (lf 15772000427)) (node (lf 1153027620231151792) (lf 7896161310237346398232) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101305037) (lf 1062934733606715404) (lf 15101305037) (lf 15101305037))) (node (node (lf 29139004497941) (lf 3178801) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959233624260750) (lf 1008911876090232867) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663051) (lf 954848888547295260) (lf 1663051) (lf 1663051)) (node (lf 15638241445) (lf 1107976778201088038) (lf 15638241445) (lf 15638241445))) (node (node (lf 5972893719) (lf 3408215) (lf 5972893719) (lf 5972893719)) (node (lf 134702322458773) (lf 11275468878) (lf 134702322458773) (lf 134702322458773)) (node (lf 102158438002440724053245970) (lf 7527172396562072010796) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1957999) (lf 7674584199774221926408) (lf 1957999) (lf 1957999)))) (node (node (node (lf 13355901063) (lf 7986815065) (lf 7674584207470803320854) (lf 13355901063)) (node (lf 10846928735012479320070) (lf 783715955561054232) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1466523) (lf 900812294651969560) (lf 1466523) (lf 1466523)) (node (lf 6510288921) (lf 9298167925027583557696) (lf 6510288921) (lf 6510288921))) (node (node (lf 7526974222789667537028) (lf 3391755) (lf 7969930289725995352120) (lf 7526974222789667537028)) (node (lf 90673421238059478307651596) (lf 864785697394393132) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 125358554284164) (lf 1134999475544096796) (lf 125358554284164) (lf 125358554284164)) (node (lf 15101321431) (lf 1044920335231418382) (lf 15101321431) (lf 15101321431))) (node (node (lf 99516339658901) (lf 3522871) (lf 99516339658901) (lf 99516339658901)) (node (lf 97318390276241) (lf 963882476215304259) (lf 97318390276241) (lf 97318390276241)) (node (lf 12249124504285802504204) (lf 963864889532268588) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 7986798631) (lf 1044936279022436408) (lf 7986798631) (lf 7986798631))) (node (node (lf 101715094462601) (lf 3490145) (lf 101715094462601) (lf 101715094462601)) (node (lf 93696104730989123407855654) (lf 864786795630952494) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308438262711230484) (lf 7896026214343152943150) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16040960209) (lf 8560262102494514708488) (lf 16040960209) (lf 16040960209))))) (node (node (node (node (lf 1335429) (lf 1071986469257216176) (lf 8707691942095406694412) (lf 1335429)) (node (lf 846763051944411276) (lf 3449251) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9076653868811560468630) (lf 1008906381753581622) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 47834326425623) (lf 864790089736650804) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 92919001391241) (lf 141304224719085) (lf 1153056754604359702) (lf 92919001391241)) (node (lf 128104447402149) (lf 783715955829489692) (lf 128104447402149) (lf 128104447402149)) (node (lf 16980091061) (lf 7527082313574408159256) (lf 16980091061) (lf 16980091061)) (node (lf 778323) (lf 130852286586990) (lf 778323) (lf 778323))) (node (node (lf 97316511015053) (lf 3408159) (lf 1153049061244076102) (lf 97316511015053)) (node (lf 26941189316623) (lf 1008901980485607470) (lf 26941189316623) (lf 26941189316623)) (node (lf 57730333745223) (lf 7379508363183486566428) (lf 57730333745223) (lf 57730333745223)) (node (lf 942181) (lf 891797948437413910) (lf 942181) (lf 942181))) (node (node (lf 47832447000599) (lf 3260743) (lf 47832447000599) (lf 47832447000599)) (node (lf 16308920467) (lf 810731505474502680) (lf 16308920467) (lf 16308920467)) (node (lf 52232104501263) (lf 1135012670488936512) (lf 52232104501263) (lf 52232104501263)) (node (lf 1049465172316979368) (lf 1098992666543030352) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 10000343173) (lf 7852433461) (lf 7674674275065304383502) (lf 10000343173)) (node (lf 6510092313) (lf 85771571191836) (lf 6510092313) (lf 6510092313)) (node (lf 106115288719513) (lf 954875280852942924) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804250415255) (lf 8265006136212335362102) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 11476787339) (lf 17249050849) (lf 9076861023945032040484) (lf 11476787339)) (node (lf 128105521160329) (lf 954848888547205148) (lf 128105521160329) (lf 128105521160329)) (node (lf 1564847) (lf 7527172385566955733016) (lf 1564847) (lf 1564847)) (node (lf 1810525) (lf 140747891343368) (lf 1810525) (lf 1810525))) (node (node (lf 1543675923) (lf 3326247) (lf 9076861061328427384936) (lf 1543675923)) (node (lf 131403519221903) (lf 1008906383028650038) (lf 131403519221903) (lf 131403519221903)) (node (lf 119310502125705) (lf 8265006121918684200988) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990819) (lf 1071946881670430756) (lf 1990819) (lf 1990819))) (node (node (lf 963853893275631750) (lf 3539279) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 99517816152213) (lf 900805697045331996) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912724066449) (lf 7527082324569524437036) (lf 114912724066449) (lf 114912724066449)) (node (lf 16980484331) (lf 1108015258960576620) (lf 16980484331) (lf 16980484331)))) (node (node (node (lf 4764852231) (lf 7986798647) (lf 7674584206371291693076) (lf 4764852231)) (node (lf 125905692598437) (lf 116557896908867) (lf 125905692598437) (lf 125905692598437)) (node (lf 417835) (lf 6641530511643681980440) (lf 417835) (lf 417835)) (node (lf 53332287348809) (lf 7896125303430559924288) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 95118293049483) (lf 3350935) (lf 9076734929752535203888) (lf 95118293049483)) (node (lf 8633859947400709554314) (lf 116559508168788) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 614467) (lf 9298122867041077215256) (lf 614467) (lf 614467)) (node (lf 16980353237) (lf 140747891376140) (lf 16980353237) (lf 16980353237))) (node (node (lf 46732801122309) (lf 3326257) (lf 46732801122309) (lf 46732801122309)) (node (lf 167129056133164) (lf 1135012667535679552) (lf 167129056133164) (lf 167129056133164)) (node (lf 13758980235) (lf 7896161312436369653788) (lf 13758980235) (lf 13758980235)) (node (lf 2007269) (lf 936845489918836784) (lf 2007269) (lf 2007269))) (node (node (lf 1677893641) (lf 3539287) (lf 1677893641) (lf 1677893641)) (node (lf 9002839869819446395028) (lf 138549740568700) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 8265042159511796252716) (lf 16309215443) (lf 16309215443)) (node (lf 13503516619794991923246) (lf 1153018270757289992) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 1188963496369373188) (lf 7852597305) (lf 1153018271696814102) (lf 1188963496369373188)) (node (lf 100617059377319) (lf 819738699561877528) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362575925) (lf 1134999475275661336) (lf 4362575925) (lf 4362575925)) (node (lf 119311441764505) (lf 8265096218100487585864) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 7527046286980976582788) (lf 3293453) (lf 9002983986652628320312) (lf 7527046286980976582788)) (node (lf 130303739125901) (lf 94568939372588) (lf 130303739125901) (lf 130303739125901)) (node (lf 56630151028807) (lf 7084324429206577840156) (lf 56630151028807) (lf 56630151028807)) (node (lf 6510338137) (lf 1107970730014720014) (lf 6510338137) (lf 6510338137))) (node (node (lf 117110136316053) (lf 3391803) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686289) (lf 117653516173347) (lf 11879686289) (lf 11879686289)) (node (lf 13758980237) (lf 95668786544686) (lf 13758980237) (lf 13758980237)) (node (lf 15638257863) (lf 140749837393976) (lf 15638257863) (lf 15638257863))) (node (node (lf 119307280490633) (lf 3309923) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107957927) (lf 954858788178526254) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443416787) (lf 864786791201767470) (lf 16443416787) (lf 16443416787)) (node (lf 16040927409) (lf 7305550241306580729868) (lf 16040927409) (lf 16040927409)))))) (node (node (node (node (node (lf 90117) (lf 15906709713) (lf 9002677717688710758412) (lf 90117)) (node (lf 972878684850667668) (lf 3309929) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 135802102669463) (lf 864790094165835828) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443449557) (lf 8265042160611307880494) (lf 16443449557) (lf 16443449557))) (node (node (lf 1188989885655097348) (lf 1693418338862694456) (lf 9076626829067826954262) (lf 1188989885655097348)) (node (lf 127004935774343) (lf 83568118751256) (lf 127004935774343) (lf 127004935774343)) (node (lf 4094074909) (lf 7822194189957278826520) (lf 4094074909) (lf 4094074909)) (node (lf 123709622493337) (lf 9298113888429124780108) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 5301985295) (lf 3293455) (lf 9003074058645175894072) (lf 5301985295)) (node (lf 130303739076749) (lf 1008900885470511148) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217821735768159698950) (lf 7895981168451274506268) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709890961617) (lf 747682760227078164) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 6641530511650192507012) (lf 3350935) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7084346957107568115856) (lf 1008922871206674499) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 130306155323533) (lf 954862088324022324) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781959) (lf 1062958374113345606) (lf 16577781959) (lf 16577781959)))) (node (node (node (lf 1335435) (lf 7986913395) (lf 1153051256375050252) (lf 1335435)) (node (lf 188431) (lf 3391869) (lf 188431) (lf 188431)) (node (lf 35737953558553) (lf 954868683783176256) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038939215151126) (lf 7822320306140008218676) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 7379382255801213173892) (lf 1153060608667254972) (lf 8707691955289546227748) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 819740898585133084) (lf 128105521160359) (lf 128105521160359)) (node (lf 4362592311) (lf 9297969744653746339864) (lf 4362592311) (lf 4362592311)) (node (lf 1827037) (lf 738675560167014408) (lf 1827037) (lf 1827037))) (node (node (lf 97316510998665) (lf 3178789) (lf 1153049061915164752) (lf 97316510998665)) (node (lf 34637770711055) (lf 98961281540148) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729796874249) (lf 9297969746852769595420) (lf 57729796874249) (lf 57729796874249)) (node (lf 843811) (lf 1071941933532561430) (lf 843811) (lf 843811))) (node (node (lf 5838659591) (lf 3375437) (lf 5838659591) (lf 5838659591)) (node (lf 64325255864357) (lf 83572548026392) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644899552838074382) (lf 1008918477992099916) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943819) (lf 1062968269717995608) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 1155205) (lf 139104664461525) (lf 1153030365788028942) (lf 1155205)) (node (lf 1400995) (lf 98965710602275) (lf 1400995) (lf 1400995)) (node (lf 106115288604825) (lf 117657408553038) (lf 106115288604825) (lf 106115288604825)) (node (lf 9076798002144061571270) (lf 8265096208204882935862) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 42333143932939) (lf 17249050849) (lf 9002839861568947552294) (lf 42333143932939)) (node (lf 8560118009301034123400) (lf 1134996726765027356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 141300197744825) (lf 918817892102406168) (lf 141300197744825) (lf 141300197744825)) (node (lf 6241820749) (lf 747682759690207244) (lf 6241820749) (lf 6241820749))) (node (node (lf 14161191059) (lf 3506477) (lf 1153055660864077932) (lf 14161191059)) (node (lf 131403384938639) (lf 918839882200670272) (lf 131403384938639) (lf 131403384938639)) (node (lf 15638143177) (lf 7896107269240841109532) (lf 15638143177) (lf 15638143177)) (node (lf 7047258149) (lf 891803996086911014) (lf 7047258149) (lf 7047258149))) (node (node (lf 1253401) (lf 3375445) (lf 1253401) (lf 1253401)) (node (lf 134702859493557) (lf 1008892088102420508) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709085524113) (lf 7379562415175108132908) (lf 123709085524113) (lf 123709085524113)) (node (lf 15906676941) (lf 1152998479547695112) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 10134560903) (lf 16577781975) (lf 1153018271562596372) (lf 10134560903)) (node (lf 125906229502117) (lf 138549405024380) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548467) (lf 702645109988229144) (lf 1548467) (lf 1548467)) (node (lf 5973401625) (lf 1008911876090347584) (lf 5973401625) (lf 5973401625))) (node (node (lf 95118293082253) (lf 3383707) (lf 9003074054247129382960) (lf 95118293082253)) (node (lf 26941055082509) (lf 783720896249823267) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295834757) (lf 819747501627588636) (lf 14295834757) (lf 14295834757)) (node (lf 1826911) (lf 792718756098211854) (lf 1826911) (lf 1826911))) (node (node (lf 86321931657363) (lf 3473717) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702701) (lf 963880277192015939) (lf 11879702701) (lf 11879702701)) (node (lf 44535388921869) (lf 9298167905236374257692) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986815079) (lf 1098975076504469552) (lf 7986815079) (lf 7986815079))) (node (node (lf 3825410057) (lf 3490139) (lf 3825410057) (lf 3825410057)) (node (lf 31339772698647) (lf 900814493138354220) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972369429) (lf 8265105209906579554348) (lf 48933972369429) (lf 48933972369429)) (node (lf 1958119) (lf 7674737322161552801800) (lf 1958119) (lf 1958119))))) (node (node (node (node (lf 90119) (lf 15906513073) (lf 9002749775282748817420) (lf 90119)) (node (lf 1269907) (lf 3285391) (lf 1269907) (lf 1269907)) (node (lf 135802505322663) (lf 954862086713409588) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832803989) (lf 8265105211006091182126) (lf 14832803989) (lf 14832803989))) (node (node (lf 92919001325703) (lf 1024123) (lf 9002983967960930648086) (lf 92919001325703)) (node (lf 8486322024707362447522) (lf 963853888912908312) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8389107741) (lf 7084333434206809341976) (lf 8389107741) (lf 8389107741)) (node (lf 1008925627905638552) (lf 1008923970718318670) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 783705509597364358) (lf 3162391) (lf 1153055657374416952) (lf 783705509597364358)) (node (lf 8707655931444491223180) (lf 864786796906020910) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 126457260597382) (lf 6715398554930970476572) (lf 126457260597382) (lf 126457260597382)) (node (lf 1013431976714764496) (lf 1044920335634071572) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 7822230220957683957892) (lf 3473729) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7717953587) (lf 1135024762163740739) (lf 7717953587) (lf 7717953587)) (node (lf 8707854109071898132620) (lf 100066833055798) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7047258185) (lf 140750777180230) (lf 7047258185) (lf 7047258185)))) (node (node (node (lf 872488965) (lf 16577880275) (lf 9002686725987477143566) (lf 872488965)) (node (lf 794653) (lf 3506557) (lf 794653) (lf 794653)) (node (lf 3825639449) (lf 918844284810657864) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748167) (lf 8265096207105371308084) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 7379454317793767399556) (lf 17248936159) (lf 7969930278730879074340) (lf 7379454317793767399556)) (node (lf 128104984289445) (lf 900809546141335580) (lf 128104984289445) (lf 128104984289445)) (node (lf 516151) (lf 7379562404179991855128) (lf 516151) (lf 516151)) (node (lf 1827027) (lf 936833943771676680) (lf 1827027) (lf 1827027))) (node (node (lf 792713258540826760) (lf 3309861) (lf 1153055658985029712) (lf 792713258540826760)) (node (lf 91277957943849737030778894) (lf 1008905279020490804) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564270279) (lf 8264961085922410414108) (lf 14564270279) (lf 14564270279)) (node (lf 1990885) (lf 828752501791981604) (lf 1990885) (lf 1990885))) (node (node (lf 118207768879251) (lf 3490125) (lf 118207768879251) (lf 118207768879251)) (node (lf 93091568025198314593337380) (lf 1134990678645768216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412361) (lf 1135023665605214292) (lf 53331750412361) (lf 53331750412361)) (node (lf 68726792478797) (lf 1071984265065775208) (lf 68726792478797) (lf 68726792478797)))) (node (node (node (lf 1105927) (lf 1135041812513980628) (lf 9003056021156922195982) (lf 1105927)) (node (lf 55528894341157) (lf 105562780491840) (lf 55528894341157) (lf 55528894341157)) (node (lf 833265998702641304) (lf 1135023663994601556) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9076798002144061472918) (lf 900825483825446976) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 9887652997285959254020) (lf 3162371) (lf 7969822198936891752496) (lf 9887652997285959254020)) (node (lf 3154468875) (lf 98967322124340) (lf 3154468875) (lf 3154468875)) (node (lf 869299194305118384) (lf 9298077831044803428376) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6241755165) (lf 936833944040112140) (lf 6241755165) (lf 6241755165))) (node (node (lf 15944596496403) (lf 3457327) (lf 15944596496403) (lf 15944596496403)) (node (lf 8781442908838841073806) (lf 954868679756505152) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107132035209) (lf 7896125283639350624284) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709733) (lf 1062940781927301158) (lf 15906709733) (lf 15906709733))) (node (node (lf 48929945346069) (lf 3490133) (lf 48929945346069) (lf 48929945346069)) (node (lf 103915996881045) (lf 105564391735360) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839167571) (lf 7896071249239915102252) (lf 5839167571) (lf 5839167571)) (node (lf 15906480301) (lf 6789077433839769534472) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 11208351879) (lf 7986913385) (lf 9002983966861419020308) (lf 11208351879)) (node (lf 8412526037914533249156) (lf 92369916723224) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564843) (lf 9297861658262689251352) (lf 1564843) (lf 1564843)) (node (lf 5973385289) (lf 9298113881832055013440) (lf 5973385289) (lf 5973385289))) (node (node (lf 112710479093893) (lf 3260681) (lf 9002902921859335503928) (lf 112710479093893)) (node (lf 59926403915789) (lf 810742495423397932) (lf 59926403915789) (lf 59926403915789)) (node (lf 125358554317000) (lf 954855490448949276) (lf 125358554317000) (lf 125358554317000)) (node (lf 6376054863) (lf 891797947900542990) (lf 6376054863) (lf 6376054863))) (node (node (lf 117108525670547) (lf 3408183) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460911) (lf 112161125417036) (lf 12953460911) (lf 12953460911)) (node (lf 12249124497688531386380) (lf 900814494748966956) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7449927751) (lf 140749300523056) (lf 7449927751) (lf 7449927751))) (node (node (lf 84122774184073) (lf 3408225) (lf 84122774184073) (lf 84122774184073)) (node (lf 65424633258007) (lf 963864887921655852) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400632852) (lf 7527082325669036064814) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040911023) (lf 7969930263337716285448) (lf 16040911023) (lf 16040911023))))) (node (node (node (node (lf 1106053) (lf 17248690353) (lf 1153012773467504652) (lf 1106053)) (node (lf 6241361941) (lf 3375481) (lf 6241361941) (lf 6241361941)) (node (lf 9076653869361651925142) (lf 864791193677463606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254343) (lf 8264961099116549947444) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 92918464454789) (lf 14020088513050675216444) (lf 9003083047152732979222) (lf 92918464454789)) (node (lf 97318121824421) (lf 1134990677303123992) (lf 97318121824421) (lf 97318121824421)) (node (lf 16980123837) (lf 6715425574329711493144) (lf 16980123837) (lf 16980123837)) (node (lf 778333) (lf 9298167937122211463254) (lf 778333) (lf 778333))) (node (node (lf 95667176464518) (lf 3490077) (lf 1153035867104346182) (lf 95667176464518)) (node (lf 1433647) (lf 918829986596020270) (lf 1433647) (lf 1433647)) (node (lf 48933703852103) (lf 8264925057125391384604) (lf 48933703852103) (lf 48933703852103)) (node (lf 1153045214430691536) (lf 738675561106538518) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 1677910023) (lf 3162439) (lf 1677910023) (lf 1677910023)) (node (lf 16308936883) (lf 92369178460184) (lf 16308936883) (lf 16308936883)) (node (lf 44535523106831) (lf 954868685393788992) (lf 44535523106831) (lf 44535523106831)) (node (lf 15638241449) (lf 1062963871671484496) (lf 15638241449) (lf 15638241449)))) (node (node (node (lf 2483134469) (lf 7852679253) (lf 6789194530728616263694) (lf 2483134469)) (node (lf 4362313753) (lf 89620399390744) (lf 4362313753) (lf 4362313753)) (node (lf 101717107974313) (lf 1008916277358231624) (lf 101717107974313) (lf 101717107974313)) (node (lf 122610110881943) (lf 7527136373262611120182) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 9597722763) (lf 140753462083774) (lf 9002947946860493013028) (lf 9597722763)) (node (lf 101716705222793) (lf 89620667285532) (lf 101716705222793) (lf 101716705222793)) (node (lf 1581247) (lf 7896071238244798824472) (lf 1581247) (lf 1581247)) (node (lf 1728667) (lf 1071941932593037320) (lf 1728667) (lf 1728667))) (node (node (lf 936845489248256136) (lf 3227943) (lf 9076861052532334362712) (lf 936845489248256136)) (node (lf 97318524477583) (lf 864791188510081078) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107132035271) (lf 864776895597117468) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892515) (lf 972867689868099620) (lf 1892515) (lf 1892515))) (node (node (lf 118209782145171) (lf 3440975) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973740197) (lf 810733704497758236) (lf 101716973740197) (lf 101716973740197)) (node (lf 1513262256791076936) (lf 7084333445201925619756) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 68726792233005) (lf 1071986464089030764) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 4764803079) (lf 1135041811574325428) (lf 1153052356020912142) (lf 4764803079)) (node (lf 10773348927598900822020) (lf 10939924558) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1007677) (lf 756690509505986584) (lf 1007677) (lf 1007677)) (node (lf 48934106603593) (lf 9298059838636526469184) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 86321394720907) (lf 3293443) (lf 9002902917461288992816) (lf 86321394720907)) (node (lf 11745452171) (lf 109962438402120) (lf 11745452171) (lf 11745452171)) (node (lf 1153027620231119024) (lf 8265096191712208519192) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16980386013) (lf 1071941932861472780) (lf 16980386013) (lf 16980386013))) (node (node (lf 46731190542357) (lf 3211569) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 1008911880586788928) (lf 1450033) (lf 1450033)) (node (lf 5302231115) (lf 963856087936253980) (lf 5302231115) (lf 5302231115)) (node (lf 16443613413) (lf 140748629696550) (lf 16443613413) (lf 16443613413))) (node (node (lf 31337759301641) (lf 3424599) (lf 31337759301641) (lf 31337759301641)) (node (lf 6936804533563976614036) (lf 116559508013140) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 900814488709169196) (lf 14430150867) (lf 14430150867)) (node (lf 61030076637231) (lf 1153011673687425032) (lf 61030076637231) (lf 61030076637231)))) (node (node (node (lf 13356032135) (lf 7986815033) (lf 6789194535126662774806) (lf 13356032135)) (node (lf 10847144907794593103878) (lf 810737553325326360) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1400987) (lf 954855490180513816) (lf 1400987) (lf 1400987)) (node (lf 5973286937) (lf 8265060189303468556360) (lf 5973286937) (lf 5973286937))) (node (node (lf 7527046280383705464964) (lf 3178765) (lf 9002947957855609290808) (lf 7527046280383705464964)) (node (lf 90673421238057828838834188) (lf 864785690951942188) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 125358554316932) (lf 6420241642551826022428) (lf 125358554316932) (lf 125358554316932)) (node (lf 1843423) (lf 1062934733740933134) (lf 1843423) (lf 1843423))) (node (node (lf 117108525703317) (lf 3178809) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686313) (lf 1008918477656555596) (lf 11879686313) (lf 11879686313)) (node (lf 14027432139) (lf 1008900885806055468) (lf 14027432139) (lf 14027432139)) (node (lf 6912794663) (lf 1062950677531951160) (lf 6912794663) (lf 6912794663))) (node (node (lf 119307280507017) (lf 3514795) (lf 119307280507017) (lf 119307280507017)) (node (lf 93696104730989123407855638) (lf 900815592649981998) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564368595) (lf 8264961095818015064110) (lf 14564368595) (lf 14564368595)) (node (lf 16040960177) (lf 1153049057083326472) (lf 16040960177) (lf 16040960177))))) (node (node (node (node (lf 1138823) (lf 1153052362329948336) (lf 1153030365653811212) (lf 1138823)) (node (lf 990878240020267148) (lf 3539321) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1515577) (lf 1135007171320184886) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 7822284277342989189172) (lf 65426781003799) (lf 65426781003799))) (node (node (lf 110511187435657) (lf 141304224719037) (lf 7674593222366639472676) (lf 110511187435657)) (node (lf 101716705222823) (lf 783712101566103580) (lf 101716705222823) (lf 101716705222823)) (node (lf 12684992669) (lf 810731501045317656) (lf 12684992669) (lf 12684992669)) (node (lf 778315) (lf 698134917183275016) (lf 778315) (lf 778315))) (node (node (lf 114908697059469) (lf 3440927) (lf 9076861042636729712710) (lf 114908697059469)) (node (lf 61026184060967) (lf 864790095440904244) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933166964745) (lf 7527082315773431414812) (lf 48933166964745) (lf 48933166964745)) (node (lf 827459) (lf 936833944711200790) (lf 827459) (lf 827459))) (node (node (lf 3691175955) (lf 3293511) (lf 3691175955) (lf 3691175955)) (node (lf 8929043885775664726162) (lf 819738704729260056) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028197523471) (lf 109962437705800) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449976939) (lf 1107999867945271376) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 11074084997) (lf 68727329169461) (lf 7969822180245194080270) (lf 11074084997)) (node (lf 303139) (lf 11275624592) (lf 303139) (lf 303139)) (node (lf 101717107875993) (lf 963882480107700300) (lf 101717107875993) (lf 101717107875993)) (node (lf 135804116164807) (lf 9298023804341949300790) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 13624270987) (lf 17249050817) (lf 1153055656032239652) (lf 13624270987)) (node (lf 6789194545579406164104) (lf 963859940924637212) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1581121) (lf 7822320290746845429784) (lf 1581121) (lf 1581121)) (node (lf 6510321749) (lf 698136016963354636) (lf 6510321749) (lf 6510321749))) (node (node (lf 3422724115) (lf 3375405) (lf 9076897090125446414440) (lf 3422724115)) (node (lf 96218744414351) (lf 1008906378532118582) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595147913) (lf 9298023790048298139676) (lf 128106595147913) (lf 128106595147913)) (node (lf 1089999768121016482) (lf 1098968479434702884) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 963870386017198226) (lf 3178833) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 134702322573477) (lf 918820095554846748) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101206733) (lf 810742496161595436) (lf 15101206733) (lf 15101206733)) (node (lf 15906726093) (lf 140753327317100) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 2617434119) (lf 7986667575) (lf 9002749779680795328532) (lf 2617434119)) (node (lf 99517145063557) (lf 117657408553027) (lf 99517145063557) (lf 99517145063557)) (node (lf 1007667) (lf 6715317487938654404632) (lf 1007667) (lf 1007667)) (node (lf 6510288983) (lf 8265060184905422045248) (lf 6510288983) (lf 6510288983))) (node (node (lf 112710479093899) (lf 3449251) (lf 1153035865627951152) (lf 112710479093899)) (node (lf 1417261) (lf 117659019796566) (lf 1417261) (lf 1417261)) (node (lf 680003) (lf 9298167903037351002136) (lf 680003) (lf 680003)) (node (lf 14832803997) (lf 698139315632504846) (lf 14832803997) (lf 14832803997))) (node (node (lf 83417800140907063963435012) (lf 3195187) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 167130062790702) (lf 918844280247222339) (lf 167130062790702) (lf 167130062790702)) (node (lf 15772246155) (lf 8265096193911231774748) (lf 15772246155) (lf 15772246155)) (node (lf 16443547813) (lf 972874286937866288) (lf 16443547813) (lf 16443547813))) (node (node (lf 3825410069) (lf 3359067) (lf 3825410069) (lf 3825410069)) (node (lf 9002857884217955877012) (lf 783720902826508332) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 7822338316140471222316) (lf 14430134419) (lf 14430134419)) (node (lf 1648378493627121710) (lf 7969822176946659196936) (lf 1648378493627121710) (lf 1648378493627121710)))) (node (node (node (lf 9740205143286557491204) (lf 7852466233) (lf 7305739397988488773654) (lf 9740205143286557491204)) (node (lf 96218610196615) (lf 864780748853870616) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362575917) (lf 7084324427007554584600) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509769) (lf 8265105225299742343240) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 1171471) (lf 3326221) (lf 9076770962947600744504) (lf 1171471)) (node (lf 97318390243469) (lf 94563235029036) (lf 97318390243469) (lf 97318390243469)) (node (lf 43435608825863) (lf 7379472334386467536924) (lf 43435608825863) (lf 43435608825863)) (node (lf 6510321753) (lf 140747891392526) (lf 6510321753) (lf 6510321753))) (node (node (lf 99516339626117) (lf 3440955) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751733905) (lf 117653516173379) (lf 106114751733905) (lf 106114751733905)) (node (lf 130305886871693) (lf 963865989043896366) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257831) (lf 936857584546742342) (lf 15638257831) (lf 15638257831))) (node (node (lf 119309428007061) (lf 3342691) (lf 119309428007061) (lf 119309428007061)) (node (lf 135802102669491) (lf 963865987433283630) (lf 135802102669491) (lf 135802102669491)) (node (lf 14295916693) (lf 7822284274044454305838) (lf 14295916693) (lf 14295916693)) (node (lf 17248936145) (lf 8707502790911056789516) (lf 17248936145) (lf 17248936145)))))) (node (node (node (node (node (lf 155653) (lf 15906709681) (lf 6789140486433576091660) (lf 155653)) (node (lf 972878684850667656) (lf 3342697) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 100617327796375) (lf 900818891184865332) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368533) (lf 8265060175009817395246) (lf 14564368533) (lf 14564368533))) (node (node (lf 84122371432583) (lf 13872483031964266987576) (lf 1153022669743390742) (lf 84122371432583)) (node (lf 100617059360903) (lf 954852741401444376) (lf 100617059360903) (lf 100617059360903)) (node (lf 8389107765) (lf 7895981166252251250712) (lf 8389107765) (lf 8389107765)) (node (lf 119311307448473) (lf 8265105227498765598796) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 9961593105863866925062) (lf 3195157) (lf 9076861034940148318264) (lf 9961593105863866925062)) (node (lf 130304812884109) (lf 1008900880973979692) (lf 130304812884109) (lf 130304812884109)) (node (lf 118210990497927) (lf 8264916049926136627228) (lf 118210990497927) (lf 118210990497927)) (node (lf 141302345474265) (lf 792718756500865044) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 7822122132367603810436) (lf 3375425) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466419) (lf 1135023665269669972) (lf 1466419) (lf 1466419)) (node (lf 15906611405) (lf 1008905283852566580) (lf 15906611405) (lf 15906611405)) (node (lf 16577781927) (lf 1071965573368102982) (lf 16577781927) (lf 16577781927)))) (node (node (node (lf 1335443) (lf 16577896691) (lf 1153055654421626892) (lf 1335443)) (node (lf 1288081174635397134) (lf 3416479) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 4362543159) (lf 963875883037933632) (lf 4362543159) (lf 4362543159)) (node (lf 103367511405016791359471638) (lf 8265042163909842763828) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 7379454313395251101828) (lf 1139544861982818492) (lf 9002839860469435924516) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 864776894657355804) (lf 128104447402121) (lf 128104447402121)) (node (lf 4362592303) (lf 7084369463003828371480) (lf 4362592303) (lf 4362592303)) (node (lf 1810643) (lf 747682759421771784) (lf 1810643) (lf 1810643))) (node (node (lf 114908697043081) (lf 3195173) (lf 9003074071839315427408) (lf 114908697043081)) (node (lf 61026049777679) (lf 954862087988478004) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333745161) (lf 7084369465202851627036) (lf 57730333745161) (lf 57730333745161)) (node (lf 106994141370981130044981282) (lf 140747555692566) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5838921751) (lf 3391821) (lf 5838921751) (lf 5838921751)) (node (lf 64325255864341) (lf 954846693550620696) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 117659019165774) (lf 1712209) (lf 1712209)) (node (lf 16040943787) (lf 1071975468972752984) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 11074183301) (lf 139104664461493) (lf 8707800029585975410702) (lf 11074183301)) (node (lf 1466531) (lf 98966986424372) (lf 1466531) (lf 1466531)) (node (lf 7084382990303170461848) (lf 123154966773838) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 8191327264458147414166) (lf 8265105215404137693238) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 42334217674763) (lf 17249050817) (lf 9076861025044543668262) (lf 42334217674763)) (node (lf 8560118009301034107016) (lf 1134992876326379548) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115557171377) (lf 7822338305145354944536) (lf 106115557171377) (lf 106115557171377)) (node (lf 8389369941) (lf 792718755963994124) (lf 8389369941) (lf 8389369941))) (node (node (lf 12013723795) (lf 3522861) (lf 1153056760375722092) (lf 12013723795)) (node (lf 131404458745999) (lf 105564055650368) (lf 131404458745999) (lf 131404458745999)) (node (lf 14564270217) (lf 8265042150715703230492) (lf 14564270217) (lf 14564270217)) (node (lf 7852630117) (lf 936839992360697894) (lf 7852630117) (lf 7852630117))) (node (node (lf 1677910037) (lf 3391829) (lf 1677910037) (lf 1677910037)) (node (lf 101716973625493) (lf 1134992877669023772) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027399313) (lf 7527136367765052981292) (lf 14027399313) (lf 14027399313)) (node (lf 15906676909) (lf 9002650693891923230728) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 11208302727) (lf 16577781943) (lf 7969822183543728963604) (lf 11208302727)) (node (lf 125906229436549) (lf 138548129792067) (lf 125906229436549) (lf 125906229436549)) (node (lf 1548459) (lf 7822122132363240767512) (lf 1548459) (lf 1548459)) (node (lf 53332287332425) (lf 1135012667535769664) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 112710479126669) (lf 3178761) (lf 9076861030542101807152) (lf 112710479126669)) (node (lf 59926672416805) (lf 783720904101576748) (lf 59926672416805) (lf 59926672416805)) (node (lf 15369576581) (lf 864783497901375516) (lf 15369576581) (lf 15369576581)) (node (lf 6510338135) (lf 792711607997562894) (lf 6510338135) (lf 6510338135))) (node (node (lf 99516071190675) (lf 3506485) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318524493969) (lf 1008916278633300040) (lf 97318524493969) (lf 97318524493969)) (node (lf 59928820162573) (lf 783720904437121068) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047274567) (lf 1098975074356985904) (lf 7047274567) (lf 7047274567))) (node (node (lf 5972893705) (lf 3539291) (lf 5972893705) (lf 5972893705)) (node (lf 65424767508519) (lf 918828891647868972) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610133) (lf 9298122878036193493036) (lf 64327403610133) (lf 64327403610133)) (node (lf 16040911023) (lf 7969885227341442498568) (lf 16040911023) (lf 16040911023))))) (node (node (node (node (lf 155659) (lf 17248886993) (lf 1153011673955860492) (lf 155659)) (node (lf 1269899) (lf 3342703) (lf 1269899) (lf 1269899)) (node (lf 135801968320663) (lf 963869285968166964) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443416725) (lf 9298167915131978907694) (lf 16443416725) (lf 16443416725))) (node (node (lf 110511187370119) (lf 2072701) (lf 9076770944255903072278) (lf 110511187370119)) (node (lf 8486285992611741450374) (lf 1008895936929988632) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953559221) (lf 783709903281045528) (lf 12953559221) (lf 12953559221)) (node (lf 977398781112287384) (lf 1135030259721961550) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 79174434898054) (lf 3277079) (lf 7969930297422576746566) (lf 79174434898054)) (node (lf 8707709976289488486540) (lf 864786790463569966) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1035945575462789254) (lf 7084333436405832597532) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1153045214564942040) (lf 1062934734143586324) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7822230220957885309060) (lf 3506497) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 92487031301390908245950482) (lf 1135030262339436640) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523139655) (lf 1008906383364194358) (lf 44535523139655) (lf 44535523139655)) (node (lf 1621353597059760200) (lf 140750776918086) (lf 1621353597059760200) (lf 1621353597059760200)))) (node (node (node (lf 1409359877) (lf 16577880243) (lf 7674584203072756809742) (lf 1409359877)) (node (lf 532505) (lf 3539325) (lf 532505) (lf 532505)) (node (lf 4362543129) (lf 109960827093064) (lf 4362543129) (lf 4362543129)) (node (lf 135804250415315) (lf 8265105214304626065460) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 1138699) (lf 140753999085790) (lf 8560226089090658467876) (lf 1138699)) (node (lf 101716168319113) (lf 900805692213452828) (lf 101716168319113) (lf 101716168319113)) (node (lf 516143) (lf 7527136356769936703512) (lf 516143) (lf 516143)) (node (lf 1827019) (lf 972862740790706184) (lf 1827019) (lf 1827019))) (node (node (lf 936828446616682632) (lf 3326245) (lf 9003056061838852423768) (lf 936828446616682632)) (node (lf 97318524510375) (lf 1135006073083625524) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638012103) (lf 9297978754052024352796) (lf 15638012103) (lf 15638012103)) (node (lf 1876131) (lf 891802896575283236) (lf 1876131) (lf 1876131))) (node (node (lf 100615582834823) (lf 3539277) (lf 100615582834823) (lf 100615582834823)) (node (lf 93091568025198314593337364) (lf 92369446895644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395977) (lf 1008923975550238806) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792478765) (lf 1099005862830047336) (lf 68726792478765) (lf 68726792478765)))) (node (node (node (lf 1006706695) (lf 1135041812513980596) (lf 9003074035555431710734) (lf 1006706695)) (node (lf 10773132750418740527108) (lf 109962102702152) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 864792845495894168) (lf 1008923973939626070) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9076798001593970114710) (lf 7822320312737077985344) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 9887797112474035109892) (lf 3187075) (lf 8707691961886615994416) (lf 9887797112474035109892)) (node (lf 11745468587) (lf 100066832859171) (lf 11745468587) (lf 11745468587)) (node (lf 9445602264933595545776) (lf 954846689524039704) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8389369885) (lf 972862741059141644) (lf 8389369885) (lf 8389369885))) (node (node (lf 29139004465171) (lf 3506479) (lf 29139004465171) (lf 29139004465171)) (node (lf 8781505959783715651726) (lf 963875884313002048) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107668906121) (lf 8265060165114212745244) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443580645) (lf 1071947981182058534) (lf 16443580645) (lf 16443580645))) (node (node (lf 1677910025) (lf 3539285) (lf 1677910025) (lf 1677910025)) (node (lf 134702859460773) (lf 109962438246472) (lf 134702859460773) (lf 134702859460773)) (node (lf 7718215763) (lf 8265006130714777223212) (lf 7718215763) (lf 7718215763)) (node (lf 130307497500845) (lf 8781325793804024987656) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 13355835527) (lf 7986913369) (lf 9076861015148939018260) (lf 13355835527)) (node (lf 8412526040113556504708) (lf 774708756306296856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564827) (lf 819747501359153176) (lf 1564827) (lf 1564827)) (node (lf 5973385241) (lf 8265105220901695832128) (lf 5973385241) (lf 5973385241))) (node (node (lf 112711552966797) (lf 3293449) (lf 9076689898154307928120) (lf 112711552966797)) (node (lf 90671650296583557193433100) (lf 819749701120606252) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 116561924391044) (lf 963862689703706652) (lf 116561924391044) (lf 116561924391044)) (node (lf 778327) (lf 936833944174329870) (lf 778327) (lf 778327))) (node (node (lf 117110136283283) (lf 3424567) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702673) (lf 112155421147203) (lf 11879702673) (lf 11879702673)) (node (lf 100344827939109294114947084) (lf 918828893258481708) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927719) (lf 891813891691561016) (lf 7449927719) (lf 7449927719))) (node (node (lf 101715094462613) (lf 3440993) (lf 101715094462613) (lf 101715094462613)) (node (lf 65424633159703) (lf 1008900884195442732) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308436063486623764) (lf 8264952088618760306734) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16040960233) (lf 8560226073697495678984) (lf 16040960233) (lf 16040960233))))) (node (node (node (node (lf 1138821) (lf 1153052362330144976) (lf 9002803818478277361676) (lf 1138821)) (node (lf 10478164998020038557708) (lf 3408249) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 9076626847213796245654) (lf 900819990696493110) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 7379562419573154644020) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 110510650499205) (lf 14020088513050138345532) (lf 9076897045045469675542) (lf 110510650499205)) (node (lf 101716168335525) (lf 92369916755996) (lf 101716168335525) (lf 101716168335525)) (node (lf 12685058221) (lf 7084360455804573614104) (lf 12685058221) (lf 12685058221)) (node (lf 761939) (lf 96767426125872) (lf 761939) (lf 761939))) (node (node (lf 95667109314694) (lf 3522845) (lf 8560262136579375169606) (lf 95667109314694)) (node (lf 26941189349415) (lf 95668451000366) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874311) (lf 6715425576528734748700) (lf 57729796874311) (lf 57729796874311)) (node (lf 843877) (lf 747682760361295894) (lf 843877) (lf 843877))) (node (node (lf 3691192343) (lf 3211591) (lf 3691192343) (lf 3691192343)) (node (lf 12282388627) (lf 774702708455473176) (lf 12282388627) (lf 12282388627)) (node (lf 61028331806735) (lf 963875884648546368) (lf 61028331806735) (lf 61028331806735)) (node (lf 128108474212521) (lf 1071971070926241872) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 2483200005) (lf 8389566549) (lf 9002803819577788989454) (lf 2483200005)) (node (lf 6509797401) (lf 83572547936280) (lf 6509797401) (lf 6509797401)) (node (lf 101717107974297) (lf 1135017066924834888) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804250415303) (lf 864791189248278582) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 11476770955) (lf 135255903944894) (lf 9076734923155465437220) (lf 11476770955)) (node (lf 128105521225897) (lf 85767142006812) (lf 128105521225897) (lf 128105521225897)) (node (lf 12819292335) (lf 8265006119719660945432) (lf 12819292335) (lf 12819292335)) (node (lf 1663131) (lf 1098963530357309448) (lf 1663131) (lf 1663131))) (node (node (lf 936845489248239752) (lf 3260711) (lf 9076897081329353392216) (lf 936845489248239752)) (node (lf 131403519221927) (lf 918834384642531382) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912455614601) (lf 7822284264148849655836) (lf 114912455614601) (lf 114912455614601)) (node (lf 1990891) (lf 1044925283906158628) (lf 1990891) (lf 1990891))) (node (node (lf 118209782145159) (lf 3457359) (lf 118209782145159) (lf 118209782145159)) (node (lf 101716973740181) (lf 819740903752515612) (lf 101716973740181) (lf 101716973740181)) (node (lf 1513262256791060552) (lf 8264925065921484406828) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13429720636300764741676) (lf 1099008061853302892) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 1543626759) (lf 2023543) (lf 1153055654555844622) (lf 1543626759)) (node (lf 99517413531813) (lf 9664315459) (lf 99517413531813) (lf 99517413531813)) (node (lf 516147) (lf 6346382606463792283672) (lf 516147) (lf 516147)) (node (lf 5973401685) (lf 918839882334961728) (lf 5973401685) (lf 5973401685))) (node (node (lf 95117487743115) (lf 3318163) (lf 1153030368069730352) (lf 95117487743115)) (node (lf 15772016811) (lf 112161461657676) (lf 15772016811) (lf 15772016811)) (node (lf 1153027620096901296) (lf 9298113859841822457880) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15101304989) (lf 1098963530625744908) (lf 15101304989) (lf 15101304989))) (node (node (lf 46732801155093) (lf 3244337) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622125) (lf 1008911876090257472) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302214667) (lf 1008892084881047580) (lf 5302214667) (lf 5302214667)) (node (lf 1941733) (lf 828759098861748272) (lf 1941733) (lf 1941733))) (node (node (lf 48929945346057) (lf 3473751) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002857885867424759972) (lf 117659019640918) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 7822320301741961707564) (lf 16309199059) (lf 16309199059)) (node (lf 61029808201775) (lf 7674638242969750470664) (lf 61029808201775) (lf 61029808201775)))) (node (node (node (lf 7305658333200028598407) (lf 7986683961) (lf 7674638250666331865110) (lf 7305658333200028598407)) (node (lf 10847144912192639614982) (lf 810731500307120152) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 855787295240175770) (lf 963862689435271192) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 123709622509781) (lf 963880277192065096) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 7527046286980976582794) (lf 3195149) (lf 1153035866164822072) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 900814494413422636) (lf 97318390292621) (lf 97318390292621)) (node (lf 1630279) (lf 6641602571436743295004) (lf 1630279) (lf 1630279)) (node (lf 1827031) (lf 1071941932995690510) (lf 1827031) (lf 1827031))) (node (node (lf 99516071190661) (lf 3277113) (lf 99516071190661) (lf 99516071190661)) (node (lf 106114751766673) (lf 1008918473160097859) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724082829) (lf 819750800967778350) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040927463) (lf 1098979474550980664) (lf 16040927463) (lf 16040927463))) (node (node (lf 119309428007063) (lf 3162467) (lf 119309428007063) (lf 119309428007063)) (node (lf 93696104703966975552176150) (lf 918829991159496750) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704738771155) (lf 7379562416274619760686) (lf 134704738771155) (lf 134704738771155)) (node (lf 17248936169) (lf 9076861008551869251592) (lf 17248936169) (lf 17248936169))))) (node (node (node (node (lf 1204359) (lf 1153052362061512880) (lf 1153040261258608652) (lf 1204359)) (node (lf 990895282651873428) (lf 3187075) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35737953558581) (lf 900825488254632000) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 7896071253637961613364) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 110512261177481) (lf 1153060609204256988) (lf 7674638258362913259556) (lf 110512261177481)) (node (lf 97318121824393) (lf 810737553593761820) (lf 97318121824393) (lf 97318121824393)) (node (lf 16980091053) (lf 7822230218754297856024) (lf 16980091053) (lf 16980091053)) (node (lf 680011) (lf 698136016694919176) (lf 680011) (lf 680011))) (node (node (lf 97316511015049) (lf 3473695) (lf 1153055658313941062) (lf 97316511015049)) (node (lf 61027123601455) (lf 864790088998453300) (lf 61027123601455) (lf 61027123601455)) (node (lf 57729259986953) (lf 7822230220953321111580) (lf 57729259986953) (lf 57729259986953)) (node (lf 827427) (lf 972862741730230294) (lf 827427) (lf 827427))) (node (node (lf 5838659603) (lf 3342663) (lf 5838659603) (lf 5838659603)) (node (lf 1482805) (lf 864774701003046936) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465414) (lf 963880282695057480) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960235) (lf 140751448268880) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 1122437) (lf 139104664576213) (lf 9002839848374808018958) (lf 1122437)) (node (lf 319523) (lf 94568939913260) (lf 319523) (lf 319523)) (node (lf 106115288703145) (lf 1008918476381487180) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804653068487) (lf 8265042165009354391606) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 7453250302387237781643) (lf 2105569) (lf 7674638259462424887334) (lf 7453250302387237781643)) (node (lf 8560118009301034123428) (lf 963856087936163868) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 4362575921) (lf 7896107267041817853976) (lf 4362575921) (lf 4362575921)) (node (lf 6510321741) (lf 698139315498287116) (lf 6510321741) (lf 6510321741))) (node (node (lf 5570207763) (lf 3391789) (lf 1153055660595642472) (lf 5570207763)) (node (lf 131403384971431) (lf 1135007169977540662) (lf 131403384971431) (lf 131403384971431)) (node (lf 14564335817) (lf 7527172387765978988572) (lf 14564335817) (lf 14564335817)) (node (lf 1876069) (lf 1107975678689460260) (lf 1876069) (lf 1876069))) (node (node (lf 7896026202252887867526) (lf 3244369) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 134702322573461) (lf 85771571281948) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556881) (lf 8264952087519248678956) (lf 123709085556881) (lf 123709085556881)) (node (lf 15906726061) (lf 1099009161364930670) (lf 15906726061) (lf 15906726061)))) (node (node (node (lf 4764917767) (lf 16577880279) (lf 1153011674492731412) (lf 4764917767)) (node (lf 125906229469349) (lf 123154966773795) (lf 125906229469349) (lf 125906229469349)) (node (lf 1007659) (lf 7084252369413516525592) (lf 1007659) (lf 1007659)) (node (lf 53332287348761) (lf 9298077853035035983936) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 86321394720901) (lf 3482023) (lf 9002983982254581809200) (lf 86321394720901)) (node (lf 26941055131685) (lf 123156577935456) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295867593) (lf 774711505353801756) (lf 14295867593) (lf 14295867593)) (node (lf 16980353229) (lf 698140415144149006) (lf 16980353229) (lf 16980353229))) (node (node (lf 83418980732527781374738436) (lf 3375413) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 167130062790700) (lf 109962102161480) (lf 167130062790700) (lf 167130062790700)) (node (lf 128656552321162) (lf 9298113862040845713436) (lf 128656552321162) (lf 128656552321162)) (node (lf 1876133) (lf 1044931880975925296) (lf 1876133) (lf 1876133))) (node (node (lf 5972893717) (lf 3391835) (lf 5972893717) (lf 5972893717)) (node (lf 9002857885867424645268) (lf 810742500590780460) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1089988771796639890) (lf 8265060173910305767468) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1648378493358686254) (lf 8781478916191355863048) (lf 1648378493358686254) (lf 1648378493358686254)))) (node (node (node (lf 1188989884648439812) (lf 7047159865) (lf 7969822184643240591382) (lf 1188989884648439812)) (node (lf 127005338443943) (lf 864774695835664408) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362575901) (lf 7379472332187444281368) (lf 4362575901) (lf 4362575901)) (node (lf 123709622509721) (lf 9298167929425630068808) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 3154239499) (lf 3162383) (lf 9003056044246666379320) (lf 3154239499)) (node (lf 130304007577741) (lf 954857684640227372) (lf 130304007577741) (lf 130304007577741)) (node (lf 98530627489893313900199942) (lf 7527046286976412385308) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510288977) (lf 140747018821646) (lf 6510288977) (lf 6510288977))) (node (node (lf 117108525670533) (lf 3473723) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953460905) (lf 123151745400899) (lf 12953460905) (lf 12953460905)) (node (lf 14832771277) (lf 1008901985317683246) (lf 14832771277) (lf 14832771277)) (node (lf 16577847527) (lf 936857582399258694) (lf 16577847527) (lf 16577847527))) (node (node (lf 119309428007049) (lf 3178857) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015777091751) (lf 1008901983707070510) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832836821) (lf 8265006131814288850990) (lf 14832836821) (lf 14832836821)) (node (lf 17248936113) (lf 1152999579327774732) (lf 17248936113) (lf 17248936113)))))) (node (node (node (node (node (lf 286725) (lf 17248919761) (lf 7674584201973245181964) (lf 286725)) (node (lf 972878684850651272) (lf 3195245) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 135801968418983) (lf 918833289694380084) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704738771093) (lf 1008901980485697582) (lf 134704738771093) (lf 134704738771093))) (node (node (lf 92918464454791) (lf 1693418338057388088) (lf 9002947939163911618582) (lf 92918464454791)) (node (lf 127005875364007) (lf 954846689523949592) (lf 127005875364007) (lf 127005875364007)) (node (lf 4094009373) (lf 8264916047727113371672) (lf 4094009373) (lf 4094009373)) (node (lf 123709622395033) (lf 9298167931624653324364) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 96216999387275) (lf 3277077) (lf 9003083065844430651448) (lf 96216999387275)) (node (lf 6936768500368374268044) (lf 1135001675037114412) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 126458200129735) (lf 9297933718055750565916) (lf 126458200129735) (lf 126458200129735)) (node (lf 141302345441489) (lf 891797948303196180) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 7822230220957885309074) (lf 3408193) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3691421747) (lf 1135023662652096579) (lf 3691421747) (lf 3691421747)) (node (lf 14832738445) (lf 1135006073419169844) (lf 14832738445) (lf 14832738445)) (node (lf 15503777959) (lf 1098987171132375110) (lf 15503777959) (lf 15503777959)))) (node (node (node (lf 729663413244969092) (lf 16443662547) (lf 6493920524759159963662) (lf 729663413244969092)) (node (lf 237593) (lf 3441021) (lf 237593) (lf 237593)) (node (lf 3825655833) (lf 1008911879311720512) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215052822) (lf 8265060178308352278580) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 7379454317793297612932) (lf 17249001711) (lf 1153022670682914852) (lf 7379454317793297612932)) (node (lf 101716705222821) (lf 864780749122306076) (lf 101716705222821) (lf 101716705222821)) (node (lf 532543) (lf 7379517368183718068248) (lf 532543) (lf 532543)) (node (lf 1810635) (lf 792718755695558664) (lf 1810635) (lf 1810635))) (node (node (lf 114910844559501) (lf 3227941) (lf 9076861048134287851600) (lf 114910844559501)) (node (lf 91276186993368266130636814) (lf 954862082686738484) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12101460473106039095304) (lf 7379517370382741323804) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1892581) (lf 747687708499165220) (lf 1892581) (lf 1892581))) (node (node (lf 84023517546404981246148614) (lf 3440973) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33538661720085) (lf 963853892805378072) (lf 33538661720085) (lf 33538661720085)) (node (lf 44535523156041) (lf 123156577386574) (lf 44535523156041) (lf 44535523156041)) (node (lf 1071986469458493610) (lf 140751984877656) (lf 1071986469458493610) (lf 1071986469458493610)))) (node (node (node (lf 1220741) (lf 139104664330421) (lf 9002983963562884136974) (lf 1220741)) (node (lf 1351717) (lf 98965710725172) (lf 1351717) (lf 1351717)) (node (lf 864792845495992488) (lf 963886878154211412) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9076798002144061571222) (lf 9298167919530025418806) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 42334217674757) (lf 141304224555201) (lf 1153052357631524902) (lf 42334217674757)) (node (lf 1400875) (lf 94569275613228) (lf 1400875) (lf 1400875)) (node (lf 141300197728441) (lf 7896125281440327368728) (lf 141300197728441) (lf 141300197728441)) (node (lf 6241820701) (lf 828747552983023628) (lf 6241820701) (lf 6241820701))) (node (node (lf 7748434236364146507923) (lf 3359023) (lf 1153055660998295662) (lf 7748434236364146507923)) (node (lf 7010555477762724118670) (lf 105558351306816) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15638012041) (lf 9298059818845317169180) (lf 15638012041) (lf 15638012041)) (node (lf 7315693605) (lf 972868789379727398) (lf 7315693605) (lf 7315693605))) (node (node (lf 13745439023113) (lf 3424597) (lf 13745439023113) (lf 13745439023113)) (node (lf 134702591025317) (lf 94569275457580) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206673) (lf 864785691690139692) (lf 15101206673) (lf 15101206673)) (node (lf 16980484301) (lf 6789068426640514777096) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 13355786375) (lf 16577650871) (lf 9002839851673342902292) (lf 13355786375)) (node (lf 6641602578041397330052) (lf 734172511369134104) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548443) (lf 7895909108658213191704) (lf 1548443) (lf 1548443)) (node (lf 6510288981) (lf 7896161332227578953792) (lf 6510288981) (lf 6510288981))) (node (node (lf 112711552868493) (lf 3211529) (lf 1153052358302613552) (lf 112711552868493)) (node (lf 59926672416781) (lf 783720897659125804) (lf 59926672416781) (lf 59926672416781)) (node (lf 15369674957) (lf 900812294920405020) (lf 15369674957) (lf 15369674957)) (node (lf 6510338127) (lf 828747553117241358) (lf 6510338127) (lf 6510338127))) (node (node (lf 117108257235091) (lf 3522869) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702697) (lf 1008916274136809539) (lf 11879702697) (lf 11879702697)) (node (lf 12249124504285802504266) (lf 810742502201393196) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7047274535) (lf 1107982275759226928) (lf 7047274535) (lf 7047274535))) (node (node (lf 5973155865) (lf 3318163) (lf 5973155865) (lf 5973155865)) (node (lf 65424767508503) (lf 94567664304172) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308438262711230546) (lf 9298167914032467279916) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1958063) (lf 8560181037701221892104) (lf 1958063) (lf 1958063))))) (node (node (node (node (lf 286739) (lf 17248886961) (lf 7305658327697637818380) (lf 286739)) (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (node (lf 7010591510958326464662) (lf 1008905282241953844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9003002018649834406036) (lf 7084369478396991160372) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 110512261111943) (lf 14020088513050675347548) (lf 1153040261929697302) (lf 110512261111943)) (node (lf 8486322021408760414342) (lf 1008889885857701912) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953559213) (lf 7822203197156533583896) (lf 12953559213) (lf 12953559213)) (node (lf 1008925627905540248) (lf 8265105231896812109908) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 783705509597364358) (lf 3440925) (lf 8560226107782356140102) (lf 783705509597364358)) (node (lf 8707709974640019669132) (lf 900815593925050414) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 126458200121478) (lf 7379481341585722294300) (lf 126458200121478) (lf 126458200121478)) (node (lf 1153045214564942032) (lf 1071941933398343700) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1237015) (lf 3522881) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 1135030259721961539) (lf 12282405043) (lf 12282405043)) (node (lf 44535523139599) (lf 900825489865244736) (lf 44535523139599) (lf 44535523139599)) (node (lf 15638257833) (lf 972891879123910736) (lf 15638257833) (lf 15638257833)))) (node (node (node (lf 2483101701) (lf 1108019665060905138) (lf 8781388847497343172622) (lf 2483101701)) (node (lf 794649) (lf 3383707) (lf 794649) (lf 794649)) (node (lf 11511056563710617616408) (lf 954873081829687368) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 119311441748119) (lf 9298167918430513791028) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 1006739467) (lf 140753999085758) (lf 8707800041680603316260) (lf 1006739467)) (node (lf 128105521160357) (lf 918823944650850332) (lf 128105521160357) (lf 128105521160357)) (node (lf 12953575607) (lf 864774696573861912) (lf 12953575607) (lf 12953575607)) (node (lf 1826971) (lf 1044920334828765192) (lf 1826971) (lf 1826971))) (node (node (lf 7674638247921714299016) (lf 3162407) (lf 9076843038133824847960) (lf 7674638247921714299016)) (node (lf 97318524510351) (lf 1135006070465912884) (lf 97318524510351) (lf 97318524510351)) (node (lf 13490512009) (lf 7379562406379015110684) (lf 13490512009) (lf 13490512009)) (node (lf 1925351) (lf 936838892849070116) (lf 1925351) (lf 1925351))) (node (node (lf 118207768879239) (lf 3359055) (lf 118207768879239) (lf 118207768879239)) (node (lf 93091568025196665124454420) (lf 774704907478728732) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12396644407632502292552) (lf 1135030262674980960) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 59930564993069) (lf 1108013062084804712) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 1543577607) (lf 1135041812513849524) (lf 9076861011850404134926) (lf 1543577607)) (node (lf 10773348927599370608674) (lf 112161125957708) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 864792845361676440) (lf 1135024763506229334) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1777753) (lf 7896107289032050409536) (lf 1777753) (lf 1777753))) (node (node (lf 9887797121270128132100) (lf 3195139) (lf 9002839867066505691184) (lf 9887797121270128132100)) (node (lf 11611234443) (lf 100066833752118) (lf 11611234443) (lf 11611234443)) (node (lf 1153027620231151800) (lf 1008889885857792024) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101305045) (lf 1044920335097200652) (lf 15101305045) (lf 15101305045))) (node (node (lf 46732801122323) (lf 3522863) (lf 46732801122323) (lf 46732801122323)) (node (lf 8781505959783715618958) (lf 963875879145463872) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8560262142083443769480) (lf 9298077833243826683932) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908965) (lf 1098969578946330662) (lf 1908965) (lf 1908965))) (node (node (lf 3825410071) (lf 3359063) (lf 3825410071) (lf 3825410071)) (node (lf 134702859460757) (lf 112161461502028) (lf 134702859460757) (lf 134702859460757)) (node (lf 5704933395) (lf 9298023798844391161900) (lf 5704933395) (lf 5704933395)) (node (lf 9298226494919463764140) (lf 9002686722688942260232) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 11208417415) (lf 7986913337) (lf 1153055654958497812) (lf 11208417415)) (node (lf 1368103) (lf 783709901133471768) (lf 1368103) (lf 1368103)) (node (lf 1466539) (lf 864783497632940056) (lf 1466539) (lf 1466539)) (node (lf 6510288969) (lf 9298122889031309770816) (lf 6510288969) (lf 6510288969))) (node (node (lf 6346382602072256233604) (lf 3326217) (lf 1153030368606601272) (lf 6346382602072256233604)) (node (lf 90673421238059478307651620) (lf 819749694678155308) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 125358017413252) (lf 1008898685977493532) (lf 125358017413252) (lf 125358017413252)) (node (lf 778319) (lf 972862741193359374) (lf 778319) (lf 778319))) (node (node (lf 86321931657349) (lf 3506487) (lf 86321931657349) (lf 86321931657349)) (node (lf 106114751766697) (lf 954875276826345539) (lf 106114751766697) (lf 106114751766697)) (node (lf 12249124504285601153036) (lf 94569274916908) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7986798663) (lf 936849887965347896) (lf 7986798663) (lf 7986798663))) (node (node (lf 119307280507029) (lf 3473761) (lf 119307280507029) (lf 119307280507029)) (node (lf 93694038668630720082395158) (lf 810743600102408238) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12544308438262509879316) (lf 7379517380278345973806) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17248936173) (lf 1153035862943596552) (lf 17248936173) (lf 17248936173))))) (node (node (node (node (lf 1204357) (lf 1153052362330144944) (lf 1153018271025725452) (lf 1204357)) (node (lf 121506572181645) (lf 3424633) (lf 121506572181645) (lf 121506572181645)) (node (lf 9076653869361651826838) (lf 918834389206007862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254295) (lf 7527136372163099492404) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 92919001325701) (lf 114852565098911132447113276) (lf 1153055655092715542) (lf 92919001325701)) (node (lf 92919941079177) (lf 774708756574732316) (lf 92919941079177) (lf 92919941079177)) (node (lf 12685058205) (lf 7379508360984463310872) (lf 12685058205) (lf 12685058205)) (node (lf 761931) (lf 129752774959212) (lf 761931) (lf 761931))) (node (node (lf 79724190736521) (lf 3359007) (lf 1153040265150922822) (lf 79724190736521)) (node (lf 61026184060971) (lf 1008901984982138926) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535120453641) (lf 7084360458003596869660) (lf 44535120453641) (lf 44535120453641)) (node (lf 876645) (lf 792718756635082774) (lf 876645) (lf 876645))) (node (node (lf 5838675991) (lf 3227975) (lf 5838675991) (lf 5838675991)) (node (lf 16308953267) (lf 783709907710230552) (lf 16308953267) (lf 16308953267)) (node (lf 43435743043599) (lf 1008911880922333248) (lf 43435743043599) (lf 43435743043599)) (node (lf 15638012073) (lf 1098992668690514000) (lf 15638012073) (lf 15638012073)))) (node (node (node (lf 9463472261) (lf 8389566517) (lf 1153018271159943182) (lf 9463472261)) (node (lf 6510092317) (lf 89620667826204) (lf 6510092317) (lf 6510092317)) (node (lf 106115288719529) (lf 112159850348620) (lf 106115288719529) (lf 106115288719529)) (node (lf 119311441649815) (lf 7822284278442500816950) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 13624254603) (lf 2105597) (lf 1153035864822644772) (lf 13624254603)) (node (lf 128104984289417) (lf 954852741669879836) (lf 128104984289417) (lf 128104984289417)) (node (lf 1564855) (lf 9298023787849274884120) (lf 1564855) (lf 1564855)) (node (lf 999920077649821850) (lf 1107970729612066824) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 1204243) (lf 3309863) (lf 1153055659521900632) (lf 1204243)) (node (lf 105015240155279) (lf 954863182198366262) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107668906183) (lf 7896071240443822080028) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925283) (lf 1062939682415673380) (lf 1925283) (lf 1925283))) (node (node (lf 819738705199775878) (lf 3490127) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 134702591025331) (lf 864776900026302492) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709085556937) (lf 7084360466799689891884) (lf 123709085556937) (lf 123709085556937)) (node (lf 13429788191944845393964) (lf 1108015261108060268) (lf 13429788191944845393964) (lf 13429788191944845393964)))) (node (node (node (lf 2617368583) (lf 7986896951) (lf 9002686729286012026900) (lf 2617368583)) (node (lf 95119098552453) (lf 116557896908835) (lf 95119098552453) (lf 95119098552453)) (node (lf 516139) (lf 6420169582758764707864) (lf 516139) (lf 516139)) (node (lf 48934106603545) (lf 7822338327135587500096) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 112709673787531) (lf 3326211) (lf 9002947953457562779696) (lf 112709673787531)) (node (lf 15771984011) (lf 11275624526) (lf 15771984011) (lf 15771984011)) (node (lf 581699) (lf 8265105198911463276568) (lf 581699) (lf 581699)) (node (lf 14832804045) (lf 1107970729880502284) (lf 14832804045) (lf 14832804045))) (node (node (lf 46732801187861) (lf 3309873) (lf 46732801187861) (lf 46732801187861)) (node (lf 1369129474381430828) (lf 1135012670153392192) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15772262603) (lf 1134992876326469660) (lf 15772262603) (lf 15772262603)) (node (lf 15906676901) (lf 891809493645049904) (lf 15906676901) (lf 15906676901))) (node (node (lf 48932092846103) (lf 3490135) (lf 48932092846103) (lf 48932092846103)) (node (lf 9002857885867424759956) (lf 123156577779808) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 7896107278036934131756) (lf 14295916691) (lf 14295916691)) (node (lf 1648378493627318318) (lf 9002803816279254106120) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 1122313) (lf 7852597337) (lf 9002803823975835500566) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 819744752580083736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1548349) (lf 1008898685709058072) (lf 1548349) (lf 1548349)) (node (lf 119311441764553) (lf 1008916274136858696) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 7527046286980775231620) (lf 3244301) (lf 8560262128882793775160) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 918828892922937388) (lf 95119232770189) (lf 95119232770189)) (node (lf 47834058006599) (lf 6715389547731715719196) (lf 47834058006599) (lf 47834058006599)) (node (lf 1843297) (lf 1098963530759962638) (lf 1843297) (lf 1843297))) (node (node (lf 117108257235077) (lf 3359035) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953460909) (lf 1135019264605519939) (lf 12953460909) (lf 12953460909)) (node (lf 15906480331) (lf 900815594260594734) (lf 15906480331) (lf 15906480331)) (node (lf 16577798375) (lf 140749837656120) (lf 16577798375) (lf 16577798375))) (node (node (lf 101715094446217) (lf 3195235) (lf 101715094446217) (lf 101715094446217)) (node (lf 93696104730989123407757334) (lf 95667175931950) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307530389) (lf 7527136368864564609070) (lf 119311307530389) (lf 119311307530389)) (node (lf 16040927441) (lf 1153055654153191432) (lf 16040927441) (lf 16040927441))))) (node (node (node (node (lf 1335431) (lf 1153051262549885104) (lf 1153049057351761932) (lf 1335431)) (node (lf 990895282651873420) (lf 3219847) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 31339772813337) (lf 918839886764146752) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038939215151174) (lf 8265006135112823734324) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 110512261243017) (lf 1153060609204256956) (lf 9002803831672416895012) (lf 110512261243017)) (node (lf 128104984289447) (lf 810733699330375708) (lf 128104984289447) (lf 128104984289447)) (node (lf 16980091037) (lf 7896017195049270280216) (lf 16980091037) (lf 16980091037)) (node (lf 1007699) (lf 698139315229851656) (lf 1007699) (lf 1007699))) (node (node (lf 114908697059465) (lf 3490079) (lf 8560262142076933308496) (lf 114908697059465)) (node (lf 61026184060943) (lf 900818886352986164) (lf 61026184060943) (lf 61026184060943)) (node (lf 57730333810761) (lf 7896017197248293535772) (lf 57730333810761) (lf 57730333810761)) (node (lf 876647) (lf 1044920335768289302) (lf 876647) (lf 876647))) (node (node (lf 47832446984211) (lf 3424585) (lf 47832446984211) (lf 47832446984211)) (node (lf 29140480991253) (lf 900803498022076440) (lf 29140480991253) (lf 29140480991253)) (node (lf 100948774286038799349235726) (lf 1008916278968844360) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726091) (lf 140751448006736) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 10000375941) (lf 139104664576181) (lf 1153022669206519822) (lf 10000375941)) (node (lf 1351843) (lf 94567664214060) (lf 1351843) (lf 1351843)) (node (lf 106115288703129) (lf 1135019265948090444) (lf 106115288703129) (lf 106115288703129)) (node (lf 122609976533143) (lf 8265060179407863906358) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 1155085) (lf 2105537) (lf 9002803832771928522790) (lf 1155085)) (node (lf 8560081976655523119240) (lf 1008895937198424092) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 4362543153) (lf 8265042148516679974936) (lf 4362543153) (lf 4362543153)) (node (lf 8389402717) (lf 698140415009931276) (lf 8389402717) (lf 8389402717))) (node (node (lf 10134659219) (lf 3440941) (lf 9076870070726705397868) (lf 10134659219)) (node (lf 105015105872015) (lf 900825489529700416) (lf 105015105872015) (lf 105015105872015)) (node (lf 15638077641) (lf 900805692616146972) (lf 15638077641) (lf 15638077641)) (node (lf 7315726437) (lf 140748495478820) (lf 7315726437) (lf 7315726437))) (node (node (lf 963870386017198214) (lf 3342673) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 103916265447589) (lf 954848892573876252) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027432081) (lf 7084369473998944649260) (lf 14027432081) (lf 14027432081)) (node (lf 139104127639725) (lf 1108016360619688046) (lf 139104127639725) (lf 139104127639725)))) (node (node (node (lf 4765048839) (lf 16577880247) (lf 7674638249566820237332) (lf 4765048839)) (node (lf 125905424130181) (lf 123156242235488) (lf 125905424130181) (lf 125905424130181)) (node (lf 11585104751533025017898) (lf 7379400274593406222360) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 5973401673) (lf 954868679756595264) (lf 5973401673) (lf 5973401673))) (node (node (lf 95117487743109) (lf 3514795) (lf 9003056039848619868208) (lf 95117487743109)) (node (lf 24741897609229) (lf 123156577386563) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758963845) (lf 783718704608559132) (lf 13758963845) (lf 13758963845)) (node (lf 14832738461) (lf 738675560569667598) (lf 14832738461) (lf 14832738461))) (node (node (lf 83418980840614172431630340) (lf 3391797) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318524526761) (lf 109956397858883) (lf 97318524526761) (lf 97318524526761)) (node (lf 1679437) (lf 8265105201110486532124) (lf 1679437) (lf 1679437)) (node (lf 1892455) (lf 1062946279485440048) (lf 1892455) (lf 1892455))) (node (node (lf 31337759285257) (lf 3440987) (lf 31337759285257) (lf 31337759285257)) (node (lf 1499191) (lf 819749699845537836) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1008900880974069804) (lf 1744981) (lf 1744981)) (node (lf 1958123) (lf 9002839845076273135624) (lf 1958123) (lf 1958123)))) (node (node (node (lf 9740205143286557491204) (lf 1693418338862825560) (lf 8781478923887937257494) (lf 9740205143286557491204)) (node (lf 100616656707719) (lf 900809545872900120) (lf 100616656707719) (lf 100616656707719)) (node (lf 8389140541) (lf 7527046284777389129752) (lf 8389140541) (lf 8389140541)) (node (lf 119311441666201) (lf 1008918473160114252) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 5301723147) (lf 3211535) (lf 9076843020541638803512) (lf 5301723147)) (node (lf 103915460010125) (lf 963864889196724268) (lf 103915460010125) (lf 103915460010125)) (node (lf 98531217785703672605851654) (lf 774704903049543708) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 12986944728738600517712) (lf 698140415546802196) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 117110136348821) (lf 3506491) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879653521) (lf 138546787237955) (lf 11879653521) (lf 11879653521)) (node (lf 15906513101) (lf 864790095776448564) (lf 15906513101) (lf 15906513101)) (node (lf 16040911047) (lf 972886381565771846) (lf 16040911047) (lf 16040911047))) (node (node (lf 828746454143238280) (lf 3211625) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107859607) (lf 1135002773273673774) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007239381) (lf 9298023799943902789678) (lf 134705007239381) (lf 134705007239381)) (node (lf 16040730801) (lf 6051198665889813790732) (lf 16040730801) (lf 16040730801)))))))
set_option maxRecDepth 524288 in
private def p44265 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8f496c52e3926624065088900a5c318dc28652df802e004c0db52dd802606e296dc23d04e649d403f52d98ece016c13a52d7847a04e40e483e304ea4b560d3893525a7282c48652d18572153405452cf80da142a1eec25b03020f661ee846307b14b3636786f10e1546ae03991aaa59705cc36d860ea59318d428352c78d4606fe25b88b0837706fc00e81baa58b08fc020826690a704fc0c1484f90a61cac42751658042036c8b252c38da61704960c8c30e1d4afe5148941941e250295ec837107239aa4a2c99112894aee1648328a5731d7413652b78bf61ada95ac82510994ace412875910994ac63ae826d02d205fc01380db09e54abe25a840ea55b04fc0dc52ab917a1c42954c9a5144a26c2492c23d24fe26544cd8a1f13ce249449b8253084209d2128c23b00660bac12852a7827e0622952c79d0f9d4a8e059810aa54302cc079529f904a214294ec8bf09a1493e1c3845f249e288294dc16b25214a663c28290a52f230438852958d9e1b44279471389661342388c7130d461c424c0c45f132226024b6ca1912d94a4e3ac84f30db618348a652918db64532947c75d23e205ac279528d8412087a945c0b301e14a26106820901e117562ea882ea50f02cc086528584860b3c013526580a64992941d1550886060a1f2c3e504e94a063b9927f89ae13fa89ac4ef002a157287dd13510f221dc87d5135a21221f489a50f7871e11d2436c86f10da43da93ec46708e60c1a93dc2410f021cea93cc23d039a0fb403c927784ea49d608988e4a4e70c645fb4c4b9896304441a8c0a989720dc41c8c4aa4e301f4937c925143e239a4aaca1112a949b63c6827324d7044c4fe5269943a254292fd25124be01f2933d2451375499626b84ff24c701f4930c99324bf2874472525d84562eb292dc5e724b3289c4e3ca19138d495e2a2803d09e1495639d925390561ada928c4d7047a24bc4c9827510b61402927ca2f12ed493625284c0a497289c50bc88311b7236c50b52498d7e223a923c923248b28744c9524384760942920cd2f045a317a448c88b112148fe03180a2a47b08a45ce488f9116223a91dcba7034a2e6a91cc88b090a224291bc8270d6d48d61d08743006a094a4b9c92f143a25ca919c847114148c609f818481f3154c35e856881eb03d400a80f8a45f1bd443388b0a45b210c41e873aa45712243d98894a45312cc37988c111621df424986d3244b228c3ce84d48ae31bcc912456b8ad61a5c2b852278d76199437f52259182488e25988b2a443469448d521f8dba228a26ac8a1114620943a9873a831b0dac40b4187830e005c0c644d3847e00ec3ad83c7055a09aa055c4d508c2134a054c0ab002602a290ec04709d9486e010801d0219234600888d1119d48663d1855ca42f02dc2ba80f2a37301c432091b8a42b12e445a52138e9e13aa908c24107fe0a8c147520f8e860942906c24105360ffc1474909896e22ba46ac92b02b62354484520b8c6a1432904c5f90c121ada903c2410ef60a7c146520581720cec08552038f064806412840310d147fe1cb8474a3fb1b5c2c551fb871e10428fcc047031147de01081b8a3eb04fc0de4975941625d28f9c5290a1547c611f8049004d47be2e986b6a3db14b48ee51eb8eaa161427951e9943e2412504ca1d1411479e77a86b6a3cb1d7402484eea3c7287c49251e1904a21a28efc6370a6214228eec7790a15476e31b85310a1924b602283d10311236646c892c817b083405e51d986620cb423a51d78efe47563c38348a3a711941a651d18dd21bbc6ef51cf804207028e6c59f2397237448e51c98f0e142a8e3c785051d47161208290828b05140db51c3827e06da489c6d51225470624d821ca37f05f40b58026a37b059c0bb8026a3770b341a6421d8db608728dcc7830a1d46de3c3850ea34308248d051b584821e1c14851b3892213428d8c8b7117e39c247bca1111ed46be24984d0a33f08248cf49af945e26ba483ca0b120d46b636986d51a9d259e412884a91c323844b351ab8f0e0a3a4e7c9e9136b28bc4e748dd91ba26d249eca25127946a651189eaa34f468c31449d793e6275a8d2c8db13a5468e4eb89f312dd4676104919ca3431b7c8cfc491043d453e36f914e921f258450c890ea33b1b848cc519b841a043243fc88907ca21fa8ccc49f043d465e41b8485112546564b08a19144d464e1668348a323237c51551878906461a8c7c43f22a54636121824508e9462e166830ca2bf222c8af518980c2029400a810c91c7238c4b483f2a30f222c3668837112546162519162a30745b4260518184aa1254183495f944a257a8bfca4d004d45f6412884ea2f719542e585eaa2f3172c311517780e2142a8bac38f22e145ce23f847d1a8d45c6166849508e945be4458429106e1304448916d9446261a8b5c49722d305c48a65167820630b28b2c21f0436125c0c45163870e0fca8b0c43b0409457e3668892a2bb05e4103515b8eb213c24fac9230227287449741118222006c089498f91c2263a4a7c8e1129d233646689f50e49252e507894a928f28bc4a35159827e009a8abc5d30c1d288e5128a22922f28bc48b491f93e6247a8aac43d22a712342655151892a0c228a7c20901da244e24d821e91bf237c489421d841205cc10e514d841208728a5c09f040d45263d384730d6d) (q (ReplayFast.packedGroup 6 0x428485484d7031e01749dc93a721361dcc1f193ad0a9a42ac30a938b0a014eb69b790a1213a12fc6c493ad1b1d4ee602e818f2142135c15282b72136427411e877307c609d449c8983133a140430a90ab0a9a4ee460a93ad097e30729dcd09d2142026465393ad097e32aa4acd0a92142256484d823d00be1dcc85b880f0fea427485884bf06364ede139835b24d349a449753afa5ce4ebc85590b510f61ddc97290b2a76b09cc9d9c31b26694ec645f80aaa75b12bc20784630995256601b8241054a1dec147895920e2103485a93af0a9a4eb29d7d2e7275b21d485549598ef60a94120828d062601749d6854d2156185485b880f213a12fc26b835b12b2260c4ce85010ed64cea9d6cbcd2757045c9d4c22320594e9e3bd82a526eb151c9ba53a5943a242a9d1c3e304e94e1e0219386a743166c3ec43c18782113a9cfc639080606ea197c32f08e94e761e083b508e94e6e9919399a6120f9611e83e4a72f04e40d353958ef214dc97053938666481a9c8c733004d4e3e189810ea71b135c1f692eb27174d2c984d30913354e263a580430a5a4e1e2c484eea70b161c2bc86b68c7718ec35b538380fe00b482c53818c7206f29bfc77309ae0f7c201934b20e224e430a8983133a1402905c7770a6e482a983c6f511651d168568745260d4df69ad90aea6f74984040535980a64c8a998c31307be0a42996c82908e9497e203840b08e91d169ad91ed0e2a42a402987450ef61ddc84d90b5265a4d0492f474580a642bc3a290b30e7a1c6c38a937b21564d644778983133a4c8c85a882526614d660f28080a6631c6c38a88ef11da260c4f3899d126e140499886110c2a4d6484d537b80a601dc79793410a86180c99b807d09e2484c82c88ef0086260c803899d0a02184434486d10b161ab410d870f0422203c09a8bb8a6f3090414753778ef214b49bac74f0f314dce30683c910a14dc684e936f901e42da985d30b08994db63fc90b0a6d70f249b4c1d920b14d9e0598119021d0f963b883e4810712e423a408181020004041536588020a3a9b1c1ed23e94c1e856935b260d4d86412889910954d6e40090b6a6b321a42069070a60f42b48f69306a68714b4972532185aa11d2983d0af215a42a426b8053260e4d0403e88ef11da260c4f3899d126e4d0c1ef934b21364c84850840107fe42d49759070a64342b4029934100fa23bc4c1899d09ae4d6c83892eb216a4c843b59326a643014c856934100fa23b44f3893726860f7c9a5909b12ae4994856877b04824d64146831326424d7c84e5321a6420ccc858859b20594d7e25f835aa6bb22dc4255359a15a0a7c13c909d216e12fc9ac5337808e4cda9adc053268201f447689e7126e4d0c1ef934b2136255c4778983141a4d3c85a876f24ca4d6c85b534da69a1c929adc80f213a12fc9a993598fea42c42cd835d205a0b9c08a80b3200d4d363cd87f521614d2e11e877304e94d0e029934100fa23b44f3893711de260c506899d11ce287c46784d7269641c497590b5269a426c11e8773268609d42808273213a067c1898319002240b49a8c0ad02294d2e47689e712ae23bc4c18a0d11ce287c4fb88e5143a4d4485081f52696426c9abc77b24214d5647880b0a6a34d4485a876f24a2426c120877b051e0a7c84e84bf0ef60904147829f213a0a449a9c31306b54d4626b8777269e18e484d8869047a1dcc41087250f364c9a07fc011015a03fc08a902ca69b1dec120934ca69f1dec120840d269b0a4418990b7114e42c43cd876b0fad4d06014802d26814d2e3b984d711de260c4ce93498a024d1e30881baa68b020403e81c700524d0682c86050e9e4cde2a184f0a4ef08f40e983e324ee0202983d0a900a642bc855933721424c1c84d82410ef60a8c908828f20e210040ea90b5010249849915307a15642a499680532682427498393438eee1dcc11e84d711ce23bc4768a1f1306279c3fc89f7133a24dc85893310f36208439253418ee608f402981e501024cfe47689e7126e09cc99ec31b267742c43fa90b6a6730c64139533780a6135c0f4887510f6020485b90b5216623bc4768777104a260c4f3899d126e4cc484d9333081a41c430a85010ed64cd645390b0a667135c43488a70c2242c43b58500a663135c11e877304ea14041ef861110d14cbe1898114a65b42a48558053216a4c8c4c98a1d11ca4c1a995c99b261209ca994c59b264f42c4992c8a7216d4c8e26b876f0c261402990c335240d4c7e0fe82b301514c7650e89fd0f194c6e11e892f04e60c4c088531980264c5e3ac93158c0613c2989c07f262323bc4c1930f940a1e32986c60707920622985c4c9216d4c264f389368c674bcc45390b48c5f18cc31786b6801349144fe400780de426c03890a90ee601a48168001000e002418c82731272260c4ce85010c22184c0dd840321694c1e0f28080a60b0c6c13953038e6a212a980c3a502bd192e43d90b28c931924355864aa5ff01cc8e452fd8cf2174c32352fb904a1d6439d52f9809a40b297bc7590c06495a97ac04f034e001403f52f387da4b62978c87d10ee42841e490b2a5df00bc0159006a5db4b4c4cc4cbd83aa185465e52eb8ede187428052e993ce23b2973c1f300c6029a20bc78300ce143220ac41508d2105a972c74d0f31015602a80af002148d611d9234a5b3) (ReplayFast.packedGroup 6 0x1dc15d874f0f321dd43bb90b1216a0c6c1f2892f143a25449af400da142001c28890ad04821dec02a90ab001a014c02e805909f63f44838902d054a4b9c9c98799051a4b9401c8037213a1d2c19d90b320b20f6480390af06160e941738dba80ab001c856851b00a90036856936f001901569d38fd0801f40b484e90ad0ef6090485084d7000e144403b934103a601e43a788e7143e233c47a8905001e13c490993370086157c82c9007025e04e40578055019e033452b82e702ae42bc52187bb25f60f62006d09d215a4284148934f216a00343a693ba801b42b43bd90a1000e14443cc82a51fa200340ef9059063b181499b400da15a001c288877b0f320a947e89341048242842f284f12426010c2af900700f2239c4768a1f13ce281c47a895b12ae12fc1ad933110de3cc485b88010fea42bc858879b05ce1ed43db835901a2033c1ae87190e3a122c18e831722be00342148a21071a25de517897708bd17962f290a0a69f42b43bd8241000e144431c840d051e0a947e89341269e01e40e181df0d1a181482c534f91de260c506934f26f90f9e1f3861d215a4d040e9874f0bca4cdc82c8139268b069c03c9301921a282c47545e58c064eea148d09d215a4e9c83890ad0ef6090485080070a223f449a081d30e9e01e447388ed11ca287c4f38a1d120a255c485800f09e24cdc021900726020f7c148831326b617941ac5301a0e2416409c90a11fa2074c0038511034e18440ff868c801f177c302860320b242cc09c9300800f42b4007800700da40b40338fd100e241c4039909b00964dc49a290ab03aa020447689e7126e4ce43b6933aa68b4dc429b8779268a23b44f3893726721dc496490b4a61708f418c808124ea09c2003c00f000e01848168063044641c24acc4b325391d163029256800f42b400789591fa24f1484d90a90ee61d149e78007213a0ad4034804b26160f7c8168773047a4db413b8939130626749ea536da05a0c949b6400780d240b40259339125e2874472807d2682001c85553d5a6524db299cc23d26714f3e7e89071039a4f1483890a921361dcc26b804b279e42ac30a85011326287447293d381023f429e7cfd12682012c03f88ef11da260c4f3899d126e012c83890a909ae4f1484d87730a024efe0d2934a8e8b070c8548fd112b2012c3a2806903ea07b481690ab20b200b403d88ef1306267499193d48e8b42a49e2909b1fa2256402590710e8a3f44854877309ae42ac30a85011326287447281c301011d160e193410e8a01fa9dcc939130628343eb4745a0e21dcc26b88ef11da260c4f3899d126e4bac28090b50c221ddc3a2934b07be21a439593ad8a861e623a2d07109ae23bc4c1899d25d642d43b988ed13ce24dc11e82b504e61d1484e53478b3645549944959a1522564032909b0ee64284031907109ae012c9a3806500c641c4850854d039e426c850907107c64ee49d65347a15618549df4959a14242a40258fd112b24f3c85581e9278a426c9e5907121521dcc7e884d70096020447788ed1306279c4ce89370a024d1c9a553cb8c2a4f2a9e2c06f27894f3e850804b279e01bc034909b205a4d040f1877327a54f3e9a090a1009641c49e793d721354f3e0e993cea7af428483881d32682135c025806b205a01ec4778983133a4bac9ead32927934c9c85a53298ed6166c93f4959a152012c9e4806f00d2426c8508fd1205a4f548558959216a070c04088ef130626749949280a7ab1dcc0e1934127a74b6c18c832526da42729e5c4d727954f469d49070a7933f4485093c921514f3e03f9275278d4f26025907127924f363b99276a7971dcc9dfd3bf278d4f269e2909aa78f0f8c9a553c5a0e201ac9d453c183f200e4051474586364c9a007c7451fa242b4007853b8ef214ec285539b848246aa4acc05f273507462478306801f42a43a28fd1215a2564007854703a241c40e1935721360ae405380170ee6017c26b93c10a02266c4f3893727860f7c96f53c380be4d2a9e0c611037107469e0854d03a242aa9e0c1c30572029c01c9381838a4162007d0ad0e8a3f444ac90a90a8e003a9a6c77723c14d1e1ef9346801f0ae40079211807a0292007c2b9001e41c40f889f68bcb0b9c857400f8572003c84d877300be4eac80385e513ef00f40534823a0b2401c797821118be086c36d86d50d21179626b81fd03ee024485590590c2a04e401882110a02265450f890502ba177c2f290b30e9a13c2007c4d704821dec908828f0f324b9483883df08021cf43a590b300ba42d485788230ede187497589951332287c50589f7121a069c007934d216d256685490a112b24e049e081c3014e00e40ed9058a7034284152909b27024f062a681e721554efe9848500a703428402f81c3039e41c40ed81e720b242ac09f93bf26960f941ef938121694efe3b9805f09ae24e44c1899d0a0218449d7c6050d194e2e02f8123023a401c81680af0b360c9493f9155820a24044cb4959a14225649c5907122aa151c9d753bd8db6086a9d7d3af179a024463853bb90de42ca8aac2b70a8e45528e1d361215d455684e900721423cbc8aa8b9f03d6416410884bf177230742488218a2ab42748508093013212fc655915508d211842578ca7238610841e98c96a2ab428484e84bf1956132c8aa849118be214c1089058a717))) (q (ReplayFast.packedGroup 6 0xf9499290b48beb00143b284d70a0218442fa90a103ea41c430e90b526271e142009295a3c24a522fac0050eca135c28086110bea1a142ff91c390e642d28b2c1c3000a147404045ff800a1e3443c873d0e7e42cc8e190b68beb09041a980050f123cbc43c8873216642d485b88250f0a22a44538819117a1d4c344873b0bea17fc3cf86b6842f416401681d900fd00361a980050f120afc006907100de085c3dbc7870c5f18dc287421786a600143c482c5001a41c40fa82bf00de09047e88f2f2152135c3b2851d00a645943db90ad0c2219dc2808993143a23940ec9059027e011c918802700fa4bbc10b80b70c5d42b63db83ff03ea01bc8565295a16645de3a0878ca2cb014c002851d0eca135c1ff81f500de090479787b722ee18442808993143a23940ec9059027e01f4014860509da009c34892310da245928bbc1f5215b06f409f93688f6f014c002851d0eca135c1ff81f50c7a4d22006cfd1039a003429587b69c231d8c3c647b7801a14447e8804f06a600143c482c5057e42a426b87650c7a4bac28090b50c221e14200886923c21cac41590b30e821edc148c0050eca135c31e85010c223cbc0fd8605008e1a2c27986f3252a1adc2bc92ef262500367e88353000a1e2416282bf001a0f7c148804f000a135c3b2851d0c7a4bac28090b50c221e148f090b30e821c643dbd059005a4c4a38cc1fb275d18f6002851d26f518ee50e88e501010036027863b20b200b409c800d215201cc3c3850d0c224d12006c63b20b204e4016804f000a135c3b2851d001a01fc22084430876239c4778e311c22287c4c18905133a4bac28090b50c2208a43c291e102ba20e4859463b83f60034148d2ff21510036027800509ae14746538401216a4dec97540078272072c0d34005a15a00343bc80070a2200144028fd080ab07dc3db4005a15a00343bc80070a2200148bb400fa4ea01e2002c005001e014402a90ad001a1de400385111e5e0fb485a8719215607543a79377056a4274148801300da13c4277902d0dae0c649a085070c7a18ea9a0c5790aee401c97790af00f20b9c99fc8ed06b2279c4ab4005a15a00340029376a6771444285464b80e24e52002d0ad00aa0ad4002909c8bef17dc35b4005a15a00343bc80070a22192c85a933b215600148bbd17720e10016007823d00a21dc413a8935141624344978a1d11ca185c0ea8004a677003c11e80510c9642d43b88275125e287447290ad001a4d0499d807120e201e40e3831d20b14cee007823d00a2192c85a877104ea42b4006939520e207348569341125e2874472800f00a201e2325c0070a2242b40068779001e014411e8a5720e21c64855829100da40b418c8271125e24d450e8a0b11ca24343254a5780e21904286464b800e003c02890ad001a1de428881d50c951c66856800d0ef21c64003400fa15a00343bc80070a22003c84d49f78dae183a4ccc7791009015600690ad0ef2001c2888055100b019c2854055a15a1d3c02a47198a224b2202ad0a11fa20034148807120e2074c02a909b07c6014411e90ad0ef2001c288879905761fe4858876d04ea24bc49a8a1d14162394486864b8a0e1844002c1a7000a01e2148c00d000e14448ee90ac80ab42b40068779000e1444007c0730a150036006804b2152135c856800f1fa2018c032806120e2426c816823d0ee60a443ba8777216242d4192859b0c3a0fb402a4291a15a003c7e8829107cf0ae49ba4291a15200340078fd100ca426c3b98061205a018c838804b09ae42b485093c71272260c4ce83e721560a443ba8777216242d42cd861d0a050f9e00680652136018c83880132152001c28890ad0e9e192c2784291801a012c854800f1fa2018c8388065213642841f183e7213a4f1c49c8983141a018481683190ee642b4148808701164bdc18e90b320b20f641d281c917310f9e854800d001e3f44032909b0ee608f4030902d009642b43fc8805216242bc192879b04ee1c649d04291800e144485687990e9642bc99d859b0f361f62007c00d009642a400390ad0a3642ac9a0831d20b2003c3af877b0eea426c858823d14ae4cfc84e400f801a012c00390a9215a14443a78799001e295c84e82a321361dcc85b823d0fea200485890af06361e6c9dc8272801f42b49b790a1000e42a428d90ab001a012c148806f00d641c41f3800f2169015613b93090a05003685484d7000e1444856800d13ee42ac28d80551fa2426c15c803d26ea08f402f8773014e02943ba8777038607c40fb90b1216a41c482c861302720fb40d3890d1416266449a850304ee166c18d902d023a42724fbca5713ed23f650e88fc94af4dbc85649f7800e14448568a57057207f44fb4a57a13a42b47e8805326820c7482c8a570ebe1dec3ba909b216208f499fc31b04e624bc50e88e5267b076403c4dbb80a6071c09c8dba94af42747e890ad000e14443a787990546426c3b9823d063a41649a0805303b2295a99bd26906b14cc608a92d786260d6296ac1f5273d3cc601081149b770fb430e92d52695295e99f8078801b42a4856936f215a003484d877300be428484e84bf267a290e11e93b68c971dcc02f861525ae4164306864a92b707e43dbc039014d1c6649c898314190c763a7831c8bcb22f41c6c6f30e1d0a4684d90a1213a017c0038511215a) (q (ReplayFast.packedGroup 6 0x4a6207fc00521423f44029907103a603fc03f802d20b2181427f91c28e3b0ccc19a902d265242c231dc00510f221a441290b289ff001443c90b3216e20943ac935c81ff00143c482c11fa2014c26b907111de260c4ce92eb216a1e1450290a10eca21e4859882510d209fc13c80ff0c0a17fa148c75326c103fe7e8805311de260c4ce80050eca135c27f8a0511ce287c467907120b200b409c80ff0e3a1e32006cfd1001a0a4448587d7260241c400286110c7642a43209312a6030014308863b21524d3c84d93450a4a075404080050ece08f447689e7126e09cc979831b27911f5e4858fd1001a0a44308863b215200141a98789057e1f5c8388641197b4c4c00247d7800a14940ea8081000a4c4c308863b215201cc002852511de260c65e91b5062628345028005216e229c85887610fae1c5c3c64cbda692001238cc719000918f602791f52602001a31dc0050a4a135c3b280530a02079431e4291800a3f440068525197a242c98293450c7641c40388c7321360a444978a1d11ca47d482c936308064c4a639c241269518ee9a280050a4a07549a7909b052218ec4974291800a1d9c63982910a1d4d3e002824123564d26200931390e242d2982ccbd000a0d4c3c482bf25f301cc8db51f5805a078403f4cbd800a3f4400685250c9e0d4c3c490a90a9e1d94029890b197a426c15f823d1b3a18543099071216a100c8fa9059005a078403f88ef11da260c4f38a05126e09cc18d90b10efa4a528fac0050a4a367430990b50c2a41c420192f9037532f602980050eca149465e9059005a078403f863d11de4c8c4c190b5140a4c4a65ec0050a4a4be465e907100de0ffc8fa52f980a600143b284d70a4a070c0f6863d20e22b4e30a850092170014006871990fa4282148c7870efe426c85880b1847a4c12006c0b1215600347e882910a222b4c38c86110c6a18dc85a9071039a4d1497c9059005a04e4002876324f201e484d88e5048246ac50e83df1216069a97cc0050c0a011c278875926a51c665698fd105221444855871920b207647e890ab05221444569871920b200b400680b1268a4be4838931b80e2142297cc07911da279c49b8c730a1a1d7c3c18787216a49e484d4c73800a01cc036909b268240b2569c005016242ac850931b0522144405890ab21420014569850d0f06470a569c005263221e48594291816242ac0068fd1000a31cc82c802d25f242849a282910c2218d431b90b520e2071c09c807f11da239429589e7143a2b4c49b890b25e6069c84d83df23550a467e890ab001a02c4639905925f242840ec8290a68b01449a7824121350a4605890ab001a4d1405890ab001a3f44002835303ea41c4027808111da279c49b8291216a14ac9798bcd213604cc3c388f085231e0c148909b048210048d552f9a156001498d81df269241c4040935f216a1e0c9ad88f125f14d7e4398004a6b71e0c148909b048210348d55349800a470c0ef802d009e01fc3c18291213601cc28749d38d42274c50c89de98e702c4855800d1fa231cc85093490c6e41c40e681fb26894d268558c73214207ec0588fd1000a4d240e6907100e204fc0de8403216a14ac346860726a721ac8594291800a1d9c47689e7126e23c4148534f80a2013c84d907126970ffc8d55349816242ac63990a103f600349a2c52b18e14d063b3933898e702c48558005263631cc058934100e24ab29a0c0b1000a21cc85a878311e24f42639c0b121563f4400281ef20e24f4463988f1263718d48e14c73809e1d7c3c39277213523c6036850e8aab1d843c640b1816242aa148d339205902c67e890a900a6001428e876509ae003405882912136155485088f10c2214044cd89930c7a279c50e893711ca4d2c1ef844b039a41c431c90b510d642cc1e4821691e315548508291213642a47e888f120e231cc9b488f120e2155485090a90162001409f8605008e06241e490b325aa31e643590b498e7001428e808100a6001428e876511ca287492892d5216923c62aa90a10522426c85480b11fa200340e680050a3a014c9c690b511e241643028c730d1645948598835216e230c63c5165904a42b63ac937291e3001463a851d00a600b403f88ed13ce24dc9df45558522426c7e890a900a6001428e876509ae155483888f10c72184485a93990a0123c685480b1000a21e443990b3216a42dc41287590c06212c461868a8aab014c002851d27990a4685480b11fa2014c002851d0eca135c00682410aaa428414886110a02266c4f3895711e241c403783ff089a0a2425d935291e30014854876509ae3f4428e80530522184428081cd0c7917d63c293648523155485090a91fa20a44856907085233f440e68555214242a40588fd100a6001428e84d7001a18f497590b50f0a1004225844d23c221a424690b30e5620b441583db0e820a422aad0a91fa2155483881e300a6001428e863d10f221cc85990b5216e20943c2840d2665155602980050a3a135c0e9863d25d621e485a90b3216e20943ac860326b902c67e88053000a14743b284d706a6070c31e850109fe1bac8b288e711de23b44728a1f1306279c50e88cf140a24dc2fa909b047a09cc99c831b062a40b49a090a103f607d482c9071263600b409c8135002202fc2aa85a1016226c451288f0a68308f4139831b2162) (ReplayFast.packedGroup 6 0x24144ce8a0d12a24ecc82c8139001a07f40028765260a0d6c25d8449073a229c858930f205a045c80380310422056a987c4d70b3606942815305801a00f40fe80050eca028c030902d114e42c42cd87dca60308f49da52b7a5b224d4505890d034e184495b52f5801a07f496ac639256f22f43475251940a42ac1fc909b000a42a43b2925120e24b5495b90b30e8221ac85a90b725ea42749369334a5eb00340fe85450152048c41152e1823a043296ac0050eca0034159938d213a42d495b90b30e824a52964c0050eca4c3a95bd2f700194a56993926d847a49b2928c00d2156471c11e80050eca0034159909d24a242cc3a0886b216a4c94858926d863649b2935d26b0f19494600692f72155471e01e854525cd0fe65028005001a01941508217216a0fe40068a050542019410b90b5236f001443589c4940b281431d51ab90fa42aa7e8c015021d31e6120840d238d31d6004878c940b4284002800d10f2271697b90b28e0b0ffc0dd45f5848210043c2828a87f321c4855428f84820a3c14683f923b1085e12085f4801b3f4400280ff0a22147429290a9215600340258051009e426c838878725c100367e8800501fe1494855851d215214440068605008e13c439387592166141c31a8c78801b3f4400280ff0a4a42ac28e90a90a22003431b931a801b3f4482c802d0e0a001407f8525215614748548511001a42748388139038e27143088635216a085c0d3890d141624d496c92ff213527160028fd101fe1494855851d2152144447690b5138a01cc84d800f25e527160028fd101fe1474854890b8a221422476c78325911c168508fd101fe1444002851d2152149438290aa919f28944e24705800a21e443990b3216a4c6431a87830a1903fe7e88c75213601444858705119e03fc8558fd1000a21c443b90b5216642dc3209071140a23b263ac90b0e0a03fc855800d213a0a6c9a74a0583aa001401691f50272239c4778a1f1306229c4828a0521621d8456990af0e7e1e32569c75926c222642ef92b3073a057a485c705119e184407f90ab1fa2001485484d70eca014c2808993143a239443b90b323ea4164002887122ca42d2467c70501fe42ac006909d1fa200144388877216a42cc85b871921361d9c02888cf20e2100c8f088a70f0642c4854871d205a01a49b1905923ea23bc4c18a050f1a1cfc40490ae919f001443890b510ee42cc38c909b00a2233c8fa88eda2ca4162467c0050e32426c3b388ef11da260c4f3899d126e4b641ef91e10f0642a444dc4d715a51c663c2840123c11c1607f863b8e3242aa2ffc071236d13fe30592b6842f0f7c1f6909b05364e6a07fc0051fa2085c30880ff0c6a42d431b907110e64284006909d1e5e21ac85b90b309fe426c97983ed125e24d450e8a0b11ca24340e692f489ff132412080730f0e0a6c8d5828d07f247641e1889b089e19e4427421781fe003484e8fd10bfe085c02893450536426a10bc4ff0c7641c42ff8fd1000a3cbc46790b510d642dc859821703ea04fc30383c90d1606240c3884f0e0a00fc8cc48cf89fe03fc31d907100e217fc7e8840312164f4a27fc0ff0c7641c403885ff03ea001447684ff13ce426c49b823d0ece09d41ef81bd002e233c85a800510d642cc2959316919f1e0c2958a568c773f4431d81cd27a518ee07f800511de23b44c189e7140a24dc27f909b0ece4bcc96c90b507be1e0c94a44ff81fe01cc3c384fe8bff42842ff800d213a3f44002863b00a2013c026909b20e240b419988ce8c7703fc00288ed13ce24dc63a91c30f06001431d932507be1034858909b0ec247e611e827498eb03fc63a90709b1708f43b393a298eb23b44f38937000a21cc85a87830c760f7c96c909b00e613fe295850c81ff3f44854805301fe00143b284d709fe18442808993143a239463a899b13ce24dc006909d23f218e49e990b510d642cc85b84c91b16426c11e827507be4dac22451f9a0e23f4485484ff0c220734002876509ae3f44029937b0a0131d60e181fb270513fe85480ff18ea41c40fa84ff216a3f4402980050eca003484e886b216e42cc2648d8b2136494450e88e527a6076482c83c9027e181c8fc4d8b85360ffc2264c7589fe42d485480ff1fa2014c26b800d213a4e34975861d2136264c14d8a1d11ca073403f8c75005a07ec82c44ffa15213fc96a80fe92174d8c9b4471d847a4ca4192932a89ff003484e90a901fe13fc84d90711fa2073483893d31fa2014c002876509ae23bc476898313ce267449b8501034a4b6227fd0712152090414d84010f0a0a3c145806b066a40b4858859b1b4a06946c540ff81fe426c8508fd100a61c7447684ff13ce42d449b83e48e3b42842ffcfd103c64f4a27fc0050eca23bc4c18a05000a21e485986030bfd03fe8508005238600143b284d71fa2014c07f86110a02264c50e88e5214218e4485907081ff428400280ff20e24c048e140ffa1423f4400281d3238603fc8508fd100a6003484e871d130623bc03f802d20b2181427f471d8f0a09044ce871d051a01ac8169329264d03fe8508fd100a600143b284d701fe18442808993143a2394982490b83a6020207fc0050f120b048508fd100a6003484e80ff1216260c477930583c60202980c7852533103431d490b800a267438e88cfa3861f5e0378241081a)))) (q (q (ReplayFast.packedGroup 6 0x1c48ed47458412244a382c6d12359051e105814685b3090c16c428d84820a32145c2410515086610482188437082410d422184120882136c23f04d909ae11f826a84d308fc134428984820a221cdc2450735099e11f82668c77122c8af463380de31e219fc78314ad0c460379356843f01ac9c9415b896e48ba02ac073236900362c084ee800f11bc2358410800b0c4400290a9000e017c84d824100b240b4006821f00c63cbc02a815b21420ffc144833f0676051423a862d889612342264055800a42a4003805f2136003410f82a100a9101e2e9864286230014854800700be426c10f800d03e2015602a90a0800b003410f8063000a42ac29c86370a1109de1508c72800b087c002887d10e221dc85090b521661904901421f801a09dc0329071043e017485487870a16001420390a1001a41c410f805d215214e48d5421f880e003413b8065000e087c3c3933a86170c2c2328310880f18cc0068407215609dc032907100ba18b48544633801a101c855827700ca001c316c787082f14e42854407801a09dc1e78cbc876f14bc2854277a0e2426c13b805b000e0034297805b000e0edc855800d00ce142c002878326250ede006805b000e019c0028f2f0a7200240fe90b5076e21ac8598223205a071482c93c10792181c08b81870d22213c36a9198876f003402d8007001242d41f681fd000a4b6449a8a0b121a0edc0d381370272416401c930d26a50ede006853900ce18442844277800a42848d5907121364284002805b000e003400491c2843f18ec838800d000e019c00282770a72002485a8763043e07f41fc90b1076e426c936909d05664c7c4ad812320b2071441143f98a720f0e03383c18efe142a1dbc53904eb019c8e4421f800a00340038009216a21cc85040098a7218d420b4007801a001485480070386002410f85110a3242ac97b90b310d642d496a90b6843f002400381c321520034002815b2142087c8558871216a42dc1e78403141a426a10fc15b2142002410f909d001a0acc8e3421f843e42d48db800c843f09dc0ad90a1000a42a43b2800d079e4a5484d415b800a003443e8879138a42aa02ac00510fa0edc8554009800e41c49c08007038600340028f2f0072002484e82752156056c28892f70c0a42cc276869110f21b4485090b705664c7c02a83c10246007410f818484eb0034002887d25e2428420390b682b7002484e800d007241c400381c3000a42a43b2815b213609d485082b3271a42d485b83c327164cd21e1d071001a028403093a882b7002484e800d007241c400381c300ca0a743a280a08013003401c8007038642a40028f2f0012144428c878b21564bdc30290b324ae13b4348868d10f221ac3aa855f0de21b4430890a1216a42dc85783cf0c5a426c35b857907f2401a004d07121520014004909b271a42d41e1873d0e82056c85990ab0c1a20949788850878742a431990b68013003401c9071000e070c0028f2f00ca002485082a1079e028485a886b10e242dc85990ab0782181c1e4884f030e1b849d5821e80130014854876510fa42ac1e1800904ee1e3400243c3a1520f0c38290a0920b1d549c347d3896a45d21e0c4c707811ed616d80ca8e0b00341e790b5000e070c00290a90eca135c28092eb0c221c148384277801a00143a089c4800f42a40068005000e09dc855851910fa21c485090b5216e07dc1e7909b26fe283213bc007215200340028f2f03f2056c13b851125ee181492b921d21661a34348872d0eaa157c19b86d110f221ac30886f1215e428485a90b70c5a1adc2bc9007079e426c1fc909d120a4c7a1fcc0050eca135c1739301126224e44978a1f13062874503899d12a21ed428183590fa64cd21e7c0650542085a13bc00702b600340fc8039000a42a43b283cf213608f413a90a107f241c49c690b5216e18cc84e82b3099211341ef8a05014201848168d8b1336279c49b8277064a264a6c5d329266928160028765001a4e2c4c9c7fd21612416838800d0e8b04749d44633800a1d9493690b10c664b24205c9831271101e15984c9089d0fe600681f900720014031813f261a42cc43590b5080618e49b1427582b600143b2827520e249ac6c5427582b600340fc80050eca018c09f931d04e90f3e006800700ca0f3c85082a10a8a256a1e7c00702b60014854876518ea0f0e0028873216a1e1443c90b3104a181c85b800d00ca09040fc876509ae3cbc28093330c22102c203868b0d1a229c45c90b122fa4ca41e7902d08ea481419d809d05190ede43990b50f0a18e494c4275847a135c497899304ea14041ef861103790cde01c8063014604fc918802701ca1b7c197c5590b15056e006873d0e89001e00290a9001a3cbc82c8a0507f2426c0ad851910e221dc85a90b3216e001c4538a0d216207c44829071213a088c15984c9205a111c030811d07860edc9288337065d49460858383254602e4404830e800f001428c876509ae0f7c20190710c2a001c9768500941b003400288a72162241484e82b309921132482c23d0eca0c6c93682730e2e4ee20adc3f921362814854800d21564944288815b213a0acc98f811d238e4f420adc005001a4bdc85990b710d642d40fe905925ea41c409c815b07be4ada0add059027200340fe80050eca4adc9808931127224bc50f8983143a) (q (ReplayFast.packedGroup 6 0x465e98f910511aa249483682b7055244e485c8767246a1d0c5dad1e313fe1e3246ac511232e449c0949373263e4414137892520da235485c91e505521d742c091c724ae4084848841514160f8c1088bb491ab24948368511232e449c0949373263e441497b9141007a00d43a4935522720adc3a788d5001a40829b9d197224e04a42889359209e015c492906d22664dcc89c85190ece446c033803d014a0acc1549105217248d4491811304e60c949bbc3c1227d4dce8cb8811224d465e288919722664dbe28f8513227226664cc911aa32f465c9b7913926e3203c8a2536f8a22145488d8067007a4bdc053914103fa21e48825197856e0acc89c935522092496492911b00ce00e48cb913303f214e4053837f278124968cb913326b2413c49290c5053a4dba492d19722664d64827892526df088c9b6d1c7212124963b99359209e4db409491270b26048c8108059056e0acc1549139220a42e428a8743006624929b6d197226607e401c936f218a4db49e080a9263e018c15b82a9220a10548489139217227e43a1893123c64dc428a912722b618148a084ed07461604129803320414dc61f181cf194d4dbe032829d01414db69ac904f0a22016438e936ba27e46c63fe9144a32f00e49b2909100c607ac8cb93690141465e9ac904f00724d9484881eb26d6446c09491270dfa144c2c99197218a477c8d8913ea32f164c2899196a6d7018c29780a726d30adc1599367a68a44e229dc0670a754d969ac93618446413a9acd3590566441415b935fa2724d549a55359823a01849ac803d0a8a029246ac0a9263e070c0f9910521220e84108813911aa094a9aec90712514d6608e806126b244e49adc03d0a8e02929acd133023a01849a5910526b2424401e80a50a5e446c987c649261d4d6608e806103e200f4050535790fa44e29aad2f726a721e48a0534f82e2125c36f914ca69721f4899534986724d9a9a2c87d22094d06269933590ee4502999c8e711ca478c0898253248609cc8fc8481073e0b2425488cb265725ac1f9532980a247d295cc113264a4f0c01092b8833f1dcc02f823d09ae044c922932527861404056819f00214c9e3b9805f0636164483853258ee6017c98ec113262f4e3c13951ad8eca14548d65313868640b63c091c48c030d0c81645f78c0217da44dc05d11354c3e30a8bd4a61b10e426542f985f21e8496d5309895e13328aac059140a0c7c8aa5305871e0f4a980c78505194bd61cb85d4a5e30b5439d52b7a56e49fa3ecc31f0fb14bb630684f2a5d71e9496dc0b505b1499e37e892ea2eb1bf42d9492f8b2645d22d7c92f24ce16ba96ac615188526fe25b847491f716bc06688fb137d42ae02b90aaa5a319c432d8ba6a59b06744684c7598ea49fa964c79d25f54ae61ef81bca56f499c2d8416d82da051a958cb9f032e30c294cc60509e14a5663881971b394a3e2308418a50300f493cc74f09dd49b6356870ea4a30c6484d52318eee1e62917c491229945d68ba8a0ca2bf0f8c8af522b982a06946185229854a0194052520f8482009a906c395028d481646284d0a4071b7c10d51df853a019482c51db84361b7c27651c3827200c405788d0a2b718348ad433180ce1422196c241007a495c2768727051a4de4198832d08260e540138559017946de79686b6a36b47e44698936a36345d4502517d8eca164c8be51ada4fe265c92289bd13fa16c43c6855f0e7a13ba8d5c057268146663b38272a32f45d4497450d8efe14328c2c76522fb49fc8bad2670b65457e4979309278542de2c98319015e1dcc84d5071a0e224ba85ac75509dd42ce417873aa163367c8508ce6a15f034c01350ab941a1dcc18c9070a153230405550a18daa086a817c5930b2240ba84ec6d10e1d426e08292e304e541c64ce840b04e5290e25f83191485416619a902d8f020a32803ccb5045231a2797c7870a19362e3bc850c997b03f4468433783d60cda63cc04f24f10a3e14d828e94af014496d4a2f847e4ac2512c76724d91c763b5871c943f017c9e54a1d80924a3a50cc04d268128460289338941f017c9c649fb89ae4baa4fcc05f278d21b6435886c93e708ec90749f1911648aa4f3d2290ae103e62d480f893cb22f48d848979116225a127c23b049d093611d824c84a708ec12949e3883a4612138c23d04e1140626b850084e708f413949919116465a449c88b112513f626b84fc8a07135c2814895911622524b8c99112e124864c88920922b264448a497f93e625fa4e5c9f313e126de4f989ca935727cc4db498393e626aa46bc98311ad23ee4c188fa91df260c47748d393ce234a4cdc9e71335240e4f3890291f3279c47c49a9941e26a24d0ca0f1341267e50c899e92c328644b0497d944a25f2465ca25119527865129354934b28944d249c1945e27024b4ca2f12d126f650889bc91eb287c47a4011943a0042392c9fb0e49277e4fc87248d43279435049dd93be1a824edc9e10d4127064ed86a092ff278c350497d93ba1a822e8c9c10ba1117e4bf845e92f725ec22f497992fa117a465c97908bd0046465801091a7234c00848d791ae0042506c77300be164c93f4a0b84124ef2503c77f0a0d281602c9328938b19d4966499383fa4b424a8c51b26b124e611f92b884a31d1c128492f80be4a02489c07123bd2436037920c9047) (ReplayFast.packedGroup 6 0x9a43a8875b266a44e219bd335226509de2a381eba272075c85c913310ee450443e84d32209075e05091330062439413b811f022e449c810803305c623e488d851303ae151c89c874313e61d945da41d7a266028413b811f224e045c01882470616439481082e311f2446c28986fd00c200f40f58af51bb242446b5809903ae077483692ad138a0cdc27648f980c200c429783c123ba206213bc0a10062439482793612122018c4949127024a408401982e311f2446c497913913e6248c493811312aa46ac1ae90c5097e09da497c54123b923e682780a11252449c0929021015e00c487282e30066091c185854126c24244031803d226601644dd91392502157c06788f311f2044c4959243049a1c5495c9339125e029a4ddc9f30eca14644918d6b248a0264280866318f924a69b09091209e44cc37e80631252015c02c90c522361e1c1db492980c624a44dd85930b2a4ddc88d49bb9252018c899803121ca26ec89c91dd2236144c855892f1b3526ee899803121ca147c8c285b3223626ec08991ab25a509de13b91049333164c4cc49298a2214bc2a3911b22fa44e20f5c18f2266446c32486150a26375a0ebd12726de31f20b0c6ab0e15028601e913303ae4a8c88d9297014244e485c8063006243940b085110a26028c89381eb0e9e13c4836800d20420c2c50582e3120f08445d74161a266075c951911b252e028489c90b900c600c487293410e2a1cf43a491410a8e4c5c8ad80a3245213c483681c3218a177c01a805f26ae093449189290226241c99c8161209e084499280b320414d5e1719021001a449c8559287209d4d06050913921724d040509139217200c4872839d26ae07ac836803504a6248c0899145274e1fd4862913f00be1dcc058535780c6151c05152b983d607c495c53418a8e301498bc0630a8e4d6c05182b903d64ae688283a120d9028685c803d268a07c43a185190eca018c01890e50142028c15090c500be150489390ab25721e3294bc1d7226600ec94b913910fa441415680a0a573413c4fe92452572184428052978076075c03191330062439415880a50142152c8829127097e1bf45eb929717954a8e01e92a2a61f477489c52a383ae44cc29792a2a5a7431413b9344a547018c05181f1220a4d5c03191dca4230bfc13350b18b522e8a49ac581224d075e0eb840a924b449c3a7800c88174d8484841d783ae408401b90912266018449280a50a2224d4862805b0a5e446c30a87730a02267420592a3062609ca49ac061124a18040eb9021006e029449a8547227124d603080310f1223ec40c492583ae40848489133126a249486282a1054a4d9a492c511124a016c05980610c2a1dcc280899d08164c5a49ad1332122075c8108c712172018401b803121ca24d488282a10572431489c805b0e8642c488d86490a32477e30a8c30a16342c45129376a163147c893800d0e4e4b3a49ac061006e028c0e180b3212221f489c9145054a431402d83e3216224d449b92d313361fd489f876d23be203489392070a16446a903c6150a2614028efc7330ef2009c88d81370c2a069a858d38f04e124be15290c483af4244899931f209e075c8c4892f18e30ab41589366925f462403080bf0062439485c830b00660b8c5f1803d0146070c4979105057207dc89c906d13e6084433581391252241c0ae492f838600f4497915b10f64502497c41b217241b409c83a117ba09341ec89290eb2241c27885df02bd075e0eb89258a5e446a0ebd1332122075c27a930e83af44cc04f8511212200c48728925218a075c88282ad057242e489c803305c61d0c3b38bb513e5075e20d81d707c610545cd4925817e00c487282a1052e441485c830b03ae0b8c5ca48d58ef61d449bc828d04d61f4c13445358eba09aa196c19100210aa6235830c80630aa48628065053a249401885110552431414e8065224e48440918535226600c428882a9218a0a740329359007a4e9c8e380a7227207f428a832d223619e4797453580620aa4862829d00ca147c89c920706da4d6a018c2a9218a477c89f829d00ca4d64827803122360164502859b132e24044de88d5204202bc4979127020a0c4c14687270b62157c01e853509dd24be15490c500ca0a74492c12911f700f42a080a491ab0aa4862829d00ca00dc09180a50a82048c15490c5053a019401b80a526b2413c8ef913f0062446c5028997137a166c89385358a8a45d489944178eba09a2018c2a9218a0a740328031204200dc091852f014900c615490c5053a019401881290a6a4842018d127055243143c3806500621bf420b913280632494836821126b2413c89382a9218a477c89f8595006202bc05f806511f6157c01e852f09da3cbc50589c51a890aa69ac904f11aa31c49a08129224e048c81082a92266249483682110dfa24bc88d852f21614d06638934122724d94031935aa6cb4d9484840a180c607c40505341855244cc9a29359209e2354154936921724d0489953698ece015c3a1878d13fa044c139832526d5465e264914498e30aa49b491328553151446a892520da0aa488282b303fa31c40e2936c8553249483691970246408410888d503b64dcc15480992172317c1d08219092e325a9b9c92520da076c46a9359209e4d546385197a6b2413c8cb80a926ab07cc98fc2232121))) (q (ReplayFast.packedGroup 6 0xc7c026802b015e4a8c47288fd020a16542cd92671fa2449a951c0311fea01e40f481df22660c74836526780623fd49b890e5009a44fc2cd9267223642448ee81d300e601e486288e50eda044c50852678b36446c03891dc92531de449449998eda00ac4cc523f8e92094a914c76b242300ac8ecc59124c942de2ab87a6a0e30e3c2094fd18a66446a6ebd35d02bd338e0f29132851f010c1474c938062078c7fa4c6d862641c2604c77926852f7e0188ff5005200bc13490b894871db40288999864a25ce03e895ba4ea09ca494c533259d102e3bc85370f310ff60188ff5038e0784848864b22650e9629684ee854b1e1c146428f80623fd42888517124902a602680a8839300c40e68ff4833f028417d8269258a1c9c39483b3051e476400d828b05b20ff423a40a9940a498403d40a1877e4842018c0a1033e00c488d8067006e072488281fd0a72028c08b904f0446499a018c19f006e02840e4910503fa00c43b28773227243142a682b900ca029a018c19f006e02840e49105006244e42a689930572045c973840a8063067c01b80a1039244140fe803121ca375c152801b00ca0184862904f235624c408991e313fa0fe48938549024a02a415690b90b0213b4079860505b641b401a89f2854b067c01b80a1039244140fe803121ca0a9405380a30542049408b90c5224e413c28a90aa854b1514050419f83924414050803121ca40841529091074a0ab415c82a1217244e486282e300661d9c02d89f31246044c99c904f00c224a42888539013a067c88d4929874a072488282a1218a00c487282a52122016c15c91390ece0ab485c902100660b8c4f9892302264ce4827806104e60c6c89f831323c627fc6eb80a103fa0f0488d83f9224e047c7e880a287f314543c643a5854a424405081c9220a07f41d291270a9202a408f9360874b408405081c9220a07f41d2803d0a8a029a1d2c03121ca012c033806500c2446c86290b7209d0a9681080a1238e072488280a10062439415682b9054242e489c90c50e860b8c3b3930f1246249c8f1811312aa27fc8d5904f054a449c3c683590a22145418d911b227e18dc50342a58142152408f92a31226446a0e4c0a126be15341fc895b0392424401e89988393063c01890e5039240841fc935f08360ac415290b90616431420a82e307c62f7a0e4c3f9125202849af854d083600dc91490c512e60ac44cc9091082a0f8c97b874f063a495c8a0906d07b21a0c1d281c9192526660f9923e92e70fe4050935f0a9a0294973806108150fe61fc895b92524d7c20d80a10e9e0c749d39257238e41b486284150d0642440e483e318d90fe69af803121ca0ac41528099217243141fc904f022e408418582e326be02843a7831d12b6495a1fcc3f90062439402b8a4292534c7489380a126be15341fc803121ca24a4827899912e630241528099218a1a3c02b93390c2224dc4cd85032236192c98f4c0992e64d7c98e80a10a9a24a48278031026200dc973931e92e74d7c98e912701421534494904f13322f449af931d224e02842a68929209e266401890e507f20a9486280572672494449b80af1336408499a80370d1e028c30880670a06446a494c0a126be15341fc803121ca01844948037022e029491480a327820ac486281c303e641b425f90b921220e841f1929712e610ba494d02100c202849af854d0062439460489290562026485c830b0d220b8c18e895ba04241b450581db04223152494d021263a449c050935f0a9a00c4872895b125242e418582e31ad635bc2d58d7292534084836821126be106c0508fb7007624a43a892b904d609a48629091082a12541f1821919c53026018931d224e02849af854d18124d0401d82b101494d06872902121720c2c1718be30b562fb2604c0a126be15349e0906d08364bdc9ad914105620e941ec8c08a63b4c749af5335a6aa028298bc4bf06b90fe6050931722721d843b2913f07f2446a98ec80d22894c5e050854d274e43143b9876d22360f0c89f530f80660b8c92152d38fea451295cc54d00760ac497352a380be018c05081f3006243940518015005200ec01b90b920420b8c921931d12454a5e02d83e323f1499e84886370661375e050874125ee45024ddc5eb04ef271c4ee41eb8eb609aa050c1eb0a5e02820ebc6a30c8d028613b81eb00ce075c85c803b014209ac393850a814300c487281eb00ce375c13b81d7217200ec4dd80a10a161e1c3bf90c5227e206418d81251aee46143938268a30b12548c54dd78a7607aa4ddc1eb00ce14444dd930e98e305e48ab49bb83d6019c13b81d7217200ec28880a7014244cc018851f224e1d74278812504d609a40bc849506620c342e9846f250a134e0d5814684ef075c85c82b1227244cc156934483d707ac13b911b03ae42e4050913309a6144c893892f8b7e4792269c1d72172134c158803b0ea209ac24a8277014200c4872892f209e018408b80a7061a11ac8c789bb220a12fc6c749bba042134c24a82772236075c85c9133078a07c483682192122192410886151a8524be7db81d7217224a486284d3056200ec3a8826b092a09dc050803121ca0c644979127024a462c6bb492f9f6e075c85c8929218a446c933913292530ac401d806511a923e63a8826889a7075c85c913318e2075c85c803b2266) (q (ReplayFast.packedGroup 6 0xff489c8761121644cc3c6873d0e8221f48a09105009228261e3826b054e0a5487280b12189265e882914112270a9c1e3826a92174ba450185ff21721f662be913f07fa44e43b0878d0e7a1d048a0853d0c0618c602484f08c57073403f45fd805617f22ffc3fd22721d0c0188ff5009e15f40009021005644fc2fec7610b674c4403e457d87fa44e431590910afa42e43a185fc8afb00c47fa862b2122013c00090210a220ff489c8523224e147488d8525226600ac7db875d23ca01242b9857d09e217fc302906d038e01e428488e5022616ca315c3fd227200c47fa8523224e147488d8525122644ca2fec001204200c47fa802b009e17f40e680788bfb00c47fa83fd22721494899851d2236148c8938511000240840158fb711ce23948f1811304a616cc31585fd0bfe15cc28587270e5e44d22fec57d0bfa13ac90e875920da0ea48a045b387fa44e489f807300da16ca315c0311fea0ff489c851d1216446a2d9d0c50b66413a2ffc6310c561ada000c3fd227200c47fa80010a22148c28e8525224e446c89980430b0231d48f284ed0e7a1c9c3ac90b90bbe18144119141005e41b484883a9038e04e40cfcdd704a500060188ff500020ff489c819f21721d0c89f87610f1a280c974808080030ff489c819f21721d0c89f87610bfe4c4400045ff932e446c0188ff5009e014484890c503ca44cc31b85fe8003000438bc03100fa3fd20cfc00100623fd4517904f009a01f4517904f132e446c89f83fd22721d8447292e9033e282450190e50f1a1c5c39e87d918ea16548934a2f932e446c0368a2f250d2f7e01881d91fe928be1fe811b0232206250ec2952209067e0188ff5009a01041fe9139227e2394089819f218a16ce19291988003265c88d83fd227244fc0188ff5000200a4001802f005a42e4836875d18ea16cc50e8a2f209e46b417d8bdf05264314192810525c646628d6c3fd103128be3ae8c75016601b451782fb103128be51780ee943b00c47fa802f2172265c88d875d18ea449c89f8595209e01b42d992868e3f44cc295850a8b6744fc1fe9139132e446c0188ff5005e42e43ae8c75224e00b483680290ec228748a087410b661e342ca8a03209e4ba4059806d010247c40e6871e98eb14a400645b387fa44e401480311fea00bc85c802d20da28748a08741132e446c89f87610f1a28044de85b10b66157c8f2852b0dfa44ca50ec75d0c1a0f4427980e704d9265e89f83fd22721d840188ff509ea014c50e8c7524fe49944cb8029005e00b44de90b920da47643ae91270fba16c48d687410abe153c8a0860709e531d62cd8591209e046c8934a1d808600c47fa8053227e0ff489c8761143a413c38e859b218a31d4932419f87fa44e47db82fb052609a40cf875b26a6441263ad13f209e166c1fe80311fea00bc8ec90b917a20a4c40c4a1da27e0ff489c876100623fd40598c75224e499c950802f005a42e4836875d0b020034945853d143a44cc034889b21214a860188ff500a60ff489c8c75224e4ae483681d900fe239c8f1858125164a8416d849b13e6453485c86db0eba13ca95cd26718ea449c05992b925ce44cc29e915aa5cf00c47fa8053227e0ff489c876103ca226c03f909111ca01a409f9325241e431295cc3fd227231d48a092b9258b21dc89952b9a24e160429e86052439499e63a912700623fd4029899d11de01f48ecc3fd227200c47fa802f005a42e4836875d0b020034279853d066f183419b4c7580623fd4029913f07fa44e43b085910fba31d493f873d0e8200b44cb914120da26f430685b10abe13ca63ac0311fea44fc1fe91390ec2476246ac2a7192644123eec7610b2231d2299c74f0a7e00321fec3fd26e2439489f80311fea3edc3ee911b00a6499c288828f0a364084899802b063a41b495c88e711ca478c08980b1218a1dec035853321720b8c987824d0e920e848a088d522094ae618e906d00623fd4810802b2679499e89f87dd22361dac0188ff500a64dc4872874f24ce431418d932704e6449c49b853f25d20034951c07d00564082933d13f0fba446c3b580311fea014c1fe93711f6e01ac29990b924ce00bc8ec91268a67012429952678e9e14fc006902121ca00c47fa90b9005e01f447391e306160b8c987824d1ad61d241519141220a0e84836923f808e456a006c0430019249636185cb11e715b44d489da91ab0a8c97247dd87fa01b48f6471f827e4242299c29911a9069e0d386110a1d02c63b680b087fb4dc4872913f00623fd48278533220a0ff408987dd218a0c4498f43fd8a6644147e880311fea4dc4872804d227e2394479807d00f2249481080af0e3e41b41fe81c7223642443b5859b06224944862471f924a40842888fd10e9e011c38f84ef2172157c17180ce924b14440188ff5051e446c1fe906d007e0c74899852112493f460188ff5005200bc01690b920da1c7e1578751078a09aa299c0311fea4dc4872913f1fa240842998029005e00b485c906d0ea20c7489981e90e3e239404085110a420034893471f80623fd408992450fba48fc862911b00e647b2299cfd1204200c47fa937121ca44fc18f804d254623949228a09247e446c299871ea47f0a3c50247dd8eda28423edc3a3247d1c7e3ed871f0fb914ce89f859524ce14cc8934fd180623fd49b890e5227e) (ReplayFast.packedGroup 6 0x3fd401581010142431418e91330b32446c3b9851b0bf614fc893859324c917ee080874f000202fc02384f109de182c2fd87f70b1517ee3a78101008e13bc2af84f10bf60c7489980311fea166488d851b209e00ac05090c5009a1ab42b98643224e28342c9899d0b5e39d4477865d00f516663a78101063a00043ba80470a5a13c42fd85990d5a477428380710c8d1666080874f008e14b427880010eea3edc27f86f50a0d155602082688993239408988e7047a4a5c1f181390e4232f4138413d90f221f45179140820341b40188ff5020244140ef80a1218a00b4827804d027a1c5403c88e502264ce41f4c55521c9057e1d0824c827b04f4893906d00021ffc3fb90e5141244e209ed06d00623fd4080910503be0284862802d209e0134000807911ca4ba40898a03027a43943fc91390ece148c3c6413d81424314827800123560cf2080c0311fea41b405090c50e3e44e43b38a0921ca04048998525265204ee9748a0302be1e32080c64f0e3e44e450490e5014243143b380311fea106c016823d209e013450e807d11ce23948f491e3022646648fc832106460f7c080911b027604e40e383e90a5604f40afc73d0e861d0485c91410092244a09ec41b228a132409e815f073a0ea422382a72171057e0188ff5005a094c0af90b90bbe0e9e3ae8630827b193c0188ff5005a3ee48a088830eb2180c50984f112ee012485c83a704a504ee827871f227200c47fa802d009a02848628a1d00fa23940899199047a106c3b3864f23f20c8c080911b00021dfc84880710c5d0406016804d00fa239492288e709ae499428085990202234409c813d0276375e1f98ce3a346188a50ec0311fea0004291851d224e446c3bf8823263d282605090c500623fd4016904f009a00048d5893725d201e403e81c703c2148c28e90912266449c88d877f104522ae28b88538fee449a38fd2d3000118fe3a483a900f249bc129460990520e6a2fcc03f0c1a009c27980db03150f2e02283cb04ce126c4294587808a1d6c1e8826a86b7274430f4341808613b20aec759215a183427985790b0e22ac91b41378a564a62050c0311fea413c2aa804d01420d0409b911b0f4a42e414a9105269600c47fa804d0f4a42e4024875d0eca14740ae855f06b613c429e91270b264ada1adc60326a505760188ff523ca101429e8605224e41b42c9802d24c904de000878100e61c7c1ad8a092042010c000878100e64cec12080311fea3edc50e88e725d2478c501887d10ee44148a082950eb242e4279823b005e1d0c4f985df0c1217e4306878d05b641b439081e102ba04dc09c8027212202dc35b863f0a1d05768f488d102ba02b410780f686b7282481080010f0201cc99d878900623fd42c0881f06b613742959133143a239c8f1887d10ee44148a08295217200bc3a18253073a22dc4274a1d80623fd403e8081005e07a450e90b8941300043c08073267643940188ff5005601f447391e30fb242e414a910510fa1c7a3ecc743261d10163ae804909e50ece05b921886b701cc00087810a150d0619e80008143413c2aa90e50002028419ed2d3227102860188ff500021e0402680a1080a0a34189833d217200bc3a187a52236142c288807d11ce23a48f1895504a610a41ad433d809200043c0828d06820c4c9bc841b00623fd419e84630826078c0188ff50766446c315c50f0c6e4d2a202c0311fea0134000807300de446c848851d0eca074c04088e5248a49fc2c991270ff6451219ec0010f0200c47fa8fb706260d0419e84750c56074c848806f080a4de2315c0311fea00043c083b3223601cc9cd850b071e1444133862b01010ece28e8765010223a4974895514060d643c682db0e7a09a2050c0311fea00043c0804d1f6e44143ec828b27364de41a0833d22360074009806f0f4a424485c80a108ea0ecc1cd872b04d51f6688283ff263d18ae16d933e877f25541ac40a180623fd402687a5217202841df902104ce0b6c31547a58eca147401787238e8616ca315c76500623fd428e802b015e242c93288e711ca4ba42c988f5248a280c89380cf11361e342af91330e7a14f427745ff8f4a0b6227ed27f09fa1c8c966457d8ffe449a2aad1b100010ff639a872910a1000689f83fd227215f43ec90b90aaa17fc848857d000240840188ff514064ba4485904f00d228240188ff5000240842be8a0325d218aa4cbc7430ec22ed498745558e861552485c02b009a01f23ecc9972266242c9748a030afa0004810913f07fa44e43b080311fea1e343ec873d0e82449c02491412422180c88d852b09e1265e48592e914062394089857d227e0ff489c876100623fd467190c500a202c4872875d00921e343a0887d132d338e48592e9140615f489f83fd22721d843c6873d0e8221f40249141220a0f1c14a826a98e70a54639490b8bfe42442be80311fea242c0258a0980a2014c862808122361edc671490b8afa00c47fa8001254518ae015807c8bff15f40188ff500024084015804f0c5617fc85c80311fea013c2be8001204244fc1fe91390ec2242c89392110bfa446c39e874122820124504910510fa28be899852b262928262ff90b907fa44e40009021009200c47fa913f0afa013c2fe874122821cf447281131411242e9748a0311ca044c2ff90b900623fd4027857d227e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b499d80311fea00b438b92e9140623a44aa88e50226239c287800d226621dc43e80492282441414a83c7218a24e411e8767233247e416d878d06260f7c1ae871b0976112419b909102724d444684337835647c408880b30269099e00081010a520572076c101015a446c000815d227203b4087d10510fa14ac89940ed81da0fa485c80452272003414a82a7078a4314872876704ce27f4500811312aa043a133d139001a0fa485c8295218a1d9c07680ad2236099c974913900021dfc080806d267605741f490b900623fd43c687410a564504899860d125a04fc04081d52121099e89c800d07d242e414a90c50ece0a9c87283c501da011449b8957021f47e41ef8449097624e416d835c81db02b488d83e9217244e408784050abe03b2087c00102020574036877f0a1e19fc19b40ed80623fd4000810100da1dfc99d81c3010223a44de815d0a52449c287867f22661bf42da40ad87d242e489c80311fea13d40568029005a00ac83690210eba043c13380ed09e210140fd85810a9d03b61f490b90eba44e40878267078a03b420242678c0a0cda087c3e921721d7489c800d020200040188fb7220a21e48a083d10c1a09b420282fb01da0b0c035810e81db09b40768186821f02cc3ae823f004e05040b2816704da101417f82f701ce11d41a2810e815b00c47fa91390a3a1d9426b83e92172003408080010e2e239c47288e9022649144aa850104ce0f2c0c7863123324314035834305260a54872910510f245043ad80ad03fe01141e884bf04da0b6c1ab40ad820229bc08a80ad259917fe2ff84748e3f01ac989463186260fa485c8031001a04040008631218a01ac1499145022a044405987fb026918c689c876500623fd428e871711ca491428083cb022606949e143cb820244e43b280311fea147438b88e5248a1404308909102260f2c86293c307be46642fcc313085f01a479881c08797040403483e9217200c47fa91390a3a1c5c47281130eca4914280826711d625d447388f5001a0004989834305260a548729105079641b41f490b9227221e48a0875b07be040403484bf085e0e742fc90210c5f02cc08a45f98422045400a80ad0f6a09b21e5c3e9217244e40068295220a21e48a0875b05260404034823f008a0f4409f826d0bf21834942830d0936062a133c61107d242e400680311fea18c438f909107960a5413343cb87d242e4018862f001a431416193c307be4d8c1e5471f801a00c47fa81d3033244149e18295218918c6080806b00d243148488199278518be46a800c8c171d0c01788e711ca478c08989f304a6466424082c90b5d180601792710fb10fa60188ff507d2446c02987a522710fa6123800d02020004018806d07d240840599349057e17ee1a1811487d344e4000877f020201b499d80311fea00bc123800d07d20d4c3ec82c5057e24ac98992e907fe01f402790908b5f1d9c028919923f20e1c254833d8652252c4bc400d827a00c47fa8001020204ec8628051001a42e4017807d25d2280c19e85998ece14d63a1878c83931bcc458413d820200040188ff50a22057488d851d027a44e20aec06d078104f6000803111563fd2006c00100623fd4006813d0a220f0488d851d0a2e214c89c413d801a057488d8001078201243ae852d0a5609ac89c913310ee45041e3813d22090576000833d02ba07248368045078a14d20e4c15d03920004080813b218a1dcc0188ff500a200b403f92e91406161c1e391772281161e3ae804904d505760e48001020204ec8628773001a00c47fa8051220a05742c3906d005a01fc52b88e50626044c92293c30a020f7c30891cf022a04022c3c58726a507260188ff50392099e0f19104839300c47fa81c9078a076483641c983860724848826707972f7c8364267801a08fc0808045027e0f2c1338027250a02cc1869197089d00360188ff5020201a484881cd020201a4036911b00623fd438f91390a3a0574000813b218a00348938599002614d22ccc0311fea14743b98051078a0f1c8369141005a1d0403f857da5d2280c1fc400d80623fd4080806d22361c7c89c851d000204ec862877300d24244028800d126e4f0c04088e5248a0c8e0d28500801b00c47fa92e9133601fc44d802b226640843ae853d001905760008101027643143b9909100623fd40289277220904ee03586008203040405090c500623fd4827804d1f7204ec810815d22660c7430291390afa42e4017832100fa1444291893524390c863a1802f0ece013447388e523c6044c4f98253143246648fc838709020c84191897712760bc22bec0a1218a0404023815d2266181409d902100623fd4827875d080a04dc278855f0b02446c2889127141a164c4ce85af11de08bc040415d8e3e44e409d90210202011c0008fb710fa21dc882914102ba451209dc101008e166489c813b22b64504962859922720404023813b22b645043a080a1218a1d9c0188ff5209e02bc015804d0002181427884ed0eba157c85c85fb11ce24c403e8a110a4615f487245fb80623fd401588f523c603343ed8253041e44141ce81fb030d04ee05090c500623fd4827851112162394922813b226614f42959127141a446a09dc5992272144443e9105014243140188ff5209e166489c8767121623940898a11027643922ccd04f0062) (q (ReplayFast.packedGroup 6 0x45a623f8893145a263c513896124220ec42608385070e091c1a98e3d060e11ac94281ad081e09fc6cf5105a2820bd420d9105263a08a41189169218a468c65f849b23824a348ce82191cf21ae473e814902e238949b7c38726db20ec9085169a63a45048b490e52532446a8b4d31d045244148b4841b070e4d8c68c84951772114495c8d4726d74a84327867d0d06350c6a0885b106a24b63628883125a224a9b1c49b25321b548a68171180945a698e910508364d8c24a8dd70daa45a26ebc2291bae2ee29b4c4c122da22529b1d31d220a106c9b1929926cf08a46ebd2a10956193c33e86831a86350437681a510b6172c6eb53658da64d529b1d31d0452106c5dc8c0509364704617883926c64ae461a53639772301424d914f23821b548a68c2b185e05243619210a6c323542b3535f8b7a4d760738134a653154c2b3531da2820bd4655931d26ba4ca48629353268247047118e52a6bb125424e8e15106e394a994d141265230729acd1c1229a39340b888391c294ca68a0931d26b20bd46558d8f08820dc4994535b917222829a4d359106220d472681790c1e1aac9a453598d9e1b4c72688351ca54c768a082f519564c7470a84411b1d4d0624a90c502e24d029abc6d50e8945e6327867d0d06393c72686ed034a216c8bc53558de622e438653498b8e1c2a98ed14105ea32ac88283df08360e741c38447269239348e090c51a5e1b3c3418c1d01320dc4725931d08c2119424e8e530d9a48444c88149144208040c786ef0956245c4b4822507de03ec081826f068e37d298ed14105ea4c7465553518292063c1005349a20a0e1c8a093491ca64d449a9c49d218a1b8438d8c1ca6a3450488283872692394c9a5c49d25711d163a2914d007e03640b18026a6934d0c20d86c524214d160fd870ca68705240ab8d2f09364d0610c80e318394cee1c39210a66b09bc1f85211890a4842973c4ab0dda069442d822507e625b448d52b98da64ae2966c75909dd0a2e3c0828aa5171f9c25c834900d60d32882d141220a0bd49458caaa20b441488d8c1508762f32882c37922094a6624d9298a52f1df426a5105a2824a5c882928b09364b32969d2a31a814a5e17a9141252e4a6487292d30d721b3c36992cd1c6234bc7268e53086a385441d85c725cd4b4e8a082f5252e4a6487292d31c6210d4994d31d1c294c962eb8146a63f08442b6531da53234bc2e392b9262b394c41b86cd25cf4aac241864f0cfa1a0c0fe8e4f1c9a04d40ab85cb017e17ac10a92e3922a2732969d299259b08a469392c58876339a95cc8c3227d4ade4619196a5471a0c950c5c725554a6636a871aa52f4a5c6558231197d43168628d2f0462351294bd2971c7a10ec6cf529784624a2e718843b1b1d49260719248a4e325dc5108990a4cf0fbc1118326a4930864186830702de4922930c6ef02060892924c75704d5490633e857109661bcc458877d23c148461d68961144e224a8ecc48f06ee134217ed19d0dc20bf445151cd8ba619128e5c0e3233946c641c8882a35b038c10c51a39a8a038c61951978b8e1c428cac6f10cfa1c328bbc0850229456e2a985a0a2b301ac0134e23906a20dc7115153891e3cc28a2c06102294506247837712b144fe3e488a2a27328ac4e586fe876b288c92442f5838608b4117910505ea0ed41ba8958a24f1b144c843fb8792213a1dad0e5224e1b5472842f5838644141178227045a2ee46198c1d04121b543a286f3229a44e41b782f5096623044588475099e0fec1da844aa27308bc61981c3220a08b47988c1ca26b26942b65133a3961682893d10521ca1c6c60e911b845a2e7a882c48f093643969208229044e32aa862c22b045239421b4c49306d142e63c18506a15b48dc4285091848e0c1a836c6ef034a13dc8e68224a09f46541d65021944626427fac3db08de0c227e8c46b06113ee605f830a9e6312cc46084d09ceb1b1441a8892997b20d431d4c9382fe4532639c1af004d2f7e25984ce94df271c2f3436986d212c42684a5789ee189a517c6d5245d287e1c3897692771bc449d4a1d89021b0c0648a0982ae0852500c68313f31b3c386497588860dec055494f918212cc36a8491251a049c26849119222085249dc6750e1924d64a789b8925b236c513491193522442475c783100923564c18a2a9157289c46d888890a7157435b47b58f6627c40648775945226a42b6471b81c64a3238bc047216918c6257843122a518ae13c83468b6b1ecc81143e991ba167a1e5c6d5233d0a3e36a928c827b12bc21c84ce821f014428d8773020301fc9308500815b2e8c0818b968063013403c400da4de0202000c00102020cdc0ae911b015a003410f82b50062431488288e5022627e2018c13d006202b400682b5021e4412018c00102020cdc0ae911b015a00340188ff5005200bc016802b1fa242e48369021220a08fc14c831d01660a3c8629133143e42441a2c06922b10cde05687970019043e08780311fea324c03f4267a4e24c3a087c001015a04040188ff500a6446c076c52d02b902b600080311fea44e41f490b9015a012c027805100a64244862911b18e61e043159104815b0fa485c9139001a040400080ad2236057407690e5054e043a076c0ad22360004080815d0a5644e4056911b01da41b4133835307d242e4000877f0202) (ReplayFast.packedGroup 6 0x490426793f90ffe1c3c61a8c2d02221c443678e23020619f40fa884f245640aa9fcc38106d62fca9f9d3e327e64fde1c08bcca7e74f8c4ac849127e54fd621c93b0a7e7367c1158ce6a7e302fc10c53ef8d7e2642902c49309664812639c09901a6081c0ff8689035631ca9f6c37d21514ebe22193aea7d720ec1d653e982c64f9e2ed8146a7cb22fc4ba53e388864f861be93b0a483230424986d311424d5492093df8926231c09e53458daa12448a684b311821bcc9a284cea7bb123421f84cea2bb1a0c8ae53db81920bc29ecc83711054f5e9ac8a26a7ab06c420953d38de61c329e8c96107554f3625988bb099d499e37a9222a32305c410c49358eae09a2194c329126a168269ec487143a20ec48a8a2d2731330646388a299730d4c2684143828620ac2ee494f8daa253c1c64ca78ada154c73b4c97891a133a5cfc2f5173e4f3493385c70702329c1138c7d14fe121c4f393bd12b217946608cb9091a1ae436787b3192e388c65d889723222872653c8c924ce171c388838119f62aac4f38571277a25642f28d470fce34f423b848d0d721b3c4458d0f0f66325c711868d095a0b2444b815b1442287c65353cfa49618ea9e6cb9f27971b54248857112b21ffc2f2438d91820e329e4c85b21294f1e08192e6973f2e7c9e38491278230ca5cfc6f7045e4f1c9e28b9ea78f4f1c62f822b197d4f1e113822f1a89499e5cf82271771329e65382271a4d325e64b82271a3125e6255897b12f225b44a59266a78b12449e0c38112b14efe9cc919104294ef62dd86d10bc924ee367893aa523124494853bb8ada1a6c37f53b988b20eaa9dbc27906914ed61c3842107554ece46293af86fa02aa9d5c6bb0cce1bfa9d4c75b0eae22929d3c7c7243d4e8e07291a0a74312c41b584d0942f285c4f6539f8cce17aa9ccc7b30d92225a9cac49f1145485e36489f0a15b485c856539392c2289c73a493f893e087222bc47b26be261c260845708aa0bc41d68961127d4d7e49e895f26bd4e3e3d4938d916e228a9c5c43b05754e1e22c82dd07554e0e2a9856ca70302642208206a6fb195441a8882a6c7172c32a8622a6bf0bc422c83aca6b71b549a05359938e17aa9abc285255d4d4e42f88650f7b1f143de873aa687024409a53418b8e1792986c4af26194ae641b933aa20b121441d88928f7f09541c883d28e0f0ddc1d8c4b309950bd617a9141220a0ec46558707229e47047248e4d0f7e39449a993411c2a4d0c95c531f8936038c10c816302de1c6c35380850132009c9429249023a02f295cce151c9a394c41d84850d86199c4499091944e271c2f847bf8e0e4704726914f09362cfc36a9357229a05240b88e150f7e394c8488e4f0cfa06bc102808b1b1d424672486ed21214a5e30a859ea123172c41d888b0d8619542f592b913851efe36a935509361b548a68149229e39248e08e4d0d86193c33e87bf1c9e270c2e593590bd51c1e8628d2f183a4244327867d0d06393c72685cb0d8e1c1c729849d0da61efc4d189c30de622e438788a3114216942de87a91062392472585eb0aa64c7a3dfcb3f136a45e471886d3093a1bcc45c84b7114622c445987bf252d1c1e3418e4d0d8e19f472785cb0c9e223441a8cbd1442289c37989b5138e45e42f58e310292055c25b8e15092a0e3c1eb83d30eb609544258825116222d420884130e0e04ec0f981ad20b204ca98ec6831c9a19f472785cb0dda4ae64e091738aa6392a848d09118391d1606f937c897b0b341b084b906990ec6882914104520ec487290c5097a45cc3a28d19106e4ae23a2c229218a45cc41887451a8220d495cd3651a8d1d161148bb9263a1254862817907ae0e141c78744a2e720c43418d41107220d468c8d47092a1b4c9ad44bd84520ec45dc9141218a4394253910526be346424a93630c9e19f43418d431a82172c8b984bd097e171c95c8d470d8a224c51388db1106215442d8d270de622f4963870ea2e7125495c8d4722e61b144498a27145a271c4c785eb098205242128d2719ce0e3c9bfc25507a54df606a8026a6e70dc412a82baa63b2aac2128d2719ce0e3c04c8371040e08140ba8165035a4c7401380d523014d7e11483b122824314872935f26e54dee46e85a0a6e74b4c5dc53718d5a162a9afc22907622ee48a090c521ca4d8c327867d1a86172c9af849d1a8e1b149b8535f99ce19f46a185cb01320dc49af8d3d25721b0c3278d4726e3496c893536384520ec45dc914121234a848624dd78b1630563aa84f093c725fc51547459bae349a1d8d10505ea126c8a7909125321b5488d8a4d185645348e093630e8a052461784790d8620e41d88c15070e10749b883ad031e06bc4ae8c3112d2216c4f143b185ea4414848929922364d8c24d86d5229a47046178839229e30ac3618a4d0e8a11e40a481ad26e6193c33e81f91862172c21485eb139a233c4708a150762091c5e6827f082a0b0442a88858f1222129b9d11b035a4dca9bbd18311254dc69b89373840a022c5e6537188f2193c33e8c310b9620e421485eb23470eb48b4c8e11399424624d8231094e08a48d18cbf18664a348ce821923821ae473e814902e205bc0b18e79111611fc712883b11262884513896122d210746cf8e3d06e24dc44bb83af058e42429b8c49b04120e144df931d88d64a140d6827f081d))) (q (ReplayFast.packedGroup 6 0x8345728026a7070b9476052338db21264919537d84f210ec161425f8f2e0afc11f802704be1cea9b5c7bb0f861cea9b3c7a30d6d4d261218241068d46468ce803f1c2908de11b8239172145ce324864d0ba61a42140c281057d446e1e88944a20b0b4c1a650e58d7a4e0a42bc7c10f721cea41fc83f108a1cea419c8571066220a862c7310e4e214273bc8dd13a939ce3ac923f09e203ac1104e4b8d621ab432344c586ce1312724c22b176d2d961188a8c898b09e41a542f3898a0bcc2a882f516ca446c9ad90e49c7b021c718c3650265376624f88a09b1f172c32b85ea96cb131417990e50aa20bd436a8b650bc9329e1d986b68eeb1b243ba939896cb1314179855105ea171c60e4551845e08c465542f59ca208b465f42f3898a0bd42a890c505e608c46198b651b1d31ce370939496cb31cc5b2919d1b12213a5b2cdd9094e31cc712883116ca02fc07280d301ba39cc4a28e311cfa1b8424f8e15043a05240b18e79004e1b0c6cf8085094e38c473e842908f60dfc4f88e3d070e0eb44b1894113524e3c68c8ca71c0604240994e31885211ec445922b0f660e1c8b78e3d06a60d547018d9f04f202649c54e158dc24f8a639cb651b3e249406e8497043a05c42208c729b1f0bcc86282311bb238546c74ca78b4a329a70ac231186602fc0728e7301a6037470a8e311cfa1ecc23d9399145226a43648b9f1ced346623d83551a3138c65b286e1093e4f8c9fc88a1114a05240b18e250f5220244038027010a10a4099845702120d547014e158462385473e86e1093e4fe410e8e25107239e270ac231106a39e410e8497106e38926c7cdd908f630cc8ce8d891cfa39e43628d8f1ce61ecc6cf85e10b4a39dc6fa9399107624947124df58aa64d826c7cc330b7e17846cf42f3a18a30741798e4901ca16fc6c785e181320dfc09a42f3a18a370c2f082f30f521ecc7298b3f8dc2127c9c649458eb609b22f0c4890902394c70a834f8dc24fe2179ce510d7a307459f8dc3218a0d3c72986e1093e46749f193f9043a02fc06980dd0292058c70a8e4d004e392c2d485530ada269c4d689a5130625844e3894513d60bcc45b88a110624e7a179c0850dd21a7c2f082f3048e363c1bf89f11c6212ac1c3845f075a0b2420d8df5215b09ec15d49f1887609fc15d42f385e611641d745e18bc21bfa1a7ce511b8645cc4f885a91c950d2e1a7846b069527c64f886bd26c136260b98a0a93e31af44f84925892e46422cbc6bd227227c22a8c4c505ea15441148dc3124a1ae43688e490da6394c3d980c90b2e28a44d48b9f1c95346616482f0973f154c2b74925a6822e7a2cbc6cd090e2e7c11488930b2e26449a48e148b2f08a43418cbd1c9915466c484c505ea165c36a93fb124a370c70a8481215a4b14729888b26ce4dac726883b27aa393c37685cb27fa4df47248d190aa225fc5159104a6fb394c70a8e4d107612049cc937d14554ff644585bd1c92392c9cc855313c54f562e39240a6fb394c726888b0dda172c8b9897ea6d705cc34182070132363a9b3c6c50d9239349b38e48a6ab172c4e0515d84f21052856d3fb0daa0824379915d093e46749f188b927e6087445188a102de1d4c856515da7f61b548ae8dd6a63b22f4969c7e719cd4576379915d236322f4386515d9c2a394c41b888b1b8612043418e4d0d8a16ec724931d14424e62492c2f5098a36242cb89251baf1b542f249258b8e24926c0c0270e6e1572618c86727a924966c086ef0b4a4fec36a8d89180a10a437985bb117a30ac38685530d0619f46188c05185e20e47bc910b124a213a6c0c5c71859350607d8224924b127c8ce821d114602fc61787a9124934fe13c8d27800e0d2268cc6d501ca34648504275882a09d43244d1982de05cc6eb45979b024b142cb4d0f885246c2673c4b91165165e6c08d271a5e351c67d847b25a6351c4458d2f094e28845138a2b122e26d44e38d0f08523464673809922ba350436288350b2e081c1028149036245ec6a145978c9e19f46a186ed0b9625fc2f5814903fe063c11286210b2e34fa687ca2d131e289c46d86f31a5e351c67d847b25421304341867d06aa35046a18d0f26fa45e63f388552429349e6978d4719f611ec6c08d27084a4daa6c4c4c51b1210d4220935527f645e467352d39cea4b4a8bccd81045238c472992a10d0645e472689d1144632f29fdc6d522d54d562629354a7f305c49f14d89898a36249aad35527e54fde072919ca7e71b4c37992c0a6ab1b4c2e393551b014f8e24f914ca6ab127c8a681fb26a94b1636993409b13362421d92c5098a363a962cd8908764b1436a934117994b1611492c51b1313146c4536782e64c56072821aa4a70d9408d834c9b134ef46c486d504121bcc45e870d0cfa07ec10d914d08c222c4459877d0766494c43452418de219f4385522b906e1ecc9cc916f1442289c4bb8961270d3626223841b1b020dfc2e38d8904524c5470a4d899b0234bc68c8d27070e4d9a6c0cbb9173f08a460e44c5973e4f8c9f98d89091a23249158439098a2f3420d85c70e2219f40fe813301f63602915cb9f27c64fcc9fb90a89c47040c81e4d89973e4fcc6c48d9d896623049ee4d89973e4fcc71183811e6136066c08d891b3a40ae1c392e699831b4c6604e23973e4fcc464813d274212cc4ac85710de6) (q (ReplayFast.packedGroup 6 0x1aa401e835d0ebf162c75585650ebd0d762338473061a097c0f480ed007a241c1738209077e011c29e8e9f04220d745d744f98fee3aba1aec3c11d520b9c10482f3042204ac9ff8cff06260d0c27d84f91d4a09cc4fa825081db07a40768c7f1d921dfc9fe91f301da01dc12f802908ce11cc186820927063b043a388cd124e24ac4aa92e906ba0d6418993ff1d7604bc0188233175d31fe07681e904be00a42d98ecf18fe145c9c74c7f8052014c03e88e723c64ff47608747119b4e0c9218ec081db07a412f802901da233463f80531e5616cc77893ff06260d0c7a4877304e624c48f1825100923cd22d9c0530e7e14743b285b29e57014c26b82e7005202bc7958049008e3cd4785823b04a2248c493892b002223dc97480cb029601e2795c73f0a3a1d94988890a98ff00a463f82e71f023cac473893112a60d6418980471e0e4ffc77591ab00623d0c0e381df0f02471478c83ff1ed93cae35a820b0d5e1aa4359820d23c609448f891b698ff1dfc8f948cd81da0b9c03b825f0052119c239830d0d6a1aa42c588cd0aca3e44024800504761f64491892712562554974835906264ffc0978eed009a3cac01848cd8d6a1aa42c582e700ee119c239830d0ebd2086288852302ba3e023afc13517c903b617381e904be00a42338473061a1ad410486a908e21d7c123823b0e8e4c3c491892b25d2233463f858b01da135c029826700f2145c7cb804707b63c241d48cf51b72030c0a5801081db1ad4354858b0e8e4c3c49592e9124e23dc491823b05ce01dc014846708e60c340768511104201e4795812f02ba1fd47c54f2b805208245f28baf147e159406180470022052c7844821801601340678565104103b63a3930f12564ba449388f705ce099c485800b019e159477680ed1ef531fe3fb81e8919b1d1c987892711ee0b9c01488cd019e002c13387f70a220b9c03b846708e60c3435a86a90b162f94097815d0fea3e7428b8f8a95d72bac7bd85211efd2bae28b851b1f1d23363a380290aca011c46685110a7e14b413380531ef523362b2855f0e8e4c3c49592e92426180c3fb8f091f1e078404080310a362086776815d1ef51d7e0f493fd0fea3cfa2fdc20d0bf50e8641088cc83d307a4189825f07421d7c483c03d1d351da68f189528ebf0b9c1ac895323c609441dfc049007a3a8a1d0c47308da07a41a4834d0626097c01493fd27060e843a39243077e249a1d0c0290d6a1abc35486b327061d7c1ac895725d2011c78083a1010201e4288805315d50e8610581c303be071c7958f1307fe06da0f4c25f27fa4e0ca05940f0ed23a8c0f493f91e4d07a69fe940f0ed20e84751846708e60c3412f940b270600a4483875f238a4e541518f2b03d223a44aa931683d300a435a86af0d521acc63f807d0102014c02781e9236e3c4c3258f3298ff4e0c01486b50d5e1aa43598511272e00c403c8edf00a6013c8db8f1312523cbc0d8858b000a159463f539783be4e5a9cac0291d461d7c1628f3507fe3c4c027939500f2071c9cbc0471e014e563b0873f0d6a1abc35486b311d24ba44aa8a03281a1e3476f85110a3a2bae96791b68ebf1d7c3c3877b1e5a3cd4029873f0a3a16ca483c20d1aca0c7c08a8ede8ed30e8412f93fd28164e0c128892712aa5034a07938304be011c106811508ce11cc18682091db604ac48343a1a81e119c239830d04be4ff4a0593830d521abc35a86b3229200a47608e9b0e8e490c4918113272a0e84761805101610e863cd8ec10e8e00a492191e313fe248c9d293971d9e1dec15191c51d8e3b0411d801908ce11c4023874f1d7a0f4c39d83a110422bac466876910be3b5a9cbc7610f1a144428e85251d923b3402387b71e5e015475e8ebf0c220f7c02781c7272d4e562338473061a08349ca8d64a81f00f412f540d863e0d62a05cf391da600a4128892b25d200f40238eb31e1e502635a86af0d521acc10681d90062501e08a91e6a80b054c63f5403863635929fcc31b0eda0144934c35924d209ca12fc20b041a47c412f5395863e045475d5383a8064e0c768425fa7f2097c2338473061a082c236820d004e09041a493ff28024e34a0193951da1500e17182e71e6d5006a00831f06323d32a00c6b50d5e1aa43598ee10636479a9ffc20d02294fe612f846708e60c34105846d041a3d7c7628f611e520bac013824106923d049c68325022a3b8a12fc46708e60c34105820d04be3d7c76293fd1e520bac01382410e663d0456393f904a23d5c491877300be044c1398313022a2be40818ee2a7fb082c10691f0a72b3b0c75d8ec106320b949c6425fa72a082c106825f05ca0b9c9cfd1f11d8125ce1068115062625ca57bc20b041a2bdc0135349804e082454b8ac70132483e1138a6c84bf119c239830d241e082c10680272692097c563534988ce11cc186820d0416009c396920f0d6a1aa4277858b041a082c0138ac715f247c423687f7057e4e7c9a4938d0ff6040c77d539f823e466a9cac46708e60c3490786b504161aa41068ed11e96009c11f872d0e663cdc1718ac727f23e0c9fe84ef0b164e7c49891e30fb24e529fec46708e60c3412fc7370e661ce4105820d147a027412f53f98a164f8e297852d057d4e7e106877300be4ce4139932f1de5483e105820d241d4e563fb8fa8a71f1fdc765538d8416) (ReplayFast.packedGroup 6 0x1347de8f4f1dee1004989405b9dae3cf4300899700a201347df8f510bf63be2006c20d041647c400682911db23cfc300899700a2016a006c20d041647c430683cf1eee3b6479f8641001a1f621e7c60d104a083410591f10eaa119c2388899109a0f4c3f78807079e0f4404086418416070c0ea81e11dfe100c0db43d18ec21ad435786a90d66239c97491e914061e343a18ec1000a3c04015922903c22b4c8db81390f063c4c3209200879f3b4c79c8f0f0fb2078400643bf877e1e043be8f50877f3efc3c28f4c84a33bec4538ef88397014c280410187a2062a02ec8a71d71016e3a9882505223f047a9879d24f500261288f5d0012016c43e8f5480b700241288f5d1d8a03b4105820d00b601743cd82f3020207dc04f8f050422009c1048a94820303b41288f5d001201743cd8ec500b6072c7b381011e2e082c1068ea7009e009c1288f5d04823d043b3823f1e523b140198ea7057e25cc0958a3a8203070c10581f108063a9c0e0802b0c2219047ab876500a604020e5c8711eb9017602d800904a23d74076805d1e820efc60481c3079e3a9c292808111ce478c3aa8c7f09c60bca02ecc090052070c20d8e950ece1d1c78b81f103da3a9c782852500a20204024887126663ca202dc00904a23d74105805b036e100c1df405b8416083402e805b004e09047a0405b9e2e09447ae876704de03b4004805d0f363b14239820b08ce08348f88027060e3ca401988711ece016c06081cb1e0a459443b8f62818329ac15f809d1465016e02d823d041229fc5188aab15ea03040c8819523691e6e288851f1eb21d7e3aa82de80bb3c5c00482511eba03b402e8f410e8f1d1c292803d1d4d1d1e3b38c090f1a280c974803d1d4e0754040405d9eba01741e783bf90e23d9a02ec05d1eae1e1c7ae8f171d4e07540278525181200a400c86af08da01240238f291e0a04e48fa88e723d2478c12983a91ec621c47b38ad325f61e74459405d80523c5c7ae87650a32226c02e899d11de00f475381d500f500261288f5d001230243af80291eb603b423984670d521e6c288803d1d4e148c28e8f591eae0124023857f060e3ca478284eb0c061d1c129892b25d20efc39787cf100e22820dcc20b0c6e06e23cdc009007a09447ae800918121d7c0148f5b1d4e1e6c483807c98131d0c0248f28920f239c8f189071ece302463fc0290092011c7948f0504a60e741d4929f1ec530268f1802900923ca43a38252920f4ba45018e1090470984183479b8416014c028804f1eae3d0478b8637038210341ff8f6710e63d523afc75501d916be0e6808080133d6c076800905d31d5429e82df8afe13ba004c2511eba3a5476280ed041608347ac8027047e09043968f291e8200cc3a1876700121e344ff89fd1406478c08992e92486094c17482df0e8e305492b852b1d4e3d5c914890b0b5d1d1e30286031e0a0ea47b140098e5a1444291851509e23a9c7ab860300123d8c4358f6689cb1abc23688010fda22ca1d0c22916a50d76105820d27210a0639787ce84bf200c076425181da20047b440ed88ce11cc186825f01da3d7c762835d00923ca417580471e0a00f4753802904a2249c49588f725d20e847ae82811eb2159429180cf001601f2140cf5d1e52094449592e91d4e14f414083bf1eae014c28e807c877f208c3af42819eba3a9c357846d050214747ab83bf0f0622d2140cf2905d63a9c10584e51ad6070c0e38281036e3c5a1d0c0491e523d7c762825112564ba44918113008e3c1401e8ea7005200643a3890707423d5c3bd877700a63d047b393c31b760f941ef8f171eaa07d496f47478a863b147af8f2905d63c142338473061a1ad435484710b163d6490985650c063d8c1ed83a91b710e863a78f291ebe094449592e912461d1c11d8f05120e3d5c3fb84d71ebe1ad435786a90d6645247b0873b0f361dac1d049078c961d7e39e8f1686bb00f47538f5b0ebe144428d852506b9233693780788ebf00f475380471e0a3d6c0f080491e521396006825086bb3d748ee8f5681db097c2338473061a03b41ae43bf8a620f021aeced10052012401e804727063cdc7588f0d06ba0efc2728fa30e7a3c843af8fa913e6248c08988cd010201e428e80511f061edc7a548cd8416070c0ef92df03723dcc1ef863707fe3e0c9e18f4a8ebf00a439e8f210c963e0c029933c8e7b013c0e3807889cb078404080310a3614842928ef31f063e4c4948fa8877f3b4447388e511d2478c089924512aa490c12687d902be1c5439e8749073a3ea47b98fb509ca3e8c1df8f8318120a8c7a5835900a24ce418993ff1de5139635a84670d52180c275884f0b16203490f43bf80a6146c0f089511ad6140463e8fb7087618449a6435d807a3ac40248f37008e3c3401484e509c60d7447388e523c64914921824d0fb21d241ce8fa91f6a14b42a18f831f46254442888251f6d0d76288808100fa07840298fa30a563e0a0f4c467041211c467e8ddb1ada055c0f48db908820f4a076c25f007a03b20f4d40519f903b61ae825f03d203b44838ead0ebe23341e08ea9077e1d1c12891e313fe1fdc75787650a321e324fac0af019d233612f80ed120e1d7c28883bf0e8e14fc2948eaf1d521d945da82508ebf0b9c2338473061a1ad4354875e86bb119c239830d04be03b448382e70d6a)))) (q (q (ReplayFast.packedGroup 6 0x119c2398247060e002401580c3034e082402384df09d22f8c67d8dd5025e1edc783815302ae0204937824c8f6f00ac10680532452099c03e871511ce478c126811512e6055c7818f0f04f24c4a320c20b041a2b1c6b686411ad5185e00480c3001a069c14880ed0d6a1abc35486b327fa46dc91486168f0f1ad423986af08da1aa4359820d0692501a2d8c5910b6118f600482e3018603b400681a7052218f491493fd0c2d18f6171820b041a47c479646178fda3ce2148cecf1d5e3e447c080530a2e00ac105820d23e23cd4171807d04ce23a438a895524ca164c9988ef0834f030c006800901da11cc1058467041a0a441208027005247b47678eaf1f221d548f88047060e3cd478582e3034e157c3c387b71f42078404088e711d2478c4aa815f06b23dc4189805507be0ffc2008f1f1f5e185c31e47b7841a082c1208027008e3c2c3db852b1e3e3cbc27581c70cf231f23c3c55f041a082c1208027008e3c2c8f88f3508ce11c428885210b5a3cbc2758fa10c0619d47d683db075236f20d3cecf041a082c8f88f3505c6090401380471e163e4401481a70a423e843db8f1f0f0e1cf20d3cecf041a082c8f88f3505c6090401380471e1600a40d38f1f0f6e3e840f080810f0f239c47a821101a1069e3c381a70e7a0f7c47491c512aa4b5a0d3c04f0272071c03d88e5274a069a4cbc0ed12a3200475c49238fda3b4a410c07d24ea02c2298c7ed01d90cb60238f0883bf3c240ef8f6e801f014400780b0852347b427a80c3001a0024239820b08ce08347678eaf1f223d24015805105223eac8f883071e6a0afc1718bc7025e2084133871512e50a46028820b041a0c6c058893312aa0d6417191f11e69097e02380268187030c006825f00123b3c1968fab08e6082c233846d041a14a4298834d1de20c7c8f883071e6a0b8c0958bda829704ac5e440c3801a097c75780091d9e00ac19680ed08e6082c233846d041a3e040a5834904821d548f8857f004e0c1c02380c300b63e8428d813b05e63ebc27182911f6107ee1058209008a0f140fd81828297003412f8eaf065a3eac4a8824100123b3c07684730416119c106875523e215fc0138307008e030c02d8fa10a361e6c08a8ef080b714f402d40c39e163cd4171823b00a6135c0158467041211c47d683db0e920ea431f930f1b7233d40a58923018600424a8c32d001a097c7d580091d9e11cc1058467041a3d248f883071e6a0afc17194028ed33b0c7a68f430f363b8238bc34927fd14366e6822b19f10cb63f880ec837300bc0158ec0829b011488d413b80a6498c4a8405d914e3ec2018c05d1d6d0036076813b0fe203b409d879d001a144400484730416119c23886b3041a1d548f8830700623a6c7518eab05c600cc3ec85150a3e249c7548ead11ee1dfc0ae850d1d3a04bc31a89f5147a157c39d84eb0f9e20f4417403188ce11cc106820b001a47c4183813b0a22002429285230a3a3e3c76592ef000a3dec11d82e30fb205742868923125604bc776863725d228fc057804d1e360cb4018413b841608348f8813b001a0024106814d1d363acc75182e30fb2249c4aa940d06b23a74189813502150536105820d0a4a148c28e8f8f1d964bbc7ca80051ef60b8c3ec892712562554974835906363d1412087b7004e3c6c023873d1e1104ee0068511001203b4239846727fa0c1c4cb85250a3a04ec7668ec11d9200bc3aa857f0e2e13ac2988ebd0c063aec76a804d0c7e070c0e381b8827711cc236802b144a14c41a6813b1e721f642bf871712563c3c9749408827714c409d8f33029a3bba09dc53108ce11c43aa82e90afe011c275860307b604ec7808edb029b0b8c3ec8769281904ee239846d0a620d340158789041228c41718edf015e013418f813b019237ac0a6815107a104ee09d8cde829b03240a68b1116262342518c02b146223d48f187d91dbe02bc026831f01962b8c5738db1029a2342518c02b11ce254c39e940d06b23b743db9400944b00ac35a86af0d521acc8db8f851efe0b8c3ec875505d215fc02384eb124e24ac783860312aa4ba47c383590e7a21ac189831b1e323e243eb8f42932f289407645fb81922f6a298c47308da083408a91d5259d0f4647380788687044c50c413ba3920afa02dc60309d5003600483d1001a0834298805b005617ec9fe813b0eca014c3d29265000a16442c98f391dbe25cc08a83431e4d04ee3c486b50d5e1aa435991b70c02265c028804d009e3e147a18eeb1e3204ec98983ff058917ee1e88009001a016c105820d181228c4300899700a201347d28f470bf63bba604c52b05e51d8e39a87ce80b73b3460493fd1d821d0c0178c7f25d2280c3c687610ec614ac769805b0c6a143263fc08100fa070c02781b983723afa604c20b041a47c4569453187a214c407688070fe2002435a86af0d521acc9fe8ad3181246dc4cb8f8498131e9479f4ad39d823b243d2c0530f4929fe2e282f28a6303b43f88009001a082c10685311d9a3e944cb8a31a3e23cca298c53105e528964038eb8920f04d48cd489980be28923cdc0af0e8f166c8aa43d19d360024076820b041a0f42320c4df004d003600480ed041608340068e9b07a347c47518997079f3acc3f78eb8801b0024076820b041a21f443b887123e2016c0068ed51eea3cec300899700a2) (q (ReplayFast.packedGroup 6 0x11cc357846d0d521acc1a68bd11792040c7718eed23ce50042c880731dd5097e1158bd683df2b4c767410f82062f9a061c1031add00e6004804b1d4e3a6c01c8e9d00d6030c0878eb105ce07bc3fa8eb883df3a9475380cf1d65043e4a880c2819f0c6c99b80b08187002401c8e9d00da3aa40358ea500d23a8474d8ea71d5e030c18d8eb3019e3aac28a8a0f0061033e00480391d3a01ac7528ea71d36030c18d8eb30ff63ae2061ce9d00d63a947538eaf00da3aa43b980691d42012c00f801304e624cc49b811312aa266c4fe810f1d62030c16180cf021207bc12f889b1d5a0a341748eaa851b1dcc1fc93270e823acc75a879d0efa4bea12fcea90a2a146475582e91d5907be7508ea51d521abc23684710d663adc20c864d0c3a0fb46f840cf9d3a030c0358ea5009601b4754877304e624cc4aa810f1d6224c48f187d91d461d5c0348ea10026082406782db04da11041e28e9f042207145c840cf9d3a01ac752804b00da3aa43b99268818701ac752804b00da3aa43b98273126625540878eb1002608240618357019e04241148bac819f08241148cde8073002401c8ea900e2033a087c2e706b1030e16d80c28073002401c806f019d00e601c8ead09ea03ec753800908e611b4752834700ea0c6474d820902562ec410882271d3e07bc5cb40398012033c03780391d49033e1118ea081870b8c49a8ea28073002475387731d3602bc025933924a224dc2c9859b13363aac7598039264600c201cc51909f1002e0ea8615021d0026076800b001200363aa803d0a820b7a004c00b0012090406040098072033c01c919b00720034233847327fa0c1c005800904be0344061425f8a5e05720f4c20902bf057c53540d18d6a1abc35486b31d920b8c8db40c3818200f40618099019500e6006846708e64ff4183800b001203b401c80d128021fb40f4803305c609343ec892711ee1d5401e80c1147a030c04e84ef0abe27d4775803d06ba0eda126cef106323d220f4cf2706323b7a068c009007211b42398347001a119c9fe8307001603443998ae505c60edc79640d180160306105820d007a009a01cc46d08e60d1c006800b00123b247618ebb0632082c106803d06ba009c2858ac9013a2902006c00d00160024239820b08da083401c834701823b0c75d8593063235e458a8bf70126009a060c4730072119c9fe8307001a002c00480ed08da11cc1a380c10416083401e802701a2093412f8af503d22d7212fc467013a28f41aa8959149109365638ad703d30b8c0efc5931dbd03465208b0f013a2b22060c20b041a00f401380d10fda50045728b1505c640ba01cc46708e64ff4183800d001600240768039019e14c406041a798562ee40648be28183082c106803d004e0344179919b0412026c04e80c102bf089c54a40d188ce11c428885150a26305479a8fa10c0618141718fad1e160f6c1d48ae8819f11cc2368716807313d4105846708e208347618ec1007a009c01c8ecf0a8e0bcc2898ecd063a4bdc3f68ebd1daa0f6c2d883a9164100e63b9805f041a14542cc89fd02264cbc139400d801a082c10691f11d96002c00484730416119c1068307000a0b8c01c9348819708249078a968187082c1068ac7004d00e6104803901263c241088cdc801b466c7a28ecb00160024239820b08ce11b410683471dda0c64520802700760c1c00282e317b5002e004847308da083406181a700163dec0f48f95001a0d247a28115063604bc776859b17ed0036061800b1d56069c7bd80530c820024765800d052211cc1058467041a09040658307000a0b8c06782a304be3dbc78481df119a057a067c00505c63dec3bd824104161abc359820d004e033c18882170c9a3c6c7cd861d1ae1033e00282e31ef6014c23384711ede033c28892e51f2e0f541d18d66819f0b8c03e88e723c6057c19640cb8012030c00681a705221dec0f4847308da0a6414689070699002e06784df0c8218f42d38009018600340d3829101da1ad4239820b0d5e11b435486b3041a47c43f685b10f6e46dc7c282e301a216544a989571dd623d48f192e9022a093403e80810692002c12080cb004e05440238f068f6f1ad435786a90d66083402985910b263ce48f382e3022a01f4189933e8b6316c47644641841608348f881b88c7b137c0d3863d1d92145c00480c301da003414892650ed6248a31ec4df0012030c067800d034e0a4407684730416119c10691f1060e157c3f6820d041647c43a586b50d5e1aa43598641236e3e1417180d11ade18f44a9879715d6478c275930f0c0628c2320c801041a082c8f885170c7a0b8c79f463d9ba61e5c6b740cf819e137a30bc4410575137e00481a7001a030c4cb829083d30024076800d0186069c3f68290819f03b4004800d0186069c14886b504161abc35486b3041a07a428b8aeb1d920c748f88f07236e0b8c06780d10fda3e12068c20d281a0d649978eea819f00ac4a9895711ea478c97480cf01a20934005815100f107a600480c3001a069c14881e909be3b222d8c5911da5137e105820d273e014c076802f00fa23a44de85b1124507a6061863d0012185c2338473048e0c1c32081a70412137c67e8be515ee3744097804709c6376c0f487b71e0d137e2338473048e0c1c061820b041a137c0138135147928c63a48f8689bf) (ReplayFast.packedGroup 6 0x75408b8eb10a2e0bcc79b802f00be01f447292e90226491450182930b323ea20eac209041a010c07740a1841608348f8829b043e3d2c0008ed1008202847c1875d03aa3c84034806306223bcc7588f5f141a0bec4ce826911de0a9c04081e31ee507560508f830536087c7a580011da211cc236818f06463bcc03a859306663d7c1a381d524e50cce0208209041a0bec09180ee864700047688041041208341918f5f02320bec077432380c23ac410f8f4b01423e0c14d8a0f1f6e16bc179821f1e9602847c1829b264e3ecc3be8773009623949748113248a280c8fc850105260f7c3088fa923c21e343a08fb4862302847c1829b043e3d2c03490ab1de50756239846d01f6164c18c8075068e022470040a180e23c840368ef300ce3ac4025829b043e3d2c0008ed108e611b418880a105f63d7c1a383191aee14ac2828fa31af607540d2930a86233bcc790829b043e3d2c0008ed100820c447d4876724ee3dcc1538f5f06322864499893712aa4ba41ac807d05b600b449c83c51e190c467908ef31e9611cc23684710a5a0aac1578f5f068e3dcc207831907c637ba14dc21f1e964ff4025829b1d62145c29185210c963e0c7d48fa31e4201b418e8ef31e1a00b418882af0e7a13247b943118ea2102a14dd3fd0a220004768804108ce11c40338f830a2a144c7d48fa305621d4447c9281063a4c6413580e713260f5a10fd3fd00d601bc77982231e4102860208416800302fc0008ef3043e028414d8f4a843f087c2d286b50d5202fc2c5851123c9028610f80a11d620004779820b041a47c4015805100fa2394922811300da01a47c18f210ee60c8c9e1421f81423ac401580011d2e3cdc10f8fa90a461d0c1888f4b00a217f403e86010c150c460008ef3017e0a6e03580ed066627d210fc0011de602fc14d8f4b043e01ac004429b85361d3c0508eb10b4a1ad435480bf0b161abc23886b30a22145c290833709de484c7c18fa32292004c00c87792416180c859429b81423ac4028802b00023bcc03e88e50226491417982938a5a150c7c18fa30ee64f0c903850104e60f7c79086110bf102860008ef3017e083403092e101d900062d286b50d5202fc2c580011d6202842c98f8300ce00f4060852f0e5a13ba050c0011d62169435a86a9017e162c239846704121abc35980a100ce018c7c18f21052613e418791e50a8a191496a8fa28527019c7c1808905e64a04054c5151f5102860008eb10b4a1ad435480bf0b1602fc239820b08ce082410680c123e22acc5b5830f01922be2000c0fb0b4a1ad435480bf0b1611cc233820900ee00040508009061a04bc0398ae51f050286000804d0b4a1ad435480bf0b1602847d9859501520a4c2d286b50d5202fc2c5820b041a47948f8851100e648a47c14293817e11cc2338209061e368467480c91add02a6149829f1e6e16c47d440a181423dcc000802b015e02fc1058209066e01ec149829f12163cdc7d488e70e86478c12987db246a0e747da8f0d008e18340c5407b866a013482c82a500de3e0c79084d70b26074c03d88e711ca491427e40a1800200ac05780bf053623fc0548f3701420cd448082a509ae3e0a050c001005601340578fb30b623ea41888f8309ae0282188c3110ef61abc3598073042e142c28785370c8d02a605f80af000223fc14d802b0b4a1ad4354858b074a24047d9833f0143165402680fb1f06145c0549347062617d4050861d1e4201bc1ff82888c3b1abc359818f0c3a06443268b7911a1240614d804d01f61abc35983370f020cd448682a50bea3c843268f830142164c4fd861d133a2de447788d7032201ea47fc29b009a03ec4ca88ff1f660cdc3c08335121a0a942fa8f211f0627ec05048ff932a23fc0268595020a0c4c1528f830a2e28121d2c4d7067e3e0a000cf4b009a02bc05f82711f660cdc485927500010cde2d286b50d52162c28b85231f063ea43a783a500261fe40764001815e01347a582711f660cdc790802b121623940cd83191ebe000496c87218ff23ea2000c3ed0002229c7dd433f8d521acc15391e500921d74202852b122609ac1e2860e866f3d2c026864b121623949228a0d1f060cfc08991f907be0cda19fc7670ee23ea47db852d067d192e28b85230a423e0c7d4864b1f450cde47489bd11ca491419b820b141a3e0c03881c10c6e45d47d14337820602bc02682711f661c8408285931f0601c48dc877f0a160cdc288877112b6242a390c04d1206240449b88e904e6242c3b987710a223e0c19f8fb684e30c943b685952135066e11e811304e609c4390819b00210d761ae850a95cb164c27c4ae380da4ffa569c013022928c629182f293fb08a467e49f5841a265e035811492af365c1148cee92a7089c5e149519f0a3c8c7a6800b1f4924d6366848b1129249e7ac85911ead248e09a8110920f073400748cd9eba14747ab47d99b36040c6bb47b79de214547754717874618f62ca85931f090256105820d05e6025404d8027041218f45538a6704722afa31ec63d0cc3089c53d463d84662d92152c073054916c629187430bf914c64a0898a89f32ef45f380c9186d137e23686af11650e8e35a86af0d521acc77691e70b223baa1abc661032e3c72196c5931af10b7e28a917c852308a45e5425f84122eb412f87ef0d5e1aa4387428d8d6a))) (q (ReplayFast.packedGroup 6 0x3b14004806d1dc601cc7a0804b00ee00040ea8999034e3d820eac511038d072e004846d00da11cc039834700ee069ca00814a838f15fc8f241a7801201b40cfc0010fe204bc12f418b9e8a0c6477641399ec21fc47ac40fd808203f209bc60d025321dc79d4127822a04b2090c1cd1d7d04060d8820281fb1d5c181826881db160c94440cd822e0474004405b8412083402d8008818348f45c8407f8a2a0bca02dd28900671f2c0774001806614440008f9308e6082c2338209041a14fc294853d0a823ea47c18fa31d621d9402d8ed10b02028402180f70236049c7798f5f061207948f8808111ca044c92291ab11363d2c0378f2080b700047c980330a823ac429e8fa301823c340f0805b1e6e1d74024820d041647c401585291f06014c29f8fa90eca144403f88e5022649140e5889b10ee18447908fb500d201bc7798f4b23564f0c7af83df1226081c0dd40c180b63cdc02480011f2600cc29e8fa30a7e3ea4105820910ee3ed4306810080b700047c980330a823ac4015805b1e1a011c0008f9300661504758802b0a7e3ea429e8fa3018221dc7da40c180b63c340008f93006614fc7d4853d1f46082c104860d03160f2443e8f7280b700047c980330a823ac429f8fa90e8614a47c180530eca14f47d185111d2e47d4472887710fa21c49228fb51ee63edc0e5889b0c224ccc38c8f4a806700047c9803300260bcc0608ef300da01840348f831d623c8428e851b1f523e8c299874f063a4c6476884f11e1a3ed402d802b0bbe04e40e38f370e920ea40cf40c181823d2c1798033002600047c9847308ce11b423880fb04463c8403180711d623e0c28e851b1f523e8c299831d26323c347da805b1e6e0c3c1ed83a910223d7c1a38319270636c202dc31d0a6611cc23380cd00b6105a066c47308ce11c415582af061a0f5c49c40c185e600cc02580011f2601cc032806f1f063ac4790851d0a363ea47d185330e9e1dec18e93191da23c347da802b038e4eb414c863f1e6d02a6015890b015e01ee0cd88e480f31dc463c405b90220c32019c0c100f63ea4105820d0066009c06680791f46016c1e08f830a3245fa02dcef304823d2c239846d00b501e603c8eb1015203b40608033014a0acc7b9807b1f524bdc43c8fb4819b03048cd4079818201e48cd8ef280f308341058033004e09047a580c100f63ea4239846d01f645fc28e8f830782016e7d98351064a2902019c0a91da2083410591f11e6e00cc060803d008e3ac4786805b0abe466c77980af009a07641088079019a23dc474405b808e3c3401e8eb108e602a4233820d041647c41878f3701823b4403d8fa9041211c40d385251f46016c3ac8fb507b60ea45d98bdd0192301a02dc20d041647c479b80471e1a02a476880c100023e4c233820908e2016c7da83db075208445d940c1815203b4768807b1f5200047c9820b041a04a40908eb11de6190417980af009a14742928f831f4647c479b874306ba011c78681d9042201e447388f523c60334129855f07523ed43ac805a815300047c984730416119c104820d0152049c8f880430b020a6a054c0011f2602860218581251101ee0008f93102200047c9853300110006105820d00023b4410f8ef3008601ec07e8f830b26028409180c1026e009c0528b5d056e02a209bc0011da201ec0508123043e3bcc07e8f830b2611cc23680651e9604dc7d487f91f660d441928bf6826f01ec0318f2100ca3d2c06080a1043e3bcc07e8f830b2614546cd915f05663dca060c21f1de603f47c185930d5e01ec35985451f4604dc0608063011e3c8432286151b4904de10f8ef301fa3e0c2c9807b00023b44050812314a5028610f8ef301fa3e0c2c9807b00023b4402180a108e6082c233820d0612075409b82f3011202740e9cad7004d04de10f8ef301fa3e0c2c9807b01423cdc23384710a2a144c7d48fa325ee0c747da83db1e1a0ea459082230182018c79040fd80023b44021807b0a5e019c1ae407b80023b44021821f1de6028479b8e971d6200bc02682fb00f60a9c7a580fd053e3dcc0008ed1008601ec1538f4b1d62087c779804d01423cdc01785230a42192c7d48fa31e421d3c09b81d31e1a132403c429f80f60bec758829f0a4614847d48fa30ef21d3c15a93ac853f0004768804300f60a9c7a58eb105f6087c779804d01423cdc0178e9701fb01f452183210e423eca03dc2fb043e3bcc75880a11e6e00bc7c185930a2e01ec7b992650eca1dac3b9876f1f523ecc7a58fb7056a0cd42fa407b9d623e0c28b821f1de6164c17d80a11e6e00bc93287650ed61dcc7d48fb31e960a7c19a8d7901fa01ea17dc21f0142000476885a508e6119c184813303a90a9e105820d048201cc013429b861203da10fc29b00023b4410f8f5f0232466c0358f4b043e3d7c0008ed102320a9c19c8110854f3e0c3b9805f043e3d7c0008ed10232466c0308eb10a2e3ecc2c88c6d02210a6e0008ed1043e3d7c08c81d5041a01b41b1810a843f028479b80011da211cc1058467041a0d4c18481d5022e3ac4017821f00da0a6c01382411e960a9c288864b02ba3c844838fb2854f01440508f37005e0bcc03e852d25d23ea45018598853700040218ed0843f0004768820b041a3e0c10f8f4b048201ac149c043004d087e0008ed108e6028423383530612) (q (ReplayFast.packedGroup 6 0x435a82090d5e1aa4359820d0eaa162448284f301ee153c30182db060627cc8db8f3b00a61d943a0857d00f900ae104820d006603c2008c9f3248e49fa001c00b0022090402e800300e63e143b080010416083402180270056012c39140738002082410680530eca499403e88e723c602c402180730b1227cc16d80f6816300042cd85910f4a010c2c48209041a01ec07880f702360c0c002400384820004105820d0052000c017807300561d1c8ac807a80571ad410486af0d521acc106802b236d01ce104820d00e501ee104820d00563b7a02ec01100160004104820d1eae3d843b2805d033e00a4061405d9eae0904035805d24ca249c08d919a80bb082c1068029004d0046005800108e60824236820d06920044028876700ba3d5c7b0871d1dc601ec0589265018700bc0158f288163249c08d811080f70144009802912e501760088051001602fc02e8e9900f6004c014804100fa3ce4190878680f701747c28001041208343d280739e7200ae181802a80bb01440008209041a02c4067893705b64ba403e80290057162407b4011801601dc0008209041a3d0c7a680530f4a3c9c3ab80fd06060104161826d01ee0f1c2c18f4f1e8a1d043ee400b80020024009804b00e60044035806900ba030c082800b1d863d0c78a8f4d00561d94914807d1e8a2394922889b05d23d1a005c009002201ac02e800100e6030c082806900961d9c005802b005a3b147648ebf00f63b4c75e889924ee1d0476391651da9002e3b3800900d2012c009800100fa2394089919902420c6c7ab8f1724ca002c49382e91eb50486004847308da01ac1a48069002601dc000895102220ba409a41058012012c7ae8ecf1e923eac01588208187002400980c3020a052c7c041058a3a048202ec7e700b901ee7678ebf1d863b5c28e8a0e80bb004400087f100ee248a008c0730012012c000801100ba3e047ab8eeb1d9202bc090890b11ca23f403d8105063e04e47c2407b9eae0024025801300f604e600087ef1f15048629181d51ef501ee7648eeb00023e1431e8f7b03aa26643b4831f00021d5c48588e912aa0d6416d826905d20a547bf887d1ed90176000801100e60024025801300ba14743b2807b00de0484015807d24ca23949749245140604ec76e889b1dde04e417483a28273012c0378edd13f63be43b280010eae1f443ce813924f6087c1fc413b801201bc00085930b3604e478d87f11e4504e63b2804b000227ec44d813b02721fc47d2413b9f2a3e6c4538f9c8273004c174800082431d9428e80011d763afc09088e5248a49fc44d85931d9a0ba4765407b8a3a0024025800100f600ac7628ebb1d861c748558ed30fe23b2a03dc077001201d43b2851d00961ad435786a90d6601f44728113248a1404308807b1dc63b8405893c323ce0f7c0dd825100fa2394089813b07ca3bbc0fa8ee680f714743b28009009601f44729245022649940008a050b2604e43b2851d24ca164c00091ab0ed21fc47a2405d8012012c00980011eba3b3c778802b029601f4472811300ba3c7c0378f490ee6284202ec0011eba3bc476780090026052c3cd8fab009600ac03e88e5248a27ec02e8fae802301cc004804b000211cc23681b9018601f447388e523c649140e384d700f60d1c142806f04f600447ae8f351d9e3bc478f823b04ce02bc4688715033a1402008c4d70012012c0dc807d11ca49143b285010f4a3b7c7608f13015e06740d28acd0021071e7c08f5701a227cc796407b801201ec02581b9000201cc061807d11ca49140e5876524ca077c3d281c683bf01dc00087f10f4a077c07f41cb801201dc15f828300de012c0dc800100e6030c03e88e5248a007c7ae8f351d9e3bc478f82670f3627ec3a48fab1f5e066e9648fac8187002400988cd018614740a5c1cb0a2e3e42061c5111f023b2429185251ef61fc4512407b837249f40398009002601dc000807b0336067c0a581cb01a23bac0618d648397147428d82e91f41052e03981b903361ad435780770012012c35486b300fa2394922814b0396071c8db41cb8372067c93e8009009607bc30082e301863bc20e3cedf140a3ce20cfc8cd1eae3b8c7ae8f610ec2166c932419b80ee067a03dc009038e0002039c00900ee0004039806d00f60afc0cd81c7825e069e12f828c8337002400980010a521d7a054c76d016209cc1928ee280f7000403d8529038d01ee03b800900e6069c161846d00da11cc1a380710096004c09781cb00f602a477885231dd902a628880010152148c2928f1b1d963d1460a8f8f005602bc18c860503363c24472873c81533b3c78f8f49049a3e4401580af0a42066c7d088e503f61cf4785407b80da01c4039804b00f63b3c78f8ef11e920934054407b809601cc038806d00f60784a008bf317ee14145fd82531dc23b7477a8ebb032e00ac00742538242165447283431e9901ee7768f1b1d963d14090802b015e0c6403d41e1803e00043ce87570efe1cec036807100e6012c0f08ee11dba3aec3b3802b00fa2394974811314064bcc3c68ef9043f1d044128ef683c301c4039812111ca044c8d582231e290486040890b0241072e004806d00e601c47a08ee31eba3b1478b8f590056148c521890b1ec2239408992f31ece229c7b441a7801201b403b81cb03c204bc0d3828c83c3) (ReplayFast.packedGroup 6 0x1361fb845507e900e60a086088067011c97640318ce619c43318e7a8057082c106804e8053089c1178bc2802349ac139400d80d20452001c2291cb500060008003001a00e4018801127123aa2008c031001a000c0148eab00563a740088ead1d4e00e4000820b0d5e1acc10684f50b26144c8558ea50482010c482802700de3a8432286150f2e3692018c00d000600a40088039000200c42a789048063000c0068eaf1d4e00ac74e8039000208241068031054e3a9418c91ab126616244aa805c8063010c01c4029805209040188003001a00e4105820d052500a6001800d00563a740088ead00023a9402b80291d5200cc75785190e3a1fc4759403390060002014c029007100c6001800d00720004019800d000600e4000801314fe03b2015c003001a00e4000802b002600c408d80ec8063000c006802b00da3aa40088ead00d23a840358ea51d4e3aac2899327141e00c4759402b8006003401c92870022000c0068ead00721abc354811b1d561c2c37e802a8097110c15d402b84160824106804323e2009c1208add157e0aec114822716a6110c546400d8056003403080cc801b11b42398001002200ac026805300ca0d1c043806700963dfc7ad8eef1e8e003418c832d1f1d012e000802b009a014c032808700c6019c00686af0d660044322846d08e60d1c2888001120a012c7bd80b11e3618546bd404b80960004289851f1dd63b247a18f81015e1fb41388f8480a71444050404d8056004402982f300e6082c106809d01360132029c4730d5e11b43598067011201940318087010a0d1c3228d77252a014a015c00100e6016c01580110d5e1acc0338065011e023403080630c8a11b4239834717922e4c5ea819700a701f478b402b8022000423986af08da1acc015800900ce01940308063068e1914029805f012a3d747ab8f171eb601ec8ef4095802200ac004846d00ca11cc030834700be014c03386af0d66018c3228001049a01ec03e8bcd01164ac203ecf1506323b7203dc00d0162145428f8f7e80bf019c35786b300c619145f98bc917f6022c1ab8b9680a700ac00480670d5e1acc00880630c8a11b4032847300c20d1c00087ed00a6500403d82b11791014e236806508e601841a380671eae3d04029805e80f70024033806108da01942398347280202a45f98bfb17ee13dc068402b800201cc015401180f60044033853900e60d7203dc0110a56000c01c8905000100460018001002201ec482803880f7004400080a100fa01cc03d80110002119c238806500c202540618f431dd646ac18c893312aa0d643aa92f724ae241416d80d10c0a09a413682ad07ad030e008807b00fa0184061807f1dd9030e008807b00fa0254236806508e601841a380630096030c26b80010a2a3d1478d875524ae241411e91ab0c0a3b2c49891c31e11030e3ec808722ce2fca04ac46d00ca11cc03083471eae3d6477185150b261f640438c2c80fb0034000407b80f6000c0008eaf00e6025403e800900c2018c77882231e3d025603d8f8100063abc7ae8011000211cc2368f910142019403080950f6e0d1c12685931af2021c5fb40a1920a002204ac06500c23d248558ef080e7004c01b80088023000c03980390142004400180731d4a3aa4753851100023aac99383ce80e700442a4807300020024044808f00c2069a039c511000211cc105846d041a00dc015809d022e02241a38073016202540e940b183163d6204ac4670d5e11b435487170fde134438780948023082c1068241002201940048037004d004603d800300720044050c5c5014100467578ea90eca09042888001041608241068eab0eaa010c2c4802709e603dc025806b0c0a0b6c1818e9d1d3e3a8c2c98035002102a6239846717b62f24158830680fb0494076405f9eae017c7b0806100c63b8c0548f170b360c9449b8d791336022c2818197191901ee272800080e7082c1068ac9004d017607b82db06b1014e3b587731e99000e00084e5000501461158c5c8017002c5cc81531765002e0ab81551721000e000800b000600ce28889048007002c00180331eb9013e11f8041004d00ce000820b041208343aa80430b12241427980f725120b6c1818f35005e00cc7a48241054e009c7c0804b00d601bc03e8ef11e3e239c47291e3248a490c50289fb0e923eac7d783bf033500ce017807700a201f447388e523c6044c92187150e9228441398fad1de20c4c301811b15c6153a014c75518e9000e0058043001600042c48003054e00a400580770002082c104820d01ee0b6c18182bf006627cc49592e900fa020402581c3009b07a401340338002083410480f706060a9c7948f2700a201f44728113143200cc8cc40298006002c0008209041a00a4017802d0eaa162448284f301ee14ac1818f33026e3c02019c07b06262b8a001c00b00ee00040018033005200bc016804d0b4a1624104820d01ee0c0c7808755120a13cc302854e809b01dc0008209041a162407b830301fe3c043aa84f305d218340948f32806700cc0218001009a1624029807d11ce478c0008209041a03dc16d830313e61fc4002404d800208241068f7b0b0603b408d80f71dd60b6c181804d1e5a01f493789f28067010c01988e700fa02040298051009a013c7758f431e321c7c1ff81e31ed900ce8f185a500ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b6491688a0926f213c44c90e89257486c49b431182e60882187c311061d1c4e2488712924f12cc4954899924e22647174927906e249a4adc49117bd0c460ca83108bff00841ca85fe90432084717495581d205be0b78218821b0054009810c92a34a7c45849438dea339a49cc44104b6025c15d4937905a0e6a499c4830d8e2822486c6df02de24323cdc1a90f3524c68b6924c925b172c4f1492b887a325a435c15110d515962b28896924f20d47154923817e4672192c3252181244e23c83ac921b03ac10d490b9bda10746f9490788fe2252481c95f03c2232a480d04f11dd23fe18a83ee91fb172c2f348f988864eca47bc2c90902232a47ac6c9132123be242889691d30054010818891cf38548c8818891cb1a148a548cd84b20c2a2fcc75910a113e63c984f88217008c00f810a88b3216c32a8882864f11641c285f9064d226e20f83f2913320e474848918952287a43cc82910991f3612c87cd061521de43392fc83d71f240f5889e8f6f21dc3db8e1e90ef10a42108e3888230e5c2084873870e0eaa1ccc39908e921c641d86c502aa4842435c1551ab5208620e8e469023095c04b82c48ff308fc12082bc8ed3055c3b447eb872a104a3f4c7e706911f769e8897a8fb71e5c40f43f9896e0fe23ecc15710720eb23ddc6551a1d1ede2128e128f3b25844bd42ed873e0bb23cdc39501fd1e1e1a4846509951e0614283468ee71d44185477182ae4faa153c77b054d1dbe366815726d91db63a6884c8ed3243c1d641eb861a0c2402081ea8ebf010401f83d28a67126429984ce8ebb12c41b5808c8e9322dc9d34747887e06e23a0c79705890bc623d82f08e7b0f5c02283d48e6b0d341a4806b250d0efe12d83be8e47126442386d911491c56246871888db11b438a4721892e1c7238fc26900760f4a38ec1710aaa249238dc71b0ce619b473c471b99a619ac65f471986d62562236c33308d915ae2b588d5242d1c5e1b584ca8e2b0ccc71c46b58d2a188a170c2e111211abe39a872f10d1192e4b88a1a84cb09941ec464199ce22bc37a863f8f0a21a2037c06f069518f63c282c28c570a149ab80690695187637a88b484d30f4c2d8826884fb09f41a546158c2a01bc1a34615869a0d1c3c093788c1b1b5c8f7460b891a2562299c533027518263368e8e8c03174c307867712090fae1f588828bfb176c35b43c7892e05ec1e345f984de103a2fac1491b1d15562d8855507a517465108e748b630f4c3ad83d68b5f125c0bd83d9008208622ccc69d0bcd164e24482f1257e225a177c3d508ea091c16382ee85f70f543ab82fa8b23122473a4585857a0b1403291c48b071b743e388a48afb01a40db45778966152645f93dc8a7f216c2e58655034a188a29ec38f03bd14e61be83b087eb1f7c1fa453387923852205c40b1b2d14be0d69356877711bc1dd830886470c8c6cb452d900202aa295c38f081d140e51688968a0312540bd80e9043113f642583d489f31e3c39d44e590960f6a264c5dd0d6d11b62138cb4884701949bc441780ca40b2205cc77084636321ffc47f11250fe643388b487ef11f423d8d0487eb1eec85b43e582f20f621f1c7eb24290f3e3e5830a878f096c1e943c5831e07fa1dfc17507a50ef634482068773091417443a9850e464a1d2c6a326e10e8e168847486bb19e42e992ca86b3082c1c8917086af09840ba83d886a320d4336892c86870d244b49334867f25c45164339884a34aa19bc84b07ad0cd60b4817b004d08f63cb823c866710b42128ca8865b10946c642718f2e0d9c1384323885a31da190c49508de0ee4183431d88de119423982ac8623069466b425d84ba027c162430f9952065c72242fd872620ba17dc3d507ae011413442f58d921b346a642e98722009a15bc0fd07b509ce4328272856b0d24153834c856712e4432885f05590a7e8a6829f25190ab68c692f108e90a6e252829a855701ac10b42a780d64de214fc03f01e50a7612a82be8537128c6f94293897246ea146c72b0e4e21a2131c26306150a0e02184f2817302e416c427390be1cea089c6db022509c613c809f0585099e3f3879706ce206212fc7e9216d094e4a08d1880e70dcc12a807307a5067624b819c84a3260c4a1423d86e608f2126c497229908f604f823b84aa0b1210fc7e10fca1cea0fdc4ab20d907be066931e819f0d9c06741e98aa20bd20f0c481270d03463ac80d083bf12dc61841d5811627c20e9c1091c79072e2d490e4838f127417e41bf89b61742061c35f018506e624993cc834f12249cc419f89361c6a0cec6db1925066e23f916e831743ec435887310e243e20a5c4910439014e3ab805280730ef401c40338eb200ca024c049082d05062498cc082771b846ec4139809224e2061c4b9018504de9dc82ec82534794482830682434a348c880f28227453494680b3237d041613f8061057d03fe13c92ae81e31bcc0df40ed8da216ec38440d189d61b7c73940cf84f60af415d87ed00c20d2a066c0e31249030e13e87e5232502c645f9222815f03946c440a988d611841b883088143125c10e409581c61782047c37509a1023646291ae81132324387407d896a18aa03dc5530d861a82039c46f08c60954184406388fe39d202fc6df2519017625c87e7115d016e032829d0149014e020830304d9013e2bb85850d6d) (q (ReplayFast.packedGroup 6 0x3a7621890709d37264432d91389d3312cc4574e9783fa07c4324471789621c5a74ac49126193a0e87a84bf21b52f8e2468be29cf707f409a4e798276181c70a44cb8922132a739c38f04d1393e27b859c9b7712e46dd4e4d8dfe392681089ea9c7b12cc23a4e3189222562708c0e3026138063638dd9907245ea090c6e1093e31cc9d381209ba7127489f4dd18f122222090c7c9024136ee3f3834c9b1f04545ef4c35887e1234617c4b30702132a615c8c52465307636f80e50441301624f822097e712349e04be388624c225e6c6df26292f0e41a8bb588fe4dda526c4852306449a4ffc09b040d255e2d4859692a712743e4889e9223170495547e191824f4a3d2c3870edd1e3637886448ecf0e0405547658dea1ada1d8c48d07611d0e1c089928e7f0e3c24a937e8b670d8c8c244ff86e2095418543c3891a134215ec5ad15ed0a5e367870a852b2bac4ab401b8da6006a127c5cb04ee363a11bc5d512a62ea20aec9f1175208b461340a5846e2ea46138233178501965128c2704522f0a02cc051200e015e11682271a7100d62de84ee8037124c6dd40118b76171c3fd87f701ea407c0ae85c70b7603d43fd8fc30b8e16ec3fb87ff0ff61704032801100c2479401e84ef09da23ec2d980a30eb21b3c15e81f71bb2183a008c0650b820f0c2e385bb01ea0a543f887fb00220f0c80d8519007a13bc27687290d9e3b6480e87010b6617cc35b801b0ab900462e385bb01ea17042d280570e8601643b380110f1a3fec4ff82e523c600d202cc7432022403c1728765176a00d202bc5bb0b82015c8f2900880af1cfc02c900f1ff2004602b801080b33ff439f80592026004618c801080cb17041e185c70b7603d414a87f10ff600ec032901b201a1d9407a85a50e861e344ff91e3006a0b9481140359ba233ec6e9824f2486154c3658483006a24442b4406580ca146480d406589fe407201dc06500760a5c05244ff807a019427f45b3807a13fe051868309d90a563ff87fb202d05762e385bb01ea1ffc3fd9017052a171c2dd80f50fee1ffc3fd85c102ba13fc03b8bcd0a3b479415f44ff8a3a407a0aec5c70b7603d43fb87fb0b82057480d877f0782141c00d80130de248642d98ecf09fd16ce29285b30cea13b22d9c6f11d9a13fe27684ef09fe1d646dc415d852a01dc2e385bb01ea1fdc3f887ff0ff617045268be318562ee481187b3186a1b4c4518141113a11842328499183a30141aa8bcd17e60afc3f087e5068e0534916815d2002055c61742958b8e16ec07a87fb0b824bfc80d85c10b76171c3fd87ff0fe21fdc07a901f0a3a1e945e68be31856380414a90090b661ecc0168c351ffe1b4c91f889c9c0301dc8f282c49be314741794def89220862008c76700212f7e04c8bde9bd728345eb4ddb89ee39926ecc6ab0e193756249889e9b77231c4504db98d9e19d48ab4db1a4960ffa6d2c667106a1b242e586e5275627ac46785e69b4313dc30f4d9b892623149d34d7b897222ba6bcc7790a0d35de3e388b7113935c6893883b27ad14fe376853e84e310ec13842df80b20b7a4ccc4ab13311e6e21d879a84bf0b5412f42f58d7e0bd26b7c47300021ea4233830c9adb12249154b9f8d862e7a09bc481026d35ae240935e9acf126c9244d6580d24ab21ccc20b0731339e115822f18a50f561ea923f07a5337e2448892942308c45084cc1a42e33e2589c231162532fe00d801301ed134e0b284d2992f485c5f04c93866e104a646c04309dd0a0e2c4828285af0b5c3d34c7f82e2081a63ec23f18f930b637088a48e471a142a745d58dee30b20b6c5d702d90eee1c985d486af1f243914261892a09841ab83bb07a531f612183088bb71af435d8e5689a7176c269400585ca001263cd1e509d648743ac83d898eb1e3c8e24c6d8ea64c0c3e7417b82f613b2334c6bf0d7639aa32ec6691962197473346698cd219446594c3190b64232616c02904562e421ddc495077530561178b9282f7125c0bd804304311d8e39587629813125c1dc83d707aa08fc19a4bdf86fe04ca472c44102f22392587c23f161d2f2e27780190e752de6520835514792dae3af80f696cb19bc7274b5d81c2009a0b6c39102d92c8639687370f9d134e1c884d285031c9c14045d59082175258ac4690ba92bae1188aea962708ac5534b118d7e1b0435d8d5c961f090415d4af9a21a447c28e8fea95ef08c41158d3095d708ac6724ae7892a3fd2572c88b12f90146118822f00a12b8e3aa84ea85071d541414411896e217c2084acd80121ada53dc67114f529fe6118835185129ee32d866719a126fe1c789be846f08dc5db823517390f6e237846507b5294e32d86671ccd290e1c88165028d1d463a892308a5701a4035852a944b08c47244a1f8b5a165a4cec99d1795286e35f86bd1cb90ba68c682e908e9286637489c089fb08fc12284fc8c2f095430b405f81ca017a27ec7390e5a13f2508c22f14f5283e3d98592941b08c45e54a0989460fc24fac67113e9281633786671c9927ee35f86bd0d763a0a4f8c22f13e127d63338cb093e308c45ce433787ae20942d88336933b26745e449bd8dca187a3bac7b309121dd24cec355178d266e36d819e93331bb40d28224932b0264718408f8966123c04746b58d6a2642193c225031e0c9a4c9c439015525ee1138c8692e7) (ReplayFast.packedGroup 6 0x1cb400c823f0046028c28180ef01ee04940c182b90f321534783821281471ea400c801f1df606f43d9839f103e150405185bf0b8e2dcc11a8aae873f1ccc1f341bd844e2b0a0dbc04b2762029c263815f0f521cdc399872d0e72110c9ba81b71796150440f41b7814e4ec426384430096057c00f81b70b7e23ea0dbc4430e664dd40c1c7a9103d029e06593b10096057c39680190486007c39c8245004611d4359820900123c6407b80a7030621340db81fd013627dc27841b7847e1cb439c884d0412060c00f8025073e13940db81bd1df5139621b8ef4837b06f41728f01038a3c4a0decf05038a3c5a053c72d0032007c0128739048a08fc21e843f014e13740c284e481974ec41218245037a10fc24680cb08e906f69d8804b02be1cb412080190486007c39c8245037a11d40048f19109a045c1a3938d1dfe3d8c7a783191ded06f63d48491098e2b1c15c8443103e06f42e38a3c8307006401281f70305140e28182eb05ce427a281d00b05ca4052025c15f117e4a740558491091a012c77a872d0e7208fc4268ac705c743a417290ba80971cb400c80250e7208fc0259283109a0b8c77f8efb0a06417417290628a07140c17281d91fa5140e0ec8fd885c708fc87490bb05c641ba1cfc025041200640c1823f1ec63c4479d82e385ca3be2108cb2d106e2c920afc001231a057c45f8491091a11dc108804b1596012c54a8ef3015610e4025841b15c22b3c3668387112e2884513896912c21dc456c822b1dc62b7449d8ada842302ac248848d0e5a00640128739030621341088a9d1e362a5421b8aa114ce007c01281b7032a3f3c0ec90568423123417180ab083611dc1cf84370422089c5488efb14ee1b3444b83871442289c4b489610ee22a1449d8ee315110e7e1138a6a85c71244120823f05c60afc56e8241047e0afc1cf42e38156106c248848d08ee1cb412087390f1221342a584370c020b8c2818901046a2b0c55086bf112e19c451390c911b621fa480c241047e3fdc874914321764324017800f0fda451a300cb29151a3c5455f8b8d16720544366838712010b8e1718a9c8a97124410945039df608d478d415f80024634248848d0e661cb49d884c71e3e057c15c87990a9a152c04d871104270e7c56e41bd8a062a5a0afc001231a123424884772762131c78f81bd02be084a281cb03046a29b20afc41b0e6e1ccc3968739109a057c04d81f703fa264c54a8ae1159e1b341c38837112e2884513896912c21dc456c8bcb13ee174c7718ada873f29ac11a8a9485c708d45394213891a2b2a0dec001231a123424893b1098e3c7c20d8019004a026404e8437250606f454e8211844e29ca0dec72d0e722134000918d08ee084c0de8211047e42ea109ca97160e3be457686cd070e20dc48041bd837a084677d82271e3506f63968739109a00048c684770e6606f483090e321be2c842df90d7076e241486990150a2a084455541bd8e5a1ce442682410032090c01182dd05c64094092811701ee0d1c837839f037a299c5488a7714e2084c44584a91302140a0dec733003e009439c815102aa07145508ab70dae207c30081bd157621a49e44f1f8e5a00640128739047e008c0778a37148a28f451d8443250628cc4268f0f02a2400c82d82e320c13c7685190cd05c64062025c241047e012a78dc83715853c6600c801f0046082407780089e2b2ca441b8b8c9e1f298c41b8a4487432c4c1d08abe83cf2b2c0ab8a9483bb065c82b41db83b607740f281e71f8d076e7878fdb03b63f22787c1e303b24192587c099161d3c36399801f23e523ce37788f2968b3c2c2e182f309ee2d141148ab29e172924784c229146d23ce2a988f29e0f16dc3884f038412127c8c64eff95d220dc5834efb94e620dc5484ef995d229b40a88a969deb2b2c779c83715c13bc6252819a8a5b14b43fc4b85848a077a596cb2d10722e12592c8351649226e1c3889a9ddf1ee477788b30d461ab445184650f4d3bbe230846b11461a9c3d34eed84e62422775c8631d99095e04b8257057531c63f388b4908f211c6384ee784f247ea771c1a50842216c25591629dc30e3c21a83d69dbf222c362897c9dbb15a434e85e89db719ac36185f09db30d549264ed78d8615ba76ad12723524eaa769c74d12cd1df63be88b09813008400e8c089da3218c42e873a9d9f1bcc46084b311613b3637a88ac9d9722e424c88a09d9320dc2148db09d8f1b549e94345938e246a01fc0b3007e0d123bec77d2449142603685089d8b172c37286209d871b442de870e879b06a40d68b5c85ff010417f83cd12893b06021828309e61d64452479f8f3e1d4605b855c855f0abc3a84ebf86da0d2a1dbc067076d3af62e58ead8d8a35c24bdc03d09d90a269808413051113e658784f88fa73ab44bd8d048f03088430780430eb215e4277475f896a0b341c787d306b208346b7875f004e14ac3c04ebb891603249df4eb988de11941e9450d9d5e143475bc2291a092d7606b8b5c9d6b03748574c5398de08a462945f9850617e44524eb18cba3ac2015c02b00113ace00b92dc9d6339a473686571969000e57b80031a993abe115823119f13ab6115822f18a93aae4e389a69d531bcc4564ea7896e22ca752c48b04293a762578e9c864b40dc19290e69d47038c1834ea1886206e274fc8bb2445))) (q (ReplayFast.packedGroup 6 0x29b49c581e68cc31b3c34641d1a2820022051c0a303a2198436a934114751e6636985c725810746051828f22a60022051c28f14e6028c00481d101c628ea0e8c28f048608fc0e88008851f28dc1bf838114e628dc3cc8123023a0dfc1b68ac915ae0e04568872d0e7219841478103045a46748508acb109a29ac0fb8ef5085240f23ccca3706fe0e045398799101628dc1bf83811bae19823ccca3706fe0e0456887990ffe298c9f98a850bc9298e51b837f070229ca3ccca3706fe0e045398a3706fe0db45648ad70206007c011811506f22b1c1c08ad10b8e22f409688150f322b8401a80e514c64142542c6d5006929c696283a0851f28dc1c08925092e0a3c5084799946e0dfc399872d0e724adc369879911462274340849910a128465388a11045a2a3253bc49700bd29ce568823115b929c65088b5294db198404c81e694cf082424d918c94c71ecc56a47098d9e1704340870894bf1afc89c9126949f12544df4a458d06290645e8ec68a9b12e42a64455885211fc0cd923908aa413a51bca3706fa28ea51bca371482032c2874a37946e3c2c52484a514c60d4c287822d0daa28cc8b58a450d924ef45274315892e0c52522ca63148a3c3c51ec429176928de0118a3b06fa22dc0908f0a8a5314a496746a18d92154c350456b8f6615aa2bac0b70aea4862303ce1502be181c9b2499584121bd42e9938493270d8c8c549018d7e20dc925899091f7127c616474d8e9a1d2c44e48a986e24d72443c20b0e8a35ba43fcc53044e08b467248778f922cfa3cac6f50f2921c6327860e90a703346b3484b8ca23b12423c679108d1fe63658eba8f3f055c7004795836221da12ec79504b90f3e1bc83ce83071b3c0c1477d916e3bba3b8c4b918e11cde00b8c088e171d3495a431d88d60c722bdc57b0f3d1ace4458d6c8bff082c2ff464189721902130c17504c1191e245877084bb110412e417b833a05ea1dfc441077d16d637a8ed111610236257808c86371bd4122c493096622ec3be8e9e837b0e540d492ae82170d4c0de8601021606f41a98245091e126c18d424586a6090c11f8307048a038c2da8a40848b091418dc4fd006a2c2a085c353037a08fc085831b048608e432383a08c03127430043cf81ce0f3a323c353047e090c0de810b0472191c18d872d0032171c38881e70d061a1c278410b8636292418d8647062609041a9850f021608a40258a3709361b5463e87f10bc9191e18d86470a1e090411f83531e16126c36a8c7d229a20045248a3b045a1fe415f81f71465191e18d8243047e0d4c11c88bd0741012e1a9804b20a60c64863431b891e0d4c122cc7d0f52000412182451c790c5622083148473126c75141bd958e0d4c0048af10d662de4323831b14da08e49ad81bc8c8f0d4c0048af10d662de43238241047e2c3c04c843b08820afc57487890f2e2bd43858231045206f454b86d527a91c2e5768aff10b6197c4438a1312d23b8a359c64706a6002457886b315da08c4114822d147a2c0c54b8a6d0daa4fec57483870b8e265492080fb25ce2bfa359c00915e208b451e8a6d08762c3a323c353001212fc57841e78c8e08a40f3466195a208a454a46478cc22a9a309c41d070e244a300c7c918f9170e24f87488b6b0d4c27ec241048613f21e4c3c90891153637988b28a97177442945418fe2202c1a5450f94be08c4524450383e207f432344fd89721fa2272c67d0de236e40f691cd1e1a0a5a263c67d25410f4e06485b4806b08a401a439f88663b9a18ac245047e0f4a01ac03503cf08b453340cb8de64c7201ac1e71542128c56184bb084a0c5401a8ab70d8a20d45da8353152a2c3c7854035819612ec1188035157d032e18a81e715421094399801f004a1ce455d886910b6070406543159586079c5508425062a2aec42d83e7156e12ec1cf8b13157d0f9e36288350caa36c21cfc1e715422aec42d87330e7221a425d872d003e009434181c1034a0e7c0bc884d153a3c6c84a439f95422aec42d801f004a069478581c1211a080432f809b15550c5656184bb04622afc18a86c5156e00d601a8f0a862b2b0c23f81e71542128c212839f031e08c455f888b097609041218f0b006a2adc031883509ca28845da8a9d122e25a41a9838712ee0fbc18a8a9909722acc1a386ef1a8100d63968019138a170c01a439f873e2b0c263867d07ce13962208a9487cf079c5508425158612ec54e84471e360e1c90881490402026478541e787ce079a263c67d0de21ae43628ab7239a3c3492041e783ce2e1455d43d387a605e427e41e783ce0f9e21d8a9481db22f407641e783ce0e7e1188abe83cf18442538ac309761ccc396801f0e720e7c4268a9d08523c6c8858f0b03ce2adc367868321f2143c8758613168a4424454870a83cf10a436285cb0caa29346b88353161e079a1cfcac30e5a1ce411f839f156e212c36285cb00c620d432a83d9144e05249ac439f89761a0c9508f0a863729b41198a96846b19ec3884213870e21c20decb0306aa2c5a0dbc6dd1aed060e37886750e11057e45c813a81df1b8460240cb834a420a053d0a5219e0b94881404b8fa20c9418f831b2061002625980190486007c12280230096124c78184750012366c07b40a3952a08ac56e404b8e5a1ce40af804b2762032c053848d0922131c0db884d0e66) (q (ReplayFast.packedGroup 6 0x1b249b0921681db1bc407686d5236103b637880ed142223048cb871114a228e48a09223147e03240084a1181a24a8452549db8da6231c38640ed8de203b22f9c4db09ae276a261c8390bd9034626193bd142217cc5bb860701a117ce50893bd14e2130c5358b6f117a3b1c49d85f294d719ac3b64a11a77a130c52893bd0de6130c9508799268229ac5bb86cf14222dc2535c4c30cfa29aa539d34f033a2a1a538c5b709864ef45ad4a6f8dd62d7a535ca6b150129b6274802494d708cc558473ba4421882261c4c314d64a8439d4a6b898629023a8c8bd0a0e42e43a84a6389b628de89388e99076496a39dc2291471130e11484c30de61cec3cc8a388e77130c327873b0d0608a455c876d15891cee47485b70d1a1b3c39d93411469267e42a861e8e7716dc474868d0d9e130c119934114710d6e39d835a8ea31f8c75444c391d2157c26185f3917a1b5410486f30ea218142f98ca714151d4636a82090de63aa44598461096e453494686af0ea217da261c8e90c9e16dc34693fb26b6298c0afc8bd0daa179410486f302be31cc8ce90c50ea61ee43f8857b09863aa2474c99f0cfa28dc3278675133e157c33e88e914c729643b68a6491d31b5410488bd0de2057c63987530f7213c475487e3048208e491b857b0aba23a4077499f8cea19f4378864f133e2a1c1198a62933f4d6c4cf4a63a6b62ae24cfca370f321db453141d989b6135c4cf89c70bd205240aa81d9049a149c58f4a37946e28e213bc2770bd1034624f85b701a2057a533c5671d56179a4c6c9d71319298e56282331525292633d92a0946f08cc51a4a33871e10d40ef4a1196de19543b649e78d9a1b1c5c349db8e7627443104993a4b6225a4b9ca29135215ba488c6cd09b632f441a925a8f7b3b1c55a46578dda136c26c86571dbe1ef2443c0db01d6019c012485789b61364376866312fa1ef64e886948b6f16dc48845d1938217421f4c3e913b51db626d88350d8a17c692d80628b6f193c33d86810d0e16dc2f846938d8a1db22dbc64f09b61a4c467822d0b6e1ef401a885715521b1c0a985e890af00d411684db041e057c41885e70d8621365a18a4b27ee2aa23dec5b70d0208b401a8b4a8b6f19ec3408693119e1ef432786ed045a20fc35c884d170e2d2c36485b716dd213635c84db09b23b7c3618b5916ee16de2db838c907f1bb411688cf09b61cec4458b8716b217a41138149145e2b123dec64f09b62e043de8b8b101720d436285e68f7b202c3de46938d0219ec32789d1107e1a4c34a8b8110171b0c3638b71157a202c9d18a5a907f1a0433d883f0dde1bb45bd483f93a2193c34a8b810eda2e2c01a880b845a2d3a3dec64f09b617a40a481531c2a2af23b6c4db09b2222c41a875f94de277234ac4db09ae065c31045f189b6135c26c8a8b150e1bb42f889d10c3e14fc42a8a7901e23b3c45c8a7d1526222c03186c513c517c626d84d91dbe2a4c2f886c30d8e2a0453493f7146917c626c84db1dbe2a4c36988cf0bce20c441c8ecb14e917b62f686950be10ede3c183b68e8b0dcc12c879305891cee26c84db12f91ce625a8d3e8e67126c07189928e5b10942138421192918060368d8a8b73058c26a42bd857a0bca2dac35f00f9160e369857f1146227423084990eb24a7c0e4457f8afe2b8a296c4b906c2464a004c009110d091600482448637002418d450f801216d201fc009007d13f60048eec879b00241e644f180123b42272c0090ebd13560048eb4899300245ae44c3801249521d0c00912e50cd6004833484e70024139431580124d4a089c00902250b8e00487bc843f002410f428f801246f2120c00910ad08fe004936a8473002441f4211801246fa0f7c0090e89074600481ee8217002497d40a3801248b201ac00913cd00be00484d4804f002439d40258012009a011d32d1141007e60f8229177500662e08710801f1afc33786e70b563932004c0350146003c0048a1126b6002411c400f814600d4004828f0e5a090400c823f001e22f400f850f013202bc15f879709dd007e0518035001e22f4004850f01461cb41478241003208fc04c82bf0f2e13c2007c1d100120a3c3968019003e1ce40118315109a003c10e8d8906ba470423084fd022a009407993bd0a1d0096147873304821ce411f8b0f01322f7c21d82bf10d21fdc457400f862a08443968739109a070c004828f048208fc012850f0132003c15f40258412006400f80250e72008c36a86f3277a3b1c6c0867d0991003e1478241047e432485d90e91fee042c017800f05c6451c3f6914284870d545264239949208b451941e78b7204d20e8c49f0dc20a3c300872d04821ce411f8023127e0d3c42888fb0276160c400829f01320afa004c72d051e0024300873903a210f44268243047e08e416d810b03ce3c3c87441e7851e00242618a6683a30a3c004848f0a5a31f201ac0a3051e00d40e886010012079c1d0828f0c0200245248b0f08762cc42208b1b070e026420d86d30b8e04cc92080fb25ce2d320f3c28f0c0200240f341d189ca074478544e5806a028c14782410e7208fc0e88aa716ae0e8453681e710160aec15f84411662106c3b685c7163604cc1c380fb25ce2d34272876f1691074614781d0806b28dc01a4a3b81f64b9a405c0a3051e202a51bcf09097629c2405c241047e) (ReplayFast.packedGroup 6 0x63c0d28b3d1d2a10e409181fe84ef136c26c814902e217a413b8b2f13922734229845b135223843b6883906b6159c17583ae90af195c03b856500662e1a1a2c565068a2e1c8e58afc868b16dc42685650066136c58481d106ea038c74a812b1bde2cf407d814913320d142f4484d8d761af45b7483f80ee195c2db8565109a20fc1188b42909b4674405483f907e3854405483f817e0524019876d06b62e1a3b6c5a916fd16de2b2801b00662e3a2b2c6ed0036136c26c888b0aca45ac49280cd0d7202fc4e081d90be6268c5108855031e06942db875f04622c142a68b748ebf1364579854d168516de74e8b35242e2bba2b2c88d11161bb426d84d90b6e27ec3af89c10be6270c0d28565166e0e0474a45b7803616da32bc07700361b7c3b680af274603948b5919d107e2e3c32b85b7970616dc595483f8dca1d7c405c23116b11d7e118875e8edb01dc2e186d10eda052c1188a4a8f7b19d4523476d8da22994372934f14b216dc523475f969616dc58e46d18036298233ac6c514c5195e00d86eb16f916de44584db09b21b1441d875e84ef136c26c86bb04ed01de03b8a6900362a3c2db86bd15021afc2e18a928b6f006c54786e509b6135c2db8855137a195c54984d909b62b944e8465780362a3c26b84db0b6e21544de91a513da1b9424f86ff0cae2a0a2dbc01b151e16dc549867511761a5233ac01b151e1b9433a84b30d2b08c453e467598e61ea424f86e109ae136445787d11506195c2ce89b1134a4a3451a856701ca2a0232bc01b151e16a43a48a808b6f16dc53c888b00362a3c37284db09ae195c0d286208b6f222c00d8a8f0dca136c26c85b7031e08c44bf8a7d14563a744c88a748caf136c26c89d28b6f006c54786e50be501de11780768a9b1ecc2b740d18db2091203bc0d100362b045c1822d0dda065c34a8b5513a2298436d922f0292467c05f84910966006c0ce8b2b1336017c5828b7500ee2e3c45d81b90276228c268841b10621ea41a98d6a80ef222c03b40478422282a019c49f0dc23b040778047006613cc3aa88fa8a4f05245e64141870246ca076c01b0eda2d52068c22d0dda1a5432b89d1119e006c1178ac116aa2e3c70a88bb029204ec41885ec8037034407685df003616dc2a68141157a202c33a435b89b6136453341418da2050406880ed0bbe006c2db85711d9e1f4442a835b0a4e1ef4405d3450d191ef606885710fa205043688ecf10aa0d6c2a68ab48a4f153429387bc8da3153429380ed0b6e193c33a86531d8e2ab233ac54d0a4e006c7638abc8a9b19d42a6801b0dde2dea33ac54d0036034401a8b8b0ae21f440a080ed09b6135c26c8edf136216745bd454d8a9a1bb407686c701a2177c26d84d7006a3b3c42a861f03b2274444588cf107e2a4c2f48d9d02ae2cba2a6c65501d9149e46080d0828303442d281410d720e320a0c0d11182006c2db814116c61694388864f01a200d47678b6910aa222c53781d882831694068838d0da21b4c2d287110c9e03440a085270dd6169c5bb8ecf111621540ec45278da22db436a86d301a203b455a8b7f14aa12cc8a0838109a22bec2468d3d1645050600d8b710b4e2dea068c0d1168e03440a08b5927e6169445c80ed00362d3c2db8b410ca6149c0818b0d097215340e487d110aa0d6a293c01b01a22d3c376814116b24fcc2d288b901da16dc5a0865309b6135c26c859f03f626cc59991a5133e03c20a0c0ed003603445a785b71682194c376869281db03440768b4b0d9e4d0452540ed81da0504367801b09b6135c26c86f30ae200d476788c10fa22154387870d0b4a193c34186750a4e1bbc1ad859d157a2e2c4d886cd15c919d65458a6915261bb4366888b03b1149e01a801b16fe222c5bd8ab50d9a215a1adc4db09ae1364375859d1cee187a0ecc4db09ae0d6a0a0c0351d9e21540768ab913ce2e1c44585b716c2006c5c084db09ae197c376835a81db006c2db80ed11824d143468ec681db230476386d5071a022638086d5245e0f2c10485710aea17da03bc6c90be5006e00d80ed0cea19f40ec8a86803701dc076867d0c9e006c0ec89111525006e04481410de21b4c00d85a50e1d07661138076828301dc076867d0282089c51a414180ee03b437880891d8619f41138a80811323040ec407783b21bc440580770b4a076437881410daa02220a0c0770b6e2ab42d38ab480ef076407686750c9e16dc26b84d9109a253c55c8aad1472006c3618141139226844d485270ad2171c03b80bf070204d24a7c1d901da19d432784db09b21b541e5922f017e05244a78a5914cf1b0c4d3c5691d5617a24a7c94f03b121360ec86f11017213436a880b14a2171c044480b83b21b54405484d83b21bc45588a3911923b0a0a0c5651589006e36181d901da193c26d84d90282006c3d4883114cd202e37888c90b761c3a2b2c4db101507660688a4b01a203b433a8b4b109a2d64362864f09b620d42f389c7144e273448a81d90cfa29f44d38b43034e2bcc94c8aa902a6122c2b28214934f03440768675169621345ac86c50c9e136c41a85e7138e289c4d389111551269e02f84771ce921360ec85a50de21b4c96041d981a22d1c076867d01a229f433a8b4b0c9e16dc26c86ef0d262d643698227109a2aa4361919d03b202fc4d385688aaf155c0134a1189b2)))) (q (q (ReplayFast.packedGroup 6 0x136c0ab85ee81db01dc00d80ed028b089c54740ed896601dc24586cd1116006c26d84d90dde29844e08a211cea18ec4c88b8310622cac21f918f07ca0dd41bd804880ef09dc00d807701da2e0c32a8b890dea19ac5b3866d151e2b043278145171e467470a834f02c6298431081af0a0a1334322882b0c91051613b801b028a2d5413b801b096603b45c180770cda2a3c0ec85491655076600d827701da2e0c362888b09b613642db4145803609dc0768b830d8a222c26d84d90b3a018a076c27700362b0403b81451712198c547814b16aa07645c7852916ea15946c491c1017e03b2294c01b04ee01dc0a28b890cbe13745b341d9803609dc5608077028a2e243318528828b006c13b81450a9a2e3c5be86ef03b1153600d8277158224fc0a2c27700362a3c2a6814502ff22fc0ad4145803609dc03b8a8f0ce62d9c37a8ac104121b6c2e986b70c9e2cec2558195084e17a4248831b09662e3c44585f9029205fc5958387106e12141d6895d12d225dc44d82c710aa11d472586430a0a05122fcc27700364a4456045e984ee006c547854d845a2d52294c93f151d133600d82771582127c37085f888bb126c0718220876f025c3cd808b0049076600d82771582362453080bf1116006c13b8ac109b6136407280e316ea15940ec427784ee1bec03b4277876e2ad403b86fd076e1b9c26d84d704622aa445f845d1362274413b84cd0fa202c474c86f510aa088c3148abc88bb0edc1188aa90966153445f93dd153e288c22e8a9b0eba2644562445d876e08c455488bf00ee1bf437384db09ae1364081845d12fa3bf43e88f8d1f3e3a643c1852888bb12cc26d84d9095a040c4be888b08ba2b1419488bb092632e22a6c3b700ee19c453443b780ee15341db85e9093e1d2401940eb81b603ac012462189aa46722f4c667170d0ede2a680770bd20edc49f865b17150ede2f4864f0c42138c1db81af035600942e986db04121bd435b80b71b1118862f4866f06ba1d640b98b6901de195c64643b782e61bd497e91cd076e08022f4c6710db62a4c32d8a8b06361a522a6c0770bd219c42a6819d0d7e222c26d84d914ea264450c8a208a9b19c42a645e98d7e222c03b84db09b21be44f185e90d7e18840a5821d08ee224c418835d04622d0c5a784dd0cb22d02310c6210bd31bf437c86bf1116136c26c85e91382268c2b480bf0cce362457e914104622d2a310c6e903861afc44584db09b2199c5b78a73164e278c4c845f382e2134c49284d5035e021410045e98f6628422a6c667150d14f624d91ac88b71b6c2e985f281db03b431043af86fe07520ecc9c1160a268c2a640ed8f662c1203bc1d900ee006c07685e9171e2e2400d86e106362d5429e822d233a38545308a8f0292039449f916b17060ebc595845b10722734470861312262cec1c28adf0d2710ec0ef453d8036106c2128429085a2cec595853d151d19de45b8c7302761ee405186758fc63baa32bc99502e603ba2f4c07703b203b42f4880b278a29922f4c5e903b21b8418d8231045e076424f8a7d043a292c9fb80328be719dc30745e980ee17a41188b4e8bd3076403b85f281db03b42f48b4f0be74f1452d45e9803608c45c443458dce255a076c0ed0d7e222c26d84d90dd208c44bf8a2b068a1a4c4c893c51696067458e434584621ba45258693092208bc52c821d14690506433877081db006c0a080ed0aca2d545308345045a2a3a076c01b028203b45c18a61003605045aa84a70dea1b6c00d819d033e2cac58288371d9210a45da885506aa1dc458c4141803612cc45f814114c116de4c8859d944227043778b7c868b006c057934f0689133626b84d90dce16721adc3791c21091690b83551261076603b8abd00362b0426d84d709b21bd437484cd155212cc12281d9158a22ec06888b1157208bc534835b13ba271c2f393dd10722a7a1adcf8d0c6a3e9a0ecc077157a1bd42668aa9048a12cc00d8ac10dd2136c26c888b12fe28ac117899103b229a2122c01b15821ae435f8245158909de26b84d90dce167a0ecc549153d01de13b85b7155212cc1ad801b15821b9403b84db09b217a40c781a5154610e40dc8ac5111607644e08855144241c44c88a9e8bd309dc2db8aa906b6006c56086e500ee17cc4458ac5117606e47d381f51e4916de13b84cc86b709dc1ad8aa9099b006c1188ac086b7006c13b8ac100ee136c26b84cd06b626f2266c27700362b0435f8ac5092601dc4ec8971096622ec9ee813d153e3b8c551435b80362b0435f8ac509261ae442a885b154612cc45d8e990872228c3f984cc84ef006c13b835b14c1116e00d84db029205cc2f48b8286b701dc32b827708b629442db8e15029205cc52c892306b5116e532856508b61b443728a510b6e136437f859713d628fc4d2849b27e215a2310c4d912e6241a2dbc5a914a9116e532817102e61ef452c4345868a2e0a13bc65700ee006c13b814b127e47046c4845b0aca2ddc35e8b8e8acb006c35f86c916e9116e05f801b09b6136422d8b8f16ea2c1444586ed0f6627044d1856e88b702fc26d84d90dca202c44582311382268c3af4453835206b426a43af803621345c186c316e90d1633a8b2a84ef01dc32b84db09ae1bb42b285b7109a20fc1a2885700662ddc13b8def017e0ebc31089d1134a03e45bf43af9bde) (q (ReplayFast.packedGroup 6 0x8ac62c49718cca297a4b6c1492571255e33786fe91a3124c9e0431b8dc20c6a424d2eb273909963c982be811f22fc04742638f8a098a0c0c84903020992321c8d10c8517ee2fd8bb08ce319c4337866719751ac645d808e82df005c0b746a191161a82272c6b109c90c9645f8324920f16a4483489b916e226a3dfc4950f7d16d616685b4873f12d41cf4781887a213a359c4290d651396353878087f312542724239916e136411c42fd84620fe211cc499129e08e4352889f0f82090427882fc87f324c41fc4955a42e31ea498c22f1261253e24c8239114124c665689238b5232ba398c89b0e620e82488cdd1102d211624c8845113d239e23d8ed887f308c41fc489d884a091623f82448d6f07bc8c0441f86fe436a1fcc6b7083e014437a83f90fa208bc50d8cad191632bc65b85530dce040c2d089b111ba288c4f789910dfe227464a46b7883e01444f891cb233a127c3708209096e1bd41fc85ff07664bac35b89bf0ba6239a20fc22f13e232b46458ca5195e1af43738911083e1bd402882090dc24674639813b0ea615ec91b889a922332bc3738cad194a1af445b841f996e014420f89f519621bfc2cb883513d631ec467855b81c6126c10c81490bd9107e44584a91336067463d8c950592485c244924e85af107c60f40ef8ab60b5a020c26d008a010407748fb831644b2184c03d09e504a68f2812906110e661cc82e2864b1f7c47d404b80960c92483c6e722b523fe3c9802691f712cc28748e19146227c36c90c4830b3b4c0c28ae68ee71d2c3b948d98dea0fe246bc6a50c99234e75c918091a31f5c322460fa566183a247c48f12b1230e035806105851d5e35f86bd19950c1e1868757060d22a633c91cc913b06744fa489b89b213c401387e31d99211e36c884690af1bd496942d185a2009a039c49500e5213637385530b52167a421c867082920fe37a877082831bd40a0482b8d7e1b0469d45fd8d821aec69a420b874e0c2a0a8c20b0bf9002e0058bbf174a0544605423d888208f2041c2cd01051e8e3d180bb0ab91cb6396882a905f1fec0ad41b58cce37ea0d9c1b503660092416c25506e64542415cca50856383a405d2bd1c4220d470d47bda1622e820ebc6a503ad1e9e3d3802688b74acc22d47b9a59a0d723c1c38f08311df641a85ea8edb121444945d98bb220ba39ac015031203ba1afc44106be095404590ac81d306bc39a40d981b203a2033c1af0c8a019c100475f9cba395c8938e168da31b4437b914100c91cd60d580248e4b08bc5cb470d845e2e8237dc1ab02c6080a368d141093627c410e914f0da2249405f82310df51c1e37385a927551bee60f8c23184203e637485a9275627ac4d280f88da308c436846f98dce16a452f46d1893627c410e914f1846199c43b86e91806308c60f8c2914be107e2d48c208427107c10946958cce39aa294c8d90a5100e601c8e3c8c1309cc02e457594f6182466b42ed8cd620e4444424b927a11e425282c905da23da074c0e900490926124824b0ae919ce22193ec8caf12d49db463fa4be20b431f462985c6205a310c68327a517e61b18734852f1a0c14b43b78f260d9c1db937c8997126c4aa436f88860dbc26545e986d638c22cec8bf25a515d626685488acb123c383454d828e009200dc01b11ad152600d89de8a53006c39244cd8036234a1e9c01b11a10ac6158881e87970d0490e90a0838f1e5c40e40f5906e28f2044c4cd01ea0f2c6128231045231345e080891172071a044cbeb01ea02241e58c2504522f0449f8c47069e303441c8429233a02fc70a8149046231342668353118631cc3d48456879713341be8bd481eb02241e59141011203d41e5cc25046208a4626859d178103d6627808901ea052c62388350aee213c26688bf06d62fec62181110287040c82a40f597d613345e0822b189a15c446093bd0fe630ec07a83d281132e9c1168227045e30945e08c4d145e0f2c36a82090de615c476788c1071a3b1c2ba808902861ada266c5290aca15242668c250a9a08a45e085b7927e057a2a6c4cd184a14a42a493fb0a99159629485490aca167637993fb181a1b5462788bd01961c345fd81110d06310c623884f020620ec82a4565899a30942a6c229178115262668c25045a2e9a266c529118202ac266844317a9133629484cd1782089c5d34529989a14a41188c248a5314a47188bc08a5308ac62644db88864ec226bc4af086e132a266c4911e61119e48c891b119625b447f437b889e10520b7c4d502dd051637a814483b31bd42e986d9113a228c421814588c2119c2879367116501de3ac84ea803701dc115801a81db1b64051889c81a316fc454401b803603b45c780d117060dec5aa8493096622ec2678145151e10fc21c8b2b03b22cea0a2c22700ed034600d80ed171e03445c4807716fa1bac1bd8b55092622ec9198b2b099a2cec09e8144899b136c26b885b034a469c7714277916e48ca068c01b01da2e3c45b801b00ee034437a88b1096609da068c01b10ce2cec43180ed171e03445c184cd114e1f7c27881d91656126411c87c1113d076603b86c709060e1c41c842102ae468c0ec44cd80361bd40768b8f1d3e133226cc7df0ef9034600d80ed171e1bd406884cd96aa0dee114807681db01dc00d80ed04ef08a45aa40ed803603b45be41d980ee) (ReplayFast.packedGroup 6 0x319c6688d3d193d0c0e2e5877c815b02b403d8b9c819f172c2e8407b815a013496280cf00f5061633581478b323b5a067c5c7138a32c465b88bd254219ec65580cf06f20932067c83526b631746568c7b0192069c65788d5079101ee056804d19664b14376935b18ba32dc245888b195a1b2c2e388bd01964d049508c8b0d4a1aa4367864f095a32c441a85cb019e0de46578553020601ec3598921138628844cc82250bd61e7c44b8ca5031e052464a87a9062a03c4527838f028e207c06f82f70309033e9a086cf196220d44458cad26b631743658c7b195e069c2a986b3144102b602680cf015907262048010815b07245d188bd0de6032c49d870902220224179875109ee02b482141c981821b542f285c10795033e02680cf04524d6c63040cf809a033c94c934b095e1b241bc88bd01964d0495086cf0c9e135c3bf88351b62215443f81c908c211ac09483790b8e1f6c3cb809d075204cc06a83030f3b265c15f477f8452319226bd299084a135c51f887e819f033c02642538f66094c90b453186fe0ea2067d35b019e4b14257877f117a032c0ad8531113a135a3bfd2c5095e1b240659341254214c4367877f0d1a1ecc90b8a29128221fc68c837f017e0ea2129c25314511ace37593548adf195447e45318452315a26bc22918b512be1148c6a87931b0c2a985a70ad10bc621488e68227346429888e6819f08a462a404d975201340679141199201341c08c870912222c3058ca1106e044c0d38a27145a25841788ca9095610841c3833383c22602178c8bf015610dc63b41138912222c41b81a7144228b44b48113195212ac1c38ee31302335c164831b1921044e41b8113059232440b4c4af117e1f9c4fd805c82271ecc3648593019231dc26b8c68819f01341c0920519b501360268ba8814b1bac2a985a71c9d013663b804d00b2038c24d821913360de41d4921c809b32d402c80a519b6332464387b308fe1b2444a8a21122e25a40b480cf06a612fc1aa8c9118ee044c65487e71286017466b830f10aa266402680fb04de3afa089c6c9112a28843f38113021213120b4c0a519b6332464387b30d9232d423f8895145226a45108059019e0d4c25f8355192231dc523811319520b74650819d02d2334c35188350ee2333c42a85531b621c6c1d482ef817e15ba16ec4a7070e1aca089c4b90fce1b24445814104f2131466b8ccf06921bac2a984651382044c2e58cd2819f029466d8cc9190e1ecc3648cb508fe2254516898f1452250425380590412066c2608ca1083611b41918497071e0f1c25b929305dd029606782dd10ee029216ed1cb00b1053607d8132819f2ea417888b70c1232d465484a306660db4643847b00b231cc3708e1502760524418814d079243447bc90a705ba31dc067816919420e1c3ce8612948f0db408481d304f61fec1a542f1990e324445b8cb506aa0b243b9833311ce261c49e805918e646743d480bf05e11dce45b82d900b10c5637988bd06f2171c25b80f111660c5442f88650fbe207c3b98026947f1bcc45e83790b8e12dc07888b3062a217c43287df11fe207a51ec7d11d4d28e649086a0946b1194169829e8fb717043ed45098a12141a126cae32426207a0b4c497049a05a4496c4d525191dfe4458c7b1902321464185530dd624b40314609916e182203ec36500f91426284877f25fe0d2a517c1e112ed10265c880c917290ace20482b285b331cc3e088770dc2136424f8209096e1cd44f782d893ab4dec4ea4a1990b624024a7c0b501e51cd645b84d9129e1c9e3938734908b217c139824110891cd63f184fc8bff3acc95343a1866a088216cc4fd0fc617fc1d0824123fe4bac39a82d894230e045f1460989b21f9c969836d0c121a8c3e0874d102d27ee9d080ab08ca10041a449f5823246724f7c4d9116e18243e088a293cf0d1469941c78b8a071a4efccc11a750d661bc82e984c613ca004c36109720d6416684951b764a2c083800903de208c17449dd85ae3692498c2d3126127360718371086609548c08eb9059e0cd4043827f26e526f6237846507ad188e2a98c208333066442d862292db15043fd8c7288ef399490b8dc685fb0bf423b822f046232b23f9c2d308ca1b6c11087f302120842399c5d30ec907663aa81d88e5b11ec23c8bdc8b3b096c16245518fa223621d4c5c5013a04d217ec2fd0b3a08c4374822f0d7a0bf437a831b02821dc442b805110ba218c45b8733196e31ec90b8a2b13960ea41188cb7194a27d4337819d0aa2116c64a872d12d926560be89950fe51f963aa87591ba909f61b387e504f9167637a859d13e126ce64b8c28926312d487b43a992621bfa183c36d096a082424d82cd01c6462c18391ff05c6087c1d449a182fa26560b588ab820e0424012473385c61cca3f9c4b506da3afc882828504211c3645b8856837f0a8c40e401b80360e2c0df447785fa0c6e37a859c806f04c4099803701ed0bf618d870d05fa4f1423b47bd9156264223bc31b045e08ac630431b85fa11dc2ea831b09221b4437a822f172a2eac3d980b112b204443de87f30ffe02b4822447785fa11dc117822b278a315a23bc2fd11a208bc17e93c50d7a1bdc0bf8381228225643e98477091a0b244ca499f906e1dd24cac22b095a31ac62d8c5911160e1c938497f8d7a272c4c193ba92e7))) (q (ReplayFast.packedGroup 6 0x25744b1882712d225043b287d90e6234647024541805e4fdc0e1854103c9161671c87311c7d028e051802e83cb365c3988da2814720f4019c8b7096e1efa017c8d100b2127c02f807b0ee600cc01780a3093e467422488b7115a18f408b827c805f00cc24f805f00f600bc051c22d1b2d00be8ce80d3232238543b9844908da010424f86e1116e136409d8c73005e028c108878f010e168a017c4d9116e43149538585005e1e5c3f68ecd0e361a44187907c80674674091849f00be01ec3b9844908da22dc01986771cf20c3c0dd907d03ca3f2a3b9c773070202324a1cd4d1aaa169c6a240ad916e136439380ac924f0d546be458b8992162a48fc5a50b4e04cc04e8e5085b322dc16c49139b0a0e1c6c6490b81361a1410341e381f60ff20e7c90b18ed07360e681e3039e3f320e6cfdd039a41fa485c22719dd242604c916091c7197c52b445188a2238a477c6630ae9120e3cf91690905162e2c584e90ab20092470c1031aa9227e37686ef1d151eee2148d848b4711241628041893e1b849d4804089fb0754167861e86af1cc412c82292396348468991cb06ae356c6aa81030e6a34ac1fe82391abd0ff629f83aba442266212cc04d0e621eec45b8229239634ac1c38dd30db2344c1ce895307fa1a8c35287c9093a23843db8d550aa64f1c6af84fd0fa20e743db8d2b070e344c9e38d5f0dde040c23c82951a560e1c4188379113e037c06a80e904b202a4085c10b116109661238259075613c44ae864d135e13d42d1489f86160c3412c846b0a1d1eee3dd8730908b09cc44b875b1f711eee1ce849d0f9222dc6e9895311c21b641fe8dd312a6042c9634731809a1eec422889f0e6118e60ff8639040d18f645b805d115a1ddc31e4731809a08a40fdc73106da23bc24c834f0e1a22dc3f3805d115a357c6aa87770f0a154c40e8ebf0b4a171407d81fb1a8923be69088b7127e127c09d90c51159227e114889e915b136402e92d30d4600ba44fc39d0f6e214c677889b927e00ca429c36d10a61506370849f229a46742dc8109148e074c13d854118e5214e69583870e1a22dc26c805d1abe4b4c97386a301f636ec13e8465005d211630487ba907b0db4370849f229a46742dc808502120a14099896d1d7d1eee089804c8e6334ac1a78e128673184c4af83388ceb187c0ff4339930e239a0ecc4d9116e076444d850f09e220f458a43299a5610741aa84d9116e0a6c6af833908c20ca46ad81d90e610ca61648d2b083a0a6c6af88b709b20d5419c84611aaa040c3778553070e20e427e87d106524aec2d38949129a0bcc4af891f013619fc4899351044913f637a84d9116e22b4775885d0482042c44f433985924c1c28787d11aaa154c377810306524aec2d285a7129a0bcc4d5809b0cfe1e442d184f50a9d0a6e1c393c71aa902b626c88b701da028c3e080ad0481044e27e81130f7637cc45b86e1127e0d3c24f8c73229a04ec9468e09121637b43d481491c0e20c405f83870aa619d4489411389fa044c14d83f71d6e08e445b9233045234ac19c8d5b1abe239c4c6853e847322dc11c43f78452348214dc4fd0536044c1fb88b7045214346958355059210741c3924d130a25dc7b5845786fe0a52089c8b7233a385449f834f18e604ec05f81490f5220c43db8457022636f222bc4571b8237846ef86130aa619d64b189a91dad115e1aa8456847319d411c44fd896e22dc27e87bf0f7708a468944fd896e22dc3df84fd06aa143227ec4a70e6a08a42868d551a42040c27e473589b222dc39a92c710ca211227ec8b702b6357c26c842911ce26144c4894711b64aec3e8890909fa215443287c10f7603b46ad47bf8412467449f834f093e31cc09d82f923fe1f0442843d386c20b341e988528d6f10d435b44cb8cf208020b2c44102c90f4e24d84cb01c608641e9816311550d7e22981fe82cb0d7c0b287be91ab03ec09547d99dc639b2241c4830fb11da6241893310721da2469c997081d2276736889792664b8c3cf47db8882452a2dac41d10e5095e1b082790f3616d421d82568eff11fc36493688e6f08640a4933a8b5f249439b8c7f0b5e034c3bec08500491ade1c787208cf708a46b1462f817e249212bc109020e095c012435f86c20b341af43d381320d9409543d187a60f4230fc16502ea00921afc35f0d6d17461b882550882234a203c679080d0e360b28024839337340648d38815b09cc97a404d809a02b418a8ba10ba21b3c9e58571228207241c645d1974217449e588c9174a45045c88b951a7a2e644938b928ba300d45d54599834a316a18ac0ad009a0c542e388c912760e048cb867b0499135e09983a9875204d218ac04d015a00d446491970c9e0e042e39141062a331c6618ccb0dda3b3c9e5934112b2222c42a8c610d721b3c2468cc51932213c0c385cb106a1e7c0ab89c320d226d4359858d0c3d0c5602680cb009a02b426b80350b8e0c54367838c862b1664364888b1192465c32783810ae225643e8848d062a1bb42e88ccd1906323c64e85530f6612b4081883711de288448b89af1382089430c85a28ba31b2444585cb106a17442a986b31386179a2e8cc63190234f464d4599870233646448c6b26822564367848d19aa328c3cf92e31439135e02693cb015912be2d092a9265110262d382f2875332fc3174315990a) (q (ReplayFast.packedGroup 6 0x8c472c42d184620b422e8c0550c850b4602782d1033a08ac5db86f705fa211c50d8d3b0cf205e4326850d0ba6134c37a806703de1744575464d845634c469984f5a42e28a44d487b308ef16a499443eb8cde34ba168c6e9009e1d2437b85db04560fac0328af71a6a199c11c8d3b08ee14341bc8d33092a20d444586f50dd2040c383855313d227ac4e08917135e288c2e4864b109a223c0c784f50f5203e432680bf10c6217413182d1061911de4f38af687d70bf424b8171043211dc4a483eb092e0bf40b88219069e134c4a685f309aa193c33f8085035e0bcc0ff85ad0882165c6b4494d817e2f8461189b30f66199c51582d712fd252624b82fd02e208642698c1f09aa02140d781ff0882364223bc49705fa05c410c80bf069e30a472e8e6b0be6033433f82f30b5a489c4f589a514460f2423b489d816600321f5c0e30da1013e118804f0456238469b404f8e922384118822b1a6608e469d889d0b7e1bdc41e88e1046208ac5198d25009e1dcc69a83eb1d5d013e37a84d30ba61b5c0bc867900ce29b42c5820d009d0fae24482c9111612b43338e75106a2884513891712ee236c32583e107d525063378e528ee7039c1bc81e70ee5247e16788ef8262451409a48e194ee22764f8934f1449217e3338d34908b08bc6594749836a08c41158de91a124f145f74725917e1d0a0f3c09b03cd159604c937281db0e3c24b8171124a114c07641b58e4a21140da8c35087e217c9a7814b17f215943338bf50e922f6a429c8bf0ecd06d64228725046208ac6868bf1092e067402f80cd036a37dc6d983451bf1211639288531089217e1158bb090a710fc2468747185e2ffa422c725046208ac6ff834f1a191c96422822f0e4a08ac62b4725a78a1c9229cc43d0a712116118822f191520f653b8058904f273c47148158cb62d923f6cd330b5634ba3f5c345195d1f6637385ab12ad0f9e21283e68f7f16fc07385e10b0d1dce1d383ce8ed3024c09a475b8b521bfa3a6c5bf17bd0f9e42d83e68e930d145fb45878b0e0f3a398c133025616fc07b46dd870e12a447b932a8d8f16fc07281308d6b20dc4418a13142a26d451186b48aaf219442f823f0aad192e256926085c30e1c240898705c2257c43944599dc6192c22c435f9b1205cc1af46b18b7e03942f0463d863a0d22304c3cd02261322170c88b130a261c4bb8a2305c1085e45f87e71af612e43b3895908ca4a2c10b83488a9b02440fb854c8bdf1c2c95a8753102d0a261c082888b4706a43f5428985120dfc6c245858d8a033a144c37f06da35f414483531b2e12940178daf085203d41168a4d0d9a31dc6d480af19dd155e8fe84e70aad1506231928e8a1f005c00981c088d7128423a428987020a22207c06923ee00321bacfed15f214647f14127802a004c093428986da0dfc1bc8353005e35cc6d18daf0f660a221abc37f088d0cf600a8ad2851336bc6cb8d851de235f205cc899221501ee144840e80af070c477402f805e1ac405c807b00ad0ca62e589d30a7d0c564d283c8835b080c0ff809b0d11042e0d681a903dd02e6017849d0e920c5405c802f06f21f248e5849d116e254c6e986a30db24b4c8a08e391cc639a46fe810307fa39b411c8329017e34e471c8e690f6e042c70f432986160c343ad846b12a10c560178315239602e424e83291a7202b426c87350f920de445b8e691c3e254c6e9815b258e2114736432986ea4c3205cc02f093a1d2405c42ff81d2392a05cc229005e472c25d8d4d116e0d5c6e986a325a501ee8e5802f805e12643a488d100f5028e17c80b9026101ee03d80a31c7200bc24c88b7047248cc7368e6907fa03ec73181031bfa0db402e87e7053722b43c2834a83cb171409940ed83fe026438f407b805e01ec0e1834f05fd01ee116807a81471cd4017c8d1014600bc0e180ed27ee1432076cdcd0e623772051c8d1014603b419e8e1f005e070c3988e2681db2344051833d05360ca401780a30f6e070c28781e506da38e42a087a9116e13643f380ed0f1e205a2a0c93f1a72396c064836d127e34e4365838703b239b473192e71dc6154c07d896b123e44d2287c0a306520a6c3db8dfd1c720e940ec8e6c874b0e1c9e38e62865300bc0518329067b16fc3e388b709b21d2407684610fc622bc3bb8814865324fc0e182ff8e62000a14dc0ad014507ee04d92308233041c8824113872a059c99240a391a2028a085c3870ed1028e05181fb02261edc05188b7021604647348dfd1a7238e442b8387090639b208cc10b0226028c11487b7005e344c4298cee8217028c24081130f6e00bc164810b1cd234e471c88390d8e055c2558387075a25744b28977136e1a7c2f7410b84520d5425382c909b222dc24087b71a560e1c14d83291abe000c47086dd0f8e16fc0db8749218a1184287930702161d343e8881f067a0dfc08c84471dd1044e051811303f70fdc70f41138226028c0fd42598cd639420fdc6091a2608a46fe41138626028c01781c3116e136425b815b0e4e044c3e385bf036e1d2408580d705fe0c4c14a83af1b1d042e1d2810a8227000c12c8e691a72072444e40a3a78a00bc9fb820f0146150470f8e2703f6044a2a0c541005e070c9fb80a30b0a0e1c24087b7233a034c05f8e1502921b8410488b709b204ec639855d106243143d483ad0482) (ReplayFast.packedGroup 6 0x8c400286e9015e3b546c940ad800a1ac411893f71b3100161158a25046200146988cf9015a34ec4ef8a29135234cc3d986bd08ed02b611880051a622a9467c804f1a2e076407d88b7015a34d442f8d330d7a03ec2d486c113d227ac4d789a5119e2134483876b0fa22bac1bf814f038e0bca0a7c55310720f2476d84fb0ace179c06380c5029e13343d787b10b9a1522002c5bf0462076402781e7000a1fb404d8aeb06fe17843cb80d7132e04e415f4005846216fc67c804f1a2e33942f080e1000a20ac69d8e490ac100162df804f0f8e06dc45b9129128a001415e41e7846234cc2df804f1a2e0db43f38315105634ec4c88a2b13961f6417981e715d6162413345618dd24eac37f86e71a6912660d28498822706a4089441f9a5a449c69443158f8e22dc40d42bd8b7e107c57541d9944a08c41158d33009e17f4118822b057a343418a8af70d7a1bdc286865d020602b427a8d3a815b08ac0ec80ad0ac234941f5c38708424b9a15ec22b0dd21bdc286823106da0a6c0f28d3b07d60c5415e46e789ba0faa2fec2310456217c11886e70456343469a831515ee17f438646e7862a08c41b681e505e608ac69a86650dcd1c3638686c11a651c3625686f70a1a0b2411586e9009e197424089e913d626bc51189df116e34cc2d4855302063bf42d089770d661f441c3856111b23492373c22b0dd21bdc286836d03ca0af469d829b9b76119414d46c18dce1d6a34fc4292499079604d81e4883312dc20c465d846208ac68b4561845608c469b45558aa6267a24cc4a9070e1b94210865b10b61b741f9869f19c5097612e8dc8890710ec8ae446993d60b5c37f43b58cb6108450c43698ca23af213bc3870842120a027c04f0d821aec35e827706d20ed40ce8a77045e2e921dac04f04ee0ed4234822f111d11a637b8c2b00b10ed635d86c1045e31921b4c22f18c206746624277809e1ae48b5823106d215dc02786b922d609da1b4cb1106d217f213bc27710550c563a68aea836b05e448540f78a1e32fc8e780f6809f08ac1178231036a12340278c7b18ba32dc470819d05fa1264656404f862a15540ce848d11c208c4374865d0e1a013c6e48e5704bb0d1472f404f862a0ed4244804f106a39d451389c70add013e1da8231091a15540ce86e922d60c5432e870d0d460e7437b804f04ba0db43b8846910aa106c2b0470d8c9e26ca2b0c8350c710ed62aa86e90462123418a865d01da222c4708dc51b7e20d4386853f065236944e8856107691c360ce896d22d61a8c1ce804f1b961dc43e18dc710aa106c50b87068cbb06744708c23183e2f8433382d70b2d0c562aa848d036a08c461480ed1c7608c44708e5d1852067473583150a7e46944f687071cc90c564708e5d033a39ac49280bf1cde17cc732867f0e0e0bcc18a89ea8aab12340da86f70a1a15545754327922e251c19389768c73492c66f4555845608c469d8489144a1ba41ce844101321554168865b0c7234d40bc88e503fe0af42df874d113a178215ecaf7057a165a31cc65b106a39d430ac5cb24b51556512837f0132110411582311a761ba403e8d331a4a15540bc88e503fe1854179818f1a6e1f6442d88268aab08ac1188489144a34d442f8e75068a288457b89b50b7e078c29f84d31a6d12361ce848d0aee1c6421844998cba1faa234c92501a603740768171092e1c7423483b9021202142aa81fe83c7258c423810909924d0c01241b5846208bc1b481b511c20d3c0ce82fd195a248c42241b586d208c411581b504ee34d20dac3690c7208ac11881e3036a1cd469283fd020634ca0f1c3690c7208ac1188a2509321cd41b68d2503c60a6a31cc369045608c41ce804f0e1a34da299c61f0c710da61ce84b3037222ec21f853308620da42ea407d86ca11041c782790f3614bc49c8025020e0b4c03e43c785320d22106c441092e0e3c3cd820d0a5e0f1c012425d924a03740b88bcd06da110404c87c3040e1a2412e84f2936717cc52940ed886a03b214dc7e7116e0a6c6bd49ab906a34d24bfc04325991dee9cd93790ef6153a4aed39b12ba4de2498c281102d01be034806e841b083449846158dea18e43b845558c2a119430a8555025525b63338dc88e2f10fc38b495592aa32b211fc7e70dea485442e8863047e097c27384f092c70b4c083855901ae02f24aec7850c91108e211834a92af12c41e1427b810e09ec03a49538a2e44522cec0930b391556237855490470b9c5e3436186c20b3424a8822886310c4168494d9472192a267c1a5186110c6117894d091a12cc45f8959099e0e0421885d50a6618440dd86f70baa4b4491d8b9b1756067442d868b174a42344a8c835051a259c845494d846208bc37b89f100a220f40ce89231959252608183fc9247184437b868b1962196c4a48cb7124636924a4c611116e1cd40dd8ca5034a423a447c6bf0d8231aa321c85b21310b461688643091a4f040444849845e08ac6334847826604c404284c88f87134c0b8892501a6037426a80e9010a07fa3bec7c3103d190e16885770c851936048877c807f00fc102464385a22fcc17e848d0dee1b4411b91a104121b7c8a6848d096622fc37a92231092133a29cc48d0a710b46118804f85a2013c42280890c8639bc1158d37019a02846e58a53068a3982321c34f045634da027c2d1009e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c64620811102862fe207cc8f917a502d6020803904562efa01cc04f000a010401c81d9016a19fc4278667189622fc89b40b5800a02d4248803900820224328804f0d76048420f8369029248bc36f80f90582305c45f813c883f164451089b5117e14fc09e8c0082433044160841e816b00e402080890b96194435d804f05fe28dc1cd40398082001424988c508ee082470a919d024204ec09e80b5007111de0208005037306e4221925c87531d7417ccc73027604f417c803883b30bcc0208667000a0ea4248804f03b2213c62588bf0e32044489b895b20aa11d60fa8223212d11a646d82ec883f2f641be8e951835076600283a9008238548ce8149017e076447c8d9b179d0ea61d48041083e08ac0278bb3178a11660078bbc883f08ac5dc43a9800a366c46287e509d50e6e1158bc4862b06ac0d8839a85ff08ac5d9425d8a1e07fa020c005278a00141c080410c9e097417f809b0b8a079409a82d7088608ac67542ff808219bc179403f813217845ef803f040d0b5e04d803f13fd0a7e04d85c50752079212ec6670083001402086f50966097445f87671162106c42a890100821bd400284b3117e22c442a876708364f1412e86bf009e18e441a822b1a3909760198005117e4f144ba822b19e1075604d867f0b8a079409a80b301ba03a410085b90a0a13cc3c8854e81f3172c0f34041800a4f14115804f000a00cc02080f91aba35641da87251a5103e600280f927ca33b207cc04f000a00cc02087250582172c41c8b1124b6107a020c22b008102b620d88528083348c68e8d1f091239d451089b5117e14fc3a18d1480672344002c23100662f84020823100660014056865b0cde372c15e8dc2815b08c402780331b6e0104002893f1b9e4fbc51589cb0dd202b46e286bd0dfe16b417982bd06290106118804f006636dc6e4896d015a371417f8dcf0df2371a019c231015a00140198c1f008230a407c86fd03aa05cc50580bf0ad507563338c2281f308c40198041185202b460f8345184101060198231000a24fc6118667015a08c40198005233a1b8424f829f016e24fc70a8149183e013c02082d704121ba461181490d7a1bfc4f588cf180620e42f585c90ec901066118c1f0d7a02243748a53180637644678468806708c40568005009e00cc44680410f6603e40ea809b057a213c405825d0dfa1714892912b10120bae141813484bb0af4405884f0cfe026c89891370b8a0bac404880102c6079409a854f00da13520eac2f304ba0754502425d8b5a1ba42cb40f9808200cc1188005009e03e418a8a5304b90c562e2809b02e6282c342890b0402114c223837f0f2e1c8c09c92f927c5097602782310066223435f8041068a202c12e9217144e271c2b78e6081f31ba41798815143d010601986bf046202b4002804f1c2e010417980f91cb20af472b8667062a0bae33f809b040e08040d581b1035e111c26a853081f3026c0278005015a08c470b83b51c6603e472b817314161a14229820081f31afc32d93ef144e271c41b88fc8083385c0078e54806708c4002804f0066010417f80f90cfe0af4427880b0d2a171489085a91cc903e611882ff0dd2010435e8033015a001402782f3128216b437f89eb12be269446780f91cd607560b98a0b01ba1ee207cce210902177c41c884f0bce3b6c34e81490ad2159c05f82eb0436086423193b51c7606c407c88d910ce077c3fe87fb1cf6075a07cc1392175010611880ad000a226c72e4033846202b4002804f008200cc04d85c501f2388473781d51cd605cc50586851216080420d84531c76111c1c38a3b17bd075671085c50bbe20e442781d51cc90b0641c842108b1075635e85a90aa61c1c7cc86b313d103e611880050412013c24f893f1c2a46745298149017e22dc26c8c7302761f048628851115a20a496d8475096e03e46fd8e371cce126470d40f9827620c463987a903aa0b0407c8e6085831af42e585eb138627244b489a903963b8c71a41d58d7a387470c870713d6233c8bd8831116e04ea019c04f000a02b411880410d7a1ba417988150b5a1bfc4f489eb12d2233c0198e211cde3b8c71d80751cd605cc505811309aa114c04281ff0876366203ac83911f900ce37486bd102a16b437f89e912d21b8424f893f1c2a46740a480bf03b2399c70d8ee31c6e27bc01940418dee385c72e8e59008224fc70a919d0bb6395c0a485b91bb202144e189691dc638cc6c8845303aa10ec13f890913ea0b0403a85370d110f162d686590b2d0af60b982bd1416138c06980e885ff0014056889a857b05cc33c85d3043a282c101820108c6034c042854c83cf23a490b41d98d7a16b433281d913d61bfc34d8699134d07664d288cf1db9071e1c2869282a31bd42e182090cf20d7430684e92566156417f414f82a203aa056c0ad029e08c45f0414f84620014056804f0dd2300c6108481038e30a40a781e703b2036c35f890d0cce0af418ac149036d0af615e82f3013e0c5404480e90cfe080218ad1271456272c9d582bd05e6027c51089b512d21afc4458ee3019e304c2c6843b078a212a15ec5ab12e1079e61486bf180636249018c230292199c0db41d99846137400782f2838f170c002414f941a02b600293f7015e08c43348bcd0292013c35880ad1afe053c37e8d93036f20ec8489126829f) (q (ReplayFast.packedGroup 6 0xe62e586551d59008e0028991224e1b24740400f800a003c1ce8bfd00722ffa007c00f0daa4ef445e85e51d8e170434183ca801f00146288023001d06e649f8c48804721dc26c88b7000a04ec639875310622fb424f86e1073a082449f919d060a214496d8c19096e008a061c00517ad003e1ce80c3037200140a58491279622fc748813d001d06e62488209233a385446282f8818730a401c8051800a309a027c0051cc5003e00282c11c8d001637b82fd000a013c00780090496019449289f0801f00140ec82fd0dee06e40f48065069e013c24a800f229e08c460f8c2913ba308a002c23100a2030c00282fd045e3252028c00505fa08c4601400f843a27c2002c00505fa1bdc00780c300b1003e00282fd14490016007822b05fa27c443b8004801f08bc17e800f056201448a781cb13e1014617e8050878b091c1e742b1801e030c368424b859a12e43f385f8801f08c417e800505620f1412586f700b203946378caf001e14c465543c5800a0bf44f842b185fa0ac21cdc10317790e668c3889114410bf61cc82fd09224f1445f84b309a20df460a42fd917e12cc1cd80c3070207a442480ab09a2056c17e862c876b112c055439b8baa0e668a0800486231b6c18842fd92ea0e0493382fd064a16fc3c9877c86d303a49f48024868b017c02c4339885e07fa10bc975042d0c1620e8e1502920ce216cc88b107626ea135c5530d66268c99441e9845e07a2115d3f7049507a612580c303d208ac9d1848d12e508ae12580c30dee20f41188c9480c303942df86c700c204d20f4c0c3049607a46cd88bf274609ac1c080ab076a0b6421b822b18b50b660618ce684d708ac63541e984960e64061826b05621afc07286e50dee08c474d8c6f0a6207a42d58cae856308c465b429b8b7e0de407387cb079e161c158813484d7092c06193f700a1092e061824b03960bf49e288488497092c115829b0396030c17e822f02d245049e288bf037616641e2826b0b8a4222125c0c303b208ac117829b0496072c37493c518b209ac182429b91a2072e061822f046232b424c86f700b2072c14d8cb705b2255451589cb0cb610c465742d981860a6c65b800906d2325214dc36d10ee385424f86e1116e0a6c027839b1142268486241cb818608c424c822f195a1bdc02c81d91916325424e8c7b039632dc4aa8a21122e26bc65786e90b52040c2a98345252e192a0e5c0c3046208bc64586f700b212640ec8c95093a31ec1648481095a32b417e919d093e1b8416c88b7017e228c0dd8ca5195e1ea40d2838703963c944c1845e893b030c43b8cb706d3030c071849b13360864658814906d10f1617e822f18c2319c62a8c6b078a317a1ccc0c300a10c1674d8c6a84d731842d48c62818708ac06140f981f62f7a068c12b06160264048826a8187001406180e306f2074409a85c505e61ba4118800506f2030c0e880e3026a17142d2849b043205240cf86b900be47048e580cd2282202c50286ff13d6233c511875f01a23b6c70d40d18eda39ac33284c2818700141bc80d10b8a026c09a80e70dee030c8a08002818700141bc80d10b8a026c09a80df01aa450435e81e5093a0b3400487e7021222ac29680c301f213a411886e91a66345c2d48e9b1a6e19fc0a080e912b9030e25c82cd0186099c1828398893b00141bc80d10b8a026c09a80d52282039c0f28997022a01b427a8797057e1c8c20240498f96039c3df84ff00910346179800522821bdc24e84cd0132034400144cd893a00148a086f70092000a24ec00509f645041bc82311a66133400480c31a2e003c274849d0735133635e866f0b5a1ba437f89ed11b627a44d78d331a1a040c426890709ee1f440dc8d371a2e23640078d2509d2108424e87c9116e133448844fb800a450427ac23119c903e645b80f887f310d41fc404986f21f2c3b980e70b7e01248fe8131026a15648bb44e9846234ea024c7cb079e012407385b2899b20c441c88a50db234d20dbc6c5036d0f1637283c48333198c0cc449985fa2112249c6d70b15085e1b5821688ef1bac4714467896a349a0e7cce7039d0c0e362830288b31b149b74455906e1152218c6bd0d81107e23c85b484f7042413d43a9888215921cdc8b7115901262c3804882d30dac0b443618ce21c6a076c0cd01d90bfe06f836085af1ba444f42d18e5e1c9a125c757009907ae3a48dec83b30e7421841b9873a0b420afc4a908cd050e1aa824a81f312740f5404188de18fa01cc60702bd00ce45c8582800b00cc01c8005029603e402040338456001401c814b01f2050c01986bf177613d45de4033807213740194143828603e601c80330d0a00140a5809b070203e2019c22b05e606e401980050072013c0a5845905fd06e60198143800a00e40a581b9073500ce115800527ca00ca06bc5bf0e9a178406b83cd11a500ce17980050072052c019814319e2003c6744143800a00e40a5804f19c1048609c82c481f317140f2813505ae110c10b84dd053d02d633c8206807300e407c80b517d103e601c804f016a03e44278041024220e40028491117e1c645f3811102862f6a07cc0050926231407c82091c2a0ea48ce4121809e2f7207cc0b50072010205ac00500724f14002822b117e25d466e404184562eba01cc005016a124401c8041009e03e44278c4b117e) (ReplayFast.packedGroup 6 0x4866a888bd277a006489584091a91042e2de829681df08a40028d2119ea1bcc1bc85c7117a28047618019049903ae2f0810b121102d600292c5005d029e0028dbd1bce449c6f040838106016a04fd08b0446411a04bc8a701de13c2040c08111f6062c87e887522750206418886d031644bc43d90fe80b7003c044805b012e04ec04f80a706ba1c2c2a3853b1d2e0202053c0a7057237aa04bc05b001e022409d809701b600143c482f3181e0b2c0d08c4908d2289a04fc0970276016c011800f01121fd404f835d0cf20d0a04fc00511b21edc04f409780b61e5c6f5405b801e022409d805b016a03ac0f881fd03ee025c1ae821d1b1200f42318759256613bc9f388870c91027e44c809e81e7236443387e3060903ae05a800f0112025c06dc17306ba362433c897f121a080490180db01d102de7eb90df0a46435a05ac023001e022410486f5012e0d746c484dd09c6482405b80f2812f0014011813b00b6106c44c8097013f00146078c270e5a2fb462881a118923064253888b144e28b4526838712c20cca04bc05b011710ec6f5405b801e0224045809f00b602060b98d890cf200f43dc86fb040606bc075405b800a027c04580810276008c0078089109e226405c913d0f6e0be412581b1012e016c05a887d226d02d60fc8635223a1454895822123b5016e00280b905f2025c3db84150906016c16c81b8813f022c04f808102760512045c0810276003c044808b0cf2029e16580b881170014040813b001e02241028207036205cc3db80b88103003c0448081014e0544002813b001e022404080a7109e226404580b50f6e0d8c87e90f90316146447590ea816b06c443382748117003c04486f50102029c0fc803d09da37ac36f92030af2022c0a740a7813e37aa040c00f011202040b980b481030014040800f011204ec011884f113204843db83631fbe43f429190f3100e204c09c80a717d904860028899109e050446c82fd0ffa0482040c005001e022409d80230386144433f8205040e06c40b987b7109e22647ef808121f904ee8ce800f011222dc09d4259800a0964734436f8dea12e43b8834905aa13c21b1c005186508862c083408173001405c4151807a05443dc4145800a008c007808910ae05141ae889905f902e642780b8828b1bd4104884f0db605cc2e9845b09c2137490481451d9a0ecc11043438dea0824427870b02e6482445a846109c9020604092e91406062c45391070ec214d409c90a482771bd433b813a860b20143244303800a365a17ec2f9133a0e0c86742f9800a1eec6cb42d9800a309c5f6835517f90b2e0028c0f0852309a125c0051ca210a47124231846236ac41b8d82846320d441c8d868047450401141a3800a20820d0c005181e068c62840238046020e00780890cfa2902011c0230936003c044820901061bd40a083630fce1dc449582928047001424d821d10ee213c44c914f0386303c52e8bfd184e312461e8c5108f2008c21486c51116288448b8bd7188a154c08881030dde192c81e89c10876173c60c933b112206840ac85e305960f4482381fd1f8906e60028936801f06e4118800f092e1c5a118c1b927f60b6412d824b001e08c4106c20d0d6d092e0dc800f04962492118c005184e08c411742d9869e06e2124c4f70ca6445a00cc687003106e600780cb037108ae25182f683d31bb44458584837307a400785e9000a06e411587b704920b6217bc48505c21302124c0050492306426e885b0dda0694619865f0d690b6600281b900a208ac3db8005090a003c61e8249183220dc36486db070e128c42d8893176a28841a991c1146a12e43f38342845700140078bd7027b1f9c25c836704f210ec39c84110692219416983b7063904ee3708209027631cc862857b027906e60028c510372127c37089ef001d06e660c82c10371003e007822b05b24fec5f742d984564f2c16c426b8caa09ac03142d984564fec2db800f18060b649de8c0685b308ac9fd800f182211fc16c8bdd0d92094c90b80bf144e42846c489c70292312c8bd8c0a85b308ac9fd800f18221b5424d914f238245346038c4b18160524364889305631954135d2590605096e0028c50849300146138231189108ae007822b03d208be002819d189108ae007822b03d208bc118857700a108ae115800f041207a424b8171071e26fc21a9305269e1c84492825b129d08ae002800f045e08ac118805109660dbc5eb4241800a3612118c00507ce3062117c005001e07a41a78c508457126c10481e902e22494527843505ee4c120f4c005181d068e8938c48827b48dc120413786e618a2007c137027a003c446839d117a29043418111109e20dc214905508ea442a09bc005001e04f425381e9090a222c5fe8a5d106e10a46228103238236245f680bf05920d5447380f5033626144c386970f5a245c4a38977127a257c4f0864b25760e2c1c4813703461f5412441e9800a0e74446884f11322ff46248429058230645eb8111188a10ec711413d83d24f2c09e41e9801e04f40f48be104562914611422b8daa222c36293bd0bca307c2d28c210f6609aa0f4c13d0daa003c24d914f238245340a486ed1846307c2e586c50caa188c16c413d80a2052c248813c83b300146c6413d800a2ff462488bf188a04f408183fd1831072e2a9814905b1))) (q (ReplayFast.packedGroup 6 0x1f443f7907123f61bbc081818f04de089448e894b06560b1c164882d07ed09fe21681c308da0c8c21584990e6a138425b84f1032e013c27886ed06fe106c32589191236288c8d2827f26c611dc28284d1013a1e5c11d83f709ba485c26c427f88362154437907123f618ec13f8393255a27342db83f7034e1362159d3b708ca11cc07fc37f071e1f9c13c80ff073e0504159834b1aca16c22dec79706fe0b0a2dcc42d00a116de24b8c1c8b6b1d3c3aa881e8b67138411485628b5b03ec0f2454d83e215322d5c47f26d116a676685068b331bcc7614005800a21aa2cbc0051285163600289128b1700144934289800a0a22017c005005d0136002804c839300140e4430f800a0c3a2c4c0051131161e00287b688db0014236440b800a102a191c00506450cb6002832c85bf001416f4585800a27922c1c0051c8916060028b008af700146434579800a30622b7c00517f915ae0028db48ad300146484567800a38322b2c0051d0d158e0028d628ac3001473f455f800a30f22a4c0051d1d151e0028df28a7f0014695453b800a38fa29bc0051c7114d60028e468a5b00147404519800a334a288c0051c8514160028e6889ff001470444fd800a3a4227dc0051bc513e60028d5e89eb001474244f1800a39b2274c0051d2513960028cb489c700145a844e1800a39c226cc0051cb513460028e50899b00146de44c3800a389a25ec0051941127e0028e2a893b00147164499800a387a246c0051c5d120e0028cd6890300146544475800a31a2234c00519b5117e0028bec88b700146e04431800a379a20ec0051bbd10460028ddc87ef00146e643f5800a37821f4c00518ed0f8e0028dac87a300146be43bf800a35ca1dbc0051b5d0e960028d048727001469c438b800a35321c4c0051a410e0e0028d5a86e300146d44363800a33ba1aec0051b450d0e0028d9e866700147464305800a355217fc0051d110bf60028e4085f300146d342f7800a3112173c00517510b960028e0485b3001468942cb800a382a15cc0051c0d0aa60028dfc853f00146674297800a38a213ac0051cf909860028e028497049410042439896002c83741f9909e17620d0c7c51199066e37987110cc21c3a0c5c6d522d6020a0a2c01500260bfc08a40f1800a39c40c580f11cde19f465b935b044e34ea090c3710ed103c60a28e531bb639940028121196e065c376818b1ce222f406580f11bfe2764490864a81e300143278e710c4e215442d80f11c75062e00292a11ce1054643183e2828b00140a293411ce1053e10f831d069905160028e710daa34ec0a28e6f0242089c65b4145800a29247384139826a04b41b2800c8243001473885c70de64d0495093bd052e1ae43438e5d1cd6172c0028e531ce2032c6ff86ed0c2239943a885530206169c27b8f7d07d1042e12a8495230213f498240f988c20aa2077c373092a11044088261077e1e3c1c982e281d70d4c78e82e505ce401206bc005014a34e40758dcd1bfa00bc738888b1cda387c06b8e390f6e051206bc005014a34e40778e5b000a16fc70f8e6d01ae39a444b80bf0bc2365a06bc0050512365c2df8113108e12dc04c843b01ae178423783970c120fd427c88c281df00140528d3901d637346fe802f1ce20a2470f855f1a7a39a414f80ee81d700146fe8e1f1cda03ac71c87b7074903ae00287bf1cb60014731802f1ce21b344458e6d1c3e154c0758e690f3e1acc4e140eb800a03bc34285c501d6365a077c0051cda398c2a981030dda394427b85a70b3e26e4490864b031e0c0c04c843b121218140ff40a5800a03e409080f9014a1bcc3cc82290de6347c6b084a701de0d540658d1081f302940678005005e03e40858229000a129c214847b1ac634ac44588371dc60e1c17b890312d5042e07c810b0452001409e8cee82170014214802f0272042c11480051ac634ac689888b028b216c0d286dc8273129c11480050852358c6ad82431a25042e2538229000a044c214802f05b6358c689824506aa35340cd85bf0f52124c09c83af19dd03e600283f6819f029411480cf01f21bcc2e388bd25424d043cc82970032193c35c8d5d1a8e01d437685cb138625a44da8ee31a5a03c442a8da11aad03e60678429019622f495093410c9e1ae44c88ec9145a215442d898f01e2239c68540cf8de6033c11487991a45033e114888d11161bcc23d85c7019622f49a093bd0dda0a5c68486b91a36213c68e80cf04a620d42b1912a81df10a407a8a4d0d9235640858d4a816b34041f38cf6814b03bc05a80a5000a03e47498de50b8e1bcc45e8379052e006414d824c81f3001407c81218452357a07cc83704524a8445e93bd0b8e1a0c3438d4b109e350c6a985a72255029600280b5014a19ec05280ef016a08a42e386f325424d0414b86870e0a355c4278d5d1a8e1d4441c84f70b4e4442052c0ef016a08a400281211a0a001423c80a501f2356c0f487731aaa154c6a640a5800a1bb444585a50b7e17146aa82f51a9a35142a989910cbe13dc5108ec9122e26bc4e0861b014a167c32587d101f612f468940f9800a1bb43df82f5132228844b48ee301f234aa09dc65f1d9103e600287bf05ea264451089af01f21a140758cee81f300146a68d550aa635144a184f70b3e03e46774121a546213c2e3883702421b142e586550be1) (q (ReplayFast.packedGroup 6 0x68c2aa400785a611bc0b4802f0a5e06f4003802510aa04ec237852f05aa0b4c23284b50c3e1cf42d8802b066e210410f827c870b05a425a88550b8a16fc01787fb027a219408c834b0692042423283850c3e10d40154385805e04ee18183b706860d741f182410d9204ea176c11f03fe0814147868884fb1e143bb919304eb1f3c40b414f84fa053a130c2c705520984116856884c315bc1ce82c7055210a441b827507fe0bb4510896904c20264446838505963b8c2a3843b06be13fc42780390caa052487c81ff0d12114c2984385858e0aa42b78275094e03d441b83ff144e258451082610852121444583970ad607844bb8385070e1a4c2a343978ade0e7416382a9085220dc13a83ff05da28844d7826101320a2424d80e3229e0ae410c812b026a0b94377814901f616942a9933b0b4215442a342ed855208a416c42618ade0bb42b582c7055220dc1ce828904ea0ffc5138229138e1efc16c82e503a2126c071899b043204d427f81490b8a3b6c13042758d9a09d416c42ed858e0aa42c582c7055215bc11484a705b209d407a42c78ade0b1c2b488bf12ea0f42163c56f278a089c16c42758d8a1b2427f80af05c9099616381c8846f0bd44c841f983b20f4417c858d278e0f8a0e4c23700ca07249d780c2839322fc03241b1814a19f48cb4019919200620d1c1c909b102de0d88861072e4bf40fc409588fe12241fb405588da0edc236852309c214d421281a304b6147c234809906fe153424685ad0ac6099427483ed01b6015413a884f0b121f9c3fa87fb0ace025405b83550861099642d837f08ed015629a848d070e11e41bf8099084a128c37a83ed01b609d427e85890cd6015426082ed08620d542b3877110aa343c5098a1512d2257c504841f04de091c132836e85db0dfc071914f0415015633586f5070e10942518985130e26244b4895f11b6184c20f82ed11060524123878910aa0afc3b888b504de015423083ef229a063c46b454d8a6a16cc220837f013215320d1c46d0a46096c28f84690b4e068a2d6c20f0b651536050854c8b4f14d42d980a1076e02641bf84410a9b1f0c63f84e909fa1a242d683fc8537110430b823b00d631d20fac0fb0e99068e236852304b6147c234854d09d216cc27081a30a6a215c2b383b703ea09bc04c828907da036c2c4884f091a0e1c23c829b08620b241aa8f6512f107d614483ed0132123423c84a30b4e0a6c21882c906aa07d21f6c2bd0a6203940ea41f5891a0e1c13a80db09fa213c2c4866b1eca42fc86e88cb0fba07d450a824720ee0afc1f6888485370a2414d899b01c6075410545a7813216f406d80b88a9b11b429a852309c2068c12d851f08d21234144885b08ef40ac0d28ee301f625bc0f289d708ee09d2291c46d0a3e11a412d885308860eda236c51f08da00bc173802f11f2030a236c02f0a3e0b9c017846d005e019223bc4770665147e28f85230386149616382368a4700bc11393c50ac5147e290802f0a3d14860e1815c8a3f08b4078451b91ee246432544d18972087c31e445189a21392216c8350caa4f3a01dc43500750dee042854c86eb0dd4216837b08a23f9228ac96303a613243b48024837f06fc1a443d7830e17dc4fc42ad899a485c261402b871e12d498283d70b620cdc01588410559144e3c788fe89a312642708505042614da25fc2c504811246348836121f1054e0a9849e88db0d3c0414451885a14547f8442d86ea0dec28f85131fcd0dee291852112a50dd61ba8af90a4a146c88741618d4a0582139c4b704e61e0c1bd442b91da281c7544415894e12b415443c1820644cc32543b58d4e49b21d7d3fb14ee01321d2c8c102b50e7e378867d13b50e361e183b484172b8c1054351886200bc22f432b8b8e2f82127c8350d8a36c2067c35108a2284a05ac1ab02ce4f9a03ac075117a0e9203ac07519f2093c62a83a5016a0cac68180cf175d0cae1278c5506560e9205ac24f18aa0e9405a832b8cfa0e9438885c7175d02d603a8cf9049e31541d28d03175e171c3888683065602d49f98d0686570e9400c8cfb0b8e10d466e8bdf01320dfc741832b097e3f8428b852321de1804880432b9fb2145c29190d50c024382127c075045a33e20ccc6cf1192188203ac3a500ea1b3c9a08bae80eb0e940658cf3074a066462a8075006a341a03acd01106a1b141d288c9003233ec33584ad0de636742b893bd19ea1f4467f8cfd02061bbc2d385530b4226c44dc88cf1dbe248403a8edb0b9208946818149031e19f403383c10c8906661d288c91a02070c1278d07106a2ebc1c085c7096606649de83c319fe340c67e8cf5030e213c11a815520d2169c67d424f806a0e920ccc3a503324ef467e419999fe1bac2e583a5006a341c41a86c5111623242a9897d049e27440aa819919ea2ebc5088cf686470dac1be83d0858f12444ac837d0185083632a851882170a5c08181ea81df0dfc085825501de1cfc06a83af07190406183820c80b709fc2728429097a016c41e804c80b709fc17381010836019401d805a8567016c032410180a210942bc403b871e003c0b88497033a0d3c0449305066e06c4080841503fe19fc01d427f8b72070c191837f08da12dc216842b0932106c13f82a90fce0aca13fc42d038611b425b842b09320c8c20d84ad04fe056c46c8867009e) (ReplayFast.packedGroup 6 0xd9400c838100760ddc1be835327964ef45e38bad179e0b24204855304a10d961c0837d17a109463d986c906ca094404f4019870200ec3798018866f065c19b4019870a0e0401d88c90e1200642e0837706d61c3c11a92c30d7202241d08bf917ee2fd45ff8bdb0b961bac41a80448743022401d870f0daa01340cb8227178a2ef45dd8bbf0b960cda1c2c381007623242e0909c86f706ec75992ad1ce50d9e36a800f232a02220d8c8bd03610d9624393da85130dec1b3836505120dce01784bb0b6608b4076846886cf0dec1b2828906ce03b425d845686cf0d9c362837b09760d4c02d84a717850d961b9838507020d94144837f060601541d0840b06ba094c05f892505290e8602a8397848a0d721c2c37f06da0f421b9c37906fe0efa1b2c38106ca0dcc02c436585124d3c1bf836486f70dfc1c0830285630ac473a437584520c121b9ca7705110d9e1bf836706e10dbe301810084632ed41fb82a9059208c21b3c289033a0d961c08294865b0cb418143618916122403a42b3860608b41f4423187ee13643d982310c5e164a118c3f709b2068c50741d787ee0aa4282804f09e2139441a86c5095a0b5c08181970b960894022891909b2233c2fa8c1c813f03243d9856c812334d469d89ab0d8a193c2e585e713861b144458d330aa61aca045c08b0122006404581fd052207f40f88091011623240eb91970da6022421f86cf109e46241af8231013d075e8ca86a503ae23ac3c642918de646c20f3c2f30509024604881e705222eb20fbc1f7045229fa0fbc285106a2f120f3c1fd2542022a0b0ca43241a111a048c08b031607dc36a914d08c642840fe812501a605841bd408b812210d421c808b01360aca045c0910872022c079c091087210d40f881fd03ee00bc1208303076e03cc1f18361014a0d7c1b881d1179a172c1df81e706b90d8604884350512021421c81f7022619340a580d7096a1f9c08c414b89aa282a053c88d228213348c380a7029601d2048c1f101220c0c2238361010a0d948b5892509aa1a945214365852a024601d809b01220d941b193a3029613b21b2c02f076e1b3421f8241106e026c8a083bf0b1a07640f881fd0836337c3b78a2106e225a477183e30dea47342e988eb0a050d8625d8dea85e719ac179435f8cbe0bca1a7c65305e50d2e28b82f2868f1e2c17943298dda0ca2125d1d704950d161bf83ec829f0d9c0a743438dde0f02195c32b07ed03be21d80ee86771f9c1b743378dde2532136c34502b905162a1826c821b0514086420b8682082a17bc09d0b79048606f8120842f22fc10b404188e201020d0c373034105be009816e857b03c461441518dea05420eac2bd03a9079e36181e685db126429b85050f4a0e4a173c6c50d9a0e0a169c26103d50aee2c583be850f08b40264285977e08a4611427d984208a45de426d809a1a0c90942658b96011212dc22d044e2eda103c8ab0695076e10381db009900869a5802e803b008400e811480a300bc0284257a3ca0e9c2b9860c84974be44788346845f13dc17941c9896a1e1a0c2c3bf06ba1fe41db40d986c21a4442781870b12001483540cf8a1645ca028c88d00aa0144750815c80a30d3c3a3806480770144125803b04ca057201dc03b0391014612581c900a208ba061c6270d321892028c25704b6033c02885790d8a0f9c41a80630112289c51489c7135203640ae824b039205c49a789250abe02fc0c282f30cfe1f6c06140d9819e014412b825b00c628a44d4857907ce022437a824b039209b417384d302e245ac9a789250d4a157c05f87b308be0364033867f05e60f2417b426d8a42033e45f824b0392033c173843f12b5033e13688550af20724255825704b6092c0ca822f0cda033a136c4b3039215e412588b10d461bd48b58089061e06ec321425783921b84125825722d6149212bc24b03921b84290916b05cd092e13281c90493020c0ae421f892e0e8210dc0cd001d06f60dd868f0062423a0a9d3bd009900160028475097a055c28c4005800a054c1c44181874e0f52067c427106a033c441413b86ca1452080c3750a9e0bca022c88b0aa6278c0d3402b845a0c0a003c5c502d212d41b685bf0b4a001c1428045037a1fec080802b02760d34232821d02de13b209dc5a50b7e05a40228101005612d41b681bd0ff6046400382850b8a046c09d8d89242a1a8c90e821a820312d41b681bd0ff604644038045000e0a1413c82870b8a187c1c784350202092410f833b0276081c2d192150d1222ac356818107761e9a10fc36d0ff6092408c85bf069a11945b5812a837b01141b68007050a09e425a87e70232087c30f838f086a06f4124c11f23a61c7a0dec7e7043e040425a836d0232001c14280450b8a06f425a836d02320db409580430e61087e2d285bf02d20114015836d000e0a142e284b5023206f41a68465043a05bc344802502c606a41258218837b22bc09dc401081a0bb2022c36d000e09e40b48044800f05a40038257008b0f4c1fc80a50605001e0b484b50b8a16fc2d28045000e1fec1c2921506960d2423386a30236119421a928d005501160b4809900fa10ec9be802b05761e4c1af826d008a0ef2003c4b50fd205a42e285090b7e16942328007086a00ac10e868906860be41f1824906e100ae01780a509c2013c26c83f70932)))) (q (q (ReplayFast.packedGroup 6 0x236437a87df0fc602dc1b18027013210ec3a240df837e0e4c25380e1005e158c144805100ea14fc212822d08ea039c06f8389014a062c1c386f505b20b3425c87e70ee20d2442a826f07e225ac51187bf046d037e0df80e101be0e4c29f8305045a11d41b18099084a0a24028807502ca095411e844105360b641e78597058a040c406903881cf06fc07083930a7e0c14116847506c60264212828900a201d4073838902ca110414d82d9020640ca073c1bf0726129c070802f0ac611fc29f84250982261c4af805100ea20dc1be83c5083d037e1b180df037e0e4c070802f0ac614fc1168475084a129c144805100ea043483c90d1034a110427c838903721bd441b837d25fa43a407387cd256904360df839301c214fc182822d08ea0d8c04c84250512014403a810d05b2040c0c58441053640fa0c5c30500a201d407081bf072600bc2b1847f0a7e1bbc1168475094e1094024838b0aa60bd408183630132037c4458389014a0e1c4c892b9144205244d7897704020c5c33f85970b4104360df839301c208b423a836300a201d40b288570149037e070802f037e0e4c2b183050dde063c1168475094e0a24028807500920bd41b1809901be06bc0d581ef025603ec11289191446043206fc0df037e0e4c070853f060a08b423a842500a201d427c80a52636216c1178165075211043eb90ec824317845ef812101aa0034074817582ca0292086c0e1005e06fc1c9856308fe0a240288075132222541c487a9092a0024086830d003a4a1206fc0e1037e0e4c11684750512014403a809b070a079409a80df01aa00340748009014903860df806480a306fc1c98175037e062c1c480e10a7e019402882d900fa0d8a028c289037e0e4c1aa82c901c214fc25b818b071201442b1888b071e11ec115841b00b60d8c0ef809909f21bb4140838b242e094c51080bf11aa088a140c0990b7e1d342f0852b01660f3433a422b837e0e4c1aa82c901c214fc25b818b071201442b1888b08f6239c4c283050dde040c02c84350445062e070853f04560b640a0818b007508ae0df8059037e0e4c1aa84a501c214fc01d839d037e0e4c01780a50ac61e5417380f483170e740df8393014a05d2070c3df00aa06fc1c980e102eb08b423a40e1837e0e4c01d83df08f60b6c07084f9014a0f9c42d81a5070605e41b1809908824e0447281ff0c9e143c0ba82d906aa062c1d0417589f2069414487e709720c1408c822f0e62030c07d83aa81c303840df8393084a128c327867907060b9c5e1824f06aa215441f82d881c306fc1c9842500760a240ba82810b7e0d8c04c84410bc22f7c1c480e1016608ac074835504020b640a481e32572059c1734281837e0e4c1c582dd071211041b14175837e0e4c212803b05120a041c5824505ba0b641c4836301324e043f384b9040a05d408c80e8850300ec2df803f06c508ae0df8393042b20dc11541bf803200a610a81bf08ea0f243058389240a158c01482d9228201d418282150a7e0e1c44584a90a3500a610a853f05560e241408029144225a4771831a85570c4c191860a85030c4c19192050ac500a6014914100e900a61898323005211d40dfc4db06c500a601481c306260c8c25882150e2a0e2441b81a7071616fc4ac87e7117e119405581bf0719088e2568326842b00641b184372761023600c808c83f700bc2d99217145226a43d986c90b4a0104994837480831b241c9804f0aa6027a01bc05909b200bc07883f70f66068c1c9848b11161b2c02e92d310ae013c42a86ab0d461b8c2788553006e169413c8775013e23cc1178831134626b42e589af136a2454282859f042a088c0a48871018500de42b84b900ba0a243f3811909b200bc07883f70f66000440d881d006e1d8c140874b09a2009c0fd84a100824c820fdc10901ee187c155863303f607fa1e4c1950a7d00164278005030e162483343c1909e00140c3906a877b22fc1e143bb8f52115214fc019117e0e9c24083bb053e120c42d83c10ad206ec18790990fce255c1de43c187920f0425e43c98a720fa21e0c3a709020a7c241838708424f1a1dec469009a12f42f7883707d6424c01d85950b7e421a1d3c019117e0e9c05543bb9b36013219fc33f1dc50e9e21b83e88743109442d924d131a030a108c963179a0184108432f865e23ba1c2c5c50b8201921bec2f501e9008601084d884f317142e0803a84eb0a343578274839310dc13c81c886ef22fc74c436b8d9240844d843658b6a323218dc31b09f10a460078088838f24cc4878646833f00bc01d418b845e0c1207bc441013217845ef81d300fa03dc0598674807312ec5dd818b050d00860d88021007214ec0cf81c7071600ec109c0cd050d067e2618837084a071c1c58023009a084c01d899b0a59008e24d8023033e038c35c8736838f12ec1078002807306c401080390976000a01cc03b007227341ae40398076126c07184c3085220dc116804d033e087410c86b90a5a052401c921106ba071c27a402183621594010803a836306c45f242338d9e1a0c14841b188224d6c0d8804d046601d20d8c36508224d6c0d8841086cb10440e183af13f90d3e377834f0b960694117873b13310a8625b841908260a84227425185420a8c080401987020dac1be825100322f22128c38100760df401a8bd88033) (q (ReplayFast.packedGroup 6 0x222c44984ab1442245c4bb83e1010f192c0274083810201ec1148835000a083c02c84d300ca01c407786cd0dea4b4c3f387710972046442a864d197a289c46d80870836020c196408780e218e444082590f120e1417588188107291c299408180f608a4282407b800a12cc00c83bc800b223400280230076009c37a88bf01620c9400c807b01b209e42da407b8dea02c4192807b117e16248a0897506e209040ab818480f722fc00c803b0b7e16d2011c8bf00321c4a002c081000a03bc0a0818b02b623643fe87ef0046092436f807a8047013404181d503450016040888d0b121bd42c38005010e111c0488083068a008c24c849f094e018c17986c51786289c12789c710aa1dc42ad81b8804702040028087088e02440418587111a162406784a701ce144401183f505ba0b84473852d09fe2f342df81630275039e06784a7111a04b40408005010e111c0488083068a161c2c4888b0d8a03ac2f085a50b7e018c5108a271452258446d89a901ce052410c849b01e2041429d8387145e03d2082c6c50f664ca416e82fc81e3039c0ac86c5111a04b42c0845b03621074179824f01e24ed4994883310b20d1c4f987ab0a5103ae0408005010e111c048808301ca0d141a040e785e606da067c88d025a02040028087088e024404183450b0e162428285370d8a0e1c06783ad02922f341a08bcd09b2178410c85a50936013c1fb87b31bea069a067c88d025a4e4a048c587111a162401380910452141429b8157070e01940e38647017e259429889b704b217b2043c081000a161c37a8087004e08a4176409184521262043c88d0b12161c4278f75010601c4867809108fe021c24f8063144e236c06781d505e622243c4897b0346095c25f40cf80e224345e686c7229e058c45581b881230244049c5bf01ca039a048c071219e3dd40ea81a30afe0d040d2825701d60caa043c88d0b12213c03890cf1eea129c04385110d8a02440ea82f301e21e244bd81a304ae0b140ec409180e224345e686c7229e16fc072816308b6178445583551ae9021e44685890046021c1fa82dd0a5a1ac41b84087870e2234427858900e2433c011888b224e11645108a27029225dc4b088db179a078443981d5048e0bcc4448789077e25ec16240058b0e22340268519097a120422486c525720014293815c810322340e1827f010203bc2248004810322340e18081028208b42284081911a1624427803b00e209fc0e18081089212448678279010e40f4085826106320c7c8619107082e0a2c097809101ca1012043c1c3067a00740c4857d20ce07148404081911a00ec13f81c30316056c46c87f50fc6020419e801d03122f34045802b00e214c426a840502090206433803b00e21bd4099813101020274043809301a606cc067408190ce213c2c4844f21fa43cc81e82df21d60a944218637010106e60f58355099906d6282853709e2216c21641ad803242a20d4d3cb007504fe120835d05f20dc41db83bf07c61bac361883b04c904b623c848509c1048e36d929b125904762308fd081e320dc3de40bd88820292048c071013a1d02045c071034501ee072832e80e30dfc03881c300f60e0443f407ba6b60a22038c289117a0a242cc813f0512171c144804d0d061a1c1bf807100f613b41a0812d06da0cf203dc08b010a07cc1b68091096e01ea048c2890246047423783950c9a02f4353934080e301c4962828880e306b40268071027e0a2433e8379012203c40528441035206d43d9822900e906d6078822919e106a6026813f00e206b404880f1035208a46a741a986f20134144813f0d0601c40d6809101e206c40d4841b06a6129c2608987144616441148d4881e30e041bc80f106fe35a43d98d9081230a2433e86830c9e0e040da81b91a6e024469841b986f20e040da80f106c20dfc1c080f10d9a06e46c985cb106a264a0dcc3811b2906d620d80a5088208a467884a706a606d43bf8d48836b129c1a986c50b5506b6144807107020ebc1ab413fa5420a22038c04d00e20a24950809b05121a0c4bd4071809a0a240d680710d0e1a0c276921d04b901c60d68289009a08140ed813f038201c42e39197101e04020d6c04d098e0a220d4c47d08f601d20d2c3790415068e1a0897b0269062e41788d882cb0aec181410d85a6159a06fc229004d01f602c803b01be0504052807d052903be013822901bd038617283550041037e03280df0932016401784e1004e461c51588df01c2035c46c815b0f2a1fec2828933017e039e2f0830281c304f418140df81be00241fb8059086a0e3c2978a33004e0a2425b80070fce046430f80e1145226a4073828903c6044c0d481ac81cf0fdc01784e109b2068c3d9804f00822e7c20481b50a09038601784e1126a32f490b87a90a0a13640898492816f00bc270804909b2154c35085cb0a0a06d405b40df80b2037c21a84b705020c0a06fc059055228cc27886ed086a009c01784e10d9a122c44584d9009e040c2a981e90a0a05e406f84951dc220c431d8a21122e26bc4e0864b036a1864204859e81bf009c01784e10916016451984f109b2013c2a981e90a0a0aa408186ed086a0fdc90b8a21036a26bc05bc409045e167a028c227004f06fc02c802701c2014403a80df01de0d8a013c1bf00b206fc1c980e1014a037c017805100ea) (ReplayFast.packedGroup 6 0x2cc09986a502c222aa031d3c50836015c02280650102110418182bb008a106c9e2808122d61ae49a78441001e105403280b10461015e02280710c6203bc07680b9000a0114038863101de03b402b868b00b6125c1c784b700ca003c44690cb00c602443f381190c560dec19a8c9281230aec0eb4063808a01c431880ef01da00143458497071e060404e879705ee4be40804001808a019403887a900020244049863100c603bc23287a101da026c07f80a2813700140078093008a01c431880ef00ca025407680cd0f5200040318465071e12dc048888d05f608b463681d701ca1b7c3f381190c56087a049c045012615dc0498091008a0194038800f111a00140738689013603840748027045214142788537029a0ff2074c925269e05c407e8c6d07b1039e073809301220114032800f111a0014074934f18da16ba074c88b004e0b9c114850509e2013c29b865507fa0ca42c790f081cf0cb4070c09305061782049c091000a0c3c0dd868b00ae41f4056805a8123106c02280d901220e3c04080930506249206ccbf300890246022809101de03b405cc4330565024620d804500ca003c4468093092e0204220934f18da0242049c41b008a0a542208080812324940b882b6811708a40da4063937e125c0774045801e22342c480d900ca02449e2809511160014049804509f6152424e84a70d8a018c21480f5144e28b41aa896105960f8c0f0813d13020e1c2c1404581260364048808b001e2234427858900ca001402282ff083a0a5c253865507ce1b1421480f521f20bf41aa868904c209c417c404581260244032800f278a025402283f504d607a40a48553179a0082022c09301b20244045800f111a213c2c493c500e2039c3588099008a127c29684290f660b7412280b922061444130880126f9011625386eb0d8a172c02284c3058203d429d813d01c1039e048800f111a162403293c5012a0dc473a86550d8a1852049c00f111a162404880d9278a0194002850509e20fdc02782d70d8a172c022809309b10366032800f01224f1404a8005111a1624427868b00ae0334116850509e212640cb8155211617fc83540cd89061464026852705610246007888d000a033404888bf12ea0362048c0cd001e03bc04840cd801e223400280cd01b3162434580570781033600280a5019a214c18140cd8836001406688bf0e86085c0fc40cd81de111a045c0d9019e0334038813501ca022c06981330f2e0a0c20282670f39036606780cd001e2234032800500e204d4072813e819f026c06740cd800a001e2df82790d12001c06680cf813203ca066d21d0401001e13c85bf00e200140f8834109da04ac2878007067902ce49280b304f20882059d16b0d4624940f68bcd03e200142878071026601a426a84f3051a1dc400e40b1906a0dc2040c00f111a001418781bb00b21a2c02b907d089229dc026822d0a6e14142788951099d01968a0800500ca015c345808103760c3c038805b20fa11242268255079e016428080e305d1015e02b820d0ae9019604082db001e222c002914100ca009c17387730042023611485370a0a13c402785530651020616d800f000a0234040914101de1414278804f0936038c07686ed0d8a172c32a8773043212640e58020810302048a080ee8103020404682db001e00149e2849b060e307428284f109ca013c15480210b960cda040c071010203bc318818681030014345808d001e22349e2830701021414758805b009e0aa40818835208e0fec81d408d800a12ec077806501c6126c038853d010209b41ad812b04f225ea040c307081e0c1c00e833d01c6126c10484b700e206241908a4f139a098c1d182cf132e09ca032c0e300e207443b980b0801f001402a8065001e01c4017808109d212ec07780e3011a086c0e887bf016304d413c820a811b00bc03d400f80ca01540078877011a03ba007c00f00ca4504270406580ca00ea007c055000a12ec0778089001e0572032c065010300bc02a84e10b0a1d0c9e28051074d0196017835100aa12ec077806500aa0d542b383b7027a01ee116846880cb00bc038822d08d203b42c4884f091a10a4867805f88760eda002c00500aa05fc0c5815b11b2050445b85850fa21ff43f784a70ace0ccc081803b00be0d4423d835525760dcc4a5848d13161a7a02fc0ef0936038c48f830c800b01940138005092e00ec03d80e30a02017c1ac407b80f6001403280270076020428280b109ca19b441a849700be136436483f70f66069c5138a29138e26a42f685e702921a7417782188163141441a849700be136436485f3124a033432780bf012a0fdc05887b3144e28a44e389a9028d02062538065004e0014059800500ca009c24b805f050e0014032802700f6020437a85f322d61f0c32786b908820dc45e1824f22f20aea059c49700be084a058ce750a09020620d87c300b50196002807b041e019407786f500b2020414a8083801201c422080990536095411d8bdf0fee200c406811d11650206040807b045220d4107800500b201941fb8083197a289c5148a2b11b626a446f80cf052a02c422080710d9a2f7c09a803f017e02cc3278ea5111205243c481ff0b3a03a2067c05901320a52058c5a50b7e010426c4083845201ec1fb808305520b240408835041e03bc29b86cd0916))) (q (q (ReplayFast.packedGroup 6 0xcc625884f208e05144bd867d20963f143a88df1208100ce1198279006500be12d804c805309f40818bb104522fc200dc00f0006001408888bd04f2006c114822d172200a433e81e7209100a6001800f000a09f408888bd04f21d44044822f2085006e13c80050b76003c001828504fa2edc1138b9d003602241a78c13086a31e200dc003001e2edc1138b9d04f200142dd8285022219f411c81f705e601dc823400f800600142dd88bd04f20d9c026822d02f600149e580030b76307c610855317e222f41b3804d04f2169460183cb02061bcc49d808907d6065c6098a3d0685001601d80038b8e00bc2df804b00e209e42d280050052003c0018333086213842b2856700aa154c03185b306e612343778103045a01340c581731b1213a405f811b045e3b94813859f028626c2001c0030b8e012c13c85bf000a00a4007856b083a0cac28681030dde10442a985a5033a1334116804d1b12049406d84fb045e0dac2cf40038b8e00a402580951116003c00285df0b7e1694001804f09b2138c15485530d921ecc90b82c9144228a448b89a9008215b40ce80bf018e031424c8d89009a1bbc256864b12ee27040cb81930322006a001c00f000a171c2df85a500060ae417285530d92485c51489a9013e009c0ce82d2800700a400285c7000609141298229017e009c6c4805a80070d544458029000a171c2df80710ac2040c1168003009a06740b98d89098602fc08d90270286261c1784029a78a00dc2e3804707be01542df804b00e2169401488bf001e12cc029841d23a215ac2a9810300fa288403887d30786029a03ec917135e26642d084fb0fa24c1a029c6c900e2485c1138a29015601344d48443013e154c17c4047806e171c02580710b4a4f1401480470d96015417e845b0aa61ed2023c5c700e200a49fa85bf006100de9e285c70b7e01c401488bf006225d41ae4031844e0132002c5c70009003e2e3807100561f9c018800f0392131432b807d02361fca007c0310fce12e42e3802b009600bc2df827900e2011c23282d50e32014c4068513260e22bc0078825006e06ec02c827b024500de25c87e7260e119438c802b043a001c8f283db014a00da029c04708ca171c015803100e216fc017804b0e320204523812300a502063f384b9260e09d4457404780621f9c25c804b0b8e00bc2df80710692011c45f80ab0c820a8c3b1818c808f171c03884b90fce0464015928b0062494c023805280e70a3c33c820127020c5423540538096171c029403180e212e43f381190b8e00ac02580311b764a2c1a4807302361e14023837700a714342df85c7010100c63f385c70056119438c803100fa1b6c4ca914c8063012c2e382790b7e119438c805302a200c4015821d0a1a02060fd800280df07fc992864c80630cb4026830f0376113401840538b7e01c425c87e702320b542ae84650e3211cc2e3802b04f2014c026840b011602340ce86db229a05f40b589a102461114040806f039a4bfc399830f205241ec2cd82f8811b119438c8058811701c408f842280a7171c232871900560874029400780e212e43f38119051e059c0bb8085000d01ce03884b90fce04642e3802b1b764a2c15a811b008e05a403e40538b8e0a52025c04b0b8e4504015899b0529012e038848f0b8e012c02c899b0055012e02587f70b7e09e403880990a3a012c2e3802b0fce014c4cd80d701de1bd433c85d30ba1012e2e3802b1336012a018c68f006241f2025c5c7228216fc03880ef00960a4c00484b901f6046c02c8073260e029424c853707d613c2039c279100e4794185404b8b8e00ac8a0804b00e201cc02c80d70dea19e420391cd10c621740d581af05c607bc07c81a101a24c1c04b800c80e7171c8a0802b00b2014e0388099088205e411d880300e5012e2e3802f04f201c497f808b011a014c9b982c312523afc025810c80a70234045827925fe01c4029829d04aa200c6bc80a9260d014e045805305a209e40c5850680a70244046808b04f24bfc2e385bf0892024c02985070b524c1c42e82e3026e0abc0544053805601c43bc8eeb102e0afc06b830100a60c42049d2ff00e20b348c9846102510246045827924ce42e474c408d811609e419888eb1d99022e13c8071100e0234092833111d6022a046c27925fe01c4406892f057d022e07c861c810301c410340658dd608bc061855313a9018e21883550acd011634381528057001401d400f8a0e281c6bc8930800f01c43f384b9023222ac3984005800216fc002804d001e011403880070c6210cc0154007800a003c0228081278a10f40e74005801e0014003800080af03b4077400f808a000413c85bf18f1000602280710002015c03183b10102003c2308465092e022c3f3811925160d241a688190c3e0234153400f80e2011403183b100ae0194002800f010224940b8816f01a60234134846f07220ee4326928b067204ca046c05700e2011403183b1010200040028bdf007e026434481ff04ce10ba040c05b0101003e002800f00e2011403183b100ae222c01382e704520164046850509e214dc0da84d907fa07d4196408b804e0014038804500c60ec402b82290a0a13c4027853712920aa2031c0d900c6009c20d8057001e001404540638836015c0228071278a125c03180810882033c0b8916b02de) (ReplayFast.packedGroup 6 0x5244b4897708ba3b8c1f983f709e2215416486f50ee20aa2003c03b0006000401080551116003c0038027278a02bc6c4819d133614dc04a84d9043a034c06e849907ee12ac90b8463070e28845168981060625a41648bdf1dc60aa4084836909e1001e004820f0076000c000802100aa003c038819f009200d429b801d03c6001c01284990066461c19f84f0804b00ec001800100e2002400e81e30bae083c0248007001e00d402780210a6e015411f816d09e213740c7885b045e0d7c06189d113b2288c490863b133220c407d89f7004a471c099401d80760024024800f006a0fdc010853700060004107805505520b2400e802b093205e401683028057122c4458398803b00ec001800100e2033c0998135003a1324034806d006e00ac06b4037801e00da01ac03b000600040108071117e085c2bb89750156106c0678133026a007426481f9035e00f2004c20f0076000c0388009117e085c8a080ab019e135a004c00900420154366803b0006000400785370b0e126425583872572461c0a48a21122e25a477184f10dea19e401a818f07e621543b88087055100d601d8203019e0802004c00f007615dc0108537006a0024154803f09e21bd40418302807f00ec02781030dde266448e892111ba02dc01bc441060500d6007803b0aee1364010853700aa000c1fb92171442245c01a84f1133203ec5ef8302806b00ec2bb800f000600040bc867927020c0a019c5d70cf202d44fb84e710f10086007803b0006000401080ef006605cc10e8a0b0606118c0698453087601ba019c0210076000c00080ef0db6003c038803305521f9c4ca914d08ca195c1814033801e008401d8003000203bc0ce849909ca1b6c104819f057a01c4189803309b223d45108917006a13c446c873307661e8c0984035832e021a019c03b0006000401080ef033a1b6c104807104da03945e686c708c6155c477813501760a843998d64804300ec03888bf278a1d0c0558437039d003e01d8003097600dc007803501de00dc00780210076026400184bb000200d403881210bc22f7c01980d50536045406b803d80da00ae37a88a88043003c01d8003006e00d4015400f804200dc25d800f0076000c000807101de044c10e817302961194945400f8076008401e80370976003c01f8295014a00ec00180f6807f00843f384b90076000c000803d006e01c46c4821d02e60374232928b049636ec1a48117007e242c34282510ef500fe01d8071216a49e440c400f8076000c000803d006e01c401f802703aa003c3dc403f804212e43f3861d10ba054401d8003000200dc33c85d300e2046425d819f041e0a5404c803f00820cec0a7831d00d60a3c30786a900e5010601d800300e21e4c3aa8818807f19e40bc9380807b12ec01b803b000600040578021007a010401f8294808300dc01d8003000202bc36b80210fce12e40cf80a50ba619e430e80070c1d00fe01d80030002137404c8071047e1424012884106de200412f8512804b110401d8003000205e426e80990fce12e44b1807107ba0f944de928b0692009414c816d1032241409c403d897603bc3f384b90076000c000803700e2215c02e881d014a0a5405e877710d205e441283e5137a0f1a010c02101bd00b601d8099000600fc0ff874d0cf210ba015c4bb0529008601d8003006e00f40008041033e362410e8173015e028406980dd08c604340158bdf01f600841aa81b908b60fac27d86f50ba619e40338368804300dc01d803d000600040208d8902e602bc050802b01322f7c0cf810d043a118c06e80d3017e01c40068201264a19e4342814b00d6010c0108047081243647ea9075217a417c0168078808f094c20e40218976161c010853b042a130a021c28d09dd00ae0cf810d0976161c0154041894e11fc25d803b00e203bc02b81131b1208740b980af0296034c2298463010a01bc1008133083610ec327899702ca150442a84c1130e262451188db27b20ab201ec4bb0076000c0cf8055000203bc6c4821d02e6034c229846300be01ba01cc03b000600e40004037845a12ec01e803b0006000402c899b033a01c402684bd0d8e2f340308039003a052401b83bb092500f60cf807a807301c41084037833e04341aa822d0af500ce0018bdf020e074c147809907a600cc09084ca806b01c407181d1026900ce1e981748063065429b402b872e0efa007c071007a003a014c0192409007e3aa8308803719f433c802a80230044603801b183e06a45dd803b1b3a00c200dc4bb0022301c01d801f045a4fec02640118076004460f822900710046008804d0352089c5dd4011807600440cc8c38802300ec00893cb1775004601d8011182e4f7c61f84851cea289c4e3879f074a0222008c03b070e10840088c3f27961dbc5dd40118076231c1cf8367011209dc5dd400f808604d2002c00f01960012007c0050b7622f400182790b4a003c00d8571006a3b3c00c84b322821f4400887f110aa0f0c01486cf127608cc3f08089009a193c113819717762ec45de839b00c900a62dd8003003204442d28029044e01343398c4b109e00cc01b85fb0192043a01bcc3702062fd2019d03510464132014cbbb17622ef41cd8bc500ea2efc36186ef0aa61ecc257401b801e000c00285bb005e08cc14281c3022209e4014801b05e6)) (q (ReplayFast.packedGroup 5 0x3c21e805300b2090a000c013000e006401580ab002200044ac80490036219c31640078006001400880148007000401f800300e200b4003800b06ca049c031400b8002000c005803b0096011c4bd400b8022002c006401b802200d200bc0050085004e016800500490036346800c8017000c0284001800200b413c801300120134004802d000e008401f800a802b005c030400184f2005c000801a801701c400f91eb05060cf40974001802a00b4004804d00260124014805f004612cc01e801904f200440128055007e476400083c3008a02249528187051a100c625800b03b900560168009002600a401e801904f2011c04785b52549004e00a85430025006e0088060802b09e400a8017801e010200ac03f04f200b440f807100320044017401384f20172008c00500ba00fc00b801b005a004c00a80108037006c018804e802f070c02d4011802200c4016801c802b00c400a87ff09bd004e0188037002600fc1264011806e00440138066802300b401c81fd0002006c00b8291006200fc008827c8073006c00b81fd01120a4401880570002444c117827c806b1a3401680050069007601c8065003a0d2c7f94039a246444c6f88fee803b01fc0324017806200dc0388003007e068a00ac027003a00e400d803709d613b43958729002a005c2a54013804e006c01b82210025019e2a2897a80cb44645188fe8802713ac276872b0e52005c2ee8039003a0054009855d159901460128035806e00d4025805080c716d4277401188120042030c25b0181017e3a9896680bb00b40124001835a0002022c0450001016e0a2800080b30f5c00040578856000202ac2350001014e1da800080a3066c000404f8ea20002026c7090001012e0c1800080933b3c00040479d860002021d3f3000101062f28000807f4ef4000403d8ae2000201dc6f1000100e63808000806f1a0c00040358d020002019c6cf000100c63438000805b22f4000402b91820002013c5bb00010096388800080431c3c000401d8e060002007c6d500010036950800080131bcc000400781960006010803b000601c40038009117e02b4006800124ce207414f830f037606f4842879708950006006800700420024000802700aa1f9c16391410fa60b240288481005612f2006c03b17e60026000800700b1000601d80030002067401d93c50042003c00384e50062016c29b800300021b6c1048055111601c40cf8499089204b41c380090d92136402780390552040c9e3864b09e2057c3999073206615640064009801e008401d93c50a6e0e1c0cf812d000e139401884ab00b6000c00086db00aa222c4c892b91442) (ReplayFast.packedGroup 0 0x12000c003802b00024f8400b8005004200cc3c080110d52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44265 : (runProg 6 (evenMask 217) (s44265,get4 s44265 0) p44265).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 57] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h20 h60 h64 h79 h80 h98 h103 h120 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s44265 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z2877 120),Z6908,(R u1 Z3 1)⟩,⟨(R Z613 u80 80),Z3795,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1395,(R Z4826 u8 8),Z1395,Z1395⟩,⟨Z2175,(R Z5543 u103 103),Z2175,Z2175⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R (R u60 Z3074 60) u64 64),Z7350,(R (R Z166 u8 8) u20 20)⟩,⟨Z971,Z4087,Z971,Z971⟩,⟨(R u29 Z1505 29),(R Z4958 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2279,Z5797,Z2279,Z2279⟩⟩,⟨⟨Z316,Z3385,(R Z7722 u64 64),Z316⟩,⟨Z1139,Z4349,Z1139,Z1139⟩,⟨Z1789,Z5095,Z1789,Z1789⟩,⟨Z2466,Z6178,Z2466,Z2466⟩⟩,⟨⟨Z505,Z3596,Z505,Z505⟩,⟨(R u120 Z1247 120),Z4651,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u98 Z1963 98),(R Z5342 u20 20),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2614 113),Z6578,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2893,Z7029,(R u65 Z28 65)⟩,⟨Z722,Z3873,Z722,Z722⟩,⟨(R u60 Z1417 60),(R (R Z4851 u8 8) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2211,Z5606,Z2211,Z2211⟩⟩,⟨⟨Z188,(R Z3207 u125 125),Z7514,Z188⟩,⟨Z1023,Z4142,Z1023,Z1023⟩,⟨Z1552,Z4986,Z1552,Z1552⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5966,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩⟩,⟨⟨Z389,Z3467,Z7800,Z389⟩,⟨Z1160,(R Z4438 u103 103),Z1160,Z1160⟩,⟨Z1836,Z5122,Z1836,Z1836⟩,⟨(R u49 Z2497 49),Z6274,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u15 Z529 15),Z3656,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1321,(R Z4742 u8 8),Z1321,Z1321⟩,⟨Z2001,(R (R Z5382 u20 20) u103 103),Z2001,Z2001⟩,⟨(R u113 Z2714 113),Z6630,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2982,Z7142,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z3994 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1453,(R (R Z4876 u8 8) u103 103),Z1453,Z1453⟩,⟨Z2235,(R Z5682 u103 103),Z2235,Z2235⟩⟩,⟨⟨Z255,(R u127 Z3300 127),(R Z7577 u64 64),Z255⟩,⟨Z1039,Z4171,Z1039,Z1039⟩,⟨(R Z1628 u64 64),Z5019,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u45 Z2333 45),Z6046,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z440 65),Z3531,Z7846,(R u65 Z440 65)⟩,⟨Z1192,Z4515,Z1192,Z1192⟩,⟨(R u98 Z1857 98),Z5150,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u49 Z2524 49),Z6402,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z564 u79 79),Z3706,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1345,(R Z4762 u8 8),Z1345,Z1345⟩,⟨(R u120 Z2073 120),Z5449,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2771 120),(R Z6698 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3041,Z7235,(R u65 Z115 65)⟩,⟨Z926,(R Z4031 u8 8),Z926,Z926⟩,⟨(R u93 Z1484 93),Z4912,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2251,(R Z5726 u103 103),Z2251,Z2251⟩⟩,⟨⟨Z286,Z3339,(R Z7677 u64 64),Z286⟩,⟨Z1102,(R Z4306 u20 20),Z1102,Z1102⟩,⟨(R u98 Z1752 98),(R Z5075 u20 20),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u109 Z2365 109),Z6118,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z485,Z3566,Z485,Z485⟩,⟨Z1230,Z4563,Z1230,Z1230⟩,⟨Z1927,Z5181,Z1927,Z1927⟩,⟨(R u49 Z2576 49),Z6478,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z580,Z3738,Z580,Z580⟩,⟨Z1363,(R Z4802 u8 8),Z1363,Z1363⟩,⟨Z2139,Z5489,Z2139,Z2139⟩,⟨(R u120 Z2817 120),(R Z6838 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z2881 120),Z6954,(R u1 Z7 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z3818,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1402,(R (R Z4830 u8 8) u103 103),Z1402,Z1402⟩,⟨(R u98 Z2179 98),Z5567,(R u98 Z2179 98),(R u98 Z2179 98)⟩⟩,⟨⟨Z174,(R (R u60 Z3078 60) u64 64),(R Z7376 u64 64),Z174⟩,⟨Z983,Z4098,Z983,Z983⟩,⟨(R u29 Z1509 29),Z4964,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2289 u124 124),(R Z5818 u103 103),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z332,Z3418,Z7730,Z332⟩,⟨Z1143,Z4363,Z1143,Z1143⟩,⟨(R (R Z1813 u97 97) u103 103),Z5102,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2482,Z6202,Z2482,Z2482⟩⟩,⟨⟨Z509,Z3616,Z509,Z509⟩,⟨(R u29 Z1260 29),Z4675,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u98 Z1969 98),(R Z5353 u20 20),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2628,Z6594,Z2628,Z2628⟩⟩⟩,⟨⟨⟨Z35,(R u113 Z2928 113),Z7057,Z35⟩,⟨(R u16 (R u15 Z780 15) 16),Z3877,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u60 Z1426 60),(R Z4857 u8 8),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2215,(R Z5627 u103 103),Z2215,Z2215⟩⟩,⟨⟨Z192,(R u127 Z3243 127),Z7531,Z192⟩,⟨Z1027,Z4147,Z1027,Z1027⟩,⟨(R u29 Z1564 29),Z4997,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2317 109),Z5994,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z398,Z3493,(R Z7811 u64 64),Z398⟩,⟨Z1172,Z4450,Z1172,Z1172⟩,⟨(R u98 Z1845 98),Z5131,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2507 113),Z6354,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z541,Z3675,Z541,Z541⟩,⟨Z1327,(R Z4746 u8 8),Z1327,Z1327⟩,⟨Z2032,(R Z5398 u20 20),Z2032,Z2032⟩,⟨Z2734,Z6654,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z2992,(R Z7157 u64 64),(R u98 (R u65 Z71 65) 98)⟩,⟨Z900,(R Z4006 u8 8),Z900,Z900⟩,⟨(R Z1462 u124 124),(R Z4884 u8 8),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2239,Z5708,Z2239,Z2239⟩⟩,⟨⟨Z267,(R u120 Z3310 120),(R Z7631 u64 64),Z267⟩,⟨(R u29 Z1044 29),(R Z4258 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1650,Z5024,Z1650,Z1650⟩,⟨(R u45 Z2337 45),Z6066,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z459,Z3538,Z459,Z459⟩,⟨Z1196,Z4526,Z1196,Z1196⟩,⟨Z1862,Z5158,Z1862,Z1862⟩,⟨(R u49 Z2531 49),Z6426,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z568,Z3712,Z568,Z568⟩,⟨Z1349,(R (R Z4785 u8 8) u20 20),Z1349,Z1349⟩,⟨Z2083,Z5457,Z2083,Z2083⟩,⟨(R u120 Z2775 120),Z6757,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3049 u124 124),Z7269,(R u65 Z125 65)⟩,⟨Z932,Z4051,Z932,Z932⟩,⟨(R u93 Z1489 93),Z4916,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2255,Z5733,Z2255,Z2255⟩⟩,⟨⟨Z290,Z3353,(R Z7686 u64 64),Z290⟩,⟨Z1112,Z4318,Z1112,Z1112⟩,⟨(R u98 Z1756 98),(R (R Z5080 u20 20) u103 103),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6127,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩⟩,⟨⟨Z491,Z3572,Z491,Z491⟩,⟨Z1235,Z4583,Z1235,Z1235⟩,⟨(R Z1946 u34 34),(R Z5316 u20 20),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u49 Z2586 49),(R Z6490 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z585,Z3758,Z585,Z585⟩,⟨Z1374,(R Z4806 u8 8),Z1374,Z1374⟩,⟨(R Z2158 u34 34),Z5510,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u127 Z2828 127),(R Z6855 u64 64),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u120 Z2885 120),Z6966,(R u1 Z18 1)⟩,⟨(R u16 Z682 16),Z3854,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1408,(R Z4836 u8 8),Z1408,Z1408⟩,⟨Z2189,Z5588,Z2189,Z2189⟩⟩,⟨⟨Z178,(R Z3180 u64 64),Z7390,Z178⟩,⟨Z988,Z4114,Z988,Z988⟩,⟨(R u93 Z1529 93),Z4974,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2294 u124 124),Z5845,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3455,Z7773,(R (R Z350 u79 79) u103 103)⟩,⟨Z1147,Z4385,Z1147,Z1147⟩,⟨Z1818,Z5109,Z1818,Z1818⟩,⟨(R Z2486 u80 80),Z6222,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u15 Z513 15),Z3620,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u93 Z1286 93),(R Z4733 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1983,(R Z5364 u20 20),Z1983,Z1983⟩,⟨(R u120 Z2666 120),Z6606,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2946,(R Z7106 u64 64),(R u1 Z40 1)⟩,⟨(R u16 (R u15 Z787 15) 16),Z3935,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨Z1440,(R Z4862 u8 8),Z1440,Z1440⟩,⟨Z2220,Z5653,Z2220,Z2220⟩⟩,⟨⟨(R Z218 u13 13),(R u127 (R Z3260 u125 125) 127),Z7542,(R Z218 u13 13)⟩,⟨Z1031,Z4155,Z1031,Z1031⟩,⟨(R u93 Z1581 93),Z5005,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2322 109),Z6010,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z403 u80 80),Z3500,Z7824,(R Z403 u80 80)⟩,⟨Z1179,Z4470,Z1179,Z1179⟩,⟨Z1849,Z5139,Z1849,Z1849⟩,⟨(R u113 Z2512 113),Z6371,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z548,Z3682,Z548,Z548⟩,⟨Z1333,(R Z4754 u8 8),Z1333,Z1333⟩,⟨(R (R Z2053 u8 8) u56 56),Z5418,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2753,(R Z6670 u64 64),Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z2996 u124 124),(R Z7166 u64 64),(R u1 Z91 1)⟩,⟨(R Z906 u20 20),(R Z4015 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1469 29),(R Z4896 u8 8),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2243,Z5712,Z2243,Z2243⟩⟩,⟨⟨(R Z273 u8 8),Z3320,(R Z7642 u64 64),(R Z273 u8 8)⟩,⟨(R u93 Z1077 93),(R Z4270 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1656 u80 80),Z5036,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u109 Z2357 109),Z6082,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z471,Z3545,Z471,Z471⟩,⟨Z1200,Z4533,Z1200,Z1200⟩,⟨Z1871,(R Z5165 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2552 113),Z6442,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z572 16),Z3718,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1353,(R (R (R Z4791 u8 8) u20 20) u103 103),Z1353,Z1353⟩,⟨Z2107,Z5464,Z2107,Z2107⟩,⟨Z2787,Z6798,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u60 Z3060 60),Z7312,(R u65 Z129 65)⟩,⟨(R Z957 u20 20),Z4066,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u93 Z1494 93),(R Z4942 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u60 Z2261 60),Z5745,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z295,Z3363,Z7705,Z295⟩,⟨Z1119,Z4326,Z1119,Z1119⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z5086 u20 20),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u109 Z2409 109),Z6146,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z497,Z3579,Z497,Z497⟩,⟨Z1239,Z4599,Z1239,Z1239⟩,⟨(R Z1950 u34 34),(R Z5321 u20 20),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u49 Z2590 49),Z6510,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z599,Z3762,Z599,Z599⟩,⟨Z1382,(R Z4815 u8 8),Z1382,Z1382⟩,⟨(R Z2162 u34 34),Z5526,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u120 Z2869 120),Z6863,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2889 120),Z6987,(R u65 Z22 65)⟩,⟨(R Z718 u80 80),Z3861,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1412,(R Z4844 u8 8),Z1412,Z1412⟩,⟨Z2204,(R Z5600 u103 103),Z2204,Z2204⟩⟩,⟨⟨Z184,Z3195,(R Z7397 u64 64),Z184⟩,⟨Z1019,Z4134,Z1019,Z1019⟩,⟨(R u93 Z1533 93),Z4982,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2302 45),Z5939,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z382,Z3462,(R Z7786 u64 64),Z382⟩,⟨Z1154,Z4403,Z1154,Z1154⟩,⟨Z1826,Z5117,Z1826,Z1826⟩,⟨(R u49 Z2492 49),Z6258,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z522,Z3647,Z522,Z522⟩,⟨(R u93 Z1299 93),(R Z4738 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1995,(R Z5371 u20 20),Z1995,Z1995⟩,⟨(R Z2678 u124 124),Z6619,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u60 Z2962 60),Z7120,(R u65 Z63 65)⟩,⟨(R u16 Z796 16),(R Z3979 u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1445,(R Z4869 u8 8),Z1445,Z1445⟩,⟨Z2225,Z5658,Z2225,Z2225⟩⟩,⟨⟨(R u65 Z232 65),(R u127 Z3293 127),Z7559,(R u65 Z232 65)⟩,⟨Z1035,Z4163,Z1035,Z1035⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5012,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2329,(R Z6026 u64 64),Z2329,Z2329⟩⟩,⟨⟨(R u1 Z408 1),Z3506,Z7835,(R u1 Z408 1)⟩,⟨Z1184,Z4494,Z1184,Z1184⟩,⟨Z1853,Z5143,Z1853,Z1853⟩,⟨(R u113 Z2519 113),Z6386,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z560 u79 79),Z3688,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1341,(R Z4758 u8 8),Z1341,Z1341⟩,⟨Z2069,Z5434,Z2069,Z2069⟩,⟨(R u120 Z2762 120),Z6683,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u60 Z3008 60),Z7207,(R u1 Z101 1)⟩,⟨Z922,(R Z4023 u8 8),Z922,Z922⟩,⟨(R u29 Z1477 29),Z4908,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2247,Z5719,Z2247,Z2247⟩⟩,⟨⟨Z281,Z3328,Z7665,Z281⟩,⟨Z1091,(R Z4286 u20 20),Z1091,Z1091⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5045,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2361 109),(R Z6098 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z479,Z3551,Z479,Z479⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z4547,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z1906 109),Z5172,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6462,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3724,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1357,(R (R Z4797 u8 8) u20 20),Z1357,Z1357⟩,⟨(R u109 Z2121 109),Z5468,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2810 u56 56),(R Z6828 u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R u60 Z3067 60),(R Z7342 u64 64),(R (R Z162 u8 8) u20 20)⟩,⟨Z967,Z4075,Z967,Z967⟩,⟨(R u29 Z1501 29),(R Z4950 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2272,Z5769,Z2272,Z2272⟩⟩,⟨⟨Z299,Z3378,Z7715,Z299⟩,⟨Z1131,(R Z4338 u103 103),Z1131,Z1131⟩,⟨Z1771,Z5091,Z1771,Z1771⟩,⟨(R u16 Z2442 16),Z6162,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨Z501,Z3591,Z501,Z501⟩,⟨(R u120 Z1243 120),(R Z4625 u103 103),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u98 Z1957 98),(R (R Z5332 u20 20) u103 103),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2604 113),(R Z6531 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z606,Z3773,Z606,Z606⟩,⟨Z1388,(R Z4819 u8 8),Z1388,Z1388⟩,⟨(R u98 Z2170 98),(R Z5534 u103 103),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u120 Z2873 120),Z6892,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u120 Z2878 120),Z6914,(R u1 Z4 1)⟩,⟨(R Z614 u80 80),Z3799,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1396,(R Z4827 u8 8),Z1396,Z1396⟩,⟨(R u98 Z2176 98),Z5546,(R u98 Z2176 98),(R u98 Z2176 98)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R (R u60 Z3075 60) u64 64),Z7351,(R (R Z167 u8 8) u20 20)⟩,⟨Z972,(R Z4091 u103 103),Z972,Z972⟩,⟨(R u29 Z1506 29),Z4959,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2281,Z5800,Z2281,Z2281⟩⟩,⟨⟨(R u15 Z320 15),Z3388,Z7724,(R u15 Z320 15)⟩,⟨Z1140,Z4350,Z1140,Z1140⟩,⟨Z1791,Z5096,Z1791,Z1791⟩,⟨Z2472,Z6182,Z2472,Z2472⟩⟩,⟨⟨Z506,Z3613,Z506,Z506⟩,⟨Z1248,Z4655,Z1248,Z1248⟩,⟨Z1966,(R Z5345 u20 20),Z1966,Z1966⟩,⟨(R u113 Z2615 113),Z6582,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u49 Z2895 49),(R Z7030 u64 64),(R u65 Z29 65)⟩,⟨(R u16 (R u15 Z729 15) 16),Z3874,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1419,(R Z4852 u8 8),Z1419,Z1419⟩,⟨Z2212,Z5610,Z2212,Z2212⟩⟩,⟨⟨Z189,(R Z3208 u125 125),Z7517,Z189⟩,⟨Z1024,Z4143,Z1024,Z1024⟩,⟨(R u29 Z1554 29),Z4989,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2313 109),Z5974,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z391,Z3488,(R Z7807 u64 64),Z391⟩,⟨Z1165,(R Z4439 u103 103),Z1165,Z1165⟩,⟨Z1837,Z5125,Z1837,Z1837⟩,⟨(R u49 Z2498 49),Z6278,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u15 Z530 15),Z3671,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1322,(R (R Z4743 u8 8) u103 103),Z1322,Z1322⟩,⟨Z2003,(R Z5385 u20 20),Z2003,Z2003⟩,⟨(R u113 Z2719 113),Z6634,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z2989,(R Z7144 u64 64),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z3997 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1456,(R (R Z4877 u8 8) u103 103),Z1456,Z1456⟩,⟨Z2236,Z5688,Z2236,Z2236⟩⟩,⟨⟨Z256,(R u120 Z3304 120),Z7585,Z256⟩,⟨Z1040,Z4182,Z1040,Z1040⟩,⟨Z1639,(R Z5021 u103 103),Z1639,Z1639⟩,⟨(R u45 Z2334 45),Z6050,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z441 65),Z3533,(R Z7847 u64 64),(R u65 Z441 65)⟩,⟨Z1193,Z4519,Z1193,Z1193⟩,⟨(R u98 Z1858 98),Z5151,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u49 Z2526 49),Z6414,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z565,Z3707,Z565,Z565⟩,⟨Z1346,(R Z4763 u8 8),Z1346,Z1346⟩,⟨Z2074,Z5454,Z2074,Z2074⟩,⟨(R u120 Z2772 120),(R Z6730 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3042 127),(R Z7237 u64 64),(R u65 Z116 65)⟩,⟨Z927,(R Z4042 u8 8),Z927,Z927⟩,⟨(R u93 Z1485 93),(R Z4913 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2252 60),(R Z5727 u103 103),(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z287,Z3341,Z7679,Z287⟩,⟨Z1107,Z4313,Z1107,Z1107⟩,⟨(R u98 Z1753 98),(R Z5076 u20 20),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2382,Z6122,Z2382,Z2382⟩⟩,⟨⟨Z486,Z3568,Z486,Z486⟩,⟨(R u120 Z1231 120),Z4567,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1928,Z5185,Z1928,Z1928⟩,⟨(R u49 Z2577 49),Z6482,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 Z582 16),Z3739,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1368,(R Z4803 u8 8),Z1368,Z1368⟩,⟨Z2140,Z5494,Z2140,Z2140⟩,⟨(R u127 (R u120 Z2818 120) 127),Z6848,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u120 Z2882 120),Z6956,(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z3823,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1404,(R Z4831 u8 8),Z1404,Z1404⟩,⟨(R u98 Z2180 98),Z5572,(R u98 Z2180 98),(R u98 Z2180 98)⟩⟩,⟨⟨Z175,(R u45 (R u29 Z3115 29) 45),Z7380,Z175⟩,⟨Z984,Z4099,Z984,Z984⟩,⟨(R u29 Z1510 29),Z4968,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2291 u124 124),(R Z5823 u103 103),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R Z347 u79 79),Z3422,(R Z7731 u64 64),(R Z347 u79 79)⟩,⟨Z1144,Z4378,Z1144,Z1144⟩,⟨(R (R Z1814 u97 97) u103 103),Z5103,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R Z2483 u80 80),Z6210,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z510,Z3617,Z510,Z510⟩,⟨(R u29 Z1261 29),Z4687,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1974,(R (R Z5355 u20 20) u103 103),Z1974,Z1974⟩,⟨(R u60 Z2642 60),(R Z6598 u64 64),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u113 Z2933 113),Z7065,(R u1 Z36 1)⟩,⟨(R u16 (R u15 Z781 15) 16),Z3878,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u60 Z1429 60),(R Z4859 u8 8),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2217,Z5633,Z2217,Z2217⟩⟩,⟨⟨Z193,(R u127 Z3245 127),Z7539,Z193⟩,⟨Z1028,Z4150,Z1028,Z1028⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5002,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2318 109),Z5998,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z400 u80 80),Z3495,(R Z7816 u64 64),(R Z400 u80 80)⟩,⟨Z1174,Z4451,Z1174,Z1174⟩,⟨(R u98 Z1846 98),Z5133,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2508 113),Z6358,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z542,Z3677,Z542,Z542⟩,⟨Z1329,(R Z4749 u8 8),Z1329,Z1329⟩,⟨Z2035,(R Z5401 u20 20),Z2035,Z2035⟩,⟨Z2742,Z6658,Z2742,Z2742⟩⟩⟩,⟨⟨⟨Z88,(R Z2993 u124 124),Z7160,Z88⟩,⟨Z901,(R Z4007 u8 8),Z901,Z901⟩,⟨(R Z1463 u124 124),(R Z4887 u8 8),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2240,(R Z5709 u103 103),Z2240,Z2240⟩⟩,⟨⟨(R Z268 u8 8),Z3317,Z7636,(R Z268 u8 8)⟩,⟨(R u29 Z1056 29),(R Z4262 u20 20),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1653 u80 80),Z5027,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u45 Z2338 45),Z6070,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z460,Z3540,Z460,Z460⟩,⟨Z1197,Z4527,Z1197,Z1197⟩,⟨Z1863,Z5159,Z1863,Z1863⟩,⟨(R u113 Z2549 113),Z6430,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z569,Z3713,Z569,Z569⟩,⟨Z1350,(R (R Z4788 u8 8) u20 20),Z1350,Z1350⟩,⟨(R u45 Z2084 45),Z5458,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2776 120),Z6768,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u60 Z3054 60),Z7275,(R u65 Z126 65)⟩,⟨Z933,(R Z4058 u20 20),Z933,Z933⟩,⟨(R u93 Z1490 93),Z4919,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2256 60),Z5736,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z291,Z3355,Z7702,Z291⟩,⟨Z1114,Z4319,Z1114,Z1114⟩,⟨(R u98 (R Z1759 u97 97) 98),(R Z5081 u20 20),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u45 Z2393 45),Z6134,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z492,Z3574,Z492,Z492⟩,⟨(R u120 Z1236 120),(R Z4590 u103 103),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R Z1947 u34 34),(R Z5317 u20 20),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u49 Z2587 49),(R Z6491 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z593,Z3759,Z593,Z593⟩,⟨Z1376,(R Z4807 u8 8),Z1376,Z1376⟩,⟨Z2159,Z5512,Z2159,Z2159⟩,⟨(R u127 Z2831 127),Z6856,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z2886 120),(R Z6970 u64 64),(R u65 Z19 65)⟩,⟨(R u16 Z684 16),Z3858,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1409,(R Z4838 u8 8),Z1409,Z1409⟩,⟨Z2197,Z5593,Z2197,Z2197⟩⟩,⟨⟨Z179,(R Z3181 u64 64),Z7392,Z179⟩,⟨Z1016,Z4115,Z1016,Z1016⟩,⟨(R u93 Z1530 93),Z4979,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2297 45),Z5855,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3456,(R Z7775 u64 64),(R (R Z351 u79 79) u103 103)⟩,⟨Z1148,Z4387,Z1148,Z1148⟩,⟨Z1823,Z5110,Z1823,Z1823⟩,⟨(R Z2487 u80 80),Z6238,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u15 Z517 15),Z3642,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u93 Z1287 93),(R (R Z4735 u8 8) u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1984,(R Z5366 u20 20),Z1984,Z1984⟩,⟨(R u120 Z2667 120),Z6610,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u60 Z2949 60),Z7107,(R u1 Z41 1)⟩,⟨(R u16 Z789 16),(R Z3974 u8 8),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1441,(R Z4863 u8 8),Z1441,Z1441⟩,⟨Z2222,Z5654,Z2222,Z2222⟩⟩,⟨⟨(R u65 Z221 65),(R u127 (R Z3261 u125 125) 127),Z7543,(R u65 Z221 65)⟩,⟨Z1032,(R Z4158 u103 103),Z1032,Z1032⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5006,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2324 109),Z6014,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z404 u80 80),Z3501,Z7825,(R Z404 u80 80)⟩,⟨Z1180,Z4471,Z1180,Z1180⟩,⟨Z1850,(R Z5140 u103 103),Z1850,Z1850⟩,⟨(R u113 Z2514 113),Z6374,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z554,Z3683,Z554,Z554⟩,⟨Z1335,(R Z4755 u8 8),Z1335,Z1335⟩,⟨(R (R Z2055 u8 8) u56 56),Z5420,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2754,Z6674,Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z2998 u124 124),(R Z7169 u64 64),(R u1 Z92 1)⟩,⟨(R Z907 u20 20),(R (R Z4018 u8 8) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1472 29),(R Z4905 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2244,Z5715,Z2244,Z2244⟩⟩,⟨⟨Z275,Z3325,Z7657,Z275⟩,⟨(R u93 Z1082 93),(R Z4274 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1657 u80 80),Z5037,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u109 Z2358 109),Z6086,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z472,Z3546,Z472,Z472⟩,⟨Z1201,Z4534,Z1201,Z1201⟩,⟨(R u45 Z1873 45),(R Z5166 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2553 113),(R Z6446 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z573,Z3719,Z573,Z573⟩,⟨Z1354,(R (R Z4792 u8 8) u20 20),Z1354,Z1354⟩,⟨(R u109 Z2110 109),(R Z5465 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2803,(R Z6805 u64 64),Z2803,Z2803⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u60 Z3061 60),Z7332,(R u65 Z130 65)⟩,⟨(R Z959 u20 20),Z4070,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1496 93),(R Z4945 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u60 Z2262 60),Z5756,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z296,Z3372,Z7709,Z296⟩,⟨Z1120,Z4327,Z1120,Z1120⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5088,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6150,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z498,Z3581,Z498,Z498⟩,⟨(R u120 Z1240 120),Z4602,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u98 Z1951 98),(R Z5322 u20 20),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u49 Z2591 49),Z6514,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z600,Z3763,Z600,Z600⟩,⟨Z1383,(R Z4816 u8 8),Z1383,Z1383⟩,⟨(R u98 Z2164 98),Z5527,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u120 Z2870 120),(R Z6873 u64 64),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u120 Z2890 120),(R Z7008 u64 64),(R u65 Z24 65)⟩,⟨(R Z719 u80 80),Z3864,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1413,(R Z4847 u8 8),Z1413,Z1413⟩,⟨Z2205,Z5601,Z2205,Z2205⟩⟩,⟨⟨Z185,Z3197,Z7493,Z185⟩,⟨Z1020,Z4135,Z1020,Z1020⟩,⟨(R u93 Z1534 93),(R Z4983 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2303 45),Z5954,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z383,Z3463,Z7789,Z383⟩,⟨Z1155,Z4426,Z1155,Z1155⟩,⟨Z1827,Z5118,Z1827,Z1827⟩,⟨(R u49 Z2493 49),Z6262,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u15 Z524 15),Z3649,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1304,(R Z4739 u8 8),Z1304,Z1304⟩,⟨Z1996,(R (R Z5374 u20 20) u103 103),Z1996,Z1996⟩,⟨(R u49 Z2682 49),Z6622,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2965,Z7121,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z3986 u8 8) u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1447,(R Z4870 u8 8),Z1447,Z1447⟩,⟨Z2229,Z5661,Z2229,Z2229⟩⟩,⟨⟨(R u65 Z233 65),(R u127 Z3294 127),(R Z7565 u64 64),(R u65 Z233 65)⟩,⟨Z1036,Z4166,Z1036,Z1036⟩,⟨Z1606,Z5014,Z1606,Z1606⟩,⟨(R u45 Z2330 45),Z6030,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z414 1),Z3527,Z7840,(R u1 Z414 1)⟩,⟨Z1186,Z4495,Z1186,Z1186⟩,⟨Z1854,Z5146,Z1854,Z1854⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6390,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R Z561 u79 79),Z3689,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1342,(R Z4759 u8 8),Z1342,Z1342⟩,⟨(R u120 Z2070 120),(R Z5435 u103 103),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2763 120),(R Z6686 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u60 Z3009 60),Z7212,(R u1 Z102 1)⟩,⟨Z923,(R Z4027 u8 8),Z923,Z923⟩,⟨(R u29 Z1479 29),Z4909,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u60 Z2248 60),Z5720,(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z282,Z3333,(R Z7666 u64 64),Z282⟩,⟨Z1095,(R Z4290 u20 20),Z1095,Z1095⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5049,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2362 109),Z6102,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z480,Z3555,Z480,Z480⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z4555,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z1917 109),Z5173,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2557 113),Z6466,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3733,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1358,(R Z4799 u8 8),Z1358,Z1358⟩,⟨(R u109 Z2122 109),Z5474,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2811 u56 56) u63 63),Z6832,(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(R u60 Z3068 60),Z7344,(R Z163 u8 8)⟩,⟨Z968,Z4078,Z968,Z968⟩,⟨(R u29 Z1502 29),Z4955,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2273,Z5774,Z2273,Z2273⟩⟩,⟨⟨Z300,Z3380,Z7716,Z300⟩,⟨Z1133,(R Z4339 u103 103),Z1133,Z1133⟩,⟨Z1772,Z5092,Z1772,Z1772⟩,⟨(R u16 Z2448 16),(R Z6166 u64 64),(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩,⟨⟨Z502,Z3593,Z502,Z502⟩,⟨Z1244,(R Z4627 u103 103),Z1244,Z1244⟩,⟨Z1960,(R Z5334 u20 20),Z1960,Z1960⟩,⟨(R u113 Z2605 113),Z6570,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z607,Z3774,Z607,Z607⟩,⟨Z1390,(R Z4820 u8 8),Z1390,Z1390⟩,⟨(R u98 Z2171 98),Z5535,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u120 Z2874 120),Z6896,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2879 120),Z6948,(R u1 Z5 1)⟩,⟨(R Z616 u80 80),Z3800,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1400,(R Z4828 u8 8),Z1400,Z1400⟩,⟨(R u98 Z2177 98),Z5554,(R u98 Z2177 98),(R u98 Z2177 98)⟩⟩,⟨⟨Z172,(R u60 Z3076 60),(R Z7352 u64 64),Z172⟩,⟨Z979,Z4094,Z979,Z979⟩,⟨(R u29 Z1507 29),Z4960,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2283,Z5802,Z2283,Z2283⟩⟩,⟨⟨(R Z323 u8 8),Z3413,Z7725,(R Z323 u8 8)⟩,⟨Z1141,Z4351,Z1141,Z1141⟩,⟨Z1800,Z5097,Z1800,Z1800⟩,⟨Z2473,Z6186,Z2473,Z2473⟩⟩,⟨⟨Z507,Z3614,Z507,Z507⟩,⟨Z1254,Z4666,Z1254,Z1254⟩,⟨(R u98 Z1967 98),(R Z5347 u20 20),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u113 Z2616 113),Z6586,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u113 Z2921 113),(R Z7035 u64 64),(R u65 Z31 65)⟩,⟨(R u15 (R Z750 u13 13) 15),Z3875,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u60 Z1420 60),(R Z4853 u8 8),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2213,Z5612,Z2213,Z2213⟩⟩,⟨⟨Z190,(R Z3209 u125 125),Z7519,Z190⟩,⟨Z1025,Z4145,Z1025,Z1025⟩,⟨(R u29 Z1555 29),Z4991,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2314 109),Z5978,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z392,Z3489,Z7809,Z392⟩,⟨Z1167,Z4442,Z1167,Z1167⟩,⟨Z1838,Z5127,Z1838,Z1838⟩,⟨(R u49 Z2505 49),(R Z6291 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3672,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1323,(R Z4744 u8 8),Z1323,Z1323⟩,⟨Z2030,(R (R Z5391 u20 20) u103 103),Z2030,Z2030⟩,⟨(R u113 Z2720 113),Z6638,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2990,Z7147,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z3998 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1460,(R (R Z4878 u8 8) u103 103),Z1460,Z1460⟩,⟨Z2237,Z5693,Z2237,Z2237⟩⟩,⟨⟨Z257,(R u120 Z3305 120),Z7625,Z257⟩,⟨Z1041,Z4183,Z1041,Z1041⟩,⟨Z1643,Z5022,Z1643,Z1643⟩,⟨(R u45 Z2335 45),Z6054,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z446 65),Z3534,(R Z7848 u64 64),(R u65 Z446 65)⟩,⟨Z1194,(R Z4522 u103 103),Z1194,Z1194⟩,⟨(R u98 Z1859 98),Z5152,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u49 Z2527 49),Z6418,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u16 Z566 16),Z3708,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1347,(R Z4766 u8 8),Z1347,Z1347⟩,⟨(R u120 Z2075 120),Z5455,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2773 120),Z6745,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3043 127),Z7241,(R u65 Z117 65)⟩,⟨Z929,(R Z4043 u8 8),Z929,Z929⟩,⟨(R u93 Z1486 93),Z4914,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2253,(R Z5730 u103 103),Z2253,Z2253⟩⟩,⟨⟨Z288,Z3351,Z7680,Z288⟩,⟨Z1108,Z4314,Z1108,Z1108⟩,⟨(R u98 Z1754 98),(R Z5077 u20 20),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u45 Z2383 45),Z6123,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z488,Z3569,Z488,Z488⟩,⟨Z1233,Z4570,Z1233,Z1233⟩,⟨Z1940,(R Z5313 u20 20),Z1940,Z1940⟩,⟨(R u49 Z2578 49),Z6483,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z583 16),Z3741,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1369,(R Z4804 u8 8),Z1369,Z1369⟩,⟨Z2152,Z5497,Z2152,Z2152⟩,⟨(R u120 Z2820 120),Z6849,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u120 Z2883 120),(R Z6958 u64 64),(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z3825,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1406,(R Z4832 u8 8),Z1406,Z1406⟩,⟨(R u98 Z2182 98),Z5579,(R u98 Z2182 98),(R u98 Z2182 98)⟩⟩,⟨⟨Z176,Z3158,Z7381,Z176⟩,⟨Z985,Z4102,Z985,Z985⟩,⟨(R u93 Z1527 93),(R Z4971 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2292 u124 124),(R Z5830 u103 103),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3427,Z7769,(R (R Z348 u79 79) u103 103)⟩,⟨Z1145,Z4379,Z1145,Z1145⟩,⟨(R Z1815 u97 97),Z5104,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2484 u80 80),Z6214,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z511,Z3618,Z511,Z511⟩,⟨Z1278,Z4702,Z1278,Z1278⟩,⟨Z1978,(R Z5358 u20 20),Z1978,Z1978⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6599 u64 64),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u113 Z2934 113),Z7087,(R u1 Z37 1)⟩,⟨(R u16 (R u15 Z783 15) 16),Z3879,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u60 Z1432 60),(R (R Z4860 u8 8) u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2218,Z5638,Z2218,Z2218⟩⟩,⟨⟨Z194,(R u127 (R Z3258 u125 125) 127),Z7540,Z194⟩,⟨Z1029,Z4151,Z1029,Z1029⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5003,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2319 109),Z6002,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z401 u80 80),Z3496,Z7820,(R Z401 u80 80)⟩,⟨Z1175,Z4462,Z1175,Z1175⟩,⟨(R u98 Z1847 98),Z5136,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2510 113),Z6366,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z546,Z3679,Z546,Z546⟩,⟨Z1330,(R (R Z4752 u8 8) u20 20),Z1330,Z1330⟩,⟨Z2041,(R Z5403 u20 20),Z2041,Z2041⟩,⟨Z2743,Z6662,Z2743,Z2743⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z2994 u124 124),Z7164,(R u1 Z89 1)⟩,⟨(R Z904 u20 20),(R Z4010 u8 8),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1464 u124 124),(R Z4889 u8 8),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2241,Z5710,Z2241,Z2241⟩⟩,⟨⟨(R Z269 u8 8),Z3318,Z7638,(R Z269 u8 8)⟩,⟨(R u93 Z1070 93),(R Z4265 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1654,(R Z5029 u103 103),Z1654,Z1654⟩,⟨(R u45 Z2339 45),Z6074,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z465,Z3542,Z465,Z465⟩,⟨Z1198,Z4530,Z1198,Z1198⟩,⟨Z1864,Z5160,Z1864,Z1864⟩,⟨(R u113 Z2550 113),Z6434,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z570 16),Z3715,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1351,(R (R Z4789 u8 8) u20 20),Z1351,Z1351⟩,⟨(R u45 Z2089 45),Z5459,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2779,Z6775,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u60 Z3055 60),Z7285,(R u65 Z127 65)⟩,⟨Z934,Z4062,Z934,Z934⟩,⟨(R u93 Z1491 93),(R Z4940 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2258 60),Z5738,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z293,Z3357,Z7703,Z293⟩,⟨Z1116,Z4322,Z1116,Z1116⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z5082 u20 20),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6138,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩⟩,⟨⟨Z495,Z3575,Z495,Z495⟩,⟨(R u120 Z1237 120),(R Z4591 u103 103),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z1948,(R Z5318 u20 20),Z1948,Z1948⟩,⟨(R u49 Z2588 49),Z6498,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z594,Z3760,Z594,Z594⟩,⟨Z1380,(R Z4808 u8 8),Z1380,Z1380⟩,⟨(R Z2160 u34 34),Z5516,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u120 Z2867 120),Z6857,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u120 Z2887 120),Z6979,(R u65 Z20 65)⟩,⟨(R Z696 u13 13),Z3859,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨Z1410,(R Z4839 u8 8),Z1410,Z1410⟩,⟨Z2198,Z5598,Z2198,Z2198⟩⟩,⟨⟨Z180,(R Z3182 u64 64),Z7395,Z180⟩,⟨Z1017,(R Z4126 u20 20),Z1017,Z1017⟩,⟨(R u93 Z1531 93),Z4980,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2298 45),Z5907,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3458,Z7776,(R (R Z352 u79 79) u103 103)⟩,⟨Z1149,(R Z4390 u103 103),Z1149,Z1149⟩,⟨Z1824,Z5115,Z1824,Z1824⟩,⟨(R u49 Z2490 49),Z6242,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3644,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u93 Z1292 93),(R Z4736 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1987,(R Z5367 u20 20),Z1987,Z1987⟩,⟨Z2670,Z6614,Z2670,Z2670⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u60 Z2958 60),Z7115,(R u1 Z43 1)⟩,⟨(R u16 Z790 16),(R Z3975 u8 8),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1442,(R Z4866 u8 8),Z1442,Z1442⟩,⟨Z2223,(R Z5655 u103 103),Z2223,Z2223⟩⟩,⟨⟨(R u65 Z226 65),(R u127 (R Z3263 u125 125) 127),Z7544,(R u65 Z226 65)⟩,⟨Z1033,(R Z4159 u103 103),Z1033,Z1033⟩,⟨(R u93 Z1590 93),Z5007,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2326 109),Z6018,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z405 u80 80),Z3503,Z7830,(R Z405 u80 80)⟩,⟨Z1181,Z4479,Z1181,Z1181⟩,⟨Z1851,Z5141,Z1851,Z1851⟩,⟨(R u113 Z2515 113),Z6378,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z558,Z3684,Z558,Z558⟩,⟨Z1336,(R Z4756 u8 8),Z1336,Z1336⟩,⟨(R (R Z2056 u8 8) u56 56),Z5426,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z2757 u56 56),Z6678,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2999,(R Z7171 u64 64),(R u1 Z99 1)⟩,⟨Z920,(R (R Z4019 u8 8) u103 103),Z920,Z920⟩,⟨(R u29 Z1473 29),Z4906,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2245 60),(R Z5717 u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩⟩,⟨⟨Z276,Z3326,(R Z7659 u64 64),Z276⟩,⟨(R u93 Z1083 93),(R Z4278 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1658 u80 80),Z5040,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u109 Z2359 109),Z6090,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z475,Z3547,Z475,Z475⟩,⟨Z1203,Z4535,Z1203,Z1203⟩,⟨(R u45 Z1886 45),(R Z5167 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6450,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z574,Z3721,Z574,Z574⟩,⟨Z1355,(R (R Z4793 u8 8) u20 20),Z1355,Z1355⟩,⟨(R u109 Z2115 109),Z5466,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2806,Z6821,Z2806,Z2806⟩⟩⟩,⟨⟨⟨Z139,(R u60 Z3062 60),Z7335,Z139⟩,⟨(R Z960 u20 20),Z4071,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z4946 u20 20),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2269,(R Z5762 u103 103),Z2269,Z2269⟩⟩,⟨⟨Z297,Z3373,(R Z7711 u64 64),Z297⟩,⟨Z1124,Z4330,Z1124,Z1124⟩,⟨Z1765,Z5089,Z1765,Z1765⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6154,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z499,Z3585,Z499,Z499⟩,⟨Z1241,Z4603,Z1241,Z1241⟩,⟨Z1954,(R Z5328 u20 20),Z1954,Z1954⟩,⟨(R u113 Z2602 113),Z6522,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z601,Z3765,Z601,Z601⟩,⟨Z1384,(R Z4817 u8 8),Z1384,Z1384⟩,⟨Z2165,Z5532,Z2165,Z2165⟩,⟨(R u120 Z2871 120),Z6876,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2891 120),(R Z7021 u64 64),(R u65 Z25 65)⟩,⟨(R Z720 u80 80),Z3866,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1414,(R Z4849 u8 8),Z1414,Z1414⟩,⟨Z2209,Z5602,Z2209,Z2209⟩⟩,⟨⟨Z186,(R Z3205 u125 125),Z7504,Z186⟩,⟨Z1021,Z4138,Z1021,Z1021⟩,⟨(R u93 Z1535 93),Z4984,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2306 45),Z5958,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z385,Z3464,(R Z7795 u64 64),Z385⟩,⟨Z1157,Z4427,Z1157,Z1157⟩,⟨Z1828,Z5120,Z1828,Z1828⟩,⟨(R u49 Z2494 49),Z6266,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u15 Z525 15),Z3651,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1307,(R Z4740 u8 8),Z1307,Z1307⟩,⟨Z1998,(R Z5376 u20 20),Z1998,Z1998⟩,⟨(R u113 Z2708 113),(R Z6626 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z2978,Z7125,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z3990 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1450,(R Z4871 u8 8),Z1450,Z1450⟩,⟨Z2232,Z5667,Z2232,Z2232⟩⟩,⟨⟨Z244,(R u127 (R u120 Z3298 120) 127),Z7570,Z244⟩,⟨Z1037,Z4167,Z1037,Z1037⟩,⟨(R u16 Z1620 16),Z5015,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u45 Z2331 45),Z6034,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z415 1),Z3528,(R Z7841 u64 64),(R u1 Z415 1)⟩,⟨Z1187,Z4507,Z1187,Z1187⟩,⟨(R u98 Z1855 98),Z5148,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2522,Z6394,Z2522,Z2522⟩⟩,⟨⟨Z562,Z3691,Z562,Z562⟩,⟨Z1343,(R (R Z4760 u8 8) u103 103),Z1343,Z1343⟩,⟨Z2071,Z5438,Z2071,Z2071⟩,⟨(R u120 Z2764 120),Z6690,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 Z3037 127),(R Z7214 u64 64),(R u1 Z103 1)⟩,⟨Z924,(R Z4029 u8 8),Z924,Z924⟩,⟨(R u29 Z1481 29),Z4910,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2249,Z5723,Z2249,Z2249⟩⟩,⟨⟨Z284,Z3335,Z7670,Z284⟩,⟨Z1096,(R Z4294 u20 20),Z1096,Z1096⟩,⟨(R u98 Z1749 98),(R Z5073 u20 20),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u109 Z2363 109),Z6106,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z481,Z3563,Z481,Z481⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z4558 u103 103),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R (R Z1920 u97 97) u103 103),Z5176,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6470,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R u16 Z578 16),Z3735,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1359,(R Z4800 u8 8),Z1359,Z1359⟩,⟨(R Z2133 u97 97),Z5476,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z2812 u56 56) u63 63),Z6835,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R u60 Z3072 60),Z7346,(R (R Z164 u8 8) u20 20)⟩,⟨Z969,Z4079,Z969,Z969⟩,⟨(R u29 Z1503 29),Z4956,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2275,Z5781,Z2275,Z2275⟩⟩,⟨⟨(R u15 Z314 15),Z3382,Z7720,(R u15 Z314 15)⟩,⟨Z1137,Z4343,Z1137,Z1137⟩,⟨Z1787,Z5093,Z1787,Z1787⟩,⟨(R u16 Z2453 16),(R Z6167 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨Z503,Z3594,Z503,Z503⟩,⟨(R u120 Z1245 120),(R Z4631 u103 103),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u98 Z1961 98),(R Z5335 u20 20),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u113 Z2612 113),Z6571,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z611,Z3793,Z611,Z611⟩,⟨Z1391,(R Z4821 u8 8),Z1391,Z1391⟩,⟨(R u98 Z2173 98),Z5537,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R u120 Z2875 120),(R Z6900 u64 64),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2880 120),Z6951,(R u1 Z6 1)⟩,⟨(R Z617 u80 80),Z3811,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1401,(R Z4829 u8 8),Z1401,Z1401⟩,⟨Z2178,(R Z5561 u103 103),Z2178,Z2178⟩⟩,⟨⟨Z173,(R (R u60 Z3077 60) u64 64),Z7374,Z173⟩,⟨Z980,Z4095,Z980,Z980⟩,⟨(R u29 Z1508 29),Z4961,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2286,Z5809,Z2286,Z2286⟩⟩,⟨⟨Z329,Z3417,Z7727,Z329⟩,⟨Z1142,Z4362,Z1142,Z1142⟩,⟨(R (R Z1812 u97 97) u103 103),Z5100,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2478,Z6198,Z2478,Z2478⟩⟩,⟨⟨Z508,Z3615,Z508,Z508⟩,⟨(R u29 Z1255 29),Z4667,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u98 Z1968 98),(R Z5350 u20 20),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2617 113),Z6590,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u113 Z2927 113),Z7041,(R (R u65 Z34 65) u97 97)⟩,⟨(R u16 (R u15 Z778 15) 16),Z3876,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u60 Z1423 60),(R Z4854 u8 8),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2214,Z5620,Z2214,Z2214⟩⟩,⟨⟨Z191,(R u127 Z3242 127),(R Z7521 u64 64),Z191⟩,⟨Z1026,Z4146,Z1026,Z1026⟩,⟨(R u29 (R u15 Z1556 15) 29),Z4992,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 Z2315 109),Z5982,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z395,Z3491,Z7810,Z395⟩,⟨Z1169,Z4443,Z1169,Z1169⟩,⟨(R Z1840 u34 34),Z5128,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2506 113),Z6350,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z536,Z3674,Z536,Z536⟩,⟨Z1324,(R Z4745 u8 8),Z1324,Z1324⟩,⟨Z2031,(R (R Z5392 u20 20) u103 103),Z2031,Z2031⟩,⟨(R Z2731 u125 125),(R Z6651 u64 64),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z2991,Z7155,(R u98 (R u65 Z70 65) 98)⟩,⟨Z883,(R Z3999 u8 8),Z883,Z883⟩,⟨(R Z1461 u124 124),(R Z4883 u8 8),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2238,Z5700,Z2238,Z2238⟩⟩,⟨⟨Z266,Z3306,(R Z7629 u64 64),Z266⟩,⟨Z1042,(R Z4254 u20 20),Z1042,Z1042⟩,⟨Z1645,Z5023,Z1645,Z1645⟩,⟨(R u45 Z2336 45),Z6058,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z455,Z3536,(R Z7850 u64 64),Z455⟩,⟨Z1195,(R Z4523 u103 103),Z1195,Z1195⟩,⟨(R u98 Z1860 98),Z5155,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u49 Z2529 49),Z6422,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z567,Z3710,Z567,Z567⟩,⟨Z1348,(R (R Z4784 u8 8) u20 20),Z1348,Z1348⟩,⟨(R u120 Z2076 120),(R Z5456 u103 103),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2774 120),Z6753,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3044 127),Z7245,(R u65 Z118 65)⟩,⟨Z930,Z4050,Z930,Z930⟩,⟨(R u93 Z1487 93),Z4915,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2254 60),Z5732,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z289,Z3352,(R Z7684 u64 64),Z289⟩,⟨Z1111,Z4315,Z1111,Z1111⟩,⟨(R u98 Z1755 98),(R Z5078 u20 20),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u45 Z2384 45),Z6126,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z489,Z3570,Z489,Z489⟩,⟨(R u120 Z1234 120),Z4571,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨(R Z1945 u34 34),(R Z5314 u20 20),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u49 Z2579 49),Z6486,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z584 16),Z3756,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1370,(R (R Z4805 u8 8) u103 103),Z1370,Z1370⟩,⟨(R Z2157 u34 34),Z5501,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u127 (R u120 Z2822 120) 127),Z6850,(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2884 120),Z6962,(R u1 Z15 1)⟩,⟨Z671,Z3830,Z671,Z671⟩,⟨Z1407,(R Z4833 u8 8),Z1407,Z1407⟩,⟨Z2185,Z5587,Z2185,Z2185⟩⟩,⟨⟨Z177,(R Z3179 u64 64),(R Z7382 u64 64),Z177⟩,⟨Z986,Z4103,Z986,Z986⟩,⟨(R u93 Z1528 93),Z4972,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2293 u124 124),Z5838,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R Z349 u103 103),Z3454,Z7770,(R Z349 u103 103)⟩,⟨Z1146,Z4382,Z1146,Z1146⟩,⟨(R (R Z1817 u97 97) u103 103),Z5105,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R Z2485 u80 80),Z6218,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z512,Z3619,Z512,Z512⟩,⟨(R u93 Z1281 93),Z4703,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1981,(R Z5363 u20 20),Z1981,Z1981⟩,⟨(R u120 Z2661 120),Z6602,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z2942 u125 125),Z7091,(R u1 Z38 1)⟩,⟨(R u16 (R u15 Z784 15) 16),Z3881,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R Z1434 u20 20),(R Z4861 u8 8),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2219,Z5645,Z2219,Z2219⟩⟩,⟨⟨(R u1 Z195 1),(R u127 (R Z3259 u125 125) 127),Z7541,(R u1 Z195 1)⟩,⟨Z1030,Z4154,Z1030,Z1030⟩,⟨(R u93 Z1580 93),(R Z5004 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2321 109),Z6006,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z402,Z3498,Z7821,Z402⟩,⟨Z1177,Z4463,Z1177,Z1177⟩,⟨(R u98 Z1848 98),Z5138,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2511 113),Z6370,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z547,Z3680,Z547,Z547⟩,⟨Z1332,(R Z4753 u8 8),Z1332,Z1332⟩,⟨(R Z2052 u8 8),(R Z5410 u20 20),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2744,Z6666,Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z2995 u124 124),Z7165,(R u1 Z90 1)⟩,⟨(R Z905 u20 20),(R Z4014 u8 8),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1465 u124 124),(R Z4892 u8 8),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2242,Z5711,Z2242,Z2242⟩⟩,⟨⟨(R Z270 u8 8),Z3319,Z7640,(R Z270 u8 8)⟩,⟨(R u93 Z1076 93),(R Z4266 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1655 u80 80),(R Z5031 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2356 109),Z6078,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z469,Z3543,Z469,Z469⟩,⟨Z1199,Z4531,Z1199,Z1199⟩,⟨Z1869,Z5163,Z1869,Z1869⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6438,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R u16 Z571 16),Z3716,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1352,(R (R Z4790 u8 8) u20 20),Z1352,Z1352⟩,⟨(R u45 Z2090 45),Z5462,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2785,Z6776,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u60 Z3056 60),(R Z7291 u64 64),(R u65 Z128 65)⟩,⟨Z936,Z4065,Z936,Z936⟩,⟨(R u93 Z1493 93),(R Z4941 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2259 60),Z5741,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z294,Z3359,(R Z7704 u64 64),Z294⟩,⟨Z1117,Z4323,Z1117,Z1117⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5083 u20 20),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u45 (R u15 Z2397 15) 45),Z6142,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩⟩,⟨⟨Z496,Z3578,Z496,Z496⟩,⟨Z1238,Z4595,Z1238,Z1238⟩,⟨(R Z1949 u34 34),(R (R Z5319 u20 20) u103 103),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u49 Z2589 49),Z6502,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z595,Z3761,Z595,Z595⟩,⟨Z1381,(R Z4813 u8 8),Z1381,Z1381⟩,⟨(R Z2161 u34 34),Z5522,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u120 Z2868 120),(R Z6862 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2888 120),(R Z6981 u64 64),(R u65 Z21 65)⟩,⟨Z715,Z3860,Z715,Z715⟩,⟨Z1411,(R Z4840 u8 8),Z1411,Z1411⟩,⟨Z2199,Z5599,Z2199,Z2199⟩⟩,⟨⟨Z181,Z3183,(R Z7396 u64 64),Z181⟩,⟨Z1018,Z4130,Z1018,Z1018⟩,⟨(R u93 Z1532 93),Z4981,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2299 45),Z5935,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z380,Z3460,(R Z7781 u64 64),Z380⟩,⟨Z1152,Z4402,Z1152,Z1152⟩,⟨Z1825,Z5116,Z1825,Z1825⟩,⟨(R u49 Z2491 49),Z6246,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3645,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u93 Z1293 93),(R Z4737 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1990,(R Z5368 u20 20),Z1990,Z1990⟩,⟨(R u120 Z2673 120),Z6618,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u60 Z2959 60),(R Z7117 u64 64),(R u65 Z62 65)⟩,⟨(R u16 Z793 16),(R Z3978 u8 8),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1444,(R (R Z4868 u8 8) u103 103),Z1444,Z1444⟩,⟨Z2224,Z5656,Z2224,Z2224⟩⟩,⟨⟨(R u65 Z227 65),(R u127 (R u120 Z3292 120) 127),(R Z7545 u64 64),(R u65 Z227 65)⟩,⟨Z1034,Z4162,Z1034,Z1034⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5010,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6022,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z406,Z3505,(R Z7831 u64 64),Z406⟩,⟨Z1182,Z4487,Z1182,Z1182⟩,⟨Z1852,Z5142,Z1852,Z1852⟩,⟨(R u113 Z2517 113),Z6382,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z559 u79 79),Z3686,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1337,(R Z4757 u8 8),Z1337,Z1337⟩,⟨Z2067,Z5432,Z2067,Z2067⟩,⟨(R Z2758 u56 56),Z6682,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u60 Z3003 60),Z7185,(R u1 Z100 1)⟩,⟨Z921,(R Z4021 u8 8),Z921,Z921⟩,⟨(R u29 Z1474 29),Z4907,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2246,Z5718,Z2246,Z2246⟩⟩,⟨⟨Z277,Z3327,Z7664,Z277⟩,⟨(R u93 Z1088 93),(R (R Z4282 u20 20) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5042,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2360 109),Z6094,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z478,Z3550,Z478,Z478⟩,⟨(R (R Z1222 u8 8) u20 20),Z4546,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u109 Z1905 109),(R Z5170 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2555 113),Z6458,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z575,Z3722,Z575,Z575⟩,⟨Z1356,(R (R Z4794 u8 8) u20 20),Z1356,Z1356⟩,⟨(R u109 Z2116 109),Z5467,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2809 u56 56) u63 63),Z6826,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩⟩,⟨⟨⟨Z141,(R u60 Z3066 60),Z7340,Z141⟩,⟨Z962,Z4074,Z962,Z962⟩,⟨Z1500,(R Z4947 u20 20),Z1500,Z1500⟩,⟨Z2270,(R Z5763 u103 103),Z2270,Z2270⟩⟩,⟨⟨Z298,Z3375,Z7712,Z298⟩,⟨Z1127,Z4334,Z1127,Z1127⟩,⟨Z1770,Z5090,Z1770,Z1770⟩,⟨Z2435,Z6158,Z2435,Z2435⟩⟩,⟨⟨Z500,Z3589,Z500,Z500⟩,⟨(R u120 Z1242 120),Z4615,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u98 Z1956 98),(R Z5330 u20 20),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u113 Z2603 113),(R Z6530 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z605,Z3767,Z605,Z605⟩,⟨Z1385,(R (R Z4818 u8 8) u103 103),Z1385,Z1385⟩,⟨Z2166,Z5533,Z2166,Z2166⟩,⟨(R u120 Z2872 120),(R Z6882 u64 64),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2892 120),(R Z7026 u64 64),(R u65 Z26 65)⟩,⟨(R Z721 u80 80),Z3868,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1416,(R Z4850 u8 8),Z1416,Z1416⟩,⟨Z2210,Z5603,Z2210,Z2210⟩⟩,⟨⟨Z187,(R Z3206 u125 125),Z7509,Z187⟩,⟨Z1022,Z4139,Z1022,Z1022⟩,⟨(R u93 Z1536 93),Z4985,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2307 45),Z5962,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z386,Z3465,Z7797,Z386⟩,⟨Z1158,Z4431,Z1158,Z1158⟩,⟨Z1835,Z5121,Z1835,Z1835⟩,⟨(R u49 Z2495 49),Z6270,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z528,Z3654,Z528,Z528⟩,⟨Z1315,(R Z4741 u8 8),Z1315,Z1315⟩,⟨Z1999,(R Z5377 u20 20),Z1999,Z1999⟩,⟨(R u113 Z2713 113),(R Z6627 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2979,(R Z7127 u64 64),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z3991 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1451,(R Z4874 u8 8),Z1451,Z1451⟩,⟨Z2233,Z5675,Z2233,Z2233⟩⟩,⟨⟨Z247,(R u127 (R u120 Z3299 120) 127),Z7575,Z247⟩,⟨Z1038,Z4170,Z1038,Z1038⟩,⟨(R u16 Z1623 16),Z5016,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u45 Z2332 45),Z6038,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u65 Z434 65),Z3530,Z7844,(R u65 Z434 65)⟩,⟨Z1191,Z4514,Z1191,Z1191⟩,⟨(R u98 Z1856 98),(R Z5149 u103 103),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u49 Z2523 49),(R Z6398 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z563 u79 79),Z3696,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1344,(R Z4761 u8 8),Z1344,Z1344⟩,⟨(R u120 Z2072 120),Z5443,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2769,Z6694,Z2769,Z2769⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3038 127),Z7230,(R u1 Z104 1)⟩,⟨Z925,(R Z4030 u8 8),Z925,Z925⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4911,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u60 Z2250 60),(R Z5725 u103 103),(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z285,Z3337,Z7675,Z285⟩,⟨Z1101,(R Z4295 u20 20),Z1101,Z1101⟩,⟨(R u98 Z1751 98),(R Z5074 u20 20),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u109 Z2364 109),Z6114,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z483,Z3564,Z483,Z483⟩,⟨Z1228,(R Z4559 u103 103),Z1228,Z1228⟩,⟨Z1924,Z5178,Z1924,Z1924⟩,⟨Z2575,Z6474,Z2575,Z2575⟩⟩,⟨⟨Z579,Z3737,Z579,Z579⟩,⟨Z1360,(R Z4801 u8 8),Z1360,Z1360⟩,⟨Z2136,(R Z5483 u103 103),Z2136,Z2136⟩,⟨(R u127 (R u120 Z2815 120) 127),Z6836,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R u60 Z3073 60) u64 64),Z7349,(R Z165 u20 20)⟩,⟨Z970,Z4082,Z970,Z970⟩,⟨(R u29 Z1504 29),Z4957,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2277,(R Z5791 u103 103),Z2277,Z2277⟩⟩,⟨⟨(R u15 Z315 15),Z3384,Z7721,(R u15 Z315 15)⟩,⟨Z1138,Z4346,Z1138,Z1138⟩,⟨Z1788,(R Z5094 u103 103),Z1788,Z1788⟩,⟨(R Z2456 u64 64),Z6170,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z504,Z3595,Z504,Z504⟩,⟨(R u120 Z1246 120),(R Z4643 u103 103),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨(R u98 Z1962 98),(R Z5341 u20 20),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u113 Z2613 113),Z6574,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z612 u80 80),Z3794,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1394,(R Z4824 u8 8),Z1394,Z1394⟩,⟨Z2174,Z5540,Z2174,Z2174⟩,⟨(R u120 Z2876 120),Z6903,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44265 ok44265)
