import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s39030 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 69826975260759) (lf 891802890870751264) (lf 57349)) (node (lf 14765236364) (lf 810727102260609040) (lf 1107993268392230980) (lf 14765236364)) (node (lf 9076653869361651826838) (lf 8264898035527627112476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364884) (lf 108857557303323) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 1140924423) (lf 1148553160883421374) (lf 140753058463776) (lf 1140924423)) (node (lf 127005338427527) (lf 1008898681950724136) (lf 127005338427527) (lf 127005338427527)) (node (lf 11806208975238779568160) (lf 8264952085320225423400) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1843421) (lf 1107982274484158472) (lf 1843421) (lf 1843421))) (node (node (lf 25839664226315) (lf 3506477) (lf 1107975676206186532) (lf 25839664226315)) (node (lf 11068532865973856059404) (lf 900827140743299136) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57730333745221) (lf 9371954890327439704108) (lf 57730333745221) (lf 57730333745221)) (node (lf 6778560549) (lf 828740400520101902) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516339626117) (lf 3490135) (lf 1044943977013116998) (lf 99516339626117)) (node (lf 7717969971) (lf 6641584550441164013584) (lf 7717969971) (lf 7717969971)) (node (lf 7449747527) (lf 7896071254737473241142) (lf 7449747527) (lf 7449747527)) (node (lf 1957999) (lf 8781397857995132813332) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1597579) (lf 17114783959) (lf 101166881374240) (lf 1597579)) (node (lf 4362346513) (lf 1008913528579162128) (lf 1044949469739286608) (lf 4362346513)) (node (lf 106115288719529) (lf 7895990175650529263644) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804653068487) (lf 666607517547266056) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 900812293645844612) (lf 3449251) (lf 8781397866791225835556) (lf 900812293645844612)) (node (lf 57728185999369) (lf 1008900885470511148) (lf 57728185999369) (lf 57728185999369)) (node (lf 1614019) (lf 8265042157312772997160) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 891787498916200456) (lf 1843423) (lf 1843423))) (node (node (lf 44531361898509) (lf 3473719) (lf 1107982276497424422) (lf 44531361898509)) (node (lf 1062946280693858444) (lf 1144019866924638272) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912455598217) (lf 7527136368864564609070) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 1153011674090078222) (lf 7047274535) (lf 7047274535))) (node (node (lf 12282159251) (lf 3539297) (lf 140753059053672) (lf 12282159251)) (node (lf 64324987297813) (lf 8264916043329066860560) (lf 64324987297813) (lf 64324987297813)) (node (lf 663625) (lf 7822320312737077985344) (lf 663625) (lf 663625)) (node (lf 131407344877742) (lf 9076680871163843870740) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 11074084997) (lf 16443580601) (lf 1071957873766367264) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 864776894657355804) (lf 9076870070726705397868) (lf 88255274378863047984037892)) (node (lf 417835) (lf 8264961085922410414108) (lf 417835) (lf 417835)) (node (lf 5973385289) (lf 1044909887320227848) (lf 5973385289) (lf 5973385289))) (node (node (lf 15944059559941) (lf 3522833) (lf 8560118002699601379364) (lf 15944059559941)) (node (lf 128104447385737) (lf 1144009971319988270) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111747289221) (lf 9371729710346070769708) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214564942032) (lf 6051171644292049518604) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 114910844559503) (lf 3195205) (lf 9002902911963730853926) (lf 114910844559503)) (node (lf 105015240155279) (lf 1144026466477916236) (lf 105015240155279) (lf 105015240155279)) (node (lf 1053954476615417994) (lf 9371909855430677545006) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9076870068535266164902) (lf 9076861011850404134926) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5972877321) (lf 3539313) (lf 8781587028970692018232) (lf 5972877321)) (node (lf 1098979476296319140) (lf 9371756716550672252944) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709085524113) (lf 9371900862525073948744) (lf 123709085524113) (lf 123709085524113)) (node (lf 7852679219) (lf 1071939182068498454) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4764852231) (lf 17181802716) (lf 1098987168514752544) (lf 4764852231)) (node (lf 8412526040113556504708) (lf 1008892084880957468) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309039) (lf 7896161312436369653788) (lf 4228309039) (lf 4228309039)) (node (lf 1827037) (lf 7231871349203642138632) (lf 1827037) (lf 1827037))) (node (node (lf 95117487743109) (lf 3260709) (lf 8707755005684329529380) (lf 95117487743109)) (node (lf 11611234443) (lf 1144021519816441908) (lf 11611234443) (lf 11611234443)) (node (lf 8486466154191170060422) (lf 7527136367765052981292) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925315) (lf 96766419206156) (lf 1925315) (lf 1925315))) (node (node (lf 12013707411) (lf 3490125) (lf 882806693846089784) (lf 12013707411)) (node (lf 97318524493969) (lf 1144031966183538774) (lf 97318524493969) (lf 97318524493969)) (node (lf 130305886871749) (lf 7896107282434980642868) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 1107966880112705556) (lf 16040943787) (lf 16040943787))) (node (node (lf 10330573028833030733832) (lf 3383707) (lf 1153056756886061112) (lf 10330573028833030733832)) (node (lf 93696104730989123407757334) (lf 7822338300747308433424) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135158341) (lf 828743703551475732) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007283) (lf 8781397859094644441110) (lf 2007283) (lf 2007283))))) (node (node (node (node (lf 77978150488493595035746308) (lf 69826975162423) (lf 1071946878649925664) (lf 77978150488493595035746308)) (node (lf 14966841495) (lf 864780748316999696) (lf 1153052359644790852) (lf 14966841495)) (node (lf 31339772813353) (lf 7084324429206577840156) (lf 31339772813353) (lf 31339772813353)) (node (lf 1761367) (lf 17180876888) (lf 1761367) (lf 1761367))) (node (node (lf 4899282953) (lf 17249067201) (lf 1099009158747635744) (lf 4899282953)) (node (lf 8486322021408760414342) (lf 783720904101576748) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 141300197744817) (lf 7822239234749645635624) (lf 141300197744817) (lf 141300197744817)) (node (lf 14832803997) (lf 828737104132898824) (lf 14832803997) (lf 14832803997))) (node (node (lf 3154239495) (lf 3440943) (lf 9076861023945032040484) (lf 3154239495)) (node (lf 130304007577771) (lf 954868685058244672) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933703852041) (lf 7822230230848925761582) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241445) (lf 1107963581577822222) (lf 15638241445) (lf 15638241445))) (node (node (lf 810733704834072708) (lf 3293529) (lf 1044949474571255888) (lf 810733704834072708)) (node (lf 16308936883) (lf 7527028265980833103888) (lf 16308936883) (lf 16308936883)) (node (lf 7449665551) (lf 7822320307239519846454) (lf 7449665551) (lf 7449665551)) (node (lf 909415) (lf 96766956077076) (lf 909415) (lf 909415)))) (node (node (node (lf 1089541) (lf 16577650871) (lf 11811880992) (lf 1089541)) (node (lf 1335331) (lf 756694358065217564) (lf 9076861048134287851600) (lf 1335331)) (node (lf 12953526453) (lf 7084360458003596869660) (lf 12953526453) (lf 12953526453)) (node (lf 999917328870719638) (lf 9076464691784659927048) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 1006739467) (lf 3178761) (lf 882802294994272292) (lf 1006739467)) (node (lf 128104447402149) (lf 1144008871808360492) (lf 128104447402149) (lf 128104447402149)) (node (lf 1613893) (lf 9371864816135868874792) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 1153030365385375752) (lf 1843297) (lf 1843297))) (node (node (lf 44531361882121) (lf 3473723) (lf 828753596807315494) (lf 44531361882121)) (node (lf 34637770711055) (lf 963880284506996808) (lf 34637770711055) (lf 34637770711055)) (node (lf 936859236700815496) (lf 9371810776238875213870) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7986798631) (lf 747675609374965774) (lf 7986798631) (lf 7986798631))) (node (node (lf 14429642887) (lf 3309923) (lf 1099009162774216814) (lf 14429642887)) (node (lf 93091568025196665124454420) (lf 7084333429808762830864) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 663569) (lf 7896125303430559924288) (lf 663569) (lf 663569)) (node (lf 7449976913) (lf 1044916484390453268) (lf 7449976913) (lf 7449976913)))) (node (node (node (lf 13221601413) (lf 140753999134904) (lf 891820483057057824) (lf 13221601413)) (node (lf 95119098552453) (lf 900809546141335580) (lf 95119098552453) (lf 95119098552453)) (node (lf 1466539) (lf 7822284264148849655836) (lf 1466539) (lf 1466539)) (node (lf 761939) (lf 6125057697579801018376) (lf 761939) (lf 761939))) (node (node (lf 42333143965709) (lf 3408153) (lf 1153022670682914852) (lf 42333143965709)) (node (lf 128105521160329) (lf 878307492533633076) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670170696942895236) (lf 7822230229749414133804) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942183) (lf 828739301008474124) (lf 942183) (lf 942183))) (node (node (lf 114910844559497) (lf 3162439) (lf 8781587019075087368230) (lf 114910844559497)) (node (lf 131403384971407) (lf 963886881576763476) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 7527091336166825705524) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257865) (lf 675621313871790100) (lf 15638257865) (lf 15638257865))) (node (node (lf 5972959253) (lf 3309941) (lf 1062950674377670712) (lf 5972959253)) (node (lf 1499191) (lf 7896026197850478526480) (lf 1499191) (lf 1499191)) (node (lf 123159329702032) (lf 7896161338824648720460) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443662515) (lf 6789140491931134230550) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 9597689991) (lf 14093884496544902529086) (lf 1044949469739221024) (lf 9597689991)) (node (lf 56628540203047) (lf 1144021518205829148) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575599) (lf 9371909845535072895004) (lf 12953575599) (lf 12953575599)) (node (lf 1827019) (lf 9002758780282980319240) (lf 1827019) (lf 1827019))) (node (node (lf 112711552868493) (lf 3211559) (lf 1153030367264423972) (lf 112711552868493)) (node (lf 15771984011) (lf 918834384642531382) (lf 15771984011) (lf 15771984011)) (node (lf 48933166964805) (lf 9371810775139363586092) (lf 48933166964805) (lf 48933166964805)) (node (lf 1597603) (lf 8707800028486463782924) (lf 1597603) (lf 1597603))) (node (node (lf 14161436819) (lf 3457359) (lf 1044936280431722552) (lf 14161436819)) (node (lf 106114751766673) (lf 6198808649475800924176) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724033677) (lf 7896125296833490157620) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742765) (lf 7231862348601457147924) (lf 7315742765) (lf 7315742765))) (node (node (lf 1286173) (lf 3506559) (lf 8781541999571487998020) (lf 1286173)) (node (lf 105015777091751) (lf 7896161305839299887120) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327403610133) (lf 11812167712) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662517) (lf 1062946279149895702) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1335429) (lf 13798732086116386390070) (lf 828753594659684384) (lf 1335429)) (node (lf 14899724430) (lf 918823943845543952) (lf 1153035867104346182) (lf 14899724430)) (node (lf 3825655849) (lf 8264916049926136627228) (lf 3825655849) (lf 3825655849)) (node (lf 65426781003847) (lf 792711608869699592) (lf 65426781003847) (lf 65426781003847))) (node (node (lf 110512261111943) (lf 17248821441) (lf 140753998102560) (lf 110512261111943)) (node (lf 22542605918217) (lf 878300894926897196) (lf 22542605918217) (lf 22542605918217)) (node (lf 140750441922744) (lf 7379562412976084877352) (lf 140750441922744) (lf 140750441922744)) (node (lf 1826911) (lf 9076626821371245559816) (lf 1826911) (lf 1826911))) (node (node (lf 9731956871) (lf 3391797) (lf 828759099599945766) (lf 9731956871)) (node (lf 97318390243469) (lf 963875879145463872) (lf 97318390243469) (lf 97318390243469)) (node (lf 99135754527527676485877768) (lf 7084369475098456277038) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 7231862345302922264590) (lf 16443547845) (lf 16443547845))) (node (node (lf 7822230220957683957892) (lf 3539291) (lf 1107999869354557520) (lf 7822230220957683957892)) (node (lf 8929043885775664726162) (lf 9371702673355143708688) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322920488879407054862) (lf 7896125297933001785398) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 909359) (lf 7231952420594004721684) (lf 909359) (lf 909359)))) (node (node (node (lf 1409392645) (lf 17249001717) (lf 134152230699040) (lf 1409392645)) (node (lf 1351843) (lf 878296495806578716) (lf 1153056758496673872) (lf 1351843)) (node (lf 516157) (lf 7896017197248293535772) (lf 516157) (lf 516157)) (node (lf 53332287348821) (lf 738665108095631368) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 13624254603) (lf 3244301) (lf 1044931881579905060) (lf 13624254603)) (node (lf 101716168335497) (lf 864786796906020910) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926090784102505085681668) (lf 8265105207707556298792) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12986944728738600517664) (lf 1071931485487562760) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 10035389081661512728588) (lf 3375425) (lf 9002839861568947552294) (lf 10035389081661512728588)) (node (lf 11142328850567594852366) (lf 1144024264971190339) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1044949476249731208) (lf 7822338317239982850094) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638257863) (lf 140749300678670) (lf 15638257863) (lf 15638257863))) (node (node (lf 2214780949) (lf 3342697) (lf 9002893914660080746552) (lf 2214780949)) (node (lf 99517816152213) (lf 9371729694952907980816) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448785) (lf 8265096213702441074752) (lf 5436448785) (lf 5436448785)) (node (lf 202317522370664) (lf 9076870022348193775636) (lf 202317522370664) (lf 202317522370664)))) (node (node (node (lf 7231862348606289805445) (lf 1040507) (lf 1071964470836232224) (lf 7231862348606289805445)) (node (lf 99517413499013) (lf 918820090991370268) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362575901) (lf 7527172387765978988572) (lf 4362575901) (lf 4362575901)) (node (lf 778323) (lf 7305649318299359805448) (lf 778323) (lf 778323))) (node (node (lf 81000833945388945089052676) (lf 3391773) (lf 8560172045895129923620) (lf 81000833945388945089052676)) (node (lf 8560118005452542083208) (lf 954862082686738484) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 98531217821732469624815622) (lf 7084369473998944649260) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 1107962482066194444) (lf 1990885) (lf 1990885))) (node (node (lf 936845489248256140) (lf 3293511) (lf 1098969576328855590) (lf 936845489248256140)) (node (lf 8781442908838841073806) (lf 1144030862041055299) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344237589254090412032012) (lf 9371765743541136310324) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1049465172316979368) (lf 96766955618324) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3825475593) (lf 3277175) (lf 140749837107256) (lf 3825475593)) (node (lf 65424767508503) (lf 7527136352371890192400) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430150867) (lf 9371909871923351961676) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 8560027923010472411158) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10134610055) (lf 141304358953199) (lf 140751447654432) (lf 10134610055)) (node (lf 100617059377319) (lf 819747502097350696) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564855) (lf 8264916056523206393896) (lf 1564855) (lf 1564855)) (node (lf 6510321749) (lf 882802293115224072) (lf 6510321749) (lf 6510321749))) (node (node (lf 112711552966797) (lf 3326247) (lf 8781587017975575740452) (lf 112711552966797)) (node (lf 59926403964965) (lf 1008906383028650038) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874311) (lf 7896125292435443646508) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852597349) (lf 6124985643284297842702) (lf 7852597349) (lf 7852597349))) (node (node (lf 5704425491) (lf 3391829) (lf 140749837828152) (lf 5704425491)) (node (lf 797232803100295312) (lf 6715317483540607893520) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 130305886822541) (lf 8265096207105371308084) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726093) (lf 8781388850795878055956) (lf 15906726093) (lf 15906726093))) (node (node (lf 85835946946058649289785356) (lf 734172510832263184) (lf 936856480538820676) (lf 85835946946058649289785356)) (node (lf 135802102669463) (lf 9371909838938003128336) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632852) (lf 130849265942555) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007221) (lf 1153022669743390742) (lf 2007221) (lf 2007221))))) (node (node (node (node (lf 1335431) (lf 17114783987) (lf 1044926379994693664) (lf 1335431)) (node (lf 6509830173) (lf 954870333050617872) (lf 140750776631366) (lf 6509830173)) (node (lf 4362543145) (lf 7084333436405832597532) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038939215151126) (lf 6124985639985762959368) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 110512261177481) (lf 3219847) (lf 7305658340891777351716) (lf 110512261177481)) (node (lf 57727112241161) (lf 918841537910636588) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 8265006128515753967656) (lf 565315) (lf 565315)) (node (lf 778327) (lf 882780299661443080) (lf 778327) (lf 778327))) (node (node (lf 783705509597364358) (lf 3522869) (lf 96768164036646) (lf 783705509597364358)) (node (lf 792728653582860428) (lf 1008911876090257472) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 128107132035271) (lf 7896026214343152943150) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 8560027918612425900046) (lf 1892455) (lf 1892455))) (node (node (lf 5838659603) (lf 3440993) (lf 134152230699096) (lf 5838659603)) (node (lf 31339638464533) (lf 7084324422609508073488) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223437) (lf 9371900852629469298742) (lf 6510223437) (lf 6510223437)) (node (lf 140203773485231) (lf 8781478922788425629716) (lf 140203773485231) (lf 140203773485231)))) (node (node (node (lf 4630683653) (lf 17249001657) (lf 891813885987192864) (lf 4630683653)) (node (lf 1351717) (lf 810737553593761820) (lf 1099009158747635800) (lf 1351717)) (node (lf 516147) (lf 7379517370382741323804) (lf 516147) (lf 516147)) (node (lf 6510288983) (lf 882780298318970888) (lf 6510288983) (lf 6510288983))) (node (node (lf 1155085) (lf 3408145) (lf 7231952429390097743908) (lf 1155085)) (node (lf 97318121808009) (lf 1008901984982138926) (lf 97318121808009) (lf 97318121808009)) (node (lf 125907840344261) (lf 6715398563727063498796) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345490641) (lf 1153049057083326472) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 97316511015053) (lf 3506497) (lf 882796792335859750) (lf 97316511015053)) (node (lf 131403519221931) (lf 963882476215304259) (lf 131403519221931) (lf 131403519221931)) (node (lf 5167996939) (lf 7896161322331974303790) (lf 5167996939) (lf 5167996939)) (node (lf 16040911015) (lf 9076626824669780443150) (lf 16040911015) (lf 16040911015))) (node (node (lf 2214780937) (lf 3408241) (lf 8781541992974418231352) (lf 2214780937)) (node (lf 134702591025317) (lf 7527082309176361648144) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223377) (lf 9371954901322555981888) (lf 6510223377) (lf 6510223377)) (node (lf 202317388120144) (lf 828744798566613014) (lf 202317388120144) (lf 202317388120144)))) (node (node (node (lf 2617319431) (lf 17248919773) (lf 936857579513495584) (lf 2617319431)) (node (lf 6641602578041397330052) (lf 963859940924637212) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564735) (lf 7822338307344378200092) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 9002749773083725561864) (lf 680011) (lf 680011))) (node (node (lf 112709673787531) (lf 3522845) (lf 1153029267752779812) (lf 112709673787531)) (node (lf 3154485291) (lf 1008905279020490804) (lf 3154485291) (lf 3154485291)) (node (lf 127008023044231) (lf 7896026213243641315372) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990887) (lf 8781388846397831544844) (lf 1990887) (lf 1990887))) (node (node (lf 3422724115) (lf 3375437) (lf 1153051258119880742) (lf 3422724115)) (node (lf 97318524526761) (lf 1008923977362178134) (lf 97318524526761) (lf 97318524526761)) (node (lf 100344827939109294114897932) (lf 7896071253637961613364) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 1044916484389994516) (lf 16040960235) (lf 16040960235))) (node (node (lf 10330428900450144256008) (lf 3187075) (lf 9076870042139403075640) (lf 10330428900450144256008)) (node (lf 93694038668630720082395158) (lf 9371810759746200797200) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134419) (lf 9371954912317672259668) (lf 14430134419) (lf 14430134419)) (node (lf 1675403390463148084) (lf 6789149499130388987926) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 13355901063) (lf 1153061708850118878) (lf 135247849783328) (lf 13355901063)) (node (lf 127005875314855) (lf 918826693899681832) (lf 127005875314855) (lf 127005875314855)) (node (lf 2089151) (lf 8264925063722461151272) (lf 2089151) (lf 2089151)) (node (lf 6241820701) (lf 1044931879700856840) (lf 6241820701) (lf 6241820701))) (node (node (lf 7527046286980976582794) (lf 3375405) (lf 1044925280483475492) (lf 7527046286980976582794)) (node (lf 59926403915789) (lf 1144014369366499382) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 8265096202707324796972) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 6124994650483552600078) (lf 7315693637) (lf 7315693637))) (node (node (lf 46732801187861) (lf 3359063) (lf 1044942877501489220) (lf 46732801187861)) (node (lf 1466419) (lf 7822122127965194256400) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 9371954894725486215220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676909) (lf 6789149498030877360148) (lf 15906676909) (lf 15906676909))) (node (node (lf 85837127663780156267462668) (lf 878296495001272336) (lf 1044942872669519940) (lf 85837127663780156267462668)) (node (lf 7010591510958326464662) (lf 6715371533333206204444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 891802890870751259) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547829) (lf 9076861016248450646038) (lf 16443547829) (lf 16443547829)))))) (node (node (node (node (node (lf 155653) (lf 69826975260727) (lf 936838887815544864) (lf 155653)) (node (lf 120956816359564) (lf 878300893047848976) (lf 140750642413636) (lf 120956816359564)) (node (lf 9076653868811560468630) (lf 9371702679952213475356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098995421161226388) (lf 114355115524123) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 1140924421) (lf 2105599) (lf 1071986461069115424) (lf 1140924421)) (node (lf 6715398561535624495238) (lf 1008913530189774888) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1441187619047702560) (lf 9371756729744811786280) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15101304989) (lf 140749300629512) (lf 15101304989) (lf 15101304989))) (node (node (lf 25839664226311) (lf 3522861) (lf 140748494929956) (lf 25839664226311)) (node (lf 11068532865973856010252) (lf 918839888039215168) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48933166948361) (lf 6715425586424339398702) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 936826793187606542) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108525670533) (lf 3539287) (lf 1107994371796418630) (lf 117108525670533)) (node (lf 7717937171) (lf 6715371526736136437776) (lf 7717937171) (lf 7717937171)) (node (lf 5436399631) (lf 8265006136212335362102) (lf 5436399631) (lf 5436399631)) (node (lf 8523735147) (lf 9002758786880050085908) (lf 8523735147) (lf 8523735147)))) (node (node (node (lf 1335443) (lf 17114783927) (lf 107763951239200) (lf 1335443)) (node (lf 6509830161) (lf 1144003925214478352) (lf 1098992666073038928) (lf 6509830161)) (node (lf 12953526455) (lf 8264925057125391384604) (lf 12953526455) (lf 12953526455)) (node (lf 122609976533143) (lf 8559955857719852957704) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 900812294115631238) (lf 3482023) (lf 9002758795676143108132) (lf 900812294115631238)) (node (lf 10920724715757726105608) (lf 1008900880973979692) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1630403) (lf 9371846801737359360040) (lf 1630403) (lf 1630403)) (node (lf 17114587351) (lf 8560181037701221892104) (lf 17114587351) (lf 17114587351))) (node (node (lf 18143082831881) (lf 3506487) (lf 140749300875302) (lf 18143082831881)) (node (lf 1433647) (lf 1144021520621748288) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 7822284274044454305838) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927751) (lf 6789149494732342476814) (lf 7449927751) (lf 7449927751))) (node (node (lf 14429642899) (lf 3162467) (lf 1071986465498316908) (lf 14429642899)) (node (lf 93089501971846011145191444) (lf 9371720687753653223440) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436416017) (lf 7896107289032050409536) (lf 5436416017) (lf 5436416017)) (node (lf 139654017663150) (lf 936830092259754004) (lf 139654017663150) (lf 139654017663150)))) (node (node (node (lf 13221568645) (lf 17248886969) (lf 1098979471933243424) (lf 13221568645)) (node (lf 88255274414891845003001860) (lf 864780749122306076) (lf 1153056760375722092) (lf 88255274414891845003001860)) (node (lf 94905178124558540946620442) (lf 9371765730346996776988) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288969) (lf 1071931485487104008) (lf 6510288969) (lf 6510288969))) (node (node (lf 24740152582149) (lf 3391763) (lf 8781478931584518651940) (lf 24740152582149)) (node (lf 101716705222793) (lf 819754099167117364) (lf 101716705222793) (lf 101716705222793)) (node (lf 8412670172896167502018) (lf 6715425585324827770924) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 140752589668560) (lf 792711609138135052) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 97316510998665) (lf 3227973) (lf 9076689888258703278118) (lf 97316510998665)) (node (lf 131404458762415) (lf 1144026463994478659) (lf 131404458762415) (lf 131404458762415)) (node (lf 1679437) (lf 9371954891426951331886) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 1153052356020912142) (lf 1908841) (lf 1908841))) (node (node (lf 5973155863) (lf 3178869) (lf 9076734934150581715000) (lf 5973155863)) (node (lf 1098979476296319124) (lf 7084369458605781860368) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123159329734856) (lf 8265105225299742343240) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986896979) (lf 1107967979624333334) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 2617434119) (lf 16376496348) (lf 1107994367903711264) (lf 2617434119)) (node (lf 1368103) (lf 1008913529384468508) (lf 1368103) (lf 1368103)) (node (lf 8523341879) (lf 8265096193911231774748) (lf 8523341879) (lf 8523341879)) (node (lf 1810643) (lf 7305658325498614562824) (lf 1810643) (lf 1810643))) (node (node (lf 112709673787525) (lf 3309861) (lf 8781541981979301953572) (lf 112709673787525)) (node (lf 15772000427) (lf 864791194952532022) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575395639430) (lf 7822284272944942678060) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925283) (lf 140749300662284) (lf 1925283) (lf 1925283))) (node (node (lf 14161191059) (lf 3539277) (lf 891813893100847160) (lf 14161191059)) (node (lf 106114751783057) (lf 1144037461594194016) (lf 106114751783057) (lf 106114751783057)) (node (lf 130305886871693) (lf 8265042163909842763828) (lf 130305886871693) (lf 130305886871693)) (node (lf 1071986469458493610) (lf 140747420729364) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 237595) (lf 3408255) (lf 7674737355146901635140) (lf 237595)) (node (lf 101717107957927) (lf 7896125277042280857616) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327672078421) (lf 1071938082556829716) (lf 64327672078421) (lf 64327672078421)) (node (lf 16443662549) (lf 9076545764274534137878) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1106053) (lf 69826975031351) (lf 1107975676205760544) (lf 1106053)) (node (lf 12751913102) (lf 864770297789153296) (lf 936857580050448454) (lf 12751913102)) (node (lf 3825655861) (lf 7527046286976412385308) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254343) (lf 140753461166107) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 79791760605864921497911300) (lf 2105569) (lf 1108016358136594464) (lf 79791760605864921497911300)) (node (lf 8486322024707295297670) (lf 878297596391964716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197695665) (lf 7896026211044618059816) (lf 141300197695665) (lf 141300197695665)) (node (lf 1810637) (lf 8560117987306438590472) (lf 1810637) (lf 1810637))) (node (node (lf 9961448974183116652550) (lf 3457327) (lf 1153051257985663012) (lf 9961448974183116652550)) (node (lf 95119232770189) (lf 954868679756505152) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874249) (lf 7896017207143898185774) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 6125057700878335901710) (lf 16443613413) (lf 16443613413))) (node (node (lf 954848892909928580) (lf 3359067) (lf 1062963873080770640) (lf 954848892909928580)) (node (lf 12282388627) (lf 7822176171160722800656) (lf 12282388627) (lf 12282388627)) (node (lf 12322920488879407054918) (lf 8265042165009354391606) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7449927727) (lf 1071953478270435348) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 872488965) (lf 140204310421687) (lf 127555160834080) (lf 872488965)) (node (lf 303139) (lf 878294296783290396) (lf 1153051260938453072) (lf 303139)) (node (lf 12416622761) (lf 7379508363183486566428) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568553951382) (lf 6124994647185017716744) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 2885787659) (lf 3211529) (lf 891809494249029668) (lf 2885787659)) (node (lf 101716705222823) (lf 1144021519279570988) (lf 101716705222823) (lf 101716705222823)) (node (lf 46734412161093) (lf 7896161319033439420456) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 936823495189987336) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 44532435656717) (lf 3506491) (lf 8560118003799113007142) (lf 44532435656717)) (node (lf 61026049777679) (lf 1008916278633300040) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560226109437932765320) (lf 7822320302841473335342) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6912794663) (lf 8781397854696597929998) (lf 6912794663) (lf 6912794663))) (node (node (lf 14429905047) (lf 3178857) (lf 140753461706862) (lf 14429905047)) (node (lf 93091568025198314593222676) (lf 7527055287578597376016) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 44535388905489) (lf 8265060184905422045248) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449944145) (lf 1071938082557329428) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 11074183301) (lf 135256306679992) (lf 936856480001851424) (lf 11074183301)) (node (lf 125905692598437) (lf 900805692213452828) (lf 125905692598437) (lf 125905692598437)) (node (lf 12752142506) (lf 7896071240443822080028) (lf 12752142506) (lf 12752142506)) (node (lf 761931) (lf 792723703497785352) (lf 761931) (lf 761931))) (node (node (lf 42334217707533) (lf 3424537) (lf 7305793448880598712356) (lf 42334217707533)) (node (lf 6789194545579406164104) (lf 918833285130903604) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8412670172895966150788) (lf 7896017206044386557996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 936825693675978764) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 792713258540826760) (lf 3211591) (lf 1153035864956862502) (lf 792713258540826760)) (node (lf 131403384938639) (lf 1008922871206674499) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162573) (lf 7822239241346715402292) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257833) (lf 1153003977911222292) (lf 15638257833) (lf 15638257833))) (node (node (lf 3825377289) (lf 3342709) (lf 1071957873766629432) (lf 3825377289)) (node (lf 31339772796967) (lf 8264961079325340647440) (lf 31339772796967) (lf 31339772796967)) (node (lf 1008921229187940496) (lf 8265096220299510841420) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577880243) (lf 7231862349700968775702) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10134560903) (lf 14093884496544902398014) (lf 1071971067906097184) (lf 10134560903)) (node (lf 88859811084653856798556166) (lf 774711505823563816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581247) (lf 9371954881531346681884) (lf 1581247) (lf 1581247)) (node (lf 1728715) (lf 9076545756577952743432) (lf 1728715) (lf 1728715))) (node (node (lf 95118293049477) (lf 3227943) (lf 936838888352776228) (lf 95118293049477)) (node (lf 8633859947400709554314) (lf 954863182198366262) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259987013) (lf 7527172396562072010796) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 1153035863212032012) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 945853788350218387) (lf 3490127) (lf 1071957878195994680) (lf 945853788350218387)) (node (lf 106114751733905) (lf 6346382602065745772560) (lf 106114751733905) (lf 106114751733905)) (node (lf 130306960662733) (lf 8265060178308352278580) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315693645) (lf 7305649324896429572116) (lf 7315693645) (lf 7315693645))) (node (node (lf 18143888187405) (lf 3539327) (lf 9002902928456405270596) (lf 18143888187405)) (node (lf 105015777091735) (lf 8265096187314162008080) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135043605) (lf 114354578259995) (lf 64327135043605) (lf 64327135043605)) (node (lf 134706483601589) (lf 1107982275423682582) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1597573) (lf 13798732086116386258998) (lf 882796790993436704) (lf 1597573)) (node (lf 122058542596238) (lf 918813493921603600) (lf 1044943972181147718) (lf 122058542596238)) (node (lf 35737953542185) (lf 9371720694350722990108) (lf 35737953542185) (lf 35737953542185)) (node (lf 65426780905495) (lf 5534689829625983565832) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 92918464454789) (lf 3162371) (lf 792724804888477732) (lf 92918464454789)) (node (lf 57727112241189) (lf 864785697394393132) (lf 57727112241189) (lf 57727112241189)) (node (lf 140750441922736) (lf 7527136365566029725736) (lf 140750441922736) (lf 140750441922736)) (node (lf 6510338135) (lf 1153022668803866632) (lf 6510338135) (lf 6510338135))) (node (node (lf 11745239183) (lf 3424565) (lf 882802295128490022) (lf 11745239183)) (node (lf 130304007577765) (lf 963877535526600768) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614661) (lf 7379517380278345973806) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547813) (lf 7305649321597894688782) (lf 16443547813) (lf 16443547813))) (node (node (lf 954862087519248516) (lf 3318163) (lf 140751448440912) (lf 954862087519248516)) (node (lf 1482805) (lf 6420241635954756255760) (lf 1482805) (lf 1482805)) (node (lf 12322920488879407022094) (lf 8265060179407863906358) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 8523735147) (lf 7305739396888977145876) (lf 8523735147) (lf 8523735147)))) (node (node (node (lf 2483134469) (lf 16577896681) (lf 135251742343200) (lf 2483134469)) (node (lf 1368227) (lf 783715955829489692) (lf 1071984262045827160) (lf 1368227)) (node (lf 499763) (lf 8264952078723155656732) (lf 499763) (lf 499763)) (node (lf 48934106603593) (lf 747672307484590088) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 11476787339) (lf 3162383) (lf 1071953479344177188) (lf 11476787339)) (node (lf 128105521160359) (lf 918829992434565166) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681079912863791333380) (lf 9371909852132142661672) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600452128) (lf 1098953083654438920) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 10035389081661512728584) (lf 3408193) (lf 9076626837863919976486) (lf 10035389081661512728584)) (node (lf 11142328850567594819598) (lf 1144024269602144328) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1663051) (lf 7896125293534955274286) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 7305739393590442262542) (lf 15638257831) (lf 15638257831))) (node (node (lf 1543675913) (lf 3457387) (lf 1153029269094957112) (lf 1543675913)) (node (lf 134702322573477) (lf 6715425569931664982032) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223433) (lf 9371900858127027437632) (lf 6510223433) (lf 6510223433)) (node (lf 1657385143260479568) (lf 1153052356423565332) (lf 1657385143260479568) (lf 1657385143260479568)))) (node (node (node (lf 1105927) (lf 1007731) (lf 1098986069003108384) (lf 1105927)) (node (lf 125906229502117) (lf 954852741669879836) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094074925) (lf 7896107269240841109532) (lf 4094074925) (lf 4094074925)) (node (lf 778315) (lf 7674584199774221926408) (lf 778315) (lf 778315))) (node (node (lf 81000834017446539126980612) (lf 3440925) (lf 8707745998485074772004) (lf 81000834017446539126980612)) (node (lf 8560118009301034123400) (lf 954870335466537012) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 127008023060679) (lf 7379517379178834346028) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876163) (lf 140746883858444) (lf 1876163) (lf 1876163))) (node (node (lf 936845489248256136) (lf 3342663) (lf 1107976775717814310) (lf 936845489248256136)) (node (lf 8781505959783715651726) (lf 1144030866671910996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827885064449117683724) (lf 7379562419573154644020) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976939) (lf 828743699054985236) (lf 7449976939) (lf 7449976939))) (node (node (lf 5972959241) (lf 3309943) (lf 9076861034940148318264) (lf 5972959241)) (node (lf 30239992635415) (lf 7822284257551779889168) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309199059) (lf 9371954907919625748556) (lf 16309199059) (lf 16309199059)) (node (lf 64329148440629) (lf 8781388851895389683734) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 11208351879) (lf 141304358953183) (lf 127550328864800) (lf 11208351879)) (node (lf 96218610196615) (lf 864783498371137576) (lf 96218610196615) (lf 96218610196615)) (node (lf 17114325175) (lf 9371720700947792756776) (lf 17114325175) (lf 17114325175)) (node (lf 6510321741) (lf 891809492369981448) (lf 6510321741) (lf 6510321741))) (node (node (lf 6346382602072256233604) (lf 3375401) (lf 9002947946860493013028) (lf 6346382602072256233604)) (node (lf 59926403964941) (lf 1008906378532118582) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120453641) (lf 8265060173910305767468) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258181) (lf 6789068429939049660430) (lf 7047258181) (lf 7047258181))) (node (node (lf 3557007381) (lf 3424597) (lf 891820490170613828) (lf 3557007381)) (node (lf 864788446912544912) (lf 7084252365015470014480) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130306960629901) (lf 9371900851529957670964) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726061) (lf 9002749779680795328532) (lf 15906726061) (lf 15906726061))) (node (node (lf 85837127537679366701088780) (lf 702640711203520528) (lf 8560226106682844512324) (lf 85837127537679366701088780)) (node (lf 100617327796375) (lf 9371954874934276915216) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974708232082422267924) (lf 130850138996768) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443547829) (lf 882787996242837526) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1597575) (lf 16577880279) (lf 1071947978161569824) (lf 1597575)) (node (lf 35736342732817) (lf 963849490866397200) (lf 1153049061244076102) (lf 35736342732817)) (node (lf 106115288719541) (lf 7379481341585722294300) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038389123694614) (lf 792714907404632072) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 756683911430455428) (lf 3293443) (lf 7674593222366639472676) (lf 756683911430455428)) (node (lf 31338833158153) (lf 954857689941966892) (lf 31338833158153) (lf 31338833158153)) (node (lf 581699) (lf 9371810772940340330536) (lf 581699) (lf 581699)) (node (lf 8523604055) (lf 8560172030501967134728) (lf 8523604055) (lf 8523604055))) (node (node (lf 1187857) (lf 3359031) (lf 1044931881714122790) (lf 1187857)) (node (lf 1062946280693907620) (lf 1008913531800387648) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912455614601) (lf 8264961095818015064110) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 8707601871202370748430) (lf 7449944167) (lf 7449944167))) (node (node (lf 3691175943) (lf 3473761) (lf 135251742343256) (lf 3691175943)) (node (lf 64325255864357) (lf 7527046280379342618640) (lf 64325255864357) (lf 64325255864357)) (node (lf 663629) (lf 8265105215404137693238) (lf 663629) (lf 663629)) (node (lf 140203773452463) (lf 9002839851673342902292) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 4630814725) (lf 16577798329) (lf 936849882931986464) (lf 4630814725)) (node (lf 29140078370853) (lf 878300893853155356) (lf 140753461166168) (lf 29140078370853)) (node (lf 516139) (lf 7527091322972686172188) (lf 516139) (lf 516139)) (node (lf 5973401673) (lf 891787497707929608) (lf 5973401673) (lf 5973401673))) (node (node (lf 15944059559947) (lf 3440913) (lf 7305739405685070168100) (lf 15944059559947)) (node (lf 128104984289445) (lf 1008901980485607470) (lf 128104984289445) (lf 128104984289445)) (node (lf 112713432342661) (lf 7084333445201925619756) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345474257) (lf 9076861008551869251592) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 114908697059469) (lf 3522881) (lf 7674737338654227218470) (lf 114908697059469)) (node (lf 105015240155303) (lf 1008918477656555596) (lf 105015240155303) (lf 105015240155303)) (node (lf 876619) (lf 8265096203806836424750) (lf 876619) (lf 876619)) (node (lf 16577781959) (lf 1153022669206519822) (lf 16577781959) (lf 16577781959))) (node (node (lf 3825475607) (lf 3457393) (lf 9002902921859335503928) (lf 3825475607)) (node (lf 134702591025301) (lf 7822230214356251344912) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556937) (lf 8265060189303468556360) (lf 123709085556937) (lf 123709085556937)) (node (lf 1990771) (lf 891795194289324054) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4764803079) (lf 140753864851676) (lf 108857557303328) (lf 4764803079)) (node (lf 8412526040113757855906) (lf 963856087936163868) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592311) (lf 7896125283639350624284) (lf 4362592311) (lf 4362592311)) (node (lf 1007699) (lf 1153011673687425032) (lf 1007699) (lf 1007699))) (node (node (lf 95118293049483) (lf 3178789) (lf 7674737337554715590692) (lf 95118293049483)) (node (lf 3020251147) (lf 1008913530995081268) (lf 3020251147) (lf 3020251147)) (node (lf 1035945575462789314) (lf 8264961094718503436332) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892547) (lf 6789149493632830849036) (lf 1892547) (lf 1892547))) (node (node (lf 5570207763) (lf 3391821) (lf 1153052357631524902) (lf 5570207763)) (node (lf 106114751783085) (lf 1144031961552699427) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724082885) (lf 8265006135112823734324) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 1062930883167911956) (lf 15906726091) (lf 15906726091))) (node (node (lf 10330573015638220111880) (lf 3219847) (lf 1153052358839484472) (lf 10330573015638220111880)) (node (lf 93696104730989123407855654) (lf 7527172381168909221904) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8929188018558074372242) (lf 9371954913417183887446) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724904574675183108148) (lf 7305658333195195957270) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13356032135) (lf 1153061708850118846) (lf 17180590112) (lf 13356032135)) (node (lf 127004935774343) (lf 954855490918711336) (lf 127004935774343) (lf 127004935774343)) (node (lf 1581121) (lf 6715425583125804515368) (lf 1581121) (lf 1581121)) (node (lf 6241755165) (lf 1062946278210371592) (lf 6241755165) (lf 6241755165))) (node (node (lf 7527046286980775231620) (lf 3391789) (lf 1062939679261392932) (lf 7527046286980775231620)) (node (lf 11068316684945203691532) (lf 1144021519950659638) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933703852101) (lf 9371900847131911159852) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693605) (lf 6789077437138304417806) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516339626131) (lf 3408215) (lf 140750643134532) (lf 99516339626131)) (node (lf 3691421747) (lf 7895909104260166680592) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 7379562420672666271798) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 7231871355800711905300) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10537304204) (lf 783715955024183312) (lf 1062957271447437380) (lf 10537304204)) (node (lf 9076653869361651925158) (lf 7084306414808068325404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 891802894427799588) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443416757) (lf 747687700647411744) (lf 16443416757) (lf 16443416757)))))) (node (node (node (node (node (lf 548871) (lf 65428660084791) (lf 90165859352608) (lf 548871)) (node (lf 12819030159) (lf 819744752043212816) (lf 1153049061109858372) (lf 12819030159)) (node (lf 1515577) (lf 6641602571436743295004) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 1071971067906097179) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 2751602697) (lf 17249067233) (lf 1108015258624950304) (lf 2751602697)) (node (lf 8486322024707362447522) (lf 1144006675268616232) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1441187619047669792) (lf 7084369471799921393704) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 14832804045) (lf 7231952413996934955016) (lf 14832804045) (lf 14832804045))) (node (node (lf 3154255887) (lf 3359023) (lf 8781695104366632828964) (lf 3154255887)) (node (lf 97318390292645) (lf 918839882200670272) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 7084360467899201519662) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 78071231414286) (lf 16443580645) (lf 16443580645))) (node (node (lf 117110136348821) (lf 3178841) (lf 140750777352262) (lf 117110136348821)) (node (lf 12282405043) (lf 7084306408210998558736) (lf 12282405043) (lf 12282405043)) (node (lf 6376005647) (lf 9371810780636921724982) (lf 6376005647) (lf 6376005647)) (node (lf 909419) (lf 9076545763175022510100) (lf 909419) (lf 909419)))) (node (node (node (lf 1597587) (lf 16577781975) (lf 108863462883360) (lf 1597587)) (node (lf 6510092321) (lf 1143993478645571600) (lf 8707908152260916215888) (lf 6510092321)) (node (lf 12416639145) (lf 9371729701549977747484) (lf 12416639145) (lf 12416639145)) (node (lf 135804116066455) (lf 8781316786604770230280) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 900812294115631236) (lf 3514795) (lf 1153012775078117412) (lf 900812294115631236)) (node (lf 101716168335525) (lf 1008913530458210348) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663171) (lf 7822338313941447966760) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 9002902895471056437256) (lf 1827031) (lf 1827031))) (node (node (lf 44531361898505) (lf 3359035) (lf 7231952430489609371686) (lf 44531361898505)) (node (lf 25841409253391) (lf 918844288233209928) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035209) (lf 7896071250339426730030) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449927719) (lf 7305658328797149446158) (lf 7449927719) (lf 7449927719))) (node (node (lf 118209782145171) (lf 3195235) (lf 1108015262517346412) (lf 118209782145171)) (node (lf 93091568025198314593337380) (lf 6641611572038928285712) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 794705) (lf 8265042170506912530496) (lf 794705) (lf 794705)) (node (lf 139654017630382) (lf 8781587009179482718228) (lf 139654017630382) (lf 139654017630382)))) (node (node (node (lf 10000375941) (lf 140753999134952) (lf 1107986671322202144) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 864776894858919964) (lf 1153055660998295662) (lf 88255274414894044026257412)) (node (lf 1564851) (lf 7379562406379015110684) (lf 1564851) (lf 1564851)) (node (lf 12691792317210438565960) (lf 1107960283042938888) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 42332338626565) (lf 3424531) (lf 9002839860469435924516) (lf 42332338626565)) (node (lf 128105521225897) (lf 819754092724666420) (lf 128105521225897) (lf 128105521225897)) (node (lf 7822338331541218279556) (lf 7084360466799689891884) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140752589652176) (lf 1153002877862707212) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 114908697043081) (lf 3293509) (lf 1153030367398641702) (lf 114908697043081)) (node (lf 131403519221903) (lf 1144026468625399884) (lf 131403519221903) (lf 131403519221903)) (node (lf 42336231399437) (lf 7084369478396991160372) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047028777) (lf 675621310113693716) (lf 7047028777) (lf 7047028777))) (node (node (lf 2214764553) (lf 3195253) (lf 1153035866164822072) (lf 2214764553)) (node (lf 1098977826827436180) (lf 7379517363785671557136) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912656949392) (lf 9371909869724328706120) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577896691) (lf 6125057705276382412822) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4764917767) (lf 2089087) (lf 140750776483872) (lf 4764917767)) (node (lf 30239724216359) (lf 1144003926019784732) (lf 30239724216359) (lf 30239724216359)) (node (lf 8523341871) (lf 9371900838335818137628) (lf 8523341871) (lf 8523341871)) (node (lf 1810635) (lf 747672310840082440) (lf 1810635) (lf 1810635))) (node (node (lf 95118293082253) (lf 3326245) (lf 9002902910864219226148) (lf 95118293082253)) (node (lf 11745452171) (lf 864791188510081078) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 7896071249239915102252) (lf 1646665) (lf 1646665)) (node (lf 1990851) (lf 8781478918390379118604) (lf 1990851) (lf 1990851))) (node (node (lf 12013723795) (lf 3359055) (lf 936849889374634040) (lf 12013723795)) (node (lf 106114751766697) (lf 1144037459110920259) (lf 106114751766697) (lf 106114751766697)) (node (lf 121510062301381) (lf 9371846808334429126708) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 792723704303091732) (lf 1941613) (lf 1941613))) (node (node (lf 221203) (lf 3441023) (lf 891820484265033796) (lf 221203)) (node (lf 101717107957911) (lf 8265060158517142978576) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327403610181) (lf 82469277884438) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662517) (lf 828759098526203926) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1138821) (lf 65427854778423) (lf 140748494503968) (lf 1138821)) (node (lf 14899396750) (lf 878307490117713936) (lf 8560226107782356140102) (lf 14899396750)) (node (lf 35737953558569) (lf 7822194192156302082076) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106488855) (lf 630578716770140168) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 92918464454791) (lf 2105537) (lf 140753461166112) (lf 92918464454791)) (node (lf 1384489) (lf 810742501865848876) (lf 1384489) (lf 1384489)) (node (lf 106115624272048) (lf 8264961092519480180776) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832738461) (lf 8781478916191355863048) (lf 14832738461) (lf 14832738461))) (node (node (lf 9731956875) (lf 3522863) (lf 9076870031144286797860) (lf 9731956875)) (node (lf 130303739125925) (lf 954870336271843392) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745161) (lf 8264952088618760306734) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676933) (lf 792723703900438542) (lf 15906676933) (lf 15906676933))) (node (node (lf 954862087519248530) (lf 3391835) (lf 1071971072335528016) (lf 954862087519248530)) (node (lf 16308953267) (lf 7895963147455695224848) (lf 16308953267) (lf 16308953267)) (node (lf 12322848423588385046542) (lf 9371846809433940754486) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1040495) (lf 1107982275289464852) (lf 1040495) (lf 1040495)))) (node (node (node (lf 2483101701) (lf 140204310323383) (lf 129754184122400) (lf 2483101701)) (node (lf 319523) (lf 774708756574732316) (lf 1153052360450097232) (lf 319523)) (node (lf 12953526441) (lf 7527082315773431414812) (lf 12953526441) (lf 12953526441)) (node (lf 1108003719927611542) (lf 792716006916276232) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 9597722763) (lf 3293449) (lf 936845490522816548) (lf 9597722763)) (node (lf 97318121824393) (lf 810743601377476654) (lf 97318121824393) (lf 97318121824393)) (node (lf 55531042086981) (lf 8265096200508301541416) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944728738600517712) (lf 8707800026287440527368) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 44532435656713) (lf 3522875) (lf 8707691956389057855526) (lf 44532435656713)) (node (lf 11142328850567594852390) (lf 1008916280780783688) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044945627757707400) (lf 8265042160611307880494) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040927463) (lf 936845489046421518) (lf 16040927463) (lf 16040927463))) (node (node (lf 118209782145159) (lf 3211625) (lf 7305793459875714990136) (lf 118209782145159)) (node (lf 101716973740197) (lf 7895990169053459496976) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223437) (lf 9371864829330008408128) (lf 6510223437) (lf 6510223437)) (node (lf 7315726417) (lf 140747421188116) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 13221666949) (lf 140753999036600) (lf 107758045659168) (lf 13221666949)) (node (lf 99517145063557) (lf 900827138327379996) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362575925) (lf 8265006121918684200988) (lf 4362575925) (lf 4362575925)) (node (lf 1007709) (lf 6789140484234552836104) (lf 1007709) (lf 1007709))) (node (node (lf 24740957888517) (lf 3490073) (lf 7674728330355460833316) (lf 24740957888517)) (node (lf 8560118009301034123428) (lf 918841538447507508) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1630279) (lf 8264952087519248678956) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 1062926485121400844) (lf 1892581) (lf 1892581))) (node (node (lf 936828446616682632) (lf 3227975) (lf 1044926379995103270) (lf 936828446616682632)) (node (lf 7010555477762724118670) (lf 1008922877850550356) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551661581) (lf 7896026217641687826484) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241481) (lf 738671705165398036) (lf 15638241481) (lf 15638241481))) (node (node (lf 5972860937) (lf 3211639) (lf 1098979471933505592) (lf 5972860937)) (node (lf 31339772698647) (lf 9371765723749927010320) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 9371900864724097204300) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 7305649325995941199894) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 11208302727) (lf 14093884496544365527102) (lf 1098992666072973344) (lf 11208302727)) (node (lf 88859811120682653817520134) (lf 783718705078321192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114341567) (lf 6641602578033813061672) (lf 17114341567) (lf 17114341567)) (node (lf 122060556353738) (lf 1153012773199069192) (lf 122060556353738) (lf 122060556353738))) (node (node (lf 112710479093893) (lf 3260711) (lf 8560226089090658467876) (lf 112710479093893)) (node (lf 1417261) (lf 963870381587324982) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 7896107278036934131756) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 9076861010750892507148) (lf 1876069) (lf 1876069))) (node (node (lf 1220629) (lf 3539279) (lf 1098979475960266808) (lf 1220629)) (node (lf 7084346957107568115856) (lf 6420169578360718196752) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 130306155323533) (lf 9371864822732938641460) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693613) (lf 7674584206371291693076) (lf 7315693613) (lf 7315693613))) (node (node (lf 33537050976269) (lf 98966985793588) (lf 9076689904751377694788) (lf 33537050976269)) (node (lf 135802505339063) (lf 9371900831738748370960) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632900) (lf 114357464334368) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007269) (lf 140749300744214) (lf 2007269) (lf 2007269))))) (node (node (node (node (lf 1138823) (lf 13798700558169410289718) (lf 936839987327189024) (lf 1138823)) (node (lf 2214830097) (lf 918841536031588368) (lf 1098987168514900038) (lf 2214830097)) (node (lf 4362543157) (lf 6641611578635998052380) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215151174) (lf 666607513789169672) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 110510650499205) (lf 3187075) (lf 6789149506826970382372) (lf 110510650499205)) (node (lf 31338833174537) (lf 900827139401121836) (lf 31338833174537) (lf 31338833174537)) (node (lf 140750441873584) (lf 7822284270745919422504) (lf 140750441873584) (lf 140750441873584)) (node (lf 794719) (lf 7305793433487435923464) (lf 794719) (lf 794719))) (node (node (lf 11745222795) (lf 3473717) (lf 891809494383247398) (lf 11745222795)) (node (lf 130304007577741) (lf 1008911876090232867) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595147973) (lf 7527091332868290822190) (lf 128106595147973) (lf 128106595147973)) (node (lf 15369543845) (lf 7674584203072756809742) (lf 15369543845) (lf 15369543845))) (node (node (lf 1237015) (lf 3375457) (lf 127555160834136) (lf 1237015)) (node (lf 29140480991253) (lf 6641602564839673528336) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322920488879004368910) (lf 9371864823832450269238) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 8523735143) (lf 828743701202665492) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 4630618117) (lf 16577896633) (lf 17181311008) (lf 4630618117)) (node (lf 1400995) (lf 783712101566103580) (lf 140753058463832) (lf 1400995)) (node (lf 499755) (lf 9371756723147742019612) (lf 499755) (lf 499755)) (node (lf 5973401685) (lf 96766150311944) (lf 5973401685) (lf 5973401685))) (node (node (lf 13624270987) (lf 3244303) (lf 1107982276363206692) (lf 13624270987)) (node (lf 128104447402121) (lf 954858789453594670) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681115941660810297348) (lf 9371954888128416448552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738332016672) (lf 1107960283043397640) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 10035389081661512712200) (lf 3440961) (lf 1153022670817132582) (lf 10035389081661512712200)) (node (lf 97318524510375) (lf 954875276826345539) (lf 97318524510375) (lf 97318524510375)) (node (lf 630859) (lf 8265060175009817395246) (lf 630859) (lf 630859)) (node (lf 16577847527) (lf 828740402667782158) (lf 16577847527) (lf 16577847527))) (node (node (lf 3825393685) (lf 3285391) (lf 7674737348549831868472) (lf 3825393685)) (node (lf 134702322573461) (lf 7084360451406527102992) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750363153) (lf 8265105220901695832128) (lf 53331750363153) (lf 53331750363153)) (node (lf 202317522370640) (lf 9076897043945958047764) (lf 202317522370640) (lf 202317522370640)))) (node (node (node (lf 1006706695) (lf 1007723) (lf 1107993268392067104) (lf 1006706695)) (node (lf 125905692565637) (lf 954848888547205148) (lf 125905692565637) (lf 125905692565637)) (node (lf 4094074909) (lf 8265042150715703230492) (lf 4094074909) (lf 4094074909)) (node (lf 1007711) (lf 738665111585325064) (lf 1007711) (lf 1007711))) (node (node (lf 86321394720907) (lf 3473693) (lf 8781532974780047196196) (lf 86321394720907)) (node (lf 8560118009301034107016) (lf 963869282075697204) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 118210990497927) (lf 7527091331768779194412) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876131) (lf 7305649320498383061004) (lf 1876131) (lf 1876131))) (node (node (lf 1204243) (lf 3424585) (lf 1153049059096592422) (lf 1204243)) (node (lf 8781505959783715618958) (lf 1008923975214694486) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947084) (lf 7527136372163099492404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449960491) (lf 936830091722489876) (lf 7449960491) (lf 7449960491))) (node (node (lf 5973155873) (lf 3342711) (lf 1153051259327840312) (lf 5973155873)) (node (lf 65424633258023) (lf 7896071233846752313360) (lf 65424633258023) (lf 65424633258023)) (node (lf 14295916691) (lf 8265105231896812109908) (lf 14295916691) (lf 14295916691)) (node (lf 1675403390463279188) (lf 9076536757075279380502) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 13355835527) (lf 141304358887615) (lf 130849266401312) (lf 13355835527)) (node (lf 127005338443943) (lf 900812295390167080) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564847) (lf 7379481348182792060968) (lf 1564847) (lf 1564847)) (node (lf 6510321693) (lf 936845488643768328) (lf 6510321693) (lf 6510321693))) (node (node (lf 7526974222789667537028) (lf 3457321) (lf 9076734923155465437220) (lf 7526974222789667537028)) (node (lf 33538124849165) (lf 1008913531129298998) (lf 33538124849165) (lf 33538124849165)) (node (lf 57730333745223) (lf 9371864818334892130348) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047258149) (lf 9076464695083194810382) (lf 7047258149) (lf 7047258149))) (node (node (lf 5704491029) (lf 3473749) (lf 936856486444400708) (lf 5704491029)) (node (lf 864788446912512144) (lf 7379400270195359711248) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8117504253868195217548) (lf 8265105214304626065460) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 1153011674492731412) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 85837127663781805736280084) (lf 878287698908119056) (lf 8707800059272789360708) (lf 85837127663781805736280084)) (node (lf 135801968418967) (lf 6346436651858344083484) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726248130400518164) (lf 135247849324571) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443416757) (lf 8560172038198548529174) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1204363) (lf 16577880247) (lf 1107976775717404704) (lf 1204363)) (node (lf 53328528777233) (lf 1008895936393117712) (lf 9076861042636729712710) (lf 53328528777233)) (node (lf 101717107974313) (lf 7527055294175667142684) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116164807) (lf 6789068426640514777096) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 900799099506311300) (lf 3318163) (lf 747687704002871332) (lf 900799099506311300)) (node (lf 57728185999397) (lf 954857684640227372) (lf 57728185999397) (lf 57728185999397)) (node (lf 614467) (lf 7822320299542938452008) (lf 614467) (lf 614467)) (node (lf 1040479) (lf 1153029265873731592) (lf 1040479) (lf 1040479))) (node (node (lf 9346855575561) (lf 3408183) (lf 1071953479478394918) (lf 9346855575561)) (node (lf 1062946280693907596) (lf 1144019866924613667) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 128106595147913) (lf 9371765740242601426990) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986815079) (lf 8781388847497343172622) (lf 7986815079) (lf 7986815079))) (node (node (lf 5838921751) (lf 3490145) (lf 17181311064) (lf 5838921751)) (node (lf 64325255864341) (lf 7822194185559232315408) (lf 64325255864341) (lf 64325255864341)) (node (lf 5436448785) (lf 9371909859828724056118) (lf 5436448785) (lf 5436448785)) (node (lf 139654017663206) (lf 9076626827968315326484) (lf 139654017663206) (lf 139654017663206)))) (node (node (node (lf 9463472261) (lf 17248985321) (lf 101160975794208) (lf 9463472261)) (node (lf 29140078338053) (lf 819740898585133084) (lf 1108019656671527000) (lf 29140078338053)) (node (lf 516123) (lf 7822239228152575868956) (lf 516123) (lf 516123)) (node (lf 53332287332425) (lf 936823494652723208) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 24740152582155) (lf 3457297) (lf 7674674287159932289060) (lf 24740152582155)) (node (lf 101716168319113) (lf 1008913530592428078) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111478853765) (lf 7895990184446622285868) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709958095056) (lf 9003083039456151584776) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 97316511015049) (lf 3547567) (lf 891803991590617126) (lf 97316511015049)) (node (lf 97318524477583) (lf 1008918473160097859) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772262603) (lf 9371900848231422787630) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 882783598196326414) (lf 16577781927) (lf 16577781927))) (node (node (lf 5972959255) (lf 3482023) (lf 9076689898154307928120) (lf 5972959255)) (node (lf 134702322458773) (lf 7896017190651223769104) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912724066449) (lf 7896161336625625464904) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986913395) (lf 936831191234117654) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1543626759) (lf 17181868268) (lf 1044943972181000224) (lf 1543626759)) (node (lf 8412490009117514285188) (lf 1008892084880695324) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592303) (lf 8265060165114212745244) (lf 4362592303) (lf 4362592303)) (node (lf 614427) (lf 792724803009429512) (lf 614427) (lf 614427))) (node (node (lf 112710479093899) (lf 3195173) (lf 891802892078989348) (lf 112710479093899)) (node (lf 90068884478223274941366282) (lf 1144013272338382900) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 963880284776317062) (lf 9371765739143089799212) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892515) (lf 1153012773467504652) (lf 1892515) (lf 1892515))) (node (node (lf 82814444134824463330082835) (lf 3440973) (lf 1153055656166457382) (lf 82814444134824463330082835)) (node (lf 97318524526737) (lf 1144031964036055126) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306155323595) (lf 9371810779537410097204) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 1071938082556870676) (lf 15906726059) (lf 15906726059))) (node (node (lf 10330573028833030750228) (lf 3416479) (lf 9076897063737167347768) (lf 10330573028833030750228)) (node (lf 93696104730989123407855638) (lf 7822320286348798918672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 74772696489992) (lf 1744981) (lf 1744981)) (node (lf 13724904574675183108148) (lf 7674593214670058078230) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 7305658333200028598407) (lf 1153061708849987774) (lf 1071984262045827104) (lf 7305658333200028598407)) (node (lf 100617059360903) (lf 1008898681950502947) (lf 100617059360903) (lf 100617059360903)) (node (lf 11806208975238779568160) (lf 7084360464600666636328) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15101305045) (lf 1071953477465128968) (lf 15101305045) (lf 15101305045))) (node (node (lf 7527046286980976582788) (lf 3440941) (lf 1071946878650351652) (lf 7527046286980976582788)) (node (lf 11068532865973856059428) (lf 900825489529700416) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729796874309) (lf 8265105209906579554348) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 738668406630514702) (lf 7852564549) (lf 7852564549))) (node (node (lf 117108525670547) (lf 3424599) (lf 936857585956028486) (lf 117108525670547)) (node (lf 7717953587) (lf 8264843985735028801552) (lf 7717953587) (lf 7717953587)) (node (lf 8707854109071898083468) (lf 7527136373262611120182) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 7305658332095684329492) (lf 15906480301) (lf 15906480301))) (node (node (lf 120956816359564) (lf 878297594512916496) (lf 1071964470836396100) (lf 120956816359564)) (node (lf 9076653869361651925142) (lf 7379454319987958022172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364932) (lf 96768163627035) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134705544077493) (lf 96768029392928) (lf 134705544077493) (lf 134705544077493)))))) (node (node (node (node (node (lf 155659) (lf 69826975162455) (lf 1044925280483049504) (lf 155659)) (node (lf 14966513807) (lf 878301992559493136) (lf 9076861041537218084932) (lf 14966513807)) (node (lf 35737953558581) (lf 6715389547731715719196) (lf 35737953558581) (lf 35737953558581)) (node (lf 1098999269653250196) (lf 127550328864795) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 4899086345) (lf 17249067201) (lf 140753326932000) (lf 4899086345)) (node (lf 8486285992611741450374) (lf 1144021519011135528) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441187618913452064) (lf 7379517376979811090472) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1810645) (lf 7305739390291907379208) (lf 1810645) (lf 1810645))) (node (node (lf 3154239499) (lf 3408175) (lf 1153049058962374692) (lf 3154239499)) (node (lf 97318390292621) (lf 918841539252813888) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333810761) (lf 7527082325669036064814) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241477) (lf 1071934784021987342) (lf 15638241477) (lf 15638241477))) (node (node (lf 117110136283269) (lf 3211609) (lf 114361021169744) (lf 117110136283269)) (node (lf 12148170899) (lf 7379454313390888255504) (lf 12148170899) (lf 12148170899)) (node (lf 7449747471) (lf 7527172402059630149686) (lf 7449747471) (lf 7449747471)) (node (lf 7449960495) (lf 828759098391986196) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 7158066364012550996100) (lf 16577781943) (lf 114361021104160) (lf 7158066364012550996100)) (node (lf 53330676293649) (lf 1144021517400522768) (lf 1153049061915164752) (lf 53330676293649)) (node (lf 106115288703145) (lf 6715425576528734748700) (lf 106115288703145) (lf 106115288703145)) (node (lf 1108007568553951430) (lf 9002677715489687502856) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 1138699) (lf 3547567) (lf 828759099465728036) (lf 1138699)) (node (lf 92919941079177) (lf 1144008874291871788) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728707) (lf 8265060171711282511912) (lf 1728707) (lf 1728707)) (node (lf 2089183) (lf 9076689871766028861448) (lf 2089183) (lf 2089183))) (node (node (lf 18143082815497) (lf 3391803) (lf 7305739406784581795878) (lf 18143082815497)) (node (lf 61026049810471) (lf 954873085252239432) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044949476249747652) (lf 8265006131814288850990) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7986798663) (lf 7674593210272011567118) (lf 7986798663) (lf 7986798663))) (node (node (lf 12282159239) (lf 3260771) (lf 140753327489132) (lf 12282159239)) (node (lf 93091568025198314593337364) (lf 6715398548333900709904) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223377) (lf 7822338327135587500096) (lf 6510223377) (lf 6510223377)) (node (lf 7449976937) (lf 1153035863748902932) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 11074117765) (lf 1153056760913526968) (lf 140749836845088) (lf 11074117765)) (node (lf 99517413531813) (lf 878307490923020316) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564843) (lf 7527136358968959959068) (lf 1564843) (lf 1564843)) (node (lf 778333) (lf 140746615422984) (lf 778333) (lf 778333))) (node (node (lf 24740957921293) (lf 3375385) (lf 9076626836764408348708) (lf 24740957921293)) (node (lf 128104984289417) (lf 864790095440904244) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412634141899923931268) (lf 7527082324569524437036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942181) (lf 96766418747404) (lf 942181) (lf 942181))) (node (node (lf 114910844559501) (lf 3342661) (lf 8707800042780114944038) (lf 114910844559501)) (node (lf 96218744414351) (lf 963886874261880899) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162629) (lf 7379517383576880857140) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282128667113555558440) (lf 792716007721582612) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3825475605) (lf 3277173) (lf 1044936275599753272) (lf 3825475605)) (node (lf 1098979476296204436) (lf 7822239221555506102288) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123159329734800) (lf 9371954905720602493000) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443662547) (lf 792723704437309462) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4765048839) (lf 14093884496544902529118) (lf 114355115524128) (lf 4765048839)) (node (lf 30239724199943) (lf 1144000075715338268) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575607) (lf 8265105201110486532124) (lf 12953575607) (lf 12953575607)) (node (lf 1827027) (lf 8560036922513145774088) (lf 1827027) (lf 1827027))) (node (node (lf 112710479126669) (lf 3162407) (lf 9076689887159191650340) (lf 112710479126669)) (node (lf 15772016811) (lf 878307492667850806) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453701) (lf 8265006130714777223212) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990819) (lf 1153022669072302092) (lf 1990819) (lf 1990819))) (node (node (lf 14161207443) (lf 3408207) (lf 101166881636408) (lf 14161207443)) (node (lf 97318390276241) (lf 1144037463741677664) (lf 97318390276241) (lf 97318390276241)) (node (lf 130306155323589) (lf 7822338320538517733428) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742797) (lf 6789140490831622602772) (lf 7315742797) (lf 7315742797))) (node (node (lf 221195) (lf 3473791) (lf 8560181070686570725444) (lf 221195)) (node (lf 135802102669491) (lf 9371864802941729341456) (lf 135802102669491) (lf 135802102669491)) (node (lf 48933972254741) (lf 11811422235) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662549) (lf 96767090294806) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1204357) (lf 13798732086116386390102) (lf 96768163627040) (lf 1204357)) (node (lf 14899724438) (lf 900827137522073616) (lf 8707800060372300988486) (lf 14899724438)) (node (lf 4362543159) (lf 7895981168451274506268) (lf 4362543159) (lf 4362543159)) (node (lf 65426915254295) (lf 792710509358055432) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 110510650499207) (lf 17248821441) (lf 1108019656671526944) (lf 110510650499207)) (node (lf 31338833174565) (lf 810742495423397932) (lf 31338833174565) (lf 31338833174565)) (node (lf 1153027620231119024) (lf 9371765736944066543656) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1810589) (lf 9002839845076273135624) (lf 1810589) (lf 1810589))) (node (node (lf 96216999387275) (lf 3375413) (lf 1153052357497307172) (lf 96216999387275)) (node (lf 130303739125901) (lf 963875879145439267) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135164195684672269221896) (lf 9371756733043346669614) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676901) (lf 6789140487533087719438) (lf 15906676901) (lf 15906676901))) (node (node (lf 954862087049461892) (lf 3490139) (lf 1098992670099800144) (lf 954862087049461892)) (node (lf 16308920467) (lf 8264898028930557345808) (lf 16308920467) (lf 16308920467)) (node (lf 12322920481182422974478) (lf 7822338321638029361206) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 8523735087) (lf 140749300727828) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 4630585349) (lf 9372058511608756486326) (lf 130853695766560) (lf 4630585349)) (node (lf 352291) (lf 774704902311346204) (lf 1153055658985029712) (lf 352291)) (node (lf 864792845495992488) (lf 7822230220953321111580) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1108007568553853078) (lf 675614716802023432) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 11476770955) (lf 3326217) (lf 96768029818916) (lf 11476770955)) (node (lf 128104984289447) (lf 819750800632234030) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681115943860034904130) (lf 9371900844932887904296) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106389051217826615441096736) (lf 1044909887320686600) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 10035172900632860393480) (lf 3350935) (lf 8781478932684030279718) (lf 10035172900632860393480)) (node (lf 11142328842320922066958) (lf 1144024267454660680) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1044949476249747592) (lf 9371846805035894243374) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16577798375) (lf 96766553423886) (lf 16577798375) (lf 16577798375))) (node (node (lf 963870385950048390) (lf 3309929) (lf 882806687940509752) (lf 963870385950048390)) (node (lf 101716973740181) (lf 8264925050528321617936) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395921) (lf 7896161332227578953792) (lf 53331750395921) (lf 53331750395921)) (node (lf 1657385143260479568) (lf 9076861015148939018260) (lf 1657385143260479568) (lf 1657385143260479568)))) (node (node (node (lf 13221798021) (lf 140753864818872) (lf 1062957271447273504) (lf 13221798021)) (node (lf 125906229469349) (lf 918823944650850332) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362575917) (lf 9371810766343270563868) (lf 4362575917) (lf 4362575917)) (node (lf 761883) (lf 7231862342004387381256) (lf 761883) (lf 761883))) (node (node (lf 42334217805837) (lf 3375389) (lf 882795692824231972) (lf 42334217805837)) (node (lf 8560081976655523119240) (lf 954862087988478004) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5839069255) (lf 9371756731943835041836) (lf 5839069255) (lf 5839069255)) (node (lf 1925349) (lf 1071933684510359564) (lf 1925349) (lf 1925349))) (node (node (lf 7674638247921714299016) (lf 3260743) (lf 1071947978161979430) (lf 7674638247921714299016)) (node (lf 8781505959783715651750) (lf 1144030864524427348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947140) (lf 8264961099116549947444) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638012073) (lf 747678904554356756) (lf 15638012073) (lf 15638012073))) (node (node (lf 5973155861) (lf 3252619) (lf 1107986671322464312) (lf 5973155861)) (node (lf 65424767508519) (lf 7379562399781945344016) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167571) (lf 8265105227498765598796) (lf 5839167571) (lf 5839167571)) (node (lf 1108019665060905138) (lf 7674584207470803320854) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 13355786375) (lf 115457101795695841518534718) (lf 1107999865461932064) (lf 13355786375)) (node (lf 88859811120685952352403462) (lf 810740302842593320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 7895981175048344272936) (lf 12819292335) (lf 12819292335)) (node (lf 1810525) (lf 828759097586679816) (lf 1810525) (lf 1810525))) (node (node (lf 112711552835717) (lf 3309863) (lf 8707800041680603316260) (lf 112711552835717)) (node (lf 24741897609229) (lf 963877534855512118) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852103) (lf 7822338316140471222316) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315726437) (lf 6051198666989325418510) (lf 7315726437) (lf 7315726437))) (node (node (lf 1946329107) (lf 3375445) (lf 1107986675215024184) (lf 1946329107)) (node (lf 864788446912544936) (lf 6641530507245635469328) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 130306960629957) (lf 7896161325630509187124) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315497005) (lf 738671708655091732) (lf 7315497005) (lf 7315497005))) (node (node (lf 51129237020685) (lf 139651063988259) (lf 1153030369411907652) (lf 51129237020685)) (node (lf 101717107859607) (lf 8265105194513416765456) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762089264516544363790356) (lf 5905842203) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007253) (lf 8781478923887937257494) (lf 2007253) (lf 2007253))))) (node (node (node (node (lf 1204359) (lf 13798732086115580952630) (lf 91265370996768) (lf 1204359)) (node (lf 4362346525) (lf 954842291477438480) (lf 1107994367903858758) (lf 4362346525)) (node (lf 3825639465) (lf 6715398554930970476572) (lf 3825639465) (lf 3825639465)) (node (lf 103366625961301253300994070) (lf 6051198663690790535176) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 110512261111941) (lf 3195139) (lf 7231871364596804927524) (lf 110512261111941)) (node (lf 57728185999399) (lf 918828892922937388) (lf 57728185999399) (lf 57728185999399)) (node (lf 1597507) (lf 7896071247040891846696) (lf 1597507) (lf 1597507)) (node (lf 8523620447) (lf 7674728314962298044424) (lf 8523620447) (lf 8523620447))) (node (node (lf 11745222791) (lf 3506485) (lf 936845490657034278) (lf 11745222791)) (node (lf 130303739076749) (lf 1008911880586788928) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514274869385) (lf 7822239238048180518958) (lf 110514274869385) (lf 110514274869385)) (node (lf 9003074085041038983332) (lf 738668410120208398) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3691175955) (lf 3408225) (lf 130853695766616) (lf 3691175955)) (node (lf 64324987412517) (lf 6715389541134645952528) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 8265096208204882935862) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 8707691946493453205524) (lf 8523735087) (lf 8523735087)))) (node (node (node (lf 2483200005) (lf 17249001705) (lf 882806686598234144) (lf 2483200005)) (node (lf 1466531) (lf 878297595318222876) (lf 1108015258624950360) (lf 1466531)) (node (lf 1007677) (lf 7084369465202851627036) (lf 1007677) (lf 1007677)) (node (lf 53332287348809) (lf 828737101985218568) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 909820592747806859) (lf 3375377) (lf 140749300858916) (lf 909820592747806859)) (node (lf 101716705222821) (lf 954870335063883822) (lf 101716705222821) (lf 101716705222821)) (node (lf 117111747322053) (lf 6641611587432091074604) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944727638820388896) (lf 140746615881736) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 79724190736521) (lf 3473729) (lf 7305793449980110340134) (lf 79724190736521)) (node (lf 97318524510351) (lf 954875284275494988) (lf 97318524510351) (lf 97318524510351)) (node (lf 7181279307) (lf 9371864819434403758126) (lf 7181279307) (lf 7181279307)) (node (lf 16040911047) (lf 9002839848374808018958) (lf 16040911047) (lf 16040911047))) (node (node (lf 5972877333) (lf 3375473) (lf 891813887195267128) (lf 5972877333)) (node (lf 101716973625493) (lf 7379508356586416799760) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436416017) (lf 9371909865326282195008) (lf 5436416017) (lf 5436416017)) (node (lf 202317522337872) (lf 96767089836054) (lf 202317522337872) (lf 202317522337872)))) (node (node (node (lf 1543577607) (lf 17248985325) (lf 140750642249760) (lf 1543577607)) (node (lf 125906229436549) (lf 954870333855924252) (lf 125906229436549) (lf 125906229436549)) (node (lf 4094009373) (lf 9371846795140289593372) (lf 4094009373) (lf 4094009373)) (node (lf 778267) (lf 8560027915313891016712) (lf 778267) (lf 778267))) (node (node (lf 95117487743115) (lf 3490077) (lf 9002893903664964468772) (lf 95117487743115)) (node (lf 1400875) (lf 1008905283517022260) (lf 1400875) (lf 1400875)) (node (lf 127007083520135) (lf 7822239236948668891180) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925351) (lf 7674584201973245181964) (lf 1925351) (lf 1925351))) (node (node (lf 1543675923) (lf 3457353) (lf 9076861025044543668262) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 1008923970718318659) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939107644646129676) (lf 7822284277342989189172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 109412288176133265261412394) (lf 81369766297620) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5973155849) (lf 3449251) (lf 9003083065844430651448) (lf 5973155849)) (node (lf 65424633159703) (lf 8265006115321614434320) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 9371909876321398472788) (lf 16309215443) (lf 16309215443)) (node (lf 1675403390463279156) (lf 792724803948953622) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 11208417415) (lf 140204310388959) (lf 134148203937824) (lf 11208417415)) (node (lf 100616656707719) (lf 900827139132686376) (lf 100616656707719) (lf 100616656707719)) (node (lf 17114325167) (lf 7895990182247599030312) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 96766150770696) (lf 6241820749) (lf 6241820749))) (node (node (lf 7527046280383705464964) (lf 3260715) (lf 1153035864822644772) (lf 7527046280383705464964)) (node (lf 59927477723173) (lf 1144014371850010678) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933166964745) (lf 7896161321232462676012) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852630117) (lf 6051207674188580175886) (lf 7852630117) (lf 7852630117))) (node (node (lf 5704687637) (lf 3490133) (lf 107763951403076) (lf 5704687637)) (node (lf 864788446778294416) (lf 7526974222785304559632) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8707800064226900869260) (lf 9371909858729212428340) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 792724803814735892) (lf 15906676941) (lf 15906676941))) (node (node (lf 85837127663781805736280076) (lf 774708755769425936) (lf 1153035866970128452) (lf 85837127663781805736280076)) (node (lf 135801968320663) (lf 6641584557038233780252) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112149942421) (lf 135248185573408) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547861) (lf 1153035863883120662) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1335435) (lf 17114783975) (lf 140748628738080) (lf 1335435)) (node (lf 53330676293661) (lf 1008885487811190800) (lf 1153052359779008582) (lf 53330676293661)) (node (lf 12416639157) (lf 7822203199355556839452) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 7231790284410349322248) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 7379454313395251101828) (lf 3350935) (lf 8560036937906308562980) (lf 7379454313395251101828)) (node (lf 57727112224777) (lf 954870334929666092) (lf 57727112224777) (lf 57727112224777)) (node (lf 680003) (lf 7896107275837910876200) (lf 680003) (lf 680003)) (node (lf 17114603743) (lf 7674737322161552801800) (lf 17114603743) (lf 17114603743))) (node (node (lf 18143082831885) (lf 3424567) (lf 1098975077242667046) (lf 18143082831885)) (node (lf 1062944631225090188) (lf 1144019869408149568) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107132035269) (lf 7379562416274619760686) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 9076536752677232869390) (lf 7047274567) (lf 7047274567))) (node (node (lf 47832446984211) (lf 3514795) (lf 1071984266475061352) (lf 47832446984211)) (node (lf 64325524299813) (lf 7895981161854204739600) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510223433) (lf 9371954895824997842998) (lf 6510223433) (lf 6510223433)) (node (lf 1144045712696983726) (lf 1153022669609173012) (lf 1144045712696983726) (lf 1144045712696983726)))) (node (node (node (lf 10000343173) (lf 17248985273) (lf 1044936275599491104) (lf 10000343173)) (node (lf 55528894341157) (lf 878301993364799516) (lf 9076861061328427384936) (lf 55528894341157)) (node (lf 1007679) (lf 7896026204447548293148) (lf 1007679) (lf 1007679)) (node (lf 6510288981) (lf 74772696530952) (lf 6510288981) (lf 6510288981))) (node (node (lf 24740957888523) (lf 3490065) (lf 828752497295687716) (lf 24740957888523)) (node (lf 128105521160357) (lf 1144009973803499566) (lf 128105521160357) (lf 128105521160357)) (node (lf 125908377247941) (lf 8264925065921484406828) (lf 125908377247941) (lf 125908377247941)) (node (lf 140752589668572) (lf 1153052355618258952) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 114908697059465) (lf 3178821) (lf 8781541983078813581350) (lf 114908697059465)) (node (lf 131403519221927) (lf 1008918479804039244) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980235) (lf 8265105211006091182126) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 1044913185855569934) (lf 15503777959) (lf 15503777959))) (node (node (lf 3825393673) (lf 3506545) (lf 1153030368606601272) (lf 3825393673)) (node (lf 828761849185206420) (lf 8264952072126085890064) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709085556881) (lf 8265096218100487585864) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852679251) (lf 82469277925398) (lf 7852679251) (lf 7852679251)))) (node (node (node (lf 2617368583) (lf 17181868252) (lf 1071965570347876384) (lf 2617368583)) (node (lf 8412526037914533249156) (lf 1008895937198424092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523358271) (lf 9371864809538799108124) (lf 8523358271) (lf 8523358271)) (node (lf 104576584825608356753915930) (lf 6789149491433807593480) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 86321394720901) (lf 3227941) (lf 8560181053094384680996) (lf 86321394720901)) (node (lf 11745468587) (lf 1144013269854871604) (lf 11745468587) (lf 11745468587)) (node (lf 1035937878814244998) (lf 7379562415175108132908) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990891) (lf 936845488912203788) (lf 1990891) (lf 1990891))) (node (node (lf 10134659219) (lf 3457357) (lf 1153056755678101542) (lf 10134659219)) (node (lf 106114751783081) (lf 1144031961552699459) (lf 106114751783081) (lf 106114751783081)) (node (lf 114912724082829) (lf 7822320306140008218676) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 1098959680723746836) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330573028833030750216) (lf 3359103) (lf 1153055657374416952) (lf 10330573028833030750216)) (node (lf 93696104703966975552176150) (lf 8265042144118633463824) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327403610195) (lf 96766419492876) (lf 64327403610195) (lf 64327403610195)) (node (lf 1675403389523623988) (lf 747680007421476886) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 1122313) (lf 1153061708313116862) (lf 1108013059601661984) (lf 1122313)) (node (lf 127005875364007) (lf 1008898686447255592) (lf 127005875364007) (lf 127005875364007)) (node (lf 1441187619047702584) (lf 7527082322370501181480) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305037) (lf 1098975075229401096) (lf 15101305037) (lf 15101305037))) (node (node (lf 1171471) (lf 3457325) (lf 1098968476817227812) (lf 1171471)) (node (lf 11068532857727317475340) (lf 900825483422752832) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535120437257) (lf 9371909854331165917228) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 96766552965134) (lf 7852564517) (lf 7852564517))) (node (node (lf 117110136283283) (lf 3473751) (lf 108863463030854) (lf 117110136283283)) (node (lf 3691405331) (lf 9371648630159615164432) (lf 3691405331) (lf 3691405331)) (node (lf 5436432399) (lf 7822284278442500816950) (lf 5436432399) (lf 5436432399)) (node (lf 1067481769849749676) (lf 747678907909849108) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14765236372) (lf 810737552788455440) (lf 1098986069003272260) (lf 14765236372)) (node (lf 9076626847213796245654) (lf 7822176177757792567324) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990909030104334484) (lf 107758045659163) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023543) (lf 828752495148040224) (lf 2023543) (lf 2023543)))))))
set_option maxRecDepth 524288 in
private def p39030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x394a9eac58921e14f4e1f890f4a7a3074c801535d89321bf42f284b48c5f128c28b935c8c5b18b4333862ea5c701ec97153cf8ba218aa9e6c5e7096949d62509274a7970f5c9e548ad8e4e184c2684401932622b21ffc3ff088a10029a5c22b26954f2e11693ca91d7042c47589cf11694f2e390806304d94f2625184daa78f01d426f53c5849a061c1e352c780f64b1a4e6c6cb101e26944ed89cca78700f404d801501ed4f060e581d71ead4efe9df93c1200e0a6c81f53c1853e0a847ff53bf9c8238dc14e8e30a77b08c402382589e8b3d147ab903d036a3efa7a2d3bd1ea6070c7a253bd839e06dc7dc53bb82be06229dcc0dd040123fe4de88fe920724f448153b7816e19a410853b58e3e1d1a9d9c2d906614ec638a8260a75f17dc33653ad815a03ca9d5c6a104213ba60658ee8851711c423a828aa75311bc1fc53a792b627744b3526f86622144937539b8196317247dd39b11f50906115803305f209029d2c15f031d4e8e0568118a74302b407b539f907e218a9cec36508d64e129cdc9dd13c54a3e947866ca70f05f49c353998d4a06ba9cbc233272b1cf4145455988d215629c9c6a10d021af29c8c11905c202b418f46c586ca10b424a46c38d8a1984361492d93d6110c49e892ca71f17643528626a71b0f749c5c9e5123f275c48f538989421c4426586890bf607fa9c3c68903fd4e16216848ca65b088c99653838d421af29c0c0ad01e94dfe2e987cea6fb27144a5537b8faa26b44e2c9db13894de61d7818890e321c43ce5377846a0b840135375879e09b29b9c469091921d61a188750f3d4dc624d806709a14dbe37f824526db1f749b5c8e1138f26d44e35369870a112a9b3c04d03154d9611987390dd5237604588dd26c7276c45553618f4a26aa9afc2df069925ce4eb8972a6bb010c264535b8012236c4ec8892a6b3117423f5357893212ca9aac9d912914d4e7fe902b0526403a9a8c22b0481049e093812d1dbd4d3e24c86f309fa12ca9a6c8b111bd1f1e3e3866ca6970e6437a803704854d2637985010e8d4d1e3fd885ea68b057c0c553438d4a084a07ec6a708f221fa07cc0f9001a03f29a0d3370d614cfe34284b70ae94cf623688192677222443e47e78fee1f9c37553398d664cde2419335933a267c49c455985be0d6c1a945538aa6192c2ac53338d0e1fbc431533188da21fa997c66104214cb610a82211899064e3458860831b16943c6922c814b217c43087c50e161baa003c18d001e064a001c0070006152406840a3814a002c051489980d6028a44bc0091132225a995c75f0a814ca6058855f01ed4c7e03c931ea64f1acc4369325a4c22652991c35b09194c864cc88cb93ae232a98fc4a30c4a1cec271531d88ee220298dc70709854c6611983ef05660a2298bc6f504814bc61198733055e0a1a002c00500024bc298ac38d08954c4e3fa884aa6230e141fd530f809a063a986c9d913554c2e0af81aea613113c92d53078ba219b2982c51525ed4c0e386856f09954c062b385c4a5ff4bfc3a3489d913a272297fd2f913594bf638a804f098d4bee4c98944a5f3276c46e52f78e624bb2472c1610895227e44f88e4a5eb02dc01352f386760cd422552f18de61d1c95a84b4a5df128c26e52ed8946137a975c7370e7e0d3a971c4a325c54ba6387877ea4db1a5c428878d0b2621b44b4d26d12d14b9e3ac879ca5cb0a2c39c873d11014b8e39f84dea5c308cc14552df8d06080296ec2df06b20d4a4b2c96513c2265296dc18302fa009a96cc6850bfd4b5e39d92d58946138a969c4a30e7e138a968c2330e7e0a2a967c9431163273c45852cd8de61be43dc52cb91f224664f08964914f229c48c52c993b62502963c73f05114b164ca897993c225e2961c8bf132d228e45189689303277447d497d933e2602450c8a112f9248e4c0899f12454b063468200a57f25144c988e2a57b1a2c2bd52558d1a495295dc91313ae234a95cc68f04014ade3a392b59282276c4d652b3810a392a958c9df0f694abe39a879ca55b0b7c1a752ab8db21b7c3ce52a98d9a1b3c3ce52a78f6e277e4ef89e1136d4a960c384c10c0d4a8e3da89bb914626ea950c8510d3a1e34433529f88660f7294ec0ed04014a6e11a823708954a5e428869d08be1e3494b8480a5330b7c18e525b90a2496a94bd25710d9496e3c6925aa52b1df4431527788b649da468c933117f277446848a5927204c445288bea527091c18c5291822e0842947c167041d4a361d3928b926624464ee8910a5131294253866ca50f0dec1d352858b9e1862941c3ad24f94a0603c84dea4ff0e1493ec2df089549ee0b681dc96eb085c1108b74a4f30cc422083dca4ef0dec1ee52758e221322939c8db0f4b276447347a38f461b5c3d25271926211fa4d1c9eb08fe24ee453893a921b229c4864895912a268c365526fa4d221b2936c9bd13cd49ae198926993ce242e4de890a920b2784482526782be009a932c5d10c01498e12682d0a4c327844ef525f8c96164292ec4270919496e22f869d10da4966241925793be2784498525581e20802929c45d24a311440f18483018e24e40fb88d7914a235a927c1e3018e07dc098924d91a2277445c524b8b4a121e34a86b2890b121c2188484a493078c33a8451043e07d235bc7910f6d1ad635b86470d69491e207845b0909) (ReplayFast.packedGroup 6 0x137c30f86230dba1b3439b90eb21e2508c85e88f1051a4d8ca1748f1836a1c8425193d71f9e01ac4788f15136243342809349256a26b47b689db007e057c4a090f3004d26c625193d71f9e01ac02184c70c5e1a1433690030a7e07249f6802691e34f5c7e781b50e4208b4035805f065609ac478892f13624d24866804301420b0c85649458a024ad2475c2b12501138e9eb803f1f9e4c7c87a81b50e4208b4379806b04da513c14690bd013642b408d813d02863c5476b80a9006a138c30484b5128a264c47789d304de1b24191832b10ca516225acfcf02be4f5c01f81b50de6126425a44e3836a1c8411684a327ae3f3c03584e30e6e43c419588eb04dd09b6390822d26c209b29e6c15f27b94f2e0368233055a0cf4143530d8a2e4bb27e7d4291f9d43ce9eb803f036a1bcc24c801d015a3b5c01a84b5896a4d742ee93dd21e5263e161813d013524ae32f84431256263a981c039279943de0c4801d01e543be03789cf8e6e4bb24a6c71d26c24f2a45ad0eb285e4f5ca148fcf036a00fc0af88b50dda1bc437786f321e643bc86685fb0942062c26593030ae2080245ad4291f9e057c9eb803f00d642b40da90db21d613d49ea871f0936239c1468297013642f408d8143027a4f4c76b8f1509a202a44a8894d1326273c4e988b5021643dc132945b10721b2487a48e78e3e239c98693b4a85350a487554118e1a504293fc46f24fd50b60b281ae9257267c49553d5a13650b49eb8f6d007e01b49ea90daa8bf0e4c0c7545d925e23c2a2dc32310ca1e5ca2cc7a321e1503e14b940e929308049a248e7845a126c473894904da13441e48609035d515e23a8210a8ab0f8c22553d5a15a0ab404d813d27a912ce01a80cb0965514e0d7801d02315146351931ca56b00e49a492b527994c9e34b9326a89f0a5c9ba9361a6c21d1a9ead3d51e29513604d800d02314f5611993d50b120a1c39c90f0a8974f5c15690aca893225c4a5428984660a2414383e325e54ee634693b8a88f265c4b8c9dd12e14f3624c86f3279951161559280a7af4f5c875544391a211f2963c49b258d1f1e3e3866d02ce176aa20c33d27454ebe03d92d28bf317e49d7543f893212d2a0fc22d04d9503e1168721283d4fce3ae940ea72b047404543f780ee08cc1fb9394a7ab0cf419f93f2a50308cc94052c78c1a1342940c3ef258d43b6058866c9ca701d496a48718bde25c44ee89970d591ca637893b48c431d644384607a56a4ed20dad3d50c0e1394876873109464a040da90ed108243cc41d90f50f7a188439490eb045a4f5430384e500c6183c1eb881513a226d4476826d051a06dc7b6943f1ca601bc9b1543f836a43b441d90f50c420f5c394822d00c6210487987bd21d6183c40a89d1136a23b4136828d27aa1cc430384e50a0643343838750a5034a047e7543b894601e431284e08c4343b49ea87310946181c272943b21351876342860089b71cc4264c4a3099106d69ea90ed0e62181c27284a3036a132603784de836b50fc84d90bd27aa128c30384e521da394ca20800b00f23f3c1e684db21ea43ac307850313aa06d486690f31eda1c1c2fd84c889b7510400c800b1ca643b49ea87310946181c27290eb0a06433438384c9098e1a1426d861d0c42206c336853d0dd5136e9ea84a321da181c27284da93ab0a5402c872913a951069ea860709ca4bdc876543fa1da4f5439884a30c0e1394a1dc07b09bd50e63968750a7ab436ca1c943b1ca601a478a90ed27aa50ec72990db0c0e139487690eb09d243348568707287b0b1c3a8543ba1b6181c27b90eaa873436c30384e521da43ac27b84e91ca643340218707215a0b1c04f813d1e2a1d449eac72d27a94fbe37e85eb0fb522ce4ec88b2a6c700fc050492593c2249422144db8e62136a303d0ed0c0e4d8c85e93ef00d63f3c0e190eaa7df42f49f78e52a86f1ef4a0354358e064fea9ffc46b04154f463a7809c8c0f4f4472990ed0c0e4fa625187310a3a137a4ead3750f7a20544ea88f0a7cf20a41ff4607a7a2394c876936327cd180e30186630c0d4f9e86d90bd21d64f9c84d93e90e56019c30583cf27fe4faa9f3c233056a1ccc14393e721594ffe4a8899313a620543de93fea86720a43165431807e50bea158f6ca85b43aca15c1c9200550a60de9002a7a7182430593d3035d509e25084c8a84b43aca11c1d52005508634481fca83f0f34136541189420124a08540792a2501c40a541d875e112a9bac22d26e90fb61f383ed27c1506e19e92f0a8331764315541787ca112aa0ac3230231504e24d83d7115a4fc49edd3db12a150462b884c6a81f0cdc18480b305d5503640c86eaa817016c9f554098a2a1d424eac92f13a926964ed89a50d95501e4c989d2a80b08cc1445403805e17949ae87d5113b22744a25401815a04e408c53ffa1e620f487b53fd845a01649bac72926e94fee3ac877ea7f3126401784b4a7ef1d643d05363908643da40bc2e70895204e9b189408d93205c3648812a7eb00bc9ae53e7a7ce0cf49f9d0f10b123c529f8c22d0e5609b298cc73326314fbe0e89002a7db057c7b653d1a7a243aa9f4d3e921e94fae24d87270c1613429f4c83721ed4f9e19f92f0a7cb11e4353820ea7c726bc3a353e1860e112a9efd2c912954f761dd818ea7b7264c47753d9862a15c407b53d7a7a2)) (q (ReplayFast.packedGroup 6 0x4bd29a5d34b1e9a3dbc0ea8f66a6974d2c7ff81c9217d4d2e0e381cf20092f76054803517b94cae0bf816aa63700d498d53238b0606d2495c6fd287d024e49580931dfa3bdc0de8f169e371eb478d492b9256024c0da85831f9a40040de90dca5fb010c38384c6a5cb160c84c529d8e421cac86f527588e2082a929d0b91ece43044a290bea14f0e1c0b54fd5856a01b404f4fd1a4a6429a5eecbdd26351af633486bc9f970ab4036924e9f93160c86e4fc58b063f324ebcfd11f923f2c7ea8fc50de6017c4eb50f38de6275a875c6a10419434676a900103d63daa6fdd0dd0d5640026fcc5870b06438a5dbc5fb24e924ae03792ee916701bc87545858d4e084a194c58321bd07be29f80b682b70f341e78fd482a3226c4774093a5fa00f494e80a301260542085c54926ad024e0ad806b25fa003c0d784710216024c875803f007a06d410886a125ca160c77e415ba53a028c97e800f0216024c01f803d036a056c0a841ed8e061d420adc06b035e11c4875821120021a84972410b80d6024c87592fd008643cc0da4093a5fa010c007806b036a024c5db9323035e028c238810b02b63c4c93b924f1e19056e2c1858721c6493c855410b823600fc01e8043005206d40858ec11e223bbc2a482111dfa198433481eb03fa15d4628410b8b0615fc2c290df1bf237ec76a90cb1ed642640548499263608b402f893f1286002445988b102b60564001810b03de07b4192832912552f76004893e976f01ac8684093a5fa00f40218029001e01ac0da828d035e0f2499180931e323c4c7608f11263624fc3d290db1e160ab47864093a64606d403592fd008600f400781af21a2024c01f85830052437c76a90cb1ed6048405485492636250c45880d102e605d45db8bdd083a1fd49e2532380d64bba868d2ef21a2437c27e90caa5fb01ac050929d80d606d494e932325de4bf2991c06b25de0b0c78793198b0642ea94ec1b5253a4c6298dc549269d4c6603592ef1dfa4c5e2c19000a1a313c427390d0a6071c3426352fda56a06d2972d2e524ee160c4da8f171dde1c1c38286ab1e22180c2f38dbea5cb3c4c86e8f6b1daa161c35581eb21c631544da94210e0a36fc2f490e4a5a3035401352b5a156160c78652a582be06bc23893aaa53b01ac94e81b50b06075478b529da5de075486e52958f5a4382948c68303f949de2c185811e3949b63338600a4a742c414b9092a49f0cfc87ac739050d43ce87990dd09ce433a879c4fb09de432a878c73f09c143ae39884e08f8f4a243e3428985560a224f0c50328052776115936e93b3115c92744b3893212ca4ebc721289d27562d2926c93a308cc97249bd8436494a44cc4a11131137603984dc91e300f4478498f80d2263a394c4f50e5126d6396943c93670f3c4ea49a980ce504a456c49b1159269e0b09378933f08ac98b499d83a24f024c9c685254907d60f181f493231a3494e424584560912121c22b048507de0f181f683f3078c0fc41f183c607c20f9c1e303e512be24c84ae89631264258498d880e49da137c22d04dd134624d84d084d708b4135498b88ea4a42434c85110d121be428886e90d72144435486790a2219a436c85110d924f6280930291b324f446c48c1927a23024bbc99f133925ae4cf897692c3267c4b5492f933e2582466c99f119922be49788ae9137264c44d4989932626224a8c99312a11d5e4de875692bf26f44af4957937a255a47ac9bd11e922f64de88bc82bb275c0ae495593ae2552489c9d7122523164ee88c491872774461489393ba224a4adc9dd12b523de4f088f69237278448d4929936a2742004c9d900111d5e4d987568d9726a43654927934e1b2a32fc9910cbd23de4c5865e918b263432f44439252110a461c92708850b7647b82dc82bb23140ae489391860572004c8930011226e44d8008a1b7019c9f850cd89ee502a85ec4a3278d0a2e119828aa15b08c49d842418df6090284dc4a52655400e14e934a9f9f11a49914f6d89424c6a175c23505d50a1e1198286850b08cc1424541894a1502130c23104c1097e118825e84b708c412d425d84620972141c2330505131625084c48997128426544e1894613821c8c2370721176e25385da84b308c412c44c78942131a261c4a109853c5639d943a9daf01dc98c49db846a4fca4e9c073283526c603d92d091d7128497e48b58d164a5244cc569098d12d6224844707f506d625a90db116a018478a93d713a612d49eb8fcf00d623ac14681b50e8626c444c48eba7ae12d486d88b500c23c5447589d3827a42b24a0c0270db60a1a475c941096a4f5c7e7806b11d606d43a189b18136010c293494191d612d486d88b500c23c549eb8fcf00d606d444c80a1026e010c01f90031dae43347b681eb09d607ec5fe48eb896a436c45a80672896426a271c2ad027a226226ec2ad027a027a25ad3d71f9e12d44759425217912d69eb8fcf00d606d484d90eb12820a5c85e90ad096a3c54a18898e896b3f3c84d81b5128242b414b90bd051a4f5c26e8517219a43ac272806b00be50ac7b6803f09c6026c478826502363b5c0548035096a042c459893e928306d49eb84dd0a2e433487584e521361c847e7806b256a4d247b689ad007e276c4a09425217a12d401a8ed7215a23c616184df8286026a26ed09b09464f5c7e7806b09ba) (q (ReplayFast.packedGroup 6 0x52478d84e511e2148490e92071e1a26ac8704f1b829201a401e809c9e230ae488486f50e8d23c6034851b11e248a25eec06911e346943d59241068a500226fc041007e00f48848faf1dda4c6c4a387ab113e490492191a520060d1409e91d305862f72001d229246e481c7888f410006025c04a803d1dda15dc09085491711000e9149207246e3c447a091a500be1bcc390800323a64f044a28747079a3ebc4d68ff925924be40af931b1dda137c15c910907cb00eca1f82430bba517a001cf41240e48dc91482c311e2026c8428eed0aee046c35583e50a924c6c65389430d8622c42458003042e324a788c28d05260a5c8d2910923a6010484281c91f5e0edc478809b131e0964776811b1e820bb401a80a90a924c6c96780d2923b1c8414c826a8afb230c48e83dc8aef15dc332857c9e1f1e9478690db003a4de2053c72b00ce08b424d87a526aa3c3486d84d1014e067c0044f0d8e56019c3d2941504d5181e379860726353c2e1a590f49dfb11c41fe4ef7935a4b242ce934e8653019496341078fc21baa002c10706523c4c00281b524ee3f2c7864ed588963b0618782e98eba0ba26fdc6b1118a265a6fcc38d26fd275e17386ea820f4c8c08343eb8bf6132a174c0af05d5041e002806d020e06d400282e900da493c6fc8329800a01b496942e980da0ab4083d2d3215501762358492800b01740028f0c81271fd42fe405da6460172047c72d27ed017600281b5215601bc2c392d50e6e42ca002c00500ba023c78b8efd065206d40498f171dfa1aac2918f110a3a3c4c03584df1d8215240ea81c91e1e3bbc98583eb254a0fc41088f1f0cc219a430585751b9d023e991809300ba148c28e84e5036a43748658ef7023602540478143200237ec76a80a90a92041c4eb81b5254a057c0d784710422198433486a70aea2cfc59d80271bf21d2405b82e90f393bde049805d0a3a001477b8f0a9e330e4c2174ef7a1ba400477b84de9e17024c02e851d0a46432c00284e5036a3b542a480a9024243748008107007e026c77bc06b13ad12c619182ed06e1041e76a80351ed643442f380d1259e12c202ec10700ba3c5a76cc47308950176083805d1f9206d25eec48b06e90f9624c805f045a2f720aac48b06ed041e02e80930a4e041c78c8f131dfa0554194c1bd1ded055603581b51dfa010c250927702aa3c3c47881c91dde057c98583eb042219a435383e51e35041e049805d0a4e00140da8329036a160c800810713af06f47e641078b0637e402184a100d6137c083815f261611c410886690d4e4a541f2c7590f461e7419c86dd25e9041e2c1900103923daa02ec1b500de01748508f0a80bb01bc0da805d1e321eac0838f1c82df0f940d7405d80de06d402e816f0b0e4b5439b90fc82df024c28b806f036a275c0b7858725aa1cdc7e981bd201105be03788f102de00fc98583eb0422199c330820127764d141dd85fc82df01bc478849900be08b42c3910525aa1cdc7b88ed9007224f409080a9127e250c00488b102de000a4ebc0930a2e01bc9b781b489bf00f426f494d91ee233a477c4690921041e39b92d480bb024c28b806f09ca06d402f8587220a4b5439d8737221a435487990c2800b024c3a78093036a041c02e82cd012606d400292b501220a34272851711de3c2c78886f3129a3c7c41c8f2091df428485486f3129a42d441c90b6800b017404981b5059a4ad40488097051a139428b88ef1dee3c2c78b8f110e421bcc4a28eef02be4c2c1e4841d04da063c2ee800491df0a3485090af21521c8402f86f3128a09b41e48fc726163d9202ec093036a0174083cf190b06437c78c80912209017608382c3051a024c272805d1e163c3c0318721281e0f34477895104da13943798f110a2e3c5c9638f1280bb041c04981b500ba4b9404890a080bb275c02e82c321721bcc048828d09ca2534863858325ae42ea02ec05d051a13941e681c32782433a4ebc2c3051a139428b9319079a435a083c10705863c3c78b815583aa3bf2083c093036a041c7e282c30122139428b92d713ad041e049809109ca06d486990d9065206d4972929d00be0a340da8107035e0f24874941e820f017c14681b502aa057c874810704d543ee23c88978d4e0842083c05f045a06d42c1828d21963dac24c86f300721d1c4d68107112d43a63d289ab0b06432c870c6f30e8d43668699317012606d419481b525ca024414684e5036a435c1e490d9035d435e02f826d21ae1bc42c190e510ae43a286cc099012e00749ec81b50b064a5286bc05f04da1bbc2c190e0a1a74c5c16180930122026404b828d09ca145c8699095218242e402f86f321ae057c0d783c904d9435e860872124a5434e14681b521a643e40ea9006a1a7434c84e81d51ff5434e02f872121a6433c37993c1079206bc3a3801d02be26b486b8f6f259200e49a750d380be073c86993c1079206bc0af934aa1a7434c7b483c9261542862c392d50e6e428286bc5430a8e03dc18a90faa1a709b486986f121ad434e13686ef21a6215c86c5317858606d498f931726314f4e4d593b4a62f3f240ea9316a63f0b0c0498091012e4c7a882c58725aa1cdc88253c7935a1d1a9e0c6f304d94ec696489ad26914de61e481aea6df161c96a873721a94c7e251934b02be06bc23892d5263e084436e84b50cd2) (ReplayFast.packedGroup 6 0xc0ca5a83aaa9772234a1154b98ce61dbc2d694aca96f0b6418054b5922623f2a59c8390c5952c62d286aca95f05b42f754ad8a6a1552a55c88b285152a622f878d294f1a7495854a58eca218aa51c47f12624984a3e54a184fa4ea2a4fc89b0d95527622f886aa8fb1a74a3e497d93d225dc2cc86ac8c3325f430c5461a5621ed432994611371526e210848ca933223424a5497911a51e2a48c0e129215256209847ea9274984a3e549181ae009aa47c367048e0b2aa46c38507851af62df80e90efa1af2a45c6690af152263869426a90f09dc1fc492392460f72a42c78d25614e2e445868110bd277e1ee938b10d51ebe4ef87ae910b1a7c44286bea9071ce41425481a4c221b2a3fc291223551f63c6886ca8f71a0c9ea5479a5721a3c18a8860a8ef091ca3a8857063551d612383c0a8430d6ca1054738ba218a2a38c0e5257151be13283daa8db14d42c846bd8d7a15e2a35c073004d51a63c792b0a8cf171436149218666242c490546581d20c72a31c88909254ac6958886ca8c3256c2aa545f88ce108c246545b86f60994221890b0659516623384230921505623a9414a89f25a42c5544d8d3a512e29a943aa8931e5c436544182e607d2a1dc86d12d21642a18c3c5285f112418d542b830a07faa14c7f110bd50963f7885ea8470d8ca10c4690925506e405886aa82b044c9d554138cfa1afaa07c36b0929502e2aa93f103f150260898352a8074aa4a1c53f38e660a12486c90d12d94fc64af88d492fb25f44f453ed8e26096a9f1c5410cd94f764af8554a7af12a42a753d581ca0802464c8bf11914f4e2fe9395809a4c0a9bcc467083612329b7c04b04b14d3e138834ca6971c2412d534984b60964366800b050d4c8e03c92eea63f1c2498cc04104b922ce28e88b2a62f1c1ca0452bf8076442495f935ca4cf01c493352ff8e5609aa97bc16107214bd637a802d115622a497c87a5133e090c48e845305b21c8402c891d283e0dec23092e59186241c19852d780ea273a495c5eb12553c2e0398f0aa5a71c843a352cf8e424d22963c04503224a6c96852b5924a23e418052a5808e0972914c71524510afe02582be87cb1c041f2529d8d4a084294ac7c907213ebe38a804f1f5d49de03b83ef2809494e0258713077a097a311c62325a9490e38a804f099549063b082eaa47f00ac02a9394a46f057c1db818ea453013ca13521d88024f8a44cc5131131481e383851f11312ede0268bb69133012444c4fc585523f12879c70721e50afe15f870923a70edc12f5109873644228d2c07925ed455e3809356a2131bfc121410b8e02042a882c51f0ea11d8e29e8762a10b0e141fe4ebb8e4a09aa001c0031d7648dc0e99084a1eb0ffc1e68c86a1e7145426350e98e7e0a1a870c3050895436e03680a0a1b3018c1e6941ea1af1c4c12f4ff9807613ac7fc8242a1ab0e1423783fca1a7198431550d18d9a0972863c0e90aed42a603580a0a1430b04020806d1f89400e384825c9ff34be47e9c9ad27693f3601d87011f9a0e644a3c947113e090a001c00323493f362f3943e9f931fd43014fc78e024d4495f943e9f8b1ccc3848fafa80a0a1c12f927f04b93d0638a825e9e3b24b443441eb8e2a0972001c00303d5055e188825c8063055c05480311e393c86035809a9e3b126ca2483289e37010412c4f0d8e42137e80186f525fd000e0019236814f01b4156809a800700fc0538f411e1a3fe4035815f0006487403084df013a026c272828d058e0ab415c923f22ae442437a88e689bf029c7a0803f1e1a3fe4001921d0292160c914400380d6421478d81490006028416181d523a5000e91480a71e82139428b851d247e000c26f4f1b814e027404d84e50a2e147428d82ad247e000c8ab4f0d837a4212776c06f27d1137e8ab8fcb0b0e4902053c0a7051a04f4034809b1dda455c26f80a7027a01a4006804122120a4c91f851d0a4a4874914858102320d149204eed814e0a3409e8069067a51325eec471089523c6020809a89bf029c146813d00d2027c01f81eb9f5e48dc0e49084814f07ac163923f17ba481c0538501246d029e7868bdd240e07ac15c9109058e48fc4788eed00661bd416191d3027a029c26f803f24523ebc80188e325f64d5c788c5430b893c365ee920703d6139404b80a697bb07ac15c9109058e48fc37a8f1b0586474c1569157027a01a45ee84e50a2e4874788806704da26ac1e68f0d1ff200744734bdd808604f4034809c83d704f403492371e3a3ebc0f5923f13a6455c78f92070072179c790800d0082442438080a300d2139428e943f17ba4872790c13d00d2027c27280a69e3f010c291809e83d723c47768f1b246e3c747d7813d00d225149038043013e14849149085025607ac3558b6925222e3a78ec13d00d200fc04d4f1b8e321c849e59156814f04f4034809b013a0b1c156923f22ae23c405387211dda007478889ad13564b24786931b243a146c9144bdd9e1a24fa053c8f11dda0ab48ab8721014e48a498d92c9135a3c42053c13d11e23bb415682b9221200cc37a915700d2027428d921d00ce3c6c05388e71ff123c64788bdd245123c601e813d00d223c4146809a91e304f4034803d1e3a23c404f4f1d815a04f403484e50a36148490e92071e363c34a2091569e371bcc9e948f1815a01a415691570e42)))) (q (q (ReplayFast.packedGroup 6 0x38d4b1d900eac7b50343cd887aac7701b4141560fac1e1ed2941c2df25060c62b1cc5c70b52464ab1bc19507b958d61bb9034ac6702cc1755631ab82564c07e562f8b8e16a483848818d4e11e4440562d8fb6271c493562b830a080ab14c79b0dd5589e1d6831eac4b20ac37555df8d12577ab11c0cb2c431674a56561f85c61d8ab0ec93b0901586e939941eac331e443da561781e20c72b0ac0ff112d584e1ac9034ac23208cae0560f8f0203f2b06c93b0905582e22e845b1a8649fc6cf560988ea0d5a0abc04702ad581e25b8602ac0b106424256038dd657e413f83faac030e14a3a55ff88920c7aafec321063e0b7c1ba55fb84720bfaafcc81d104e1baaafbc0cb060157d62078d9eabe701fc09a55f18aaa24bc4804efd870a3bf2af7c24705a957b60659532a8d31194a34532790a24c9a86cc72b21b14fc622b93f08d7b1a0435e4ff98e023fe2303c4f10c0d4f0628093c0aae31fd4ab855138e22544aae5c4652891571623595caab571a4cae2428b80f60a2aaadc6f12ab5550637f95aaaa6b1664a9a553184325502a20c69d2a614f6622a9440a59f0a5c96751058e0e4412085c03302153f1e01d8fc682df05940b7489380924f620aec1e502b91d5e42a875685bb0794449422f845e0b72abdc4572a99506e231941aa2af00ec8ab542b855e55ea97fc06725fd4fd628193f4925700e449546238e6e188a456c68928552216340888480cb019445655b588d64eaa1dac3b52b690fae38883ea83d7013c0f555eb8d1e217a98fc2c1263d4bf629192fca1e301ec87850ad809e42b2af4c6732bcf16b435954cda99a0beaaa6c67b2a99579635086beabc719ec24088d12a99521634b85a529095786100953f01ed577e0ff8201015a4b6aab8c385030a55c29d4c2712751506e34d941aabbb113c23e55db935a556aa89c4c30d1a544aaecc6792a1d56de33d95b6abaf1a5c358546b870e51aaaeac82307f9574e34986750d6157462d295ccab9f498443688690cae0f5449255cd844a18e435a55cb86d2124aae4c6b12b8f4c9443555c58c624a129a7c46f269d570e22f9468ab831a9c23c887cab7f14d433b865eab7b1fc442e546b869e0d4c056946aa85f10ac123942f28e956ee02685f9291156e63be8192ab6f03240fb540d903e50322c2c4790b0915be03682ad013d158602082b92b210f862b0856f0cd90f7e1f0843907bd0a2e39f92d50d4a0a2c10755278d32173ca938616ab6b058494a491d80b224721f2d2c925f20f921f5c04d07d556ce02180a0ab63148c26d55af80761c04a1f53c1852e4f029edc06b2615436619493db21b156b63ac87370f3956ae1d082428f071e0c40755a9896e14c2ad3d36104d55696176899eab470f3413655a18552565aab0c51f2ac1567e0bb817516dd22663868898ab3b1bcc9ab559b8d9a4feaacbc0472b2d4fbe0279590913b22749f755998e720cfc9fb55978e1e0c5c12e55958fe20f12ac9c7350f41564618994e0aad317ecab453178e624c5aac7c70905761d42ac6c0c71511562e02280f291bb23749a855898522022aac3c293036943a603d90e8ab0b23fc49b45458a8a23daac1c8210c4d560636a8026aaaf1c3402185212aad55fe4468492aafb1b4c370877eaaf71ccc0f655799106217aabbc7e110bd55d62409573a66a492a9a6d34d01a555c620f83c2aa6f012ca9b556f8c121342ab6c17318c1188639a8620aad701349dd44d180b61342ab4c3bd0321559e3ac9364aacb179c52b55638942128c29655618e1a555aaafc75910fd557636b877eaab71c743a3555984a20c62aabc567098d278637e89e0aaab4d5c409808aaaa71ccc1435551907a218aaa7c86f07aa0cb29a3c687268d553606781f6a7e3166433980cf03ee4fc4a9a554b8e1a1c2c2fe55498d4a20a40d5862aaa8f116c1ec95458902247c49a55438ebe19b205ac689016a19b2aa0c67528813f260c38fc8aa7f4ae40229506aa7b068c0d48026aa771a5c42881e30cea2312a9cc5d10bfd54de1de9502aa6b19cca5647e98fd21fe43755533810a04d2a98c2d92a5f0414a91552d88e21a940d5820eaa571a4c34b8db6aa5319d410e950eaa4f1634a92c8a312fd548e232879724dd548623881a70415547e33a821d2a1e4b0c358551d8b4e1a54a8dc675043a5466a8792c30d65545e35a81312a2b23044d055138e222edca13951181da080a181c66b0cd218aa17fc303086a0bfaa87c457018e07daa86ca43043a2822a85c5cf0c6a17c2a84c68f10c1541e34781feaa0b113ca5b55038e2609821aac8210d4621f21a8c355088e0d42a80c0b90ae953fe2e788f6a9fb09c41ff54fb8ede53e62cd94a8a9ef4ae42b68192a9eb1e5c19841fd81ce07f2a6fc68129bd49ae3cb926b10dd53ce39e8284a9e317640b554ef911a1242a76c073050553ae16c876f019e0c02a74c2d904ca0cb2a73c46d29cb221c24854e388d20d8c24654e18e1e0972486c331121a1642a6fc88f10c1537616c92b4a9b71f2c97b54d98fe20f02a6bc4290921535621983d8a9a701dc14154b588a652d2a07c42d281d52d61bd840904760e8ca5a8302a34f42dc8d394d18e1e096aa67c7910661533622083a4a9974984a64c46328f9531e17e82930f6153164828330a987096ca60c7130e1e218aa5fc0e7258152f61af84928757) (q (ReplayFast.packedGroup 6 0x32d2725ce4b216251fc73c4e4b9c960a6414f9092a8771a74a1d573f916a5d94600845108fa2344b26430ba33e0c2cb9f811b0fe222d4b69576788a250bcb2957658d1e4ae418a8862ae7f49fcb7b973f19315d3e1c2846f08955cfe93f974e86170c2cb9bd19f2e6d556633c8451285f05d40fa47c5ac1631aa185c30b24fe046c185942f2ab2467c3e28c992e7e360aaacc2df2ab201a4036834cae2316c4b2dc5c7204d50be23a830a8f8b5bdc810430ba33e596c3e290212e2250bc94d83850fe2112cb47825307820f0cbb295f904a20c2c99983fd25724d121d9c44907660c6abb2c44b061a0f02b6dd5c101fa1a9c39a96daacb7467c8108471285f5bdc64c8d271b0650bcb2d4e6d9cda360abb1c28322215d861a680212acd467e214919e9c97392c1498e5caebf05d4a85575d8996490c024831887730ee41db90310bd63d42badc2512e1d5c9e36d86e10f3951be1289726908f11ac24847b38fe256f43b287b30aaa1d0c329946f108d5d663fc877910b9467e4469499092211143f895bd06260f0273ec285290658ec3998e7d22d60a848cf5757862e0f02baac01505055d4e3c78c22aea303240f9574f8822360aba6c5d710361f943e7574b8f1a4232aaccec32ab2026aba4c38507f13fb67c781b31fd95d1e0828f08ae8b083c0388210ae87060407581faae83026c76196f9807e07ea77fd00f1dfe0cac81753a3a746082a761c03d013538467088ec302523cb278ece111c1e048473a43cb87963c72736c265082244423e2c7c5091a046c64c9021285e0e14ba09021285e0e1403b82870e6640ac1508e6ca85f098c142963f0e660a8481547c5891a349c58b8b1b2df2091c166942f1b060e141fd94750e5e1f14382968f0dd550be2468d272df2091c166811b0e9e36942db9021201e409c1e785cb206620cca1796890ada4a4ab7cc48d02363264b2d9021201e360c14a838507f239b6b7c8e349cb7396c736574187fa082c39e8073050d5cfe04284111c6d5cf6b9e829b052a3feab9ece33051e38c2b9dc3b108955ce648d88ce9e3b11841e783251e395cde08d8374adf301acb7c809aae6b0e241e05701ae0249a4a2456f984a25be2b99c25103020efab98c2650822397ab97c38510460feab96c5db2a855cae03581aeae5322f40995727807a0c62a37c7ff10dd2486490946eae4b003c0d7572380da5012b90c36524b95c7e00a80f4ae3b13943a3539780da4e5ab8dc03f078d521e0d39486918f246c46356e788ee5b9ab8cc5e523655c5e3b287b8ae2b3a0cb1d9122ae2711d493e571188322a0ab87c0eb06314a1631a9284ae031e5cb80570d905206ac1fe562b8d1258aab85c4832e1324c4b83d26128915c1600582829d7353cc4d8828300ee18b272dce5b05263ae2b81c5a302655c060828332adff116c2078480adfb114492d56fb833a202c1ef56f9807e0efab7bc419081e32324e8c6a708f22742b7ac40f188149e635380fd2b82083c10887810ffe065407f9278ade711442278c10ade322fcb2656ef8d36572ab76c78f0f464232b75d44303e15a8e62084512d455ba62d8878f0f695ab6b568868abff57fc1df5671ace22352b73c79b0f3259caaafc3c707861c3c222955f0efd5b962d88dceadc71ea409856e1abba5b7eac29504adbb5a4cadb56dba5120292b6cc24d077d5b5e11c83c0adab1ddc43156cf88ee1a9c94486eb2d0e1e6c1ab560b88a2374cb0596ceada7171cb68c5a920755b3ea2195b6ad9b16c4b65c5c720755b1634586872d8957ee65f80c72bb207c469d816d0ff6218c1e387652bf55b26223831ead8f11f4aee845118215b1622896532b6e576467956c388a256daa24c69d28915b06172844aad7f58744f5546b888a1124a3556bda4525aee331866b0af55ae611c83c6ad6f08dcb3a56b58b52409aa45c6612915094e12987f307815aceae7832cad6301a404f566f81e259bab57c4792c295ab6220832707b55aae1c3927cad0f045cb43511d84ca4472b54c1812a215a9e166806d05a95a9647f88d4ad473104adb8d92ad43308cadb8d34ad3f308c1328c00ad3b1ef444e569b842202b4ac3569980ee0a1ab4bc0b32b0d5a560bd8181004d5a4e4688482ad2354f410749d193a201cc44b568f85c6112ab46c66f25115a2e22489d6812309cc04882d0ad1311241e05687822a009ab42c52f0ace14b2b41c20f251e06ba3e7c3890f9d227644e892aad030f041e1967f80960972b3ec9bb126d59ee5508aa50dd523360ee88cd127159e62078cdaacef06143448203062e0f1aa28c82128a159d61c38026ace749f494d83890dd559c64af9620acdf1a341015625905a5892b36c273022e0d42b35c68d132207fc4c593b92cd305ec013566788960b5c180482b88ee20b441589d6accb41a40da82932029275e94d89d70895598e0239002acb31174b2c566180e65012b2fc20103fe01149d0565d91a21212b2dc265201d596622d8d1aacaf04a476356558712112ab29cc632b6e372ab28d5ff0789593e225929b05c61baab26cca72b6e3002ac3c20f042201c408c5391a722593403a852ea28f561c8a3564d80d24e42b25c3ad21c1592602484caa8a71a9c23c95c1041e0844410807128a5591e00e81aeac8b1a34838856d0401464e2e39192ac8715b42e356418d1a08042b69026ac7f) (ReplayFast.packedGroup 6 0x24cc4c0837320425bd41c28883078231ac11c8443294a0bf2256c11b1822217c34580f918ba032cafd410184d2308c0608c110202221cb9f44438cde1a2c62e80cb0ede22e2080d4e704d21fc442f868b18ba030460880cb023603e4337885d0eca308c635878f08d6123c1b8844306f2040477287592b361e7a080c28d01823044065934718c611943c785b114c229741c988d7116e23e44ac89b7026204d417f85550aa61ecc0818101010606fc0e58659095a27940ae935a91af030460882d92e6d110e1e0844b049e1d743bf42698fe2030408d81e313a209a41b9963f08ae031c16c96b92c160de46ef88630eca0c0448088ff11ae543c32696cb08ba110a6efc2d9018e115c0f1811b0cde1a2c4de80f91bbe5b2ab1fc11b13a20304134963f06e6339c228845d1106120c6809021126259e493096ef2a5a33f2b1fc26913a21fc4060811b268e217442f87650d1603e4b1f8cf3019257ee1b98ec684d32744060811b1a4e32fc22880c72ec20dcc76380f90d16220cafd8d43126609a24e8c88d13a1557e33d80c91171274606097670fe2046c9a3885d10be1d94330866f0d1658fc67985b101925da4680846d2662557c2478759286a05b41b8877f2ea2093c46a83c1117a0e1409a807f13a20b42bb4c0c90b6203049a38cf908ca1e3c0ba9751119e2354930895f13761ecabb3c88d2ec157ee0608cbf08ae22fc4c095faaec3030465f80c70fe24d1c42e885f1a761d94337868b2bb259c469a563f88ae031c16c963f2eb75a9418056b388ca2414b59573fa88231aab9bc90529e909a622f848284cf09a4133949ead73115c46788f903e25ae417d560b88ae0f041e1823902da582ab56c46124c2246cb568924ae3f2224b0856d786f25b5c17d560bac1607c2b5cc16d2d715bc6034809aadd302140ec56cb86f20e1449284611b0553d6232810529e95a9e23294f48b6f16dc09a535ba6b6090ab51c6a50356084ab39c46108ca367ab1fc4572bb2594ab1ec8d713d1586613182caac175a9417d546b853a446a8cfcc6b018e3402185ce5f1c920a7473340c1861610acb05830b018249fc34787f110c61dcc3bc919f28ea51ac58d963d15e951ae1c38445046e0b7c1ac975b048e0c64b51946b0e5a59cab05c30b085603043f8830b233e51d411b8389070a1a3c43187730ef21d94af588b51106582cb2c9619157a2d9c59f92890f1e16c434892b0ac3359643b286eb0e9658fc2428931126e49844dd96a72d96374c2d89618ad971e3c43487ff10955a9ea3e8d42ad47036c18a96a7004d58fe2078d931b3e16c4a54563daeca58de2079020ac17349c6d58d831b7216c4230947f8f1e529aa30d479206950be3539288a087167485849898776541a060c30b085603043f888b518ba16c48cf8c4d02360c2ca3a83852dea5b2a060d4610ef21fc445a830b023603044c4842b05be091c1ac831928ea4f142228389270203d4bb092dc93130304185835905be091c18c87f10856091ca3a83c7070e50ba060c30b085626242ee947f08a21fc445a830b048e0bb41c99475078e0de4222838502da596424189311266498448d88bf2d465a840f881f50182191c20795cb20863ffcb0589dd0d4e1ef4b1b820e931351fc22887f1116a0c2c4c488bf126610aca3a83852cb2120aa3fd4610eca1fc445a919f0616091c6d5867b019259c4ba8816d08560f1aa30c7f10616218c343842b048e51d41e39689070e0c7ca17c04503154a0e46a88bd216304140984e0d85be0d6418d48b98b6211943c794608f8b1d0c16843b98eca5882185d19f02360c2c1dc83750f8a0ebcb8947c58236467c1dc830b285e42c41ba87650efa0c5420283130fe222e43b98779078a08dc2228e0d14c63174b3985b129521f14441963c9c1b0c2c8cf811b077250bc85883750efa0c5493f87f1117210142288e0d126224cc93088bf2d462624adb93470d0e220c3e28601283617446e74e0da33e0ee4185942f21621df418a84050fe2121445cc11b193231346d580850b6219ec06481351c1a4a0c76588b90146148430188bf02da5d42a17d50707765d92858c3b921620c2c202919f02361fc4ade9333116a218c44188430cc219bc94187c508ea084422f85c70b52592c19e96652e7d4a0e64c8c4d1b6236ac04281750b620324ba8924da49a04d2858d7370771232646481e0939319e4a17498988a25d9c33c965287730c2c1c983b90d1e541c92a88ad25720eec43190310ef258fa1dcd0b105be0c2c202919f072651fc3bc877d24fe1fc481896e9077227243e28989090a300449984512de127263f890310efa1de41c9847711064a0c9a3963e9313101481a84851072210c4999033205640a445f87bd0de21d14b5187d7101627244c4864487730e4c2ee963f077142c6185839328fe1de43be90b12a0e22b495c83bb2c7e40c2858d0b120690ee6bae83190772408ab1fc2ed061e0c5cbae8ffd20461bfc01d824511c2271c3ef85e5205142c68cf947f0efa5ba4185841f080a1fc481887650726220c41c8843090a1f14819902b205224cc49b89350f7a1bc445f89bb11961f5cb5190b1139202144058745131258fc32283d70bd20762b74c11b193231346d58085019238d47638ec3007a5c7aa3fd02d0616046c3f895bd116a210c81587ad2cb542c663c8ca72dd2))) (q (ReplayFast.packedGroup 6 0x36d46c183792bf55eb622e84651b7153d641a885ca9cb53d444394e508d6124cb52c11b085a0dc2aa6d4b72d4a5532a72c46b29ca53d6a7a97ad18e15ece216848ea9eb53d4bd68c00af631d943b7819318b953d606080c72f5a320463c8cb505b2214423297ab29e95ebeb398d1b08c6350abd6c42d111a211abd5c45703c622fc4c088c303e20e561ca82fa82a3019c0a892feaf531d3c16957a5af4a4d3abd3c47310464ceabd2c44927515ae6b5c88d2a9eb241ca7a57a399b6101c6735791880e367abc0c40b082a360abb5cec91ea643de02290f6adbf496c63556d3869249029d6d3ad1ea1540e0209502ada30fec131832ca75b01149d6566988c6202c9c6941aabeb0e2c22555978e12097a3f1c38d0fc64dfa19ac33509690cce77193bd216d0cbe199843b065d5516aa2898ca577115433c817903e94a9645f89332ef14a2e01f81889e83013c7a0495991a6244c1d1487388fa4a2c1d2482b9056353c2098d82905710242068d5a897711a41ad848e849f4aec1d34155801e005c04d4101863a0c6c02390d68183055420f80c109761a3c080815508de0e1440b929b10e609c495283fb12b21fc41e0824f1056207441395f92cf62c6c9848b6690e7030425d868f02aa0e143f8979a8977055420f810102aa11bc1c284bb275209c41fd87f107860f04118824f049a4d14343846f102e565a415c873251220aaacbd5f929df129c25085fca54b0d7c9bc44bb823603040808155070a11bc95284bb06ee3b1c9cd94058fe21a2cbcd44bb823603040808155070a11bc9bc8491280a1a2cbcd8857070a1a2cbcd87fb08de4a9422592f3066e5d24bb582110cd215e42bd84bb0b915016080815508de046c060838529de4a96bc892a48fbf2624248415582aa4ae4347810108ea030408d87f10fb259e443187650fbe565c21595f5280a15b4b68540582365b4a0aad40502aa4c1c34594eea80b50140aa80c102361fc4a77868b10c61d94acb95f5090a24c493096691d8e3b242158376acd35e848cf54ef8182046ca775405820211d43ec41558236030407c868b020211d43f887d910be218c2b6940508560554b5a540588ea5e04a02955b089603cc9d68387002a4e6610893990415565e6c1977d1b7153be9cd89cb8b8e16a4765489f99ce031c62647df8d1e0e4c3f895eb10c6565c1bb97811ffa40c442188390dfe40ac81490330f7a1f5c4e189cb26aa227cb6f8e35005a59a23ecc42929dd1b1e3ef86c70fb14a96b6092a4af43117ca3e55f58b5252a4afa56298f3258a2b92d7952e4a03dabcfc44f06015e76005818aaf3712b4431576ba68a5daaac5c3c300960f02952d58b25495e6601f82caaf2f0d341a9972726c95e5600a800b01ed5e4e010801301e55e46a02844aaf1f1fec34388628adf00f42b75787a1f611d4bc38492af1b13040c392d8af0711d4bc1578b8d0a15ec3358604af131e345b35787868a03f2bc2c5a90b9240eabc1d741022e01ac10554a78eca529abc0d6f706ee4082b7bd6f71b06104464c577f8cce084abbec463294d5dee17280dd03dd5de622d847caeef18ec6da577585ae0d5abb9c5d12ee312dc96c54a1834e5282bb7c18104af095c1e356bfad7e21b2bb6c23504660d3abb5c3bf24d60972bb4c80b10dd5d9e1c287f30fca580aa53c78d0b52529abb0c5d12e7f1a14b9bc4b70bf95c360d381a1004d5bd62b996d980ee0d32abcc68524c9556e0228047078d501622482e501e60114b6c457386a60d3439c94048203040420f8572a6331a2c983c7f12af1390634293069c63390471982931c613c7600581188ae7040421585729dbf03e49cd8ec68ae73b7c06081010726046c1b687f1206215cc95c8ec727361a2c42f88631072210c3bb903320561ef437887d7138a26b498c8f1d1c694c66051963b09ca556c98c93528ae70304080811b1dbe0db43f89031072615cc41c8843205240cc81587bd0de21f5c4e189c526aa26b4b6f8e350a1a0214aad56df81463b0c272805300de4fac81245738fe22624ade885f0ae603e29cdd39b182203246794989931257aa920c0b324813c7678e80c7010a3002b6bcec3007a00540794f1d810a31c276fc4290201384678e8e11023a049476f56a9adbe5b2ab4dc68f2a125b6c3ac80fcacf31fc444195eaac6f1a2c0c987712db54e6e063939aa90f1a34b54535b917e543a174c2651eed040608d810105d21a9c23c969b257127460c096d885d303049ad81010d1e046c3f8886306e658dc95c8de92042379c05c82e914ba59ccb3c82d9290e113cb6589d1126559e6b3c8ce6ac6f040434787f110c61d9408d935b01820dcc65f8d431a4e117c22796cb1266260477296371a353b961c28ee4ad97113c241535b911a4d6ab5cc8cb03b958fe3468991277258fab34c29f048558feb3481feac171f440b6950aabf711c4b86559b96762cfc01354a58d36202ca0d86350b9e067430c47b38fea1a243d952a5a4d64a941df5487a88236e29adc959020149ae1df87130785230646081349dcb11c445b4ddf80f206ba5eec471290d29761c28bdc93a32604b6b88c292b31fc4af548d783ba22e60b69506916f0f04225823905ae0bf23d9c18524c912b61e0870f2d01110e34e926a84d30ba422541018182046c3f882691822308c16c8101189a5bcc22e84ad0906) (q (ReplayFast.packedGroup 6 0x5f1e2f583a11ae15efe23a929b05be112c1ac8271084a4d3c1c592ad2f7e5e5abe1c2750f39092e08b811508ea0b7c125824901ea009c1c797c2af8b059410557c385be09d41a586eb0eea1d8a1c7c38f08955efe124803d05955ef636e86e30f395ebe372802507215e5eb939686aed3059410747c98f924a54bcb800f270156a63a795a8ae0f11a41ac9384a937119ca4d56ed88a2120ab6ec7812ce1594e22a92bb2ca55b1e34d9768ad431144b6e40838f3204bc06097072f5e020c6118d0d1a36349c2288407090224cc45f96a1257634ecb56c7ef1169020eb8397af0f3204bc060808318d6367c6bc8db908a2101c23e8933117e56dcbdf8dd281075c1cbd787990182020cb5680c108a2120c498893324c222fc22896c727b2191cae5487386f6101c43956ad9866557e226925a901305dc6314083ae0e1e64b76878f0182356c6c1837b189a11540f18b19162a214409782ed02e65e04bde8dab019256dcaaf85b1119e2354469876b0ece5ab445e89bb1226202440181350f6e0e8c44a808311b6267abdec77d116a4ccc41f80071ea54f3e35293ceae0f1e6409780c12e0e31ac6a18d791b725eb4bdf97bd1ba55efe228877d2666376424188d125755ef66dc84512f795c1e3cc970718465bf469357078f3204bcbd697072a5a5eb406097bf186635d422892592ddd5efebd6844d090624c44999261117e5f0cadb92bb2f7e1fbc45a96ef1b9d5efeb778dd4ae0f03046268d5b2f7e1df49998db12e0e4aeabe1d6ef18cd5efe0608c4d1ab636ac22a97bd81924a0e94195b6af771054a2193d8ae0f5c1c46757a3846208cc16652f1a5e22132b71c423091d1e663cc8c79025e03046408c0108aa2234adc8ca72c9a0324941c5b1250550963439424ada311041bc96d0ace314d42ce8590ac2b1e343c88d42849f05e412740ef849203bc1904799a73a04ba2afc19d2cd10bee1c583fc825f04bc17d8c710abe220c060961519ce3334608845515422a94b7180fd2b821e64b0c8cdb08b611f449988bf2b6e272c6795615910e52f22afc2fb0abe34040608ce7199a30443e2c45524b5157e44682fb025e52f463842fbace20bec0608c3308a6157c44196df18990bee2af88832ce20bec64c845724b632d217dc55f110604bcb3882fb0f8957762d4858a937b116c22f8d9e8f8b11d4bdd42fbace20becb0c87c4914b229424247c588ae0304bd1845724b61f14ba984848f8b031c22b89bd12650beeb38812f2c3216a40608d5b04e2031c22b8db9084a1e34aee843b02e607c446a88bd11fe26ec09a82fb0f6e01fc11c87c4abbb031c22b947d13c626f645f97be8abf157c60080c708ae59c464c80c1190204bc23a89bd191a116c20395dd126e22f42d4925b0262585465a49bd8abe3004b3884571932496cb0c8cb48abf59c4097855f13793b7e08d8ede937b26f481a49cba9ca50324dec0c11866114c626976b2dbd157e2af80c7023603e44e5455faf7a26f4b38855f025d5f0692d8d9e8abf1a2c2d48475018e5eec76390270d4e0d542af898b2d055ef609789bd2ce211d4bb597bb818e115c06097bb1b3e35e46dc840708b605ccaee88d103e15eee92d80c12d8e360c231869d0b521e340b981f1119e235493088bd10de04c440580ff253a36d2bdbc3e10bf9539634594e4af57115c92d49cb8236272a765c5c71d9526f64de9034af475b1c6bc5503859a540c1695753882a36e24dec12f018e59c4060811b2ea65dac4de8d78aed703f41a290fa937b58642128db9082a26f2ba9c11b2ce2031c22b80c12d8e3b4c87b81731ec55b1e92d8d5aad47209c0835671911a04bcb3894bd180159c609796a3297a031c22b8ca72c9a19ec3b79670ad470304b5194bd19015a8e06384572f7e1a2c42f81930eca031c22b88d511a622f447f891312e60c0422087d108d21fbca5e8cad0b5205cc33c950b02620e9c65880ff08165a8c64654bd88d252f2a72c7770fda216a083c68b0326217c3b88777020d04be0978cbf29ca5b1ab71d6192f455b1e673845d0182333460884152d8e24c44998919117e4f6432586470b520414b70c7910b215b163f7885a937b05ccbb5412fa9ca03044de812f1866308c62682d908ba4eb4aee893121f6241407f83310f02220c07e53ad880e5864620412f937a539408d83730182031c9d68c811ab6343422e82d9025e101487d96e12bba03fc4988937120a22f4b718330825f03046868d5b110603f43c096af05b211740638457018204bc19895d92d8a241c6b889810fde0c043b2885aa75b031c4de94e502360dcc9d690faac33220cb0853ad9d8e05cc9d6412f85b2031c22b88cf11aa241445e88ff026204bc17d83010f5201fc11c9619065d26f6a7280c12ea630cc6ad8d791a1a115c22e8483137a24c432392612b955d4ea7284532f561014bdb8c2318d63134ba982d92f5a2144bdd847caf6f114cbdb80c708a65ef4bdfc17303e15ef6bd682d9080a233c45f89332bba32646dc84250f1e2144b598d82af57114cbd58c2318d63134ba982d92f5a214424197bb9262498448296b32dde0cc46208c6701fe5ee623896a2af57114cbd597b79a4e5ed692d8d42af57031c0f1845305b25eb4bda950f0c8e1934bd589e31266120cae58db8af6b5eb446788bf24c224cc2418db90f1e2144b7796b3124a) (ReplayFast.packedGroup 6 0x11a4af5805d2a0e5e0c1da878d08960ce472154358fa2114c6468cad06f6102c0bb83a7122a23fca8392b9076a02e4b3353ad81864e3e08d887386e201721edc4672dc50b6e3c782d928b5093e6088cdb19f20dec12740c3851a030a13cc32b224509a622683a6817b0b6c05e83008187030c23d80c12a8a35e4ba980c32a8a03046bc844d16c62d9c04195eb2a121f443f687e104f24e3c6a182692b720b7c3b98dd30dd616c43a582752bee26f46cf847d10e624dc11c88bd06320b3c05c95f284d35424af587d1018235e42268b6316ce0f6c3f087ed286a09a4083538f84f25424af587e10fda1f440608d79089a2d8c5b3847b2f5a11f4499898112224eb43b986eb2bee4e3c6cf55f78e961094afc884ca75b54243b295eb0fda1f443478b6316ce35e468094b70172032c1018dd302da041c1d3826906f6367a13cd5eb0fa203046bc844d04f20f6e4de93ad1b3d09e608d80c104f20d6468095090eca35e42268b6316ce594c21d962307b6258c6e989032bed594e08d80c104f235e4226847d1266256cb11c3591a0250946ec95090eca2d8c5b383db1ba619dcb11427988f609e29c7c37b271d5516061954501055936226844f1999584e1c5865caa8b117ca81d4a72a1150d62378271084a09a4a81968b286a0d3aa0cc31506e54eb61bd847d126624449c7c8b9074d38164988dfda4c25e822d5c5ab0269379e0bb950a94fb0b6422988c2921f01fc0ef47cd8f2e59c232ec425275109e6a3c837283cf102c1d341518f461d02061c0830182030c0a881e5833e57ac34781e508ea0b7c22583b503fd07966dc8d270f1e2c6ca8495eb0e161dcc58b868f2aee1baca128d5b1b060decadc8dab0b62046cbc092271b6a2094a3c81e509a61cdc2e4918c83cb4e3c0b4d5072a7e063a0a8c083033e030ca8495eb0e161a3c3b98b17163655dc21295f904f21baa061c083033e36e4a848a7d02d2020c0cf811b162e5424af5870b284a16a43c6869d08ea0c8c0608d5b1b060dec2318db119ce114c4288b1b16322c543b287d12f0205dc91383a70f9a36d44878915020e1a9448c88ff04ea1d2c4128e0508960b5c6f38925060219740f281e71bfa030c0a8858a9c0b4a540b294189bcf0b5c19c89251c0a1d0426985c882d303046ad8d8306f636e42318ce708a621443b2811b1a4e0dcc16c92b91bce05a253ec19f1b722c5ca8495eb0e161e3458d83db0f9b16a408d877f0b8e1d6483543db884a041cb5182798e962132134c4250e9609e416982cd008209820cfd5092bd611ac42392b92a0e124c21083b506be0d94134416981724ad2097c98111860e5c17e40bb885a1242041c083110604bc3e680830b5205a464c8c0108a229f40608c81150211dc19180fd2b8258441aa87810ffe3234658845b06f6101c34c927908fa06540cf8931126e161448c891b117a03fc2c983db026604c401580bb02a14a0e08d85c72d6904be0978883010504be09796130f9949e620395448f331a142bd87990af1093e22a824f25751f360b4808301821f346198c23189a4eb4b0c8c41089a11744d4c47d1262246c4828479110649e23e6c083025e05a406087cd1a1a356c2288f4b13524a0c6b547cd81061f34b0c964d2cb2115444194252d26594ab26c12f1e96020a4acc479253625644305547a52a4f4600e9043802e04623e6c083025e05a422a87cd2b6e36ac7a5c8832b711f36097808302d2349c44188d5117a56e46d580c920851e6625b85c882d304bc3cc82df010611b4060844b02d230043e68c8d19021a9c236888906aa4cf46588391033a05cc0b081651e9505a61ad8168a71b102c1ee49598ee65b6a3e6d71f0105123e22a817312b24f620b4c46d11125eca041c12f010605a465a848f1b7203046bc8c6b27a21f346cf89bd080e4e323e6cb6316ce1f329e8c0c11af2115495d95b71bb25ab46e9538d818235e422a94428f9b0b7c23a844b06b24d3cbdf838b06320924b4347c58f9a17641c8448f82d2020c0979707196905a60418169091e32640608c810f8a30022f0c77d020222d2247c12f06b611d416f844b06f203046408c0108aa078c428888d091e56e4a128173080a329cb268cad0cf6032429a859d119e2354469869d11ee257c48985510bc20e9a9c0c16d07450fee1c683faa65f0dec1d2523186b209c423792aca45f117cb5f522788c65b1c405819d271948461bd922ea297373c0648c66935330cc0648d6a8f931724838438f88ea1b74371879d2ed9092e9e882ca82d3020c23a812f06b20b7c225929b04964a6418c877304921f240b492dd2f860d320b4c0c108ea0b7c22597af0ef21dcc3be929b06b2046c08a96870a82171c2d4838f02d2059437582750e964ab4ad687351352216433686a5202a41647de906f0c260f5c6cd49a9a84a48c48a58ff7244e4844bae89a909d647da3e4c47506b20b7c138934f07165e5c956424b818211d416f97bf06b2092c96e834d04ea1f243b9879ca45f101caa347c985be11d422587c9265e218a3e4d7c52529092e08d97bf08ea0b7c22583590182092c95692ab0722003c0b28161270256e445a883f1e89092e060847505be112cbd7929b06b2046c13a824b1c1a1df43b987790b8e16a49c086eb0f9206d402480450f9a48bc42c86051eaa41b4be3904aa45f509491791f71f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a3c431577d88be4c9abb6c0b308954cae2ea932aaed719d43398b76aebb08644fa57539c6a40ac14c900e8fd70e243f55749ad2a07fab80d70123f213b4909570f846a0c6ab84d7011d325c1e2758ea0ae0313e428291e4adc719cc3388da69a6319cc3388d30adb718fc5e956c78d1e597a382c7050e120f02b62cc4f1b5a03245ec56bf8c7e3192b5ac63f1a79595e31f86391b5d594633a86730ce23162af1c04f2ca157263398671166d39f622b95e29c1f1fa4431412b8d2e5722093d6571cfa049c0958e0ead4b42bc88c82911ced5a8eb5b83c3078208c4b4a569b81c6009a995c38726551fae3f5937eab0356042655649917e55ea8a6d20b244213e4755512b8e1a130a860c70d2c91427e0378041013d3b6602096b09d170e1476c4e5780c6568a185ce57213e3a2c149829f0615427e72b82a1052e0c2a745ce4d0532425272bce571d160a3c14d830a9d1744ac1488e8a9caf430484f82951cad43e687c914d05260a7c732514d9caa0a6484e50f9a1f23abc148914cad231aa4112932d04322dcab28c049009a5942b3ac4490789595e81396571c69599e03880732e913b8694d96750895195e77082f9215d195649886550cae2492b30c419081e2e0ab29cfe71cee06cc7c4564792ee1ad2b1cd1671cde07347c356378d261852b1ac0152c8d553634493d4aa0755ec46896ca884f11e421348fba96e23ecae5545b8d0e5b12a29c0cf0ede5532a1ac76f2969030e061821285b7118c229885105b53d9611d8f6483d707aca6893bd0aed4eb611d90b6823f047c02e539b86f629f29b7d3bd26de07ea970c44b07c60d32947c689040149e62128271096a4d3a920c07725c1030e736844a8107030c8cf808284930924b87519f88f24a6cb4d50d788f258441aa81ae9cdb0fd473643f188b649e208fd5c1108e11e4353820f07e25d1487d80fd1cda112cb6993e103f60d5498540838106047c9964e7d824e39d2490ca5f04362c5a08fc083023e030c23684912842124c1b28405084610a49cd8e7d233e4eb41bd846104ca570407e90fb0ffe1e0407f89208107020c81a500da1ae097c387885c9e3b003478e4eefad1e564a76fc1552e5520ae14781b48107020c14680c3023620acbb5837493970e4422548978ef21fb442e482b8186047c1ad811b2c22514a08fc11f265a020c08f80c1139620ac08d828d06ee030cae080fd0e6a225c041828d01823b7c81094e51076096c9a9489788f2598444b49cbac22030a213d29b2c6d0f9e3b889ca823f030c236811b2b8203f435394e721f6124c107811f2da60f9c22584271cdb05943e5430f9ae218d46ba411f861e047a3e6cec704761f323e5c7cb07211f369de8ffc87cf5dac1b8430f87ce0fc422583490b09047e1f383f1089649042c240c38f9a0c3c06187cd023e340495c80b92a0e05b4a8487652bd61f441108db9108e067c2028989196a0eac6bc47cd823e030c10a8c6a861f56e4a3c900c83cb1a7408287cc823f047c22f80c31dde540c996411f9dde047ca1a950925720c3caf59507251e0ed422584751a4e1e3ca3c87f103ca39b2947c47108960e2c1c288fda84a05a208fc0c31dde339ca1a95eb11fa541c0b692b9017258d46c1811f076a5424385868f28b611d440b878d0efe50943f8856302d2356c947978106f61a949138db4823f118c3e8811f0fe2356ab1ad4351dde2c5c58d811b08e24ae4af5868f284a1fc40b4801d002e06841c595e12746082c22596a3068e100aa1aceef265a030a9c7c23b193123f63b2876f032636aa08fc45306f621443c782d9296e047c47c88fd0cae4984482891310de0cb41e783a6823f0b641bd845325ca047c95a4eef9dde469c0618eef2842467c235846509260d94a2c94349ddf211c777938f08d2124c4c495072bd6108c1da844b284a0cdc0b4815f04150eae11d83aaa71f046c02e819f06e13bbe0618847271e11ac249963506be4eb4b1c94591cfa10a4a12939b27da001c404823b296a047c777878d068a3dc2b1cc2152f6158d623584932d4a211ab17c6870bf90eae22983aaac47113ca5155f7ae1211fa4d1c9a32835512e231869d0f1a512aa2dc2211a4d50d673e919f275a0994b805269a4d20cba9d6c2151801109e2138490a7370854619538f842a30428cfc215184539f610a8c40849f1a94b4840c3a33e39f48cf824f018632d40608d7918d61154adc8dd30b6256dc06488d5117a54ca8cfd19f0182093c6bc80c3196a340411d811b0b5254249f692b92c8606d28cfc24f018632d468080c11af208ec8cf95f6849f093cadc811b2c5d4a0e14c9122a34f51e402e500d823658e273ed5b928f24a0a736cd27193210bc73e8e6c913f118cb63480982e62022127c24f0186046c23d9634849f030c060824f1ab6227c9c780c11902046c042945928b5227e0608c33284a35c400381751ec50cce11d900c849f030c060811b049e0ccc64c837719ce08ec8d387652a110cce06180c1066654249f6876528b2403411d977d19b50cce0618c712bd65424a1293ad0eca11a4a2c9434849f030c060811b0106093c1bb8ce7113e08ec199424f8106030408d96231822509467c817928b2336c204824f0fa2217c345939b01f2001c76256238186020c060823b201a4fb69f694d110b957de76993bd2019551605c92b8a8b7) (q (ReplayFast.packedGroup 6 0x139474a84f51d361b4c3a882c503aa3a12755c5011d453a5e7558e970942128c8324eab8942128c75590658d7220ca830c79d0f1a3ac2755c4a30942418474c8ea109ce3aaa830c4a30942418427984ff23c9418625184a123e213b4905505791125712809d32103b92cde31f8b36a0035ca44cd46bb8b02422a35cc4a5094e1ae435d866c91db139436d86d3094623b480990650ea220f4146870310864184831905b20721ef42818e3b058240041cd90d8a02723b4274901320f5414e9399108a02723b427484ed09ca1b6c3698703107a210c71f907720f240f43938751051a0b0415a9005202e00ec03383cf2c364422476c4e50db61b4c25184a120ae41243a8883d051a1c0c421905320aa413481b87bd0e4e13dc71c82b52026019c1e788ed283d60760ba8f5691db23b4c06c92921913a5ec0684a309423a7c74a84ef1d2d3a7e27d84e91d3d6036281980cb037265c35a55838946129cac1581992be153ac0bc997302b1a54358581388be1202c08ca2101822b6a50ac5b914292d2631c863f1691603e35092888d3f1a7c944580d8946128428484f723c53f9e8cd86131fcd51561f49454aabb1d643ae8352a6d71b34aae50d98dfe00ec9b590d8ae5f01b49b1405580aa0494285808aae335cbc0208743099a5c64293980d00d20282c06d7191e7a160c8f8572f857245dab8cc14922ed237602d802d11b939e6b978e78a38b43041f582028df31be48e255a1ab4241cc83384f120b55ae6b5c8fbb0c1e418ab5cc60d0c163f0ab31c5831e115686ad0906909ea4162ad0c50709de41729d8c69f0b9121de43b879ca6fb00eca1f47db8f7a4fac9be87daa6bb4ec49ae509f8a36052484f51c5806a4712ac4c3c90c124f6aab4d2c50d5d52ae11186aea3a7012c8e953fd8292028a9fcc29527f94d5e651878f18e94cee996969117ae085c5be5237a8ba09ba3c9c79313490e763de839ca3bf012c91b45058de614149fc404f809e55a28eac7a7000500ae0158129011534be3c68d2ea38b15349ab51b3904a189a8cec06d00820a9c04f5185ac6a561a8bdc6f309d64ed286cc5e50dfa1f6a864c60b0e4e20521cec39d11393fee245836e9fe338c414f82991ff53ceeaeb93352ef13b9e0ba96b913913ade10d95b69d531e3c9934e9d8d0252aa749c46d2675391e350846b041d29c614790d8907701ac9b14833906620ec7544987858e4672381c9870e060b1c2578837233a075481a4a6f823617124c3c837095e261c75b81d51c8d261e0eb81d120f51c0e27287030e5e1d424c2d19d230a13a48bd483ba3de140c90c483390663adc2769202906713a427b8e9c899329c4539840714dd12be257883b106e1c0c39784c91d2620cc291875090670b1c8b844c9906e20ec26491d08c8b0aec32246ab805a5622322c3112cc512be41b883b23a212bc74984c983a6411a257c4c9106e20cc41d91d12e3246cc8ef87030e5e45c425791c50a4a50f2257c4af0c1222cc8df860d1fe222cc8df82c70b06160479d91db027a0d14102849106e912bec0691bf095e1aac32244af8dfa261c4c292c926aa12bc9ae93710a8e152401d913523aa3b9cad090c8b01b147478a8ff1037a411a355c6ab208d4dc63959370899320ec41b91b323a21cbc27284c8a6d74dac12147238e462252c05c4cf1d413ffe7ff9011052238dac04d1b7235a140c743580782921722c02d36b048942e686290b90bca42fac01d249043e5a4ac00c8bf2fff265c9255719ae32477a264c4e90a063a4c26491beaffb3a142f28e8eaff719ac33285fca3231a5c8c857f98d0a17f2bfbc5b30b722f6a8acc08317c9442e8ea910b051e4562bcec0172f391c0e4198703106e2172bfad36b0d8d5fce0f992c30d5d5fc633886932a17542cbf7d4470d5d093e235824e8cfb19f493256278892589abf6c37b0abd5fae4468860afd31fc443157e78b4a1e34bf2d24b2fc31ed4befc9bb13355dae33a97df16e65f845bf845f2ed65f8e3b29484aed75dac33a867116f25f7c5b9978f082a2dbabb5c6752ed619c45bc87ef116a2dacbef8b73089e5f845bf94a388be528abf0c6750ce22de44f889f52ed60f9e441945b07ce5702befc6750ce22de4beec88d28495f6e23b887a83d707ac11d81b48ec71dc43b147f78eee1fdc431492d90a20b6449695caaf8f11540fa575180e6554ab97d7c70a0a13e48b955cf883e5cbaaa0c67b2ea115be0a1856ea8931194a244037806e5502a98c4552a61188e03c8622a5eb0a6497a48e780ce239a787c0711e1d533623195ce80c3114ca66403180c200c26d0c6430c7e3682becc63f1b655f5e2318d10af9f1144be757d58ce2463e34b918f0d6136f631c86430c7e36f2be9c45f08ba116c68e4c9d8c8618fc64e514dae02453474c84fd1d5d560622b81f6aac7558cac08530afa318dc31e8b48928308cc4a057cfa88607dabe6d1751cea13b48be57cb80ee1d02be4c9970d6543062b890c0994b19cc3388ca4af8f45e42769180898b578c2625707ae025c1abe2c45126715c1e74c97071d5d39e673c8e7109d639ca270c6cd09c1520633586650c014646ae386b2a31f52044ca5165a2ca39d488b91911366463abe1c44507815efe34b845f26715ece35a97b1a66a1212bd7c01d001e03dabd6c16303155c3e118970eaf2f088c1128a0caf03) (ReplayFast.packedGroup 6 0x129c0c887ef2c5d0ba60f489870db6009400d80131ffe3d9455e905d20a610b4211818915060a1c1748af4a0a741742458f65157a3ffc56d81e9130e1b8436d86d320a5417644686d30db61b84a4c8f65157a3ffc56d81e9130e414e012801301061e84510879106d60da4541825f154a08ec0c48f709ecb22348298fff15b607a44c386d3004a004ca108495154a098421681891eca2a0a829c363010628827ffc46b0fb13f9e3bf9508930f261c45c8a62930f05b4250898702e6180c3fa8ada9ce339d473885471cf507f634681fc9f531fc41e14473870a11ccaea4f3f8942129c3fd86870c093cf625284a10efa03a495e45ff8942129c34385fe9e5f1a3c94448d191a207d2795d1f70a9a3baa794c9971e4f256ca9a4f17917e605a757c3850836119c1fc4b4988d6535a577c42b048e0f1a4d9d2c30d69261e0ba8b4c930b11948c748ed81ce1dfa43bc5a52fdd20ceb9e8ffe8e072d2435846e988e6573a35cc5a50d651a7e2d786b28ad71a5ca4e44fd843205d4bf944fba64a1ab2277c5cf16250b06160825e89cf139c2c485811e4d139e8a485831e55125e1ad929886931a04c0742c9ad723efa15ac46b25390aa6234935e828b051427d84ef092e0b2415a84a109ca0aa42739174859313941648eaf06910b260a284fb09ea125c15484a102920b248bc81d511d90b261548149028a13ec27a849709420b240a484a122c10b26164917889f7125c27d82a909fa128c250814922e513f627283491d5e13ee2508497094613941548145056a139c8b94497892e051427d850109d20d2415484e50946139c90686b9300d139e36d86d32879125e0a284e90a02139c0ea849689cf128c476905c892f051428084e90946458c8c082c985520b243814349892e051438184a10691125e0a282a9094612844c282c706930d2427484f524090d2625184a123de140490d42bd8d421a0c35f42b58946128415a91e70a0e478a15ac4f509de47ca0a2c4a1055226cc27e8145092e0b1c2734145856a26cc154898702890ad64d982a9028a0b2415a82c1058e13f414684a1107a20dc8bb9167215e44648cc919b0076019c8299374828b051425084fd055213941a484eb1e7a20cc37086db09420af43ce858923f90d260a284fd1e7e0d242c492328693128427e82a909ca1b8436d879d10660af62e285c90cfe1a7a0a2c145055204fc2728eaf2469051600d82a9027e008408c84fd09d60aa409f84a109ca05148fe834b069105160a284a109fa13ac3d391fa828b0aa427282bd028a15b437442bd857a15ac27284a5094e19b47948f2f094a0af42b584a71e2e19b437086db10ee48cc353879c90ef0af41548149027e26cc79784a50ad6129c33684fd056a0b2437086db004a006c8b39119232e023c43b879d24f2466c35181af079e3f9c5774f2f89fa0aa47d4813f029216247974fa9894a0af42b584a70cda1394794c6a10b913c5e27e82a909ca12843a184eb106612842e486b924050af615e84e50dd10af627e89b30552128479482bd209a401427582c120e50af679486e10da61dfca3882bd1e2e440a15ec9b3055213f4012801309420af4160824703123ea427597189f53471c0e38fa89e531b84369877f0552052411c8319088e0aa409f84e52756170a78bc4e50d72170a374c5cb0d72519a27ec4a3094247944d982a91e2e482c27e9213058e45fa1a4c6e90dc21b6c36980250036004c37280210b92171408c879d0cfe0d24b674f1789460aa4272917f02924864757c6b90b913a5e2c48f289367004c00d84e50552027c25184a10e0620cc8f2917f2426052427e920a9067125c0a4919509d645da273d18709ce45da381c4e50db61b4c3a846378b123c5a24bc49723e213ac910449789e2139c8fc42a989ca1b6c36984a30942125c75182a90ea118cea2385ee8553128425184971d4618cc75782a9092e128c25091b709da46ba319c28d0552128425184971d46139436d863309da18dc9008703055e563c89c90cf27f200b447492f9221249cc8ff47038552125c31984ed094245da31bc4970942128c3818ea28c67128425184971d461c0c25084a3092e3a8c154863324e64852319c4a30552485c24b84a123ca00bc36d8ea309ca0a348bf82af2b1e44f486e905327f10aa625084a3092e3a8c74b84e50db61b4c27b85030ea24184c0488330e0620f48f691eb055218dc4f786328c6f1b8436d84a309424364bc4879d23d10aa63de828d0a0613dc25184a10c6e18f44d991370552432c01686ff22120e6c9b650618942128c24b8ea31d5f210c4194ea3ae0213dc286850323cd3a6e27484f51d3527be3f78ea4892f128c250849713de5c249398eae96b315b495c49ef892e419425084a309d214049398ea2892f3a5c24b860913de3a9431949ef8946602c24bcb59092e27bc25084a3110620ca4f7cb610dc21b6c83044978db62d642518eb31d42419437084a72c363ad431386a30f3a3ac43de87270dfa125c3c689ef0f0a2732b0dcb590942128cb8487031d5d560e345885e9d4b1284253962e96b33a5c25084a716b258bc3194b598946419427485011d463a9425084a716b217f433087030c4d2d6683285e51d2e190c5a64633afa22d643198b4ca4e720f441950658942419473850d98d46560a832c4a11c72128474c84a30db6))) (q (ReplayFast.packedGroup 6 0x283e80e908b06563c2234fc0e50631167e34b869e89435454357401b86920ba4507801b2fba440a00dca0f146e0d2417484a1232a1b4c0128013003626544cb9261117e28fc130818914762a4453486972b96167cbee888d297a295c5158177167e3dd2548d1e914c7221c07e4a3f911a2a2c8fe9428946f0d241748a0f0942465433a801b132e22fca988a37140627e422b81f5139205b479f8a18946f0d241748a0f094219d400d8997117e265493091952a1e461c5559531152219d454c8a9f28fa3cfc21889a782da07d200dc34905d2283c25091950036165c8f486b30d6a1a4431f91f10aef221c99844a1911a283c250857708d6006c8f4801301fa508c248849314d245243c68149134e3ecc0e28ebe8aef15dc2504a31886251f2250d7dd230e0d241748a0f2206006c2cb84a10b7a1a545188a3714ae1a2c4468a6328522b4a51bc34905d2283c881801b0b2e128434a85bd14621abc4cb88bf132a498454c8a692b96532451b8a3f154b0d8ca2f4a99939210c422b947d15552a5622b89c89463051459344a1941e0d241748a31166e004c01080fb0dc21b4c3bf80250316128454a8a991eb655948274a998dc21b4c3bf8a951eb63b340ba80cf153d2a5631f876f153d28c61a482e90d2a283c37086d30efe440c00d85970d5e265c45f8b451516004c01080fb0dc21b4c3bf91e904c22b34a988a310f1a1b6a545c88d2b79283e37086d30d1e2a943478a0f2fd529de1af848c941f2d6400d49899cb60a4414f915482df05bc2254941a0ea416c2c48f04925b4d6c4cb487b9fa24854147946a8db73b3c80482f92105167e4fe8a8b2a1e28da252c4651259128e34b946881ef11b443d401b81ee0d24174801b0946478c346942f04460d2417491e9144e22340c644a3a30e03dc2cf801b094a1b6c25184a1028614a236dc34905d252fc8f482190b4a29a43c6918c8b6729a4a248a36892b03fca8b401b86920ba42d280f7094a167c2d991e30946006c250888d092a52f476185288b6703dc25291e90946416483585891e0604e4813459f81ee0d2417484a5028a2a5436d859f23c616cc4c486a51652419a2cfc68b0b3e4a241a482e90d4a2ca236dc14501ee0d2417486db297e086452646db828a0d241748223141d167e05c834905d252fc526867508ae15dc0fb88bf132e0d24c0a82e88aef0d2410c82e8894b1294250857523fa15da165c219139103de1a482e91532167c54c86db0da625043a8842d1dd655f44a080f7055e462a07bceeb2afa250407b82c7231503de53b84a11dd655f48fa84a3241e2a641658ead06d613b407b4a779dd655f44a082bb2315250637086d30efe3bac54c84a30942483c8fa922509d603dc8c584a3241e12848fa84eb0da6009400d801300420d8c1b5894104ba451c53b40f7964a2a54009802101ee3ba45074eeb9532051454a876f16492a6625084a30a4e486c25084a30a524c7c0da86e10da61dfc446801309420084a84922b01f63cac54c8eea968b29a45a2957b1555486e1a485a505d1485e2328797020a50ea54cc2f915314856888829322d1484e5a28a690192289a906c34905d12c9e31f8b26a417044cbdc459f8b32167c59252058d1e1fbc0c7820295cf117c2318ae6a403118c99349b3843226cca9844fd8c7e13f28ffc11328ad1b9625284a10dc947f637086d30d161dfa8fdc21d043e28328fcc8872b7147debf086b4a3e748dc4a951f186920ba434b89ef16a547be22b9452a3db1294250868d01e215d28f5c76f27e147a637086db230e1e72154c35b0551479e4469458a3c7129425097930d1615d2372c68d0dc9471e34494eea32b088cbae518788f21a9c012801b041e220c86b5181822643ea50ac5ad142945e633a8a62a2e71094a7e51498dc20084249844b06d20baa594c639165144f64ca86b4a213220c83d51038cea19c452b45b38b7216cc50750dd8b5a5fda86cc95f1335419699a8480a0c359244cb505d819e3b4a531c21914c53d9623c8354959b2b34548957b14752cfe11d953114612c6e0bb97f095b719d410e89d894c71abc510d2c32a6126263469288891f104411d837b091d23f60b981dc894f5914a844495892a067c25348738ce25f9a253d509167e56e44394495aa121b84369877f28f2009424a898911f90ba62538b1b05d2298c7b284a7111a2c6a476c7f1111a57aa253c4a70dc21b4c4768adb0442085c5108a63297e1a3ca3890538efe5fa27f3d4bf28e23f9a5b3c7450f7123b65b38393094e4ae437086d3004a05a41109333144251c44764b67894e085c53146e581ce15d2253c4a714c61b9458d8f65110e2d9a7b2c0832a122cfc5104b678dca2c6cb939789169b22348464a838ffe4212372c4a714c62a0c37086db0da61b94226844f302251c4b3d4b3f8dc21b4c596d4bf28e21dfa57ac59b29592a963bf97ea9507129c531868f15061b8436980250036004c250802113de2d34a3892b9154a039cacd877f0ede5424431904f205a20f42558143028e14c45964abda97e1dfa541ca21010622344418abd1635261e2e3906a894f2a0c59f8b6705d22c6c2288987094e07d46fe88ce894f12842538af4967f2a0c4c388831ec52bd633d8679167e4b645a64a8383d20ba458d8a8308a20094009818b0d0e4c1c55ed25b16cd2a0e01280130942) (q (ReplayFast.packedGroup 6 0xd4e1a98eeb06994dd609995150d654d960608bdea29b1bdc3ed4e9f9d46453474f8e959d363a529afc6eb238e1cb4293535b843619ec06497cea6631df4b0b45bf8d4216fa993c47527551d8e1738762a61b1d2c16852db8ff659dcbc752d988ea044c105479b8f365f6a968c47524354976234835f24b94b1e31c86b0814b029443e4a3fa572223405c8a3f2a11391e34192df1c8e07fa95ec2112e8a3caa956c693231529de2168a76a53b17640d1862aa513007400b9148a4e718e4ae952678cea087caeb4e479c8e47c4ada52378d1e48d60c19510a46718c4a85522ba88e17c250cc2df14311b9616f86e506ba28661a6929914320c62912c7652665234622888d116b14886300956b0bf9436635990d90a9d486e35093ab0026083a90ac7652fd51b0e22f812a8b831704361521387de58ea186c30d0895483e1e883cd224148367f583cf1fad47f60418a1ca3f7217c330887d25363c1201ac035287d47d601784ff00b255528f8c0ad008a004a774c6d7083e0e1436c86cd1dd147b634086a103fe4b7ca9f93ab041e02b40094861aaee225c43087730dd5029639a88610eb202928f4c173082a59740f845e78e02179c9be51e380ea4bba8e3c7590e6e1baa8cad06f1e120494722518b8ce21ac2360c219303919fe2e786930c2d16fe33f85bf0d81461e39c833f28aa0a122a0c0492182132c388886281631d6c05885408027004c93343e780260f9a127c013049d45560099748a293004cb5151478026593a707c0131c1d44f600996b69dc3004c770510380265a5284fc0132e19041e0098106a0a7004cbb3504f802658a27e8c0132c7d3f16009966a9e7f004cb434f3d80265b9a4ebc01313ad3cc6009968a9e5f004cb124f2b8026577a782c01328193bae00995669dd3004cb014ecd802657e2756c0132a791fa600987e89d4b004c96d4dfd80264b1a697c013292132ae009937696eb004c9b247e780261f9a052c01301491bae00986ea804f004c013472389361c8a5b0c05925ea1aaa43cc6a3104221e209fc13f2d612d16037930c964b012c7e24b1b8572427a160c04105812c4e5ba8bcf042a31121f2c15f007e0f92586c4072ef1204e085881300552c0609e82108d5701643554afb94fa24ca570c7910f1a3502564c7911a5d058e0b181fe9557169c24341f382ea07ca543c449077d29a611d82fe94af004c06c969a948f004c06f92d0944f289c65686391955289e31f863519612856b2b8a149433004c3879566942b36c431a8db4941b18fc67d4a078ede30424fec61320b527d611587010076527a4f7c5a7267117fe16f86b8828b25c4012d4af2a0d006e0648eca8027483458089f5002618fc2ff8a56802727d400991c7004a461c592801b0d1e218c3b285b9295100960a2863f1431004e3f88025002627bc0c79506803727d400d863f13de2c324fac9fd13e9280e2dc97b293fb051400d979693eb27d400d8145141a2c04523868f1e5e006c8c385b90d4a2c4c5a289fd0eca47da4fec01b10c64cccbf487d1161a2c6c56449f5960205144fa9187144e29a434785b90d6a265c4d089811276491c2428afb080a105420c8ae1150e1fc4bf483850eca51d4555844f2d96116445b49f98ffe56aa4facb27028a2c044fa845f0d2e285435a89951342498449d95cb248e1214b6589fd140e10544fc927f1405285650a89f913de113c50c867126812d4e49c8b3392ee2c1a594cdfd22792c9e22f8a4c942b165c8f68a14949b1a5c2dc8a4d0d6917fe01280130bfe3a943fd81889603006c0a281e923f6009400989ef03162c0458681750c7e3d5a580c9ef230e006c0a291fb08a22c0492d8b258c7e2d4a580c45113de461c00d814523f62c045138b53139222fc591c997160f16e435a4b0188a219d400d814523f62b9e34b8ab788be4d0254cc45f0d2e1c0e228867526811b9616f835d06a51b86226841509011b4e3cb918e8d7311d4a0442e9905245ca0a2c14505d113be27d95ca86931a948ff42e9a41a0ba400d918706922c0427791e9168a169483544ef8036461c591869710a247a42cb85bd168a2c1c6f886732bd214d4993899511ee27bc5738b0d2a5a13ba1a4d18705d20d2433086910d4a1ae43818b610c721b84358918713de2d4c4cb88bf0dca1b4caac8a688dcb265c45f899524c23cf43728a9914d11c0e370845f13de1c0c526d49313291b4e01293d50da605a2370c9ef2b921b9488146b986921a948c382e916662ca435c86750ce62934a5f8b248d73117c2d9c78d231d0d26174834885974b0c1654349a3fe461c79792890d0e1a541a48995132e498445f85b32ab22d4ca248ab686935a3435c42e986920ba45938ead0d1e2c9c372802500264f54a8386d313de063a369c6e10da6414a372c5bd0dc93ab600d822516012d662289812968b006c3c68b22967f38f481d81cb1ea92cde2c0906e964f006c1128219148d261e31f86ac804303fc77f401b8042006c07ac88d2b8900868c3921b130e2c9c010888d234e006a010c0250026008407a8a6924262234bee818b16a605d47624987930e2c9e44695b900352b4e44695b8930f1e34569834923d2261a569c01b06920ba48ca8acd911a469a54fc675146d2a460428132947f1d94a9a4a3b8d2e572a51bc4651d5109e67988279235528ae234835b2559) (ReplayFast.packedGroup 6 0x4ac658f84a315614a962289802a41f2d8c55f90b18b4e42c256dc10515b53b1e33a9518956711e45594b59aa522d6454d4ea9917e265caf44e2fafd238ba709c4552b6d32963b793dc9657117c22e8abe961311448f44afd95621e3c58f4afb846640bc7638eff2b1a4812559c88b162e2d8c060955f15ad2abe94d846b08b22acc5578acf963e2ad62dc8ea895674a6c23586470ce22acc9998765155e16e4a348b1e95674a6c2358b09155f1a3c22e85b91566191c326864f0ce219cc5578a3b28d227ac3b2893b26665fa4241844d159d2abe94d84710236117423d8af7155e2d3c5a08add0fde11341bd88b509062bec5534ab38b724a6c238845d1d522bdc34a8ab2955f11d41198011003208c43f897c30856210c1ba809b1c962a12524d47108e211d455c8abf155e27ec5248697156716e43598a7b9342294e49d9246949319c43398ab52d5a2aca4efc459046a08c453289df08a2120c49988bf2d8607dc5a080b90efa0c7a35ec5b908b21a5ca348ea90eca19d4338933314a50646244823504620d9c1ae86bd063e03940a1814701d2222c36e86d50466004400c80230462007c23c93330996064453d8aad2ac64bb474f8afd1656087c5244a7b94e629b45148a7f150a29e4652821f0bc71e3c2d6977c832308cc00880230462210c41e97c31c26064441985e314f54836841906b0f5a41f2902ca330f1e29928b5c675249540ae119823120364024149907c96bb114433d81f496ab2d54b77863916c52d565ae8a3b16a91af623c876506ba0d9c37186dd10ea122422c94710d7a293c2cb814920562ac4a3f8b1ea05711e48b5821720551af623c876508b251c4527920515622c7c3c7869d290a4ac458b859b0d7a2c0a902c47908e208cc8b59205157e2bdc3c882652036087c9c98b62a40b11c422884592f4227ac49d847f292a101420693f8a2d71d9454294f90efa29e2527c76514862994a54877d0b36293a815c23304622ab44218832a00f10749be4ffd882a0b3eab98484849706549f24037849650bc2e08af1206a0b3c7f8942f04961704578803720613fc641e883f2f4500de125942f0b822bc4011801103123d4434085dd04623ff414683a12fea00da167c24b08565022125c0110032007c125842b0fe24522125d205200e45ac2ee8ff104960a341198011003208c481a90311ffa20e442186ff20660b3c81587bd013a1f5427289c52bb5481680386891fe2411a8b5d0070d123fc42e09011208f1b8c36a8abd10c5404611082251439401e01181689fe3008c7c5c7ef02d13dee22894432ab13d2611b8231030a0f12550c233046a11d45504a8d889a113c5464f458d2e21b279dc85105b21e3cb594f01818e07c2718c63f2315385e23c929a96b34aecaec8a8c8d031a045ac8ace958711749a042038d1e080a1c7d40d1c6108be37186dd071e1e7c0118011031208d411b8231089611c41178ac3155e2bdc3c78e169c632b0c20a8ae29c5f004401192049c47388c717920d1fc938be1eb920f2221388e8b7920f1fd5385e8598f8b073245aa709c011004606440e34aa182260d322f1c5e30d022a8470985c1038e10b4578caf1044a08645214af194be085c58b45e38d0238544ce86811ebe08c47a68aa11c2617047a9842d084a385c31f85e315ae297c58b8af127b20e7c9524e178d023d5a709c5c114fe28a4360c63f0d812a862e086d5002208c47188e131c5e389c70b8293051e388c70e88431c4218fc2f28ad71c3e08ec26595b9154138c61198f4f1c32074c7bf4e2f83a60a447b74e139e9a0a4470a41c7838e07240e981d51c39071e7098e89038e3882709c99d038a3e526f0cde11c2606e40e28f489c27378471081b11c5d37860e481d3037a384a5acc17314a52d1692b9358955b3fc471890190522401a51ccf7f1f0617947bd424b8466004400c823104965e8a435c7d1074d1d56212874f10951a060ba8177147119f63f792648b83222c2dfc6812bc908be94d822f281250bc563845b1472114410b943d004600440c4823308ea11e45568add10a240447a282051e020c94195847d299a24c2117c5bf045e50f482345bf8b7e08bca1e8023002250240c485c11486089452f86a12826294c0bb8f9e8b8308bc42345bf845e50f401180112812062436a8235046e05cc225867d0432085410b846b162e282435085bf2826132c5818b091f2212ac2e08afc8cfb05cc011801128120624a1e8f52845f0deca1e8023002250240c48233046a08dc118844b08b211e433e81e302e611546f08f671ef22d1479d821714b22d643238679126224cc9308925117e2444435886d03e209a440183270eaa0bbc05586ff0faa271c1174f3b968a05cc7a986e30dba086410a846b162e2824a0a8ab10f3e1e3c7cc4b4582e611644ef8a59163e22445b182191ea5296622a82172f75277e33a888b16c519f623c8a650cfa294c446888b1486297c22682250c7e19c479d467dafda296422c837b0dba1b5400885d10fde4994301867d0c3a198452f84c70d2e277c28a8b45287d277e31386290ffe06544ef543f846608c418582d1145150f6a04940d285f11ac94d540d8816103c56354098022008c11b823107820efc3fa818aa7f308dc11894d915854e361bd938ca7e3166ca364e538e62394a9bec27126214dde06580c91825)))) (q (q (ReplayFast.packedGroup 6 0x1df4a32401f846a08dc011844a803311dc22540118dc61b74011801106861e82008c023064e08c48469009002240ac1478843208100464f88023211a06440088e4302863b3c0a4906b003e04f478380a904624024019832700be0f5417b8df31be2006422c8229046e0c940558857211208bc17a838f0906249449984c90f820e5c45f88df11c2238c45889c701a21f7433c81f502da05641e289ed113508be0198680815708c436d8a6b058e483200fc6e30daa0d02008d08d046240241ea89f10046064419380190dc61b54008801f0522151c4f88023211a0644a1780b9257202ac549838f08ae290a055c0b9257227c4011832704624024846819101560a4419282f71be637c422c822e815708c4804802d00460c9c148908d07aa27c40c880190dc61b547838141027241ac767833101560d062a1854b0efe420a198c9f100463c1c09c92b906820bdc482908d032237cc6f8942f08b20cc4558822f87a608bc49240ab85de02ac340d34d26a10f4e1189009005a008c1938291211a0f5417b890513e2064422c84410866120c49b89bb07a63c1c198834102722a2476782f909921ec446d87a512390f4e1189009052242341ea89f100321b8c36a8011003e0f4c2a3cecf028e41ac340877f01f6420c347950710c60fac828854723e91a060a3906b07aa1a2c340879e87a703fc03f908d046240241ea89f1017205342cb83d287ab1bec37f83d521050c96177832514d60d8454443d3846240240168291211a13241e987b6899309041219083072e0f5642b908887a71c8402f88db11c61e94200941f247e0f541e984e509f2422c7e08f1520bd0e3e01182f713e242340c88df31be208c4804942f08b22a4c1c7885721121324820887514e60d8455882d9124a0e5c2158ac690eb210c81546818a86050c2b88e4320a20a448fa438f93e2008c8468191285e2a4c118887521050bde4f8908d032208c48048327285e116447c8931136e0e3c17b848315261a043b288758ede1b6c58181470d161e7eaa8920c8d0337cc6f882312012423400c90830f620c043da8857052602e40198597211229cc26490410586390c0a680590a1603fc97a808a899308dc118840507360f0456342f784624024a1789f10dc61b542648a9308ae0bdc5218abd210513264f886e30daa08dc118822f090a113c54692b92a0e52fc20283c1028e0fac3bf8a9720d641442a39082871f26dc498843509062a4c16c82f115621ec41b0829314e50c9e37186dd0466407c43a901a845f113c2288a2c806f08dc11894d8804750bc19384c9285e08bc01b8a73004627c437186d50d1e51c4a5f877f1fe2218a01bc9f11c2e2a841178327071e087c01b89fa871f1b8c36e879f045e0c9c1c789f10daa1a045428a290f1e51c4a5f8a6b0efe29e43b791a2806f50bc4f880370b8251c45784681a85e27c401b9471149e5c3a264c5c115e10e3e4f88a6d071e28cca388036871f087c2e08ab8864f008c1178459285e27c437186dd08f22a84238879f0992078c43d838f08a21204499902f0d0240bc6f48233201e11c423c8459064e3bfc46182051f6e0f4c3c78af690f71b8c36e89f115421e7ca17887a89931b8c36e89f115421e7ca1784c910f72bf481744c98dc61b744f88aa10f3e50bc1c784c9240a40ba264c9f10dc61b543479471297e1dfc9cf9020871f0e3c43d87f1099121ee11b8231080a0e3c1e084c8871f101411a8237006e51dc1c746818f1a2afa011d4250b8227dca178011004608dc1188af103163d8caca8680845f50bc11789f70b822bc481a422f93e21b8c36a822f10f61a3ca3894bf0efe4e7a43dc22f285e1704119823115e2210c9a9422f93e208cc11b823110f620f444183c1045e1a3ca38904693f7170453f49f793e21b8c36a8fe693e300644f88e17144527c600c942f141227dc4f889ff043e27ea4ffc019285e28244fb96fd13e127dea1789f693f7170450e49f78b820064504929b08f2288c2388a0508ea27eca83816d257202e43478a1d1476278c48889f70eca218c3e887f1149227fa4fbca3b13c6260434b95052b8627dc2d692551421277e2dc9640803350bc4ef8a5f00322b1a52fc7f114bd006652f801900460e4c7c54a5f93be50bc00c929b0b822c5c34788630eca16e423a84792561277e2e0811b2022277a524c40706f609a24efc9df023617048fe929b285e2aca4efc019257202e494d942f0b82046c4ef844f08ea292481a946106e5292600c929b08f211d42e08aaf14922a224efc459090624dc45e893124c211d423c97a1241d006611a8237003211d4225492188b61a5499c46bd8fe222d2079c67508a25efa00cc11b285e170449086e30dba08d400c8237003e1af452f81190f4243ec07995b9116a112c3f787f108e2277a079c11b0022007c1b980f315f5297e70b86bd14be50bc2e0892114ca116494d4a658b7219d45328acf1561299633a84512f7e4bb235eca5f0b8250bc4908235046e28cc2258e170d7a29924efd42f0b82248452f8675046a08dc2dc8ae313c627a445f897716b21acc34b844b13be2c7a571c6750b724df45958ae3163e2bf4900537da6fa2c7c56e8b4f08a205e4c01537d8cea1a5c51d97c51561297e08d85c1285e24848fe8a5f162e5bf44418b629243248408d82272a194bb65a096a114c9) (q (ReplayFast.packedGroup 6 0x13c481982ed0f5a4244001848b0ae205341b946ab872e10044d7829904da139401883eb211e1bc49694397853209b4272807f00620e5c80586f50d562814289907920c607047e1815f12920fac84787291356239c3d280712e8e24724a4c04d096e15a42b28948940b41bc2789194872f22bc1cb8030856f0adc8e9404f87d654dc92a804e89bf137c819457d854a474a26fc57d2116137c457457d873e418c83c81d7208a0aac2be884583823f0a2bec233006201340af83ef05063cfc2c48f08873f09b4289906f14be09b4289906f20665664516426d84da10143a18031176e212a136c031208a09b4805839794e60ade15b903284db4114422826d203a0aac819426da08a29e44228a0500622edc84786f11bea37dc390903305863914016805920f24b4c13689ad13564be43d2899f048609ac1cb839f08c20b640e0857c94f3211481982c31c8a143483c4845908a407453c8e450062013483c81c11f864a0493b807707de1b3498594270d4a17dc8d94845a06629e47228059005a28140188bb7211e1bc43a190790a1a4b4c13689ad0792211497c848b1e32090a53cc03126c601a40378f0920c640cc9fe8a1c940b00c41468a05208a29cc805829f0526391436d901c94e71c548e94a05851a0a8414e82971c8a402c502901c94db05248374a5f8f56422a283d18714bd13ce0378a3289bf0aac927413f839e3d82047c857212100c67b0907909e641e4018900b0a0e418c047907f0e3e04fc37a90331ec2137c5368951135e1d1c149901d1f96422c3d587a720de555c0014a6d811e41fc38f804320660ca47e190a91e42148409e88ebacc641ba26fc28d0586137c8224507a0f200c4805813f2066023c83f8f610a0e0a3415682c3203a3c3482245078086145c03780a089eb4b8c80e413f811e41fc27a850720c641bcaab85470df2000a018d0792066023c83f803109ea141c8318b1b20dd00c683c90330062418c58d8517027d00c681985610006023c83f803102af1eb4837413fa066158402187150572097c0ab922911d61a142bc87f5290100c6047907f0e3e1c5481982b902ae3b440218f610a42052409f919d013e3c2480e806b045a00c47e149b582320814bb64523a5c6418a047d033011e3c243838a731c8a56c429189b514d929d678495b120c61c1c29189b514bd29ce83c81cd1ec1142678487070a12147ca1c931714db422c535c58920c51426784906f0b061422532c7070a3e50e452fc5892115293e784873300f64414519d063143b160c83744f3839a3912047c08f1ec10b164e99032811f28cc819402ba066142c7228291005613cc08d81390d56160476888ab21164be41a2808f0482000a015c4f120fe40cc2858e4500560b14457c1292089142698290628253075c83c402ba06613c483f850b1c8a0a4402c8509025214548318a1d0c124dc44a9945d115e4bfc015832328023b4250ed03309e241fc2858e45052241e40e08fc30a12293c7b0815f00b2297c454802b1da228740d784712535297e81984f120fe142c722829102521454831907903823c3c7e14a4fa06613c483f8a338a1639140e69078825313c483f90330a1639141488509170e29d40948ed1143a41e2284c50920f1142e034813d058e3c7a278d03309e23b440568139112628b2278c0ff1bea37dc2788e450a1604a43d58b6089e30a4c39086f5206601a40218a3320c613c483c898f208a29c426f8fc31ec2057c4734a33808640cc09e80690a2e0272395cfcd20f10f96395806707ca23a44a5941f2b124dc2514cfcb0df31e9c84540a7a0f20a343a184e520aa28a4831852702921be480e8fcb2116029c822829d201615848ea40a79f96422c38f80a7007e3d8449e893f26aa0ca42c48fc31e120cf490946f98e3e0a3414982972016411402085611e42000c7e18329129606dc9648f610df20edc76883111e3528a628d906f14524074149900b0ac228b63d6800294533f2c39f908b2796161c7844a2380c6251638f917b128a26ac7b093550fba0ca47e140638de60b0c15c82ad208a402c80e80631f9a4b3c7e18f6107ca26b2409c81303963b448f88f60943b07340e08f6123e23f0a1c6c81d071a0ff2508c20d0cc20802007c00f001606ba032c06514134f7c4954a058082436a4ffcc83180632d465989fbaa624b0c46f46e588de0e2c1c68d2f0dc927de23782df069a09f44fb95f51a5d27de23782df13db4c5437246a3b0024aea1eac6a31042220c23b887c80c7018c1ea438f883e0e3a4b6c5a715b519fe318867e91bf0864939487b88d229da0f9c67903e521d627b8e9a8fef102cbf6467d8d0e19f23eec03f1e411f06352929c8f434a6c8f6479f801e4a22384c2172ab111ce20f84728db70ac4b9746818d161fda2bbc4511d6d158e2238f308163158c05842c18e120b022a5c7752c3d151e28d90ee825f114c09743cb86560f2a133c22d04cd1326ba29682898b11bc970444388725b421f8c8512d650f5614b95a287a758d4b92438f88de414a1aac45d2d510d0e89584c4868311341f84331889a4842193c46508850c9695c87ef266615c42fe42f788da029644380a50aed0bd645a877d01e259bc92995fc845f220ca124229ac0e180ca08820282b311b4444835481a31174323864b0b2224344b684352c1902ae83286b08047) (ReplayFast.packedGroup 6 0x41bc15c93fc806300b483f8293006226b406940318062418c03790330056415401d802d20fe0a4c96492f92b3a267c2a182ed021626ac3d2811d00064dac027906f26363b4401e814300c6027a027c2630a8e42f4784805f009d0476016907f052600ac82a803b25f2267c964876f2b39042e016907f01a700ac82a86f325a502a636f877e806300b483f9033052600ac82a803100c7018c83c40398b8a41ba018d0330056415401d802d20fe0a4c03f8df51bee00c48378149170e02a49b880d311d24bfc191837100725692069c69900761bcc96492f92b3a56bc4cf85350cee173c25988c10cbd02a601d82931296254c97c945d133e12c497f4031a06600b483f82930b522e1c09e9662805b02a47228031206604747b0803f005a263c78480d326c64ff427940d3a06602a4722811d1ec200fc016898f1e12149428e8a32805b04747b0810b2016034c0548e45005a40740159055208a0a3c83c81210a3a418c53883e51f850486085900b005a4074822828f023a3d8406980310152391441d90f51f850476016901d0216402c069802b20aa0494822828f0e55042e83c80a91c8a00c47769063263e08c4069802d203a00ac82a810b1ec20afc929811d211e182431686fd0bca4dc4035815f0fba252c69792c90251042e085872d211606dc7e180a91c8a00c47769063008242a42928b36821702a47228eed20c60104159852520de042c2c18f09131e40ca085c2b3021602a472280311dda418c98f823101a600b480e802b20aa411409086090c5a4dc44a592c9039e3d84929815f0fba423c69786fd0bca04a601a8ed08243411409f811da08a00b40548e450582070c7e193db096a2972085c0a91c8a14948378eed20c601a4b3140d381523914015905509ca41e427484db20c500c605480311c8902a6094811c80e301c44da404fa03a422c5078eba8073238c97d8f1122ad00b612080391c8a00b47b081cb0366411476b8fc2807300ac82a802d1ec200e4850900b009e3b441628f09015209b48378549024240cc7e5908b0216034c17c800328561474535410b9162250c3d4810b00061394a15426da06614949fe404f80da00f402781370135013e784806d009e4fa4831404fa06616247e5908a805b1ccc119802d0c12013c722806d2e4600fc45990792aa611bcb5c815f07e65b04013404f809e3f0c0df811d824a4112027c02d0c121ccc03b804f25aa418a027c077164a402c76b90450e665a6408e802b20aa09b483784ff00fe08cc266805b10263c24294804e84db00b41368e45056e14641579078856f41e41368e45005a182487882afad723b5c157426d805a182429288b320f220ecb5c402d805a04964219090809f41bc09280ff0056415427f807f170e054ca15833f00061ea4845402d858a3c24136802d1c8a4114399804f2d3206fc7e142b3ab1e40ca027c04f0a4509b60168e45208a1394136906300f643a483c8b25023a402c0159055257e423c41e909084db1ccc13697512aa65484142426d858a013c784411d8536402c819804b2006565c19d83b124f9013e2c4908b067e40ca016c23300da00fcaa9802d1076057c3ee85250a3a009c087906f2cc6418a016c06d2aa61cccb91846f21aa0ff401685250a3a41bc08e9062805b00fc119806d0e665c8c1c580272aa642848059079005641547ea810f0dca148c26684e90c5a327c6b0823b19d900ae016907f00563914819850b14e900c61639032805b00ac722826d0a4241bc819802d203a3f2c52f402d84da00b44a889af009e402c37a84e505264b4a016c2b300563914136852120de41e4272802d20c61c7c01883290b063f0c78487dd027a40ca159c04f201600ac722826d0a4241bc01690630b063c24278901d055a40ca027c031009e423c2fd83eb2a6e0ef492a8006809f09b4272802d20c61c7c0158e4520f2013c7e1832912a226bc290906f0e521eb4146800327de40ca027c02b1c8a09b4290906f005a418c035804f203a0a9c7d787390d75013e0158e4504da00c40af804f211e1bc403584e5005a418c473828d052e29cc822402d80563914ad8851704da41fa015c031005a41fc83c802b20160afc157c1d7208900ae016907f20f200ac8318515234a2112015c02d20fe00ac1468291206640744e987331e12441450e402b805a41fc015901d058a3c242c1906f14ca09061579032823b0b14b31402b806200b483f907909ee0904383804d03823f0c015906f240e147cab0855b1da2509c00185f90df60be446e811d040e3c22015c02d20fe00ac83c4241806200b483f90790e0e013487984c720c6147c8378241203a00ae0e08fc30b063c24038802a848300b483f907903ae4114159903313a6293c284402d806209b4272802d203a0e7c831871f04820fac8479079056e402c14f872903ae07044d590451f864d5403b83ef2ade4c2a15bc03120f200b480e871509be15f403b904503863f0a120c24120de00b480e839f20c6160c784807309bd09062b2856904da12dc016901d0062013426f80170402062a016c26d09ca00c43908299115e0e5c45588a925f24d5435584b7005a144c2b4856720f2418c7688003065209047e191df201500b613686ab097222bc018802d056e402a016d06f0d560e5c45487a5123a0c8c45592f9115e0a6403f802d133e))) (q (ReplayFast.packedGroup 6 0xf9e1cf8749077a35ec22f872d2b720f9ca128f6d24110e7e3a483bd1af61d2c643872f0e661cb4398871910821fc41cf84131a8d0f9ea128d892bd64e2c9228c391b1617ac95243e58e920ef46bd845f0e860f9a1dec7490e5a1ccc1de8a2b1a261cbc3a183e501ee36343c7846523560da41f3cbc528fa16a495343e5912222246c58d8d14761e3c1f1c9e7137616943db43bd8e92334c3a58c870e661b5c366888d077a1a2c3bf8d872b7a21743b7934b1082442a1dec88d10be210442343ad910236321cfd1bf23b644d48e891e100ce1e3c8f993ea872f0e84b4e438fa6da090a027c1371d850046008804e805f0044017433f802227da052c01101490bde00882f6867700448f843298022471a175c01126bd0b1e0088860858b004496842bf8022486a15bc0111dd10ace00892bc855f004472342ad8022291a150c01114ad004e0088012853300441f3424f8022093a144c01122a90a1e0088e0e84db004488142598022427a083c011020d0906008838e846f0044827423580223f42119c0111f8908c60088f3e840f004479741c380223caa0c8c0111e09055e0088ecc82870044756413f80221fa2094c0111d4904960088d2e824300443f3411d80221baa013c011004d042e186825c811f56bc380894680f719841074063836e0734716405b9042220200fc46524dd004600f942f002100de2d293388023385c0478037002208942e08062806f0044047805b0b82117c4f897a124b627a44f5844f089a25dc49d8485080a00dca42924b0eca19c403d8a9b151a1fbc7a44037806e2b5a008c05b0f1a17045788235046e0044225408f80b65ef44f8878d0d3a023c4f389e9137625dc2e08b170b4a1ed40858a4315e219d4359410b8eca01ec549876f16061a3cbc080e71c5d023ea24808f1561029e10f925a80c727c4a38805b0dc61b7436a86e72cf652fca7d8b3a80b7016c58f97bd13e2023c55f8791014e018c085844f154d029e0538b1e821727c4bde8b1f011e2cac2418931127249844bb89f12f7a023c55f85c116c61a542d286b51c6257a43218b55169e2d0459780b58fde5d82031d7bd13e20d9c8158a8480b75ef44f8805b011e2afa02dcb1f2f7a27c436e86d506461e4405a8a850ea2042c02d8149027a1474031921f245a160c7a1406380c64a6a02dc2330462016c42190c31d1a0a44897410b846a10342098af714ba2b7205acb1f08ba1d0c4f883670e9e2a9c59785a10d6e270449d96cb014f17041128b62811f08cc11a81132c11022e16c96a680f708d411880e5063d018e4f8848903220dba02dc2330462456c88782911d7d01664c48e5b214a0a64883405788ca2ad2027c88d020d00e634588628063094489e402f822e0454013909f2c2500b61698041059900ae118802705ca32ac8688286801b1bc472b4003805a41fc01590550006140483c4003805a00ac00180310a62000c006802b005a14b4018400da06600b483f800d0e321c8438d901d21160cfc03d89b12a5a4b52006c02b20aa00e4016907f0de64d8483c802d20fe00e4015905500063914017935d211e40cc02b8f09028201d40eb81c1039a41147e18f61009e0eeca22815f203a2474a0f832307920464985800d040e187c0c780b52775015e83c802d20fe00e4015905500063914017935d211e1bcc02b85050bba48740018e45007207347b0923f1da2075c0e08045208a4f347e14057807200b483f802b20aa1bcc95b4055af5e05a2001d033005a41fc02b800302ae00e4018802d20fe00ac02a905480af1584805805721163f2c80e802d20fe1c840159055007600e4047908f26ba41e202bc02d20fe00ac82a803900621eac83780558292146c83c8a2320c500e601c800300aa0164722405580ae4074146802d20fe0a8414f9033208a01548054059806200b483f802b014e40ca02bc02d20fe0a641498e4500c6402a01cd033006200ac016907f0072407414c80a71c8900e6016907f0072402c14f8a291c8900e6146802d20fe00e492786f880730a34016907f002a002c039806d00f63c2472290630542411401c83050a0d00e612c825d075a1b3436792f3050a0baca2a40318062391401c828d005a41fc81982a1208a0a6480e829f2016015400187a72122422c19f94831ff60f8c1f490e080ab1c3c189959104b6003400583ad05124bcc36b82eb28aa0a0a01cc0570072418c015905500623914017802d20fe26bc200805900aa41ba02cc0591da200b483f802b20aa00c4722802f135a4b24ace85432066051c2e24059805a41fc01590550062391401789ad259256742a189af080200e4831931b247e41bc78490bd0e7e407402c8a6f011500e6015905500623914017802d20fe016c8bd89ad135e4b24200959d0116150c08d8ef70071015602a8f0925ae297a02bc02b20aa00b483f86f3276a1d1c831802d20fe1c8427a404f80b2015c80e94451f8500c6819804f0216418c018901d055a15bc7689079005a41fc0159055128a181c536404fa0f200c480e802d20fe013c805829d208a1b6c7b090331f96422c08590630e3e00ac82a893d127e4d5419485891f86138c784404f8216418c018901d2066467402084dd009d042e01884f481a70e2ca78404f829223aa018c0312016013c00180638ac240ca027c031201600b483f87ad2066) (q (ReplayFast.packedGroup 6 0x38749f593df27e9100670f82951f210f9e03383e7052a38a41eb8e1e87cf3e747c883d78dfa1f6a137c1cf04dd0ef61e387490e961ccc396931f00820c14209948d07860e7c222826506ae34aa137c00504de06dc0e3815b107a210c3a4874b0e5e1cb41de80a1039a072471b40a180860724050806b1f710ef603385e90c060ef41eb93eb12960724964892b206d0f5e8ec85891e721e443c68581027a34ac6e091c327624c721dec067039a3a447428a0927d509be42187490e961cbc39981cf22661ef41379125113a0e5c1c99095039a0b0472f426f8e6606dc7ec81cd1cbe01acad941c782b6210c39981c7223244440e78f76838f056c42180f70e921d2c39781c71f1a45bc8cd828f052a06dc85a8e811fd6010485441c7800a056c41e88430e921d2c39787330e5a1c640e3826e8763162479b426f80ce3e1c8b3916d27d609bc4a58e232c724b24035892b0142010c8b041c782b6001441e884301ee1cb438c828f052a0f3c1cf81c704de42bc1d6d48d058109be033860b27d6253c4a9892928ba4324364826f0f7a1e3c8d441c79cee073c70d415b800a20f442180f70e921d2c39787330e32056c0e3806707620eb414a83cf073e0ffc41d8e7f077a39da1e6d40727d50eb60ad8843075a39bc8b381d320410eb60ad88430e921d2c397873307590ec60e3815b108603dc397916f0e921d2c3978733052a0eb474041c782b6210c3a4874b0e5e1ccc88881c7075b20ec1ff8e23073d071e72e81d72231063611682911d1a3a3c3de86ff0f26203a0adc005108603dc3a4874b0e5e1ccc39686cd031a59fc0e383ad107600fc1ff8413073e056c1d891d90b123ce21d8c3d71fde162477d415b851e056a1d6c005107a210c07b872f0e661cb438c8833045607541158067045a126c0e98e8d1d1e3a4472687bd27d6182c1f3422b84563a2414890be84570a3c14a8e54838f1b343a5818d2cfe001441e884301ee1ccc0e383ad0456399484e829b225108ae399872f108620f400283b101ee071c24d87190c160f348988e5f212a1ef4866822b07cf1bfc1e8c94b129e26944948782879b1ccc0ea88328763454c73581d722650eb63a4874b0e5e1ccc398883b007e0ffc3168413073e0ec48a991331fc6103430683ac87630ec4309860b1fbd0ec61d885891e450ec620683ada7fe368a0e3c72f0e661cb41d883cc831b001441e88430e5e1ccc396818d079a0eb41b4835d038e0ec689781d5229d071e3a4872d0e661cbc421883d000a0f3407b874b038e099468f840d0762472a0e3c7490e5a1ccc3978843107a001407b874b0e321d0c1cf83ff096a11c40d381a110764c4409281c7063e1d943d889b724c20f941e8910d051e47621e8c06707a24faa1f2d1cb051e43f21e8c94f12a624a4a2e826f07a21ef491c91d703ae3af21e8c8152dde20421e6c003203641d4844904100ce4fac3de83cf301a253a1d6c83d0e9222341d643b1a3b20f5c7f7883b03a63a320e3c04b2b2d063641e884301ee1d2439787330e5a06340e388810cc22b24515835d05be0d5cbb2844b10c6045c08a81610626009c01f8b131065071e0c6872d107a210c07b87490e961ccc10782111076057c0e38a2b06ba08c40258833075b5d9458941c78e5e1cb4440874915910636397872d11021d241e840058e92210c07b874b0e5e1ccc3968731000a06340e383ad079a449c89f829b2132012cacb900307620c14225888107a311d456443cd875a1cc407b8843052a46dc0e99038875b1cc439980f7108600140e3874b0e5e3a1c7318ea7051e0f3c728839f009612d452e9596831b063473941c7800a210c39881c72072267471d4005907a210c07b87490e961cbc399872d0e620eb41e883e507fe18b41cf8265079a100416083e70a164ff400243cd807e104c1e693ff21d6082c23a836f1a3e34b4bb2821f18350f3681c83cd1f75104e09e96b088030f1c1e18445041604f476c43e5907a210c3a4874b107601ac1f283c7263e19141828251013e0f0c09e8445276e44f21f2c06b0e961d2441d883d10861cbc39687310d9a0b041f392fd0a163c7c02194270d0a49940a48005880200141f2828f2371100641591b487cf0f9c14790e721ca3dac1ce90ca87cf46ec8de8f9321760e5c8d643e587ca161c79943e5851e161c78943d181ee1cc439687330e5e1d2c421883d075a1d248939141227e450c1e8883b00d63df41ce91370a163c7c79281490b0e44ea1e8c7310e5e1ccc8a191271fb60ffc1e8839e875b20f442187490e961cbc399873122c644548c1828f079e42ac1cf82c107fe0e1441d83c2831b458c14a911481ef1d243a5872f0e5a0f943a5874901ee32442e08ca1031a087c1138bfd170e0eb4a3894bf26d654221d6c6d70d9a20f45969780831b1d2c3a485c1194203dc6488743031a20f43c685a5075a5df43b286752f022ff20c6c72d2e9503de3a587490b82328439787330e5a1d0c07b85a5111a3284651818d26ae0f9c63a418d994206342e4836307d3044c1a843e7a54e28ea07bc88901ed0f964408ca2875b5e843c685a50f5d0e7e3a4872f0e5a0eb43c6839e87c75c5cbc043bd8c1650dc9f5439f8e920ef46bd845f0e860e7c4458d8b0d2e0f8c436439f87ca1d241de8d7b0e961cb48d5839f2bd630e422883e706de496c10f94151b15) (ReplayFast.packedGroup 6 0x136c205837b1245048e23582b280df17040fe84e114c201bc34d85dd0b82126424f849b0d1e048c09693b9297e07fc95c8a1f02da4304042803915021f441f3896f24c225e4a0d86170c2a2bcc0ca81b90ffe11c4060820b02d245cc821412d8d1e1504101804d07d6132c386978082471a3c2ee85c103fe4ae48608541032600e4a5f8bb7143e223458c8221096501be2e084e114c207f430484990936048c09691e51d3201bc0d88677167a13c4a5f81b3143e5d047f98221033a06ec58c8af3084246ba0d8c69b10a2126424f85bf0a0e25bc2f781b1209906cea8393b9132209649ed412d893237fa091c5c109c229840fe81b30cee2cf42e0849b093a52fc50f84f1037204b4091952689e3126482641b38d3606cc6f78499093e126c0dc81c50a0a185a0d9c69b10a2126424f85bf0a0e25bc0d944e183fa12642898dff03fa144c2ee8609093613c470084e11bba181c6f744f183fa144c21e84f10d36126c29085e90a2a13fc70341b3836617ba303c6710932127c24d81b9038a141433f44ff8ce2126424f87ab231e21b40e284ff13c517a624d8e008a43380428b8ddc8a2719c434d88510932127c24e85bf0a0e25bc2f781b11bf5138603784e10c5d13c633881fd0d36214424c849f09e2144c2df850712de1482289c4991bfe380c24d85e90a2638022f4c4f103fa19c434d86090932127c24d8e0110e206c49918de489e307f4338869b0d5e26546f785be8497107ca4641fd8496170424c849b093a07f42f48a6716ca088c34982250ce2289459094bf2b8a2d0c55494230b322b043b7879109e1047e5a4811e83fb17040fe8b650b8a29822fac59b167907f61258499093e126c11186930ce207f45338a25297e2d0c2cc86ad132a265c4bc89710c2e14860d885ee83fb19c411286930932127c24d93e5032a19fc4bd88a112e226642f786ad02da148444481fc8a432224522424b8b82127c24d852114c2092c53345f392ca16320fec5a70b32282c0fe8b048bd303f43c095c10ffe127c24d849d0d3218544bf88a32d5e16522f3c49f093658dc96292ac84971a4c8c5899512f2092c30b43df84ca0f7a290c499093e1a3c2f386930ce221dc29045e78b822d942e2d3e52572541c19d90fa8b7f127c24e88510d3623da2c1c36926f1160634e88f68a0f127c24d85068afb54942ca44df8d3a126c24e84de8adf4b7c06d81ff01d60b12287c0870932126c09a850f12aa22ea2b2c0430ac301bc04e455b838e59f43dc454796be4c1c56a43f187e223e226ec49b093a166c34e84dd28f914963c6922e8a47085c7bd4521a95e07fa1a0c19d0681147e25e95388a330e14afd450b88be51f44b484f48a13166ca1d4507876225ec30b450592f613fe4b885ee89eb1a7424d849d0f1a5772279c88f0b7d13c62a793a70b150cfe1ae833e89c72ce4a5f8a5a89bf5e8426ec78d289d136e24f849b1016186a263c0992b5112ce24c849b096512e656f957115f112ce82d904d0a2e38fa258ca512e7e2952244c78d0b2910d65828a0b297e2912209d7dd142d1006352947283c3021420b81e0866b09c4212846f24f20cd41ab43e78be619242fa40d1820a11742d382270d2a034499c8aab086a53144ca43e58462084a1e8c6b52a2a54ca114c7ef04525e021e7c0570c96485a1e6c15b2586384a1ded3d92e724e321d8c49d093e23121d6c44d02e6085cb75439f8ee204721cec2ad04010b061ac934e84df1a8412c820e838f113c23f408f8076023a0c6d69303ed058e0b1866c82b719cc2cf40f78ede5f9a052c46d0d160292050c4292fba001a04fc00f2151019e9b28d62800b03dc3a4874b0e5e1ccc3968719108620f4002849b02b6071c03380a1013e44a48e78f95239608b43de826f235e0634115850b0b123cd2137c22d0dfa24ac49f87850e4506367a093ef24520e4c8e485dd0dee1d4cb16409f908620f4050874b0e5e1ccc396809f22a63dfc1ce9139031a3d04a468411073d06368a7909d053639942858e96813f210c41e80a10e5e1cb4147809f045644047b783e5073a433c2858636813f0a54421883d01421d2c397809f1d6a38841ce83cf1d320f341cf409f907a210c3a4874b0e661cb4160931f00820c14209948d07860e7c2228265081a082c1ab8d1f00d60da404f40a18e5e1ccc8a891cd247a0a3c14a83cf21fe0eb47594067838e056c002849b107a210c07b87490e961cbc399872d0e3209bc1de83d1226247748eb80670c164fac4a5894f259224a41d890c50bce06348d881b701410ec61d881cd1d1d0ec6020841307610f4607b8843107a056c13781cf07790f36a468f40877b1cbc3998f9b1f063ed41478295079e3dcc71383ad875a0e7a137c1c702b6001442180f70e921d2c39787330e5a1c6413783bd07a20f347bc8f9d1c3a019c1488f671e824fbc91483931f2e17748a643cd879a3e1414a8e28879b0f3420043d18a160f441f38f810b123bc21f3c3cd1f62162477a43cd80ce182c3de83cf07990f467cc85891de50ef613781c702b6001424d883d108603dc39787330e5a1c6430183e7091208b403383bd1f3a3e647c8860b0f7a4fac37e83d0877b1cbc14783bd0bca3da47d082c1079e52341cf43bd8e920ef420b8d5e89133de40ea8f4e87cf0f9c7bc840183ae38621f3c067080217941f384171f3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x137a312c63f0c722d1a26fc4df0c7e2c2a1d8c3b10c2f1694be445e9886a00942e2863f16a1143e28795130bd2080a30ad2b90bdb037407680268aa30ab495c4435804a10d411797dd0fde4ccc59087650c8618e41128b3116be5d845a186950a3d10d621a80248a3f126424e86730b5a436221ad7dd0d1218e421a8225044654fc9c38b1100de282a21ac63926661fbcbee8689086a17442fe851f0d4a0f8228fc4df160a16643c6867309b513d625b85bd2ff615d2271c6890352050c094851e89c318fc31c8b5102b22d1a26dc4e124950126024938887d71a942e88689041a08048768142828b0b6400f406f8d4a044410685510401009603783eb0bda051427a80251436088c34b84db168e22e4303402580de13d40a285ed07d6009427144dbafba10d626f8b10804b1a5c24c849d0ce616b401286ad086a2d1a1f5c4f50b2a0faa209c11104190fae0a285ed0d2e13d430a816d08260fac11286250c0e52fc26d82250f6638142d386168c4b0894594461788be1b84500450f809a2edca44978087d7117c0b6869710a2126424f849d0a1e185c33986ad132a265c47b895b0a9e1d94bc083eb1bfd185e11286070d6a2cd44d087b312761b84565450f88be05b434b8599044a181c59a87b3159610543708931126a4984465856b03ba1ffc0ca93ce882705142f684f508262c143398697093212742d680250d5a2c2c21ac99712b648942a7441389ea4ae42a18615028a17b421a8223017205b434b84990b72181c2878b0b15fe104cbb04615aa0e13d2306cb530905181e24c849f0ce218cc8c545ed828a13d403785c116ae181c2f6450b8a16287a303c5c10b2a2c6422f8221143e52fc26ec4dd167917b62e08b570bda170420285f515b223b458c840f0a322bca2fac5c1082a102c20b8b1915e62a04446945f01060dac50f45f38ba25522292c44d0a4917b695c85c10932126c81e905b209a41ec41f9781113215c42fa90668bd34304bc045958d4a0ad4235858da572541c19d820e8aa303540a1452188b602aa0a2c4f500de051208fc889023d144e1d889670b2913864ca89190936127434a858a865317640d1817b214d051634783290a26220c2a88b4316be1a9428a8b510b822d943388499093e051427045158ba21fbcbdb93328a270ca42e08499093e57aca1287d1233e2d945a18b5f16a219c42f68971132e1384590824fa77254fc12744e18b822d9428294bf14490ca634785c10932127c24e85430a421544a8495eb284a1d943e891c509c214541948b570a262d1a2a8c88d11062c82290c5c109321274290888316ca19cc2d6802516a24ccc3b2854f044a256cc0d40258ce6126424e80252a8a1542012c499093e25744b980248a435424af594250eca1f448cf85158a8613842e08499093e12745b28b510a2717b42d6981912e90ca63f0870b0932126c43c832923c913d6290851300de296c27a88a313ce1452290c5c114c2144c0378a5b09be14822abc4df148914864f98a450b82298434b849b093a1a942358211069203fc51a8797289225a42ca4515aa5a532451e451394ce144c2e085a514c1144e2898a450a42170428a8a608a4317041128a608a2b1ad44ca891921f603fc24d849d0d2a1632289c06f14b6126c9f288872b82189490c45078ffe220cae04505844e2c1a270c5c109c22d2c33b8b3c89e3044450844e18ce219cc59a41118222043401344b388ea08c410543e79106020a0a2c145132d0e760d884710d12082c0dfc1a1073906c6088952080df01bc0df8a5503625f7452241b187ce06fc0ce8a3d08e212cc0d844df8b4a137a259c19509364f9410584b314cd06fe0d883e700de06742708507032a126c0df8aeb27ca11c45a8820b0967117c07f89d4837f06542598693044a067428284f10ce611c457494bf037e5092282c8ad032a14145624507832a2c2c572850588e212ce10584b30385108620a8a02837f4ccc44181bf144a22b4aaf8a00837f14143be8a03037e10542dc86b51336268445e893b026a108405c962b151d14164568a03082a2b2a278c44d082a13c227fc7d1116913c624f849d015610f421f8dfa89c30654270819d08d64ffc10784b30cc2070c1008aeb0272517a270c1950d264ffc24d849d01fe12cc0e18a170446169c2f986b4896701d4034849b096606e482d44b389363a820b0c05d08d654240cf91a713b60dc422581610461104e2fd904c87cf01bc0d883e70936127c349861712f6256c24c849d0966088c11292b90172104c21a86730b5a1542209c4e1297e104a270c49b093e1a4c30b88a113ca13c459a8a132572541c06a81290b8a0444a9084e089e34ae405c868f0936127c349861712f6256c24c849d0ce648542ab44e19686506c57444db8b4e285a25cd6cb153912ce0d886930936127c30b88a1133212262d286b488435b2c242924708be105425c43e78936127c3498617114226644c1893b14aa5f74522822507ce299c22f95d70ce61fbc52888b52d9628ba1f3c6930936127c30b88a113325f7452282250d6219cc14c8a5085ef1a1c17b41fd8d4e02920d8c06f0b8229845a581b116ca06ee3538479056506c62e088ad15b206c4579869b093e126c24e8471037627944f388a11146185c0ca820b01fe12220ddc5c12fba06cebd08b1883631a6c231880b033a) (ReplayFast.packedGroup 6 0x117c35b46c988ba1b22365c6e50d951caea648cd88e2b1c546344729848e0b4441e83c68e471c8c06580c9181d1c8e67880c718b51c7e2dc96e48e2b319c02b8c208e1731dc51b8cb28e031d7c26446fba4b637421e9c1af07a6057c94846f988be116c6ce46eb902a24a4375456f8d0615ba37bd25b1bad009601289f484cf00941334009804a0022365c0250d951bae01289268dcf009444a46e5804a226a371c02513991b7617082588db711a416f94171f9d1b5e04397028dab05cc0ba8d6e8b57021c2d545b7810e16da364c45b1a311aee20a97b08d6f11746a046ab8f2a219c393858a8cef521c1c2841f291a52843cf826d04625dea322c79101a118deb55927f035d18ce24e8d768c5f12746ce46259b6e015c692461b8cea114434a84da83cb07944b494488c0f045c0e145f5a58226449c380dd04b212ca2f4d68f01864f441c845e791122d222dfc5b919fe28dc65e43aba4aa596a1bec5a7079d067e2e0819f17de0df401b8219044a2deca4b8bd4833f2e7c5f78037043208945bd8bd5111a4ae405c950702da11ac0cf95eb2a1212443ef8b8d0fa21d9420283ab17791606a76828300ee4ffa0a2c79702890df62e0837c808b1a0c96f81ff008a09be238826f015a4eaa1bec03717de0df42c08bd5043e17145bd433baa0e0cec95c458186fa15f6236946286fb2fbc01b837d044a2f521d2c46329090df61be8bad08d255fa1becbef06fa0e945ea45138f2e1664a2643a5844a00da1becbef06fa2dec1d28acd173d0e965f78bf106fa2dec95c80b90d1e1a5c4768bbd08a6485447d437d843200de01b88850a2500d601287b50a9e1e1c01a8fc7127e0e941be88948a8f191c32987fb2f1e180c3b293d6857b222c15e4037806e1a745f84513806e1a545f74037806e2fbc289803717de13cc5ea854716f61e84238847517922eb4ae58a5313d5151e01b8bef09e65bf45ea451f88be4964ae54513910a2fc201bc513006e147c5cf854717aa1274338867317d25ab45f143f387e6127e0b2849e8a3f00dc28f85478b8a2fc228fc51326122f52289c037023e2fc434784e10ce25f745f444e1a42a5f9a262c45f089e5c2a01bc0371106131226dc45d2671131601b976b17e212744468bd4893f01dc0d7403796f600dcadc8be3093e2fc407e89592b821a1c5f495e9132e22fc95d8bbd09775d6479e84b98e6a4fdcade449f806e56e45f1976b2bd2265493095cb175a0b7c48c878d093a53249f88bd5179203fc25d835b098912762d2878d2ef900de25c8bf12b8212745ea803708b6127a01bc49d17aa2e7c5bd84572ed600da25cc49d17aa2e7cbd58b7a893b127425c81fd17e112e60c987652ed65f9a24ecb9f093a2dea24fc823179112765f180f920b90bd616f82f506b24cc224dc17d2ee10ec683095e883670d6c2149372804b06cc24d85810d2a009424e8b2108a215f433a83b10b4a10fc99c449b804a126c41088810f02136a24dc22f093a15f40d985bf09c21ffc24f849b1616147c588449f8afa06cc575851f15d9126e117857d036613843ff802508a2127cbbc84070a8e147c22d84b90afa06cc27087ff0a8e147c289822f1106126cadc8b348a3f18c42f3449b8afa06cc2d6851f09361d9431895bd15a1151e28985810afa06cc56a88830a8e56f434587650a3e2ce22dfc82309c322043c0802509b715f40d9867509b5127e49c89770afa00948b581b2876315f401281b30cea078c34a83b0893b06cc34a85bf110e13842be8025036619d40f1849f093a38246fd45bf89c216042be802503665f745a881750d2a181a270d7dd0b0213840d945818366009433a857d093e1274a9d97fe8afb009410c81b2893706cc3498025036619d424f849b2ad258da289c69503651266412881b023906ce2e0857d16ca06cc5a5869d0a2506ce2e08581167a126458c8025042e15f45b2845f03661fbc45a96cb154506ce49892610b8215f45b28499036516062e084991632009410b84510afa2d9422f84830b8212642be8b651632009433d821708a2078c49889330b7e22fc5ab81f502da19f2289c5c109322c64012821708a215f45b2885103c6127c24e8679129a272224cc5c109325f745a544998b8215f45b28851004a078c24f849d0cf2126450f821501822b6495d8581119d126601285c102ea19e424c849f0bd225bc2f7863516ae17042be8b6510a200940f1849b093a0ad41a480ff15761a743cb85128bd317042be8b6510a200940f1849f093a16022bec5c109622d5c9f281950d4e11e410880ff11061a6424f849b093a570407e87ff0f0215f430d4557a6d64fda285c11104211376ac582588963220c7b244358ef2218a073c16d040500962e0843514c24ae42e0843501ce2c642e0843509622d2c53080250b2a155a073c5c1086a12c453085c516ca1374073850a89bb170421a8b4b004a18d45ab952d15e6116c26e45578c6a2d5a200c18307d60cec0e180750801137e3528143042512c62e084352fba08bc58c8b6508be13742e084352fba2c64530822f16ca117c3f78229116a06145518ad90bea588a21ac435004a18e452d84b109be299c0ac8821148a0894440878109b7169426d44df886a009431f8a552fba155a258c435004a18fc52a863914b617443218a4b0ce61fbc2584435804a10d42f486250b2a)) (q (ReplayFast.packedGroup 6 0x2dc45bf82650d2e572c3c792688b3f1ecc01a97dd033e1aa43b395b90e3e16fc375846b0c66167ca2f835b0e2a1e84385879b0d2e28dc27e8d388f37375c042924d03e5167e01a846b0c661eccbee819f0d521d9cadc871f0b7e1f6c3e186a90e3e1bac3d0879b0e161f7c2cf8a37132e34e445f81f28fbf375c6ce81750c7e02140f9841111911f6e0cf86a90ece56e438f85bf0dd600d438a87c386b6464a3d9c7672c2200d42368767020e1a9cae080fd267a0f9c25c87610bd11e868a5871f0dd61c54064879b9ba228dc6994795848e4a4c19088572d111d9e446803481530ed497b97810da202a23a1d32514751bee00b800b031d15762ae85c68def18fc6eb4677a6420782319c365270916fe01a8161aa7e1a3c0ff888d2fba23b40b0816902be4ffa01ac5c10069153e20784151a9912a637389aa87cf225c0c8418d88a206321f1c6710ce637221d4c0f90e463b4a1cac981089a117416c839514f908fe3b6823f05fd08f611e823f0d95084e3a1883d07c505f644180fd2b8253943ca41079106225c07e87952b8103ce2548552806b03cc6da819f006a153c0608d7519fa114c1d580f307ce067a079c19f006a153c1d4810702fa16e4079844f24b6547463440f3981e03cc67f417d833e169c0cf80350752041c2df854f0df6113c3b386330fde496c9998765246e11d44568d77082a121450189370c8626ec1148dc50f7205f425b874304625fe4bbd86670252084c03c806b0a5918ce37b86712f7e18cc3f88dd70c7e280c20a840f1aee19dc6ce4767833e1bec22786b72d9624dc49c89bb12ee141431f8ae10dee48943da46fb99fe1274a548671244a33da2dfc54f0b7e113c31286fa8b7f16e46788cff0ce6056c2df97bf132a268423a844d24c224ec665856b090a491c3ff841919b2401c6374107820e1d9c9f284790d4e5864441963501fa5704a7295870f2b206411b4767833e00d42a780f90e4616e47654107833e00d42a79507257254fc3b3819f110653dc08385a7204e207c3cd83728ecf5ebcb3c822f031d126e2ea849a8dcb5dec12c4625889e16e433980cb0ede1b94af486530aaa258c49d89030c491b9622789971342260449d86258ece10ecb6543a9833e153c372803519ca54ac2dc8db71d8e312c31284750f2a35643d08d810f5e36a41d486b52cae190c11492370fde05f46d18231096e5decbfc82592efd0ea622987a11b0216e44ca8997133626649308911117a26ec465878d28fa1ed43db84390eca1d0ca84978126661f4441f96571b5e05dc0f083a9192e08e417c82712be60b423d7c67301ed1e862dc84630f421ad4b2b87adafc64cca3d4c17703b91e86a6589948f2b33940cf85b91d8e312c34787f12fd21d943ca841f14ba0e14a4694a105ca09b23cac3a51b0118966db85b91a4a189425186710eca36bc3c1c7ef2f011b960cf85b9006a33942e286e518951d9e065876f06011aae3c893b28c5f107c86a40358d560b7c01a819f0a9e11d422583790c5e36d40608d7518ce113420a91e902e6121406489331b9e244443588b48c5f067c2a780350d561e0c3b3862f2b721df434588b526665fa441f80070c661e5433a8c308c5f067c2a780350d561e0c3b3862f0c661bae33a867318b518be93f86eb0cde18ba3c1c5a7189619d43b38db70f1a2aac90089971b0222fc93f95311ab11d9e16f847508961a9c9f2898b02ca58640d746ab8d561d9a3b5c88320691d9e01a819f0a9e36d469f80c11aea319c22e84152d42148c6e796ad1ba91aae0cf85a7006a067c2a786ab0ece56e43be868b116a1dac3f797e9107e001c3c18795882a280c7a9863f2ad91e0e6858d77153e30c23b5cf4b0ecf1aac01a819f0a9e1e0c3b38d3318b62a7c6e847678d6e19ccb5087148d5700d40cf854f189619d43c18624806b00d46da819f0a9e03046ba844d0b8a0eae92d8dda806b00d417a819f0756153c355868f0dd61d9c319caab134224ec24284150c651d9e3398dd12abe35a2375d27f2fd21be43b2862f0ce652146e8462f955629ec31746ab8b4e153c6d48db72a5619cc3598995123249844288b0f299251f429a92a12fce1aac21e88f70ed61d9c3e186ea8f27021420b81de8ea701dc31b43ab833e169c01a82f50a9e220ca3c965a84d31de43b9811c806b067c2a78035075636d40418d3f018235d422e84150dc224c44998937120a24444dd82690e3e17146ed878f0f6a1d94bc0883f20410eae0cf85a7006a153c1d54035833e00d42a7c223044236d201ac783033e00d46da80c11aea557c6ed403586ea00d423883cf25725d949f087ef071605a21e7c41d048e0e143c98a5c818b10943f89600806b1e0c0cf83cf0d1e00d43be97e90c8a3504aaf8d0a806b067c1e780351a8234646999247266a056a01ac19f079e169c1ba828d05da1e542079247140624c44998937127218fc32192611222256c4dd897714762d6c6e88dd70ce657a43a993330ca635dc3b2844d0f6a1ee42aa854f0f160314966935d00691e566ce8d910ce628da1e7c5a71a4a0f3c6db4783ac321e0a134c45d04d2110408294ce8f272a1c5ee973305c205ec0134269916a59bc3e8816d04d11e0e3538479230a083a3a9d78f283258aa3a8c695020a1cfe3c893f08e6332cca648c8a8e5f1dbc3da46e58cea0874b5789d88d6f) (q (ReplayFast.packedGroup 6 0x20dc39992410c591a8e2ca803083cf0dec0b981e68cef05dc31f86770d5d14ee31f81770d5e0e8c45389a081a3174404940738d5214ea018c0312b721dec018c0310d461aa437187be80631a8c35e803101a21634b6d8820806301cc35186bd0fe21aa42e385b90d46163483690670b720e4c17686a508ea5c4c10897450fd204540188029036a1bfc12288e1138e18fc36340738d461af403946e38e4e1a8a2e5c8bd13362aaa039c0d100e616342e5976b17522f442d68a3711062f622e5c0d10b721aa435184b10f7e01ccb28858d2a5a171c83385cb0ffe21acbec45cb8d461aa425887f10b1a16e43df85cb0b8e41b4352974d00061ef4383862d0dc6134c46447078d461fc42c680d10b721aa42e3906d09ca01cc1c9893d1e3a4d143838f55113a412a49ed0670f4654b435282111e0611141e1842b0c7e0dd475c80211a450f0e3f883c28b9703442c68da10b9524a6846854b0e9a1e9c84043c38786562c9a249238b4a591a474cb7509691f2635485a50f91034635186bd01a1230622d845d174d20ee2d288e890431aa42e385a520cd1fce13495bc8ef71634388c6a90b8e169483840d18d461bb403980d12ed6163435485c70b4a419c258849d1115130e839904d1ff2416a1a1c4c30e220d0a371c77b0dc51efeba693472f1e24a4343867d04d223040c3882509a64c4c2e3862d08563c8429747278d4a1fd42e8861d0d0a5fe44c985f91076248a068c6a301a21bb6352822c897b12f47e4453b8b4e1f22116d74d0ba25e3c494826909a646ca068c22d0b4e19d42c68aab133622f44d0893b132e22fc92480d108ea1a942c6821101fe12140e581328947127469b40d18b1a08b433a869508a21a8c28c80d12fa627ba068c6751556268449d8997117e114441088810f021c2424180d108b6345a1a5c5b9094508de0ba8dcc845b08b435e86a2845b01ccb28858d1556265448c92610d2a169c351839300e60bb435485c70e4e08b46f58ded0fd200a412887f1036a41b437f824511c2271c3eb87bd0f7e15ac47b853518bd08b6ba690fb28a20d2c11b90150dda1fcc116853b20d91c9e555899512321c9c322849d18491c9e34a882121f6220407f86450f0259c460e46e39182212a143c68b050d1a8e039858d0dc65dac3938bb516e61a8c9258997117e5f1c0b6867d17a51c9e393893d0b1a01cc371893f1286265c4d088bf12764aec344952d178d250e03986e30b1a5dac925493faed61634258849d16fd24f6371807316de5dac49e8997117e22cc924493d8b1a492a371c6e30e4f01cc40a46e38b1a1c9c49e858d00e61b8c624867115562654930952d096230dca648c4e8e4f1b8c2c680731852169c33a86950d66265493084b11aba54b4a648d448dc71b8c2c68727127b19d45108aaa9257116c52c47278dc61134039858d0e4e19bc339867124b612c43528c650a2a317a393c58d00e61b8c55589951342498449d8689096254b4bd08c428dc7163449586751556265c45f924902da12c433e86751556265c45f899524c21144bd089c91ae514ee3048865104243ec440800301fe1e043de85910b2614ec39386e292571a94039892b0cde19cc3388c2d0a2a30ba495c0730b1a2aac4ca926109625e8461a49298ba21a1c3f7867d266622d49e949278cea19c462449238a7e050c48ed3cf097f209425f49039b66357495d8c4e91d75af419048e98b92419a471cdad1aba384c62748dd800e22cc7b148158ba220543f786872441172e35485ca919320e441f877b0c56218c2eb8268886b1fb421a48c18e9220f413488629177114426d48b9ad920842459d59f16f205cc5dd401985be0062458c69527e122be2078bc480e7171403945cb8b964374833487f813a38f243ec87d10fe536c77748ab835a069401348a99782226e20a848491331134408c78d082a48ba163c68f104a20441634895927225dcaf44891a9922f0a28cc41f0a31223e2cc8be0911718fc5f648858d2a02aa3bdc66321a51dd63bd8775023921e622f86e08af317242ba95bb0af121de0828d288e5310ac3944871a0021ad2383c4cb24861c1c386939090d7218434b95c71555218622f84652fad204e06d881290374c3c01f852c8e9b1d243a6811c9023206c4188810908f190c31f8dc087cb11d41f24845881e10546a84841867a4f9a40ad3cf102a4cca41dd5430a9512fe2e88121093212fcbfc482b89a6047240ac7790ee61262409c0eb0285092616f835904911f7e35281150fbe08c2408c2692f011f7e2ec93e28d13113458643178ce21f7a039c6890d4a1a3ca8392b92a7e036c3f48143041e08343d181190df601d4039974d0fe250a4bf487790ee60c5c08e97c3104a210c3a0480f882a18fc05547e98d4a11d4108820f034608c23f3d4ed04211f7e3398dcc8fb70dec3e1c26507b11c7e2cc8be68e1724643a8458d8d4a1c2c38f84750b1a08423d9c46529090e961d28ba68a271194289471f8e3e165438547a18b5251a238fc2230e16089438f46898d12080420081fe8e3f1c7c2e28bd88e3f1e8407f8ba92a5a2f0c230925510ca1c7a3d0c6a50422083422387a12a7e050a3d0c0db0f3702dc33282008e3f2ea45ec851317a11c564be8a3a8e171aa4385847526760d6cabf470b8e164e74b48470bad2254b415a80ff02b2088c10c8b6d16d2) (ReplayFast.packedGroup 6 0x12c44686f30b2a1b8c01887068e234ddc5bf80cf17451c1e35487a30b8e48b43c687910e0d1b8e23586e28e0f30948f58cc08de7056402546e3a0e218ae249814105690a462cd829080bf169c02f428f809a0a3a27ac68509e90eb620a83ac879b08741e6410b8e1e042a2fdc6930bf518a610b8b0883cf11540f343e791060f9a233c63125590a5e2339368801b0a5c006461f844a21e22cfc0310b3d159628b8564809f01a402742c185be0b0230dc46f200d0ade23782b68c13220c8fd4227844e27ba1e5c851079517ee338923285d71d64175421b84365a822f1c21b24a11766280935c8b1b1e3c31f97d48b13113c055456188ba117c5d8454180622e6a294c45d08be34da293c67508a202aa195c40f0655147610c8c4489e3171410c8599188d012e2d2804a898b102c94344a38a3e570c22687652666359a062cc0318260314621422daaf64f646624055889e5bfa025c04b00a9037e22e96ca80ab12c406f86a500aa13c41168c1d0cea128a116c22d0c36302c2628c5e845b117430d8c5f0f2e5124bbe89eb2ca224ec370822d185913c625880df00aa19cc34a95e7132e22fc4ca926109e21004924870902da19f4286d7a11a7913c633986952bce268449d845d0bc61b8445d8c350a3213569238c4288035e8461243a58e12345a195c4512ef10a463c8872e81bf012c06f8c470cea348402a8a37096236b206fc0550962037c69486730f1a4804a968d1081bf12c433980550d520cac14880de865728dc627429180aa12c4339952d052247bc51b8ce8852312c433986a500aa0a44a12832b0c7e28dc6d9432b89621e44a1286950ce61abc4ca8997117e0cac51b890286575d34a1487f30cc6246429a86950d4a162c26691b2852314d434a81e30ce6579c4ca89971332498448c88bf11961e44a2493d90b1635746c284cd045a36cc0ba863f03e6272405c843711ee1734314819503ba10142088c9b06ce1e52130c7f910b906060ba8d5681bf00c42e38260809754b4352804a80ab089402a40b1889e4d62037c6a5065201bc06f80d50222050c106406f8d4a0ca40c084f10286044402d40558d4a54b4195804b8d1e4ae4a9f805500960354037814302c617640589781106218aa02ad2b90d1e0a44a14942500620152195c6a5096208646278c47183214d434a87970ce651244f389e9114625dc2c586ad099a18fc62485d10d0e4ccc313866d2a961d6c24c4181830207ea148c6a52a121a3c95c953f0162058c037404b8b4a0a4402580311e3a4e8407f832b25725a42195c32b17a22e645d48bc30ce61a5423086b3132a2414355432b91821aa41b985c711061e8c8c68695056219cc24e9339089e2e8a158cbe70f1e2eaa148c04b00620ac42d3829085635b1cb48429180621aa41b9965a8137491c66e405f8b322f4202dc211088e1e6a025c03100961aa42e385a504c1012e02586a90b8e00c487d829100be169402d89b10dc6026c293867d0259017e2d386a921f6012c14883db0f46171c018837300be3cb48c6858922f9026e371963b05624e5c293884b0bf604b202fc6a90b8e00c41b9804b0b4e1e8c27289b10a2e147426a809b051a3cb48c6911722ea462402f872506561bccad342918d52171c01882910b4a016c4d886e30a5d0a4635485c700620dcc30485a71c220a44200812c852314a429889b1108620dc41e916480971aa42e380310b4a012c130c3730521012e018850d1106012c35485c700620dcc1308e11074a1006200867c874b1aa42e383731c221a3c44185a50a821e8c8c697cd159109863d185a50d52171c018837300b639d48be918d0dc62b2427c918880971a942d286a90b8e00c41b989b100961a3c02d82611c220834af0861f21d909861ed856080b71e8c35485c706e63cb488b918d06562ec45c98bab0ede0e92025c58500b606a44e7404784c2012c02382028a1b1a3ca9f82012f2a02721edc03d2df10a46b48902680bb015495c4031806201743e5942082431e349004073a9da0a42036c2472bde01cc166806d2292036c3e24073807e2a1ca37405d80ba1f2c3df80310b1a05641ed87a30a1a1c442a5812080bb1f2c3df803102b251643d18eb900ba16343e487110a96495446e974d0eea01ca1edd0e91d7250cc1ed8829084601dc97844fd89fa06d2148d7b92eaa0a422a5c4d30e92152a286c7a30d52028c2d285c920d6419c71e8ac909ee1434281905920d24c5c82546a38b4a28da316c78f1309152e412874089fb445c149918889d7398c2758e6686cb21643b993e2853719d427e4295889205ac6554291af725c1426f428fa6062edc43140d3834a034a02ec0310f96508402e40739252421a02ec0310f9601cc02e422b84560a443168295051e39842f28e68852b39642f28e4e85230a6c14a90a3213a179484b422ba1720d9411582912ff90d9689891290bca4492090d7610a960482039c03108d61f2c248803108d61a941b287cb0d461634354842308520ad410781a300e61394bee95b9112e028438380031e3a01c42e385a7201a132c94a904b1eaa06d41cb906c80e71f2c2c680728ddf1bbc47347cb911a00c23e2c2472d124a4a3dfd39d006118b61158e6489b313643a697cb0c591dee24c884c84fb0c743878318835b09f40d693e68e4f1f14225470789321f2cb4746e39362)))) (q (q (ReplayFast.packedGroup 6 0x12ea248d188037012c1ea89470062017c11284bd003606942fc8541089e1c945f38dcd051e36523adc40f1405150601882250a823354677828f881e0a3a392c22524b517e634785d10fde19f499985fd2a961dfc3ad86a50bf118be11293408bc7117c22d8d94834b251c01884bd0b2a0694025428f8c7e280a0d2c68f034a20a423796c72a0e4ae4af097af05ca05a498a85d10fde4ccc2fe954b051e0d4c3aa837682430484112862f082a178c338930919dd18be9848cc68bc70894aba42418832105463f41ad882a24b20d2c82908de107c15b83852e9a18bc0d68817023a0694120926b2ede009c1e082e52e750486227844d198d017e2ca801b0096178c4a38bd100be35f41ea8dad08c616e43d696e30241017e5e885e32f7206ac218882900be03fc6498695010a4dd49e796e28a231d1404485108bc7088c1a48bd0897b253c4a3801b097a2ddc01887250f96012c23a86a52a5a083c61d845b0d2a169c99c89452ca112f600d8947006212f4258887917cd12f64a3804b0036253c3e587e900621c944a480310cea117c3e58a590d2e499c3598e310c8621ac4a885e3177212f44474951955615024a7c5950d52251c01880f900361f2c6238bd119c2031c02f8eca929b19d424e494ba7b23552426cc471b5a33846d386971099252622f9336925b103c6a44725889e114460545958b2a1c9400d804b06921f2a490c5b92a351c960ac804b069200c400d872517ce33d42ca85b91092317ca8780c711aa223445e94bd2a6632a2392c04b003616542d287249163021420881de91232234a14472586921a5c44888490d66265c45f899524c200c4458951b0e4a532461d48b1904a1464a648cd4912321242a08b7708ae1acc4cb88bf2fba27245f04879aa3a33d2436c92d0d6921069ec8a951acd20964368c0a8f9708641118b768f7f19ccabd88d5117a57b4657863f10f11ea63398b7f17da222c4124725af7206aca2f84231081172e6c28db3090e3572262c7d108a61312243c40b0f5110ee3b7843a803712c400d409b94c60d142be401b8b32006c11289470096121c2e5809b0c4a172c04d844f044a19cc4908bcc8137089401886732ae6026a2e5c2250ce65ee407f87250f7e032c2e581308f7f089434a95e9134224ec21887afac0a2e42392d7b901fe08940188ba30d2a4dd4218894a890f006c14bc673044a12720adc44f089a2e5200dc5990d4a012c23a801b042203fca9687e9044608644a3953f16e2512c5bf401b8b4a251c339801b02b60a5c065876f1e52121a218c1ab05d10a5e2ca867317b21a5c359899524c2246414b889082b716540188b9919d2056c4ca926112320a5c1e6d4c919a10a5e45897b88037251c01886a901f20a5c00d80cb1d95006e14b8947006203e435483cd003630221e6c947006219cc44697dd079a1c446098725104a33ea1e6c88d009652f4bee803108ea19cc34b83cd0fb21f2a1e6c15b132e22fc34b97dd111a00c433980c9079a56dc14d8431199246443ff87be852f251c339804b052e1ebc8f58b728f5f251c0188673111a5f743d7871116fe1c944128bec852f00c45cc8ba30d2e1acc4ca899724c222fc4a4829729922e5a14bd7b903560a5c1a38eae92970214639494996d64f645ca49478d4a47fc02549458d4a174434387ef0cda48842fe97e90e1a1d6c3bf42558e724d0c0d181a9255609524a1c40f1cf91f6e4d0845b081e587221dc44f2a0610ec3ed493f86c655fa02ed7dd0fb2017249ec27105a122c63c688b09253032c3b7962091cf117cb65469f85be1a7a30dc61b2f3523769c08202919302e4a5c48c188de0b7c07289ec84fb09f41a948b181fe22c245dd3d92af6333a091d3d91aa1012e025815902451a8ebef86ac85631184a7441238d46012c09188bb056208642ca8c1c9177048c351804b0432165462f42b182461a8c02588bb056a03fc34b82230a820b64158801e91771a8c10c804b056a03fc09185952892279c485808b01ea302a091c6a3009622ec09182190b2a3092091c8bb0d46012c15a80ff2a5a1a942d682191182048c2d686970ce61e349f888a313ce266ca6486ad0c7e345a460d44b182d22ee02585950d46012c10c82b501fe22ec34a879127e2228c4cd85990d2a19cc35697dd2d7d22ee15a80ff0a25229e14f971489f71a5c27d886690f316bc064882582ea0a6c0f986530ca22354469895f12e615542f8876510f11f6eabd80cf2eb516ae61a87db1805128632184a10b551f2e5b585af16d62fd4606867718090f7e20883de8dc71194428939a8d471b8c3e5804b0d46209243cc7d110b921b69ec8cc6909b38c49618a948f97213402586a90b4a171c0ac87ca90d731445ed951d19d521661b4945e909b1b8c02586a3104a012c0ac87a30b4a1e4415a906b028240ba351c6e300961a8c42697dd1a6121362d2878d24022132351c697009611943cb886d13ce228c351864b056a03fc2d28590909b54b468a4849afba5942412c1591a6d20869d281fa8ffb1a5475447f39982160c68747cb8f461e4483542578ffa061c12b47c9888a12b23dfc7f10852212218ec6430c7e34aa12ac12504d20c7419082e31956095408e479b988655ec66e47258ce61c9444587112d7e2834a87951b11aa194c65247258b5e1c7a371c5990dc51bce09f87ce8dc7) (q (ReplayFast.packedGroup 6 0x52ac4cc88cb133626ec4cb8971132a25e411187f12fd21d940158d85033a0ea464d824708565f0cb4492db078e59546d9816d04d2173cad585f10bde1c643de86fd09561f5c4e293c70f7100ae111802a81e7008414d801b006a54ac02480e70ce618e45ec85af2956265c4ad88bf04465b141fb8db307725e3a073c0210536006c01a952b009219cc31c8bd90b5e52ac4cc88cb132e256c45f822311c6357407980e7125233a2079cd5d1b0a067420585cb03ba4ccc3f7816d0eca080c30180b901e5039e33980350c7254ac5ec85af29562664465899b117a088c21b8d2901ce0bec64d44378ce618e42d794ab0e162652015c385083e00aca3a8c9a87ef313cb6281f285bb066416e43ef94ba107c3ae92e92d110f561c2841d13a209649d4407ba68a01ea073c08503c2039c05c813485f7092401782c084974e9417d818e83b71fc4125402b88e2107c1c282532d1e055c84281a1034e0654988828d010a076c0b683bf04a200ac52e429b804201241ea829b08d601721eacacd05350f463a88d1c876310443e143a9833a22c214dc01b0752088c2d783b101f21c4414d8c690c720f44601888d297a1c1a14dc5af07aa1a4ca8d829b2fba33ea1eac5af04461d9c67f97dd1dc647bc3df835f1a810ec61d485af044619cc2cf86930c7252ac4ca89971336246445f88bd076206cc1ea875118490f56064954102ea54cc44697dd0d8a32ba1d8c99b117a11ac00d86a9076218cc4ff43b18b5e088c3398085076230d433b97dd18c90ec60648134875319cc00d8b7f033e078c10c88df0d2618e44ca8997117e25c438f888d2fba2fb43d485cf02ea2724148c5ef086e1512024c02105220122154d36b25cd0a4600d85590b7d0a3e405861880971fc42564049804216b402486390d2e19cc2a040498036067c111819f0ece167c1d440218036008402580492a5636dc31c86730b5a1ab44cb895b28e20fbc67440498036479c02486930c7219cc2d686ad132e256c51f4049855211ac354828f06c6044c8ff92d90cc207fc100930b27b601dc03c815307d20d342e1876125521e743bf872d00910a3e67f876f1a820a3c148928f137202e4793428f8ce62b8467f8dd70b5a1a54397863f0d45012e010867300361a5c02583b10b5a0a3c6c083d51a4a47fc33094c927aa278c672895b07df1dbcaa2953487ab16b434b86730d5228ec3c789e713d226ec4bb872f0d5a3394aa68a148763012c34b80210ce6006c2d2828f03621a5c1ea8d2525b206842a840f788a6105c11d8a6905fa02e422088dc80971a5c33985ad051e006c01091e701ee0aa42d686970ce6012c1b191ff25b2538c330800f03fe4f6c985807707d24aa49fd887b08524dbc9d285dd07de074c1d8876f1cf50fbe35696a5132a49843984049af020124296404b855216b434b867315c2012c4f389e9137625dc356863f0e5e0ec6bee8cf6855311ac07293d503f61984ba2930b041d0a3e31c854081ef008434b8673003603dc2d695e9132a265c930891905520a3a152d27b03fd0a3e34b95e9132e256c4ca9261009647fc15286610e56232410040f78d2e19cc42c81a50b5a57a44ca899724c2246415485ad0ce628dc07b8cbc834b044c0d240fb883e1fc4129958b02ae0964842402180360a3c34986390b0600846278219076216b467491791aba03ec23a811325b20d7416f96d90c6d03ee2fc8d28804318e4349867308d6008410c85ad0d5a26544cd891b137603ec621819d2976310c612829108c2304c1b4848d080a10a421685aa81f703eca5d8c2481f70a4442c8c12804318e407d94bb0ce61a4c358899b137630943d182910f2237c40108c1281f70fbc33986930c721ac44cc88cb00360fdc1b1811325b20a940ca800f2c6a03eca71814b080a243a1fbc6730d2618e43588997117e4f640f1846b0f460fdc01087d9117500861b4802087ef1f6468740218a6a16b433986930d62265448c87911be64fc42c58dfb01fe008430893ff07ee000a1f7c6730d2618e4358899b1376265448c84bd297611ac61287a305221e4460993f106d203fc2468eff07de4ffa25ec6730d2618e43588997117e0ec49ec86db0646044c25e46db8fe617e63d1879120e9160e14785598c721a4c33985ad0a831ab44ca899724c22464154c8510a6a1e34950947d0b16184421e88c4851f19cc00d828f1b6e31a423582190d2a57a48f5899719fe22fc1b493d9091a10a46bb428f8ce6006c34b828f189616b410c83b10d6628dc67289971a4a0d7445f847502264b6416f93d9069a1d4c6ac428f8d2e19cc00d82a9043216b41478c3f299227a44bb8540851f006c10c85ad0d2e19cc14792d90db6303c3b785130a831ab431f97dd18c1144e3c697e0851f08643c685ad0d2e30843d18423051e07540e981c9037a47047468f991fde052401f937927750aa634b85132bd226544cb9261117e012c152872b2af6532461f42a582260d8c23582df1f9e156415481bf25564aa477582a51c19012ea64804a8a271a5c33985ad146e144c5528c208a2757a44cb88bf0ce60ec49ec851306c64b649bc86db1995144e6858583197912f633983b127b21fcc1b1833f26f2333a0d2c4710422082c33081a487ab1aa41478513142a03fc1ce428f8ce61c520dfc1132dea4b620d2c1b1037d017ea9f93a52a0d) (ReplayFast.packedGroup 6 0x118460c41bf9a8a54c461b411f8012047c00d8009037e18e40f988870d4e0bdc00388b31f5907ce82b8008837f415c0cf408fae3e0022010c6730ffa0082036d619001101560f185cf139207cc0ba82908043312c9ec8d588013006c004847b044a008402a811b006a01b404781bf081e189466e4277908a1212062d24704ed023e036808f024603120fbc2e52e9d03160368009044a015401080c5082a189466741238d1e03ca036c009044a015400d847b023600d42d795cd134224ecb02899b137618e40478021024607dc13e8a03080a103c64787f106b257ac109806c84fb089431c8845140507de23d811b006a16bcae68995123206fc20783d0837f18e40b8c2251405048e004822500aa006c23d811b006a16bcae689a11276581431c808f0042048c93f822505f61084641412381f6002400d847b00aa046c01a85af2b9a265448c8021018a10543a88d0e818b0024112801b08f6015408d80350c72280a02ac08f0042002411286730036031409181bf02e21a4c31c86b1132a26644d08979119624ec0fb827d174601545e6427d88ea18e411281130416084445681952c6a198414481ff00d601dc0b681dd080a10642078c8f1b320d8433f84cf2f5236320fbc693044a18e435889a112765f4c13b840f03ed09de66e80df1a3907de34982250c721ac44cc88cb0156113c66e819d11ad05c60cf8d9d19fe103c22782770d2a05c20dfc22508f619cc42281f7037e00d45e686930c7214820dfc1bf03ee2114112867304ee1a4c31c86b11332232c96c819511ad09de11286f9090224e44bb91ff0d2257a20dfc1f7108a089433997d3037e1a4c31c80aa83ef113c2268cce837f5f4c1128d9d19fe35dc6a0837b089e05c434482d90ca9048e3398123037e089423d9471006a2f343498639081e067435880ab132a26644d084331236232c49d83d903be0774b0282630d1e01fc0b68b910e5250a2091c1bf108a048a0dfc45908b65f4c5e682df06ba044c07281bf069a1a7c153814a8247089433981230d2618e4055844d28e22f02091d471033d0316047802100120894339801b03ee031409186930c721ac44d0893b034a297417283d50f5d048e0d2819e818b0314112867302461a4c31c86b1134224ec13b8ba301be2ec213bc1b10d1e091e95c80d50511048e112867319fe1adc34a844f024507de00d80090042023c06282250ce607dc34986390d62268449d88a902f60894121c2431136343a121c45d01be1b8466741f7818a067c67f869502e205ee08992d9073a06840b44171889e089433986b7024716b499c40c5844a19cc06286930c721ac44cb89a112e224ec0918171115a2fb43d78385083a091c1df960b28e905c6072974303f606c40bd8cab14b9048e06286730d26089431c86b1134224ec0b8846f05be048c225838b2c0a2e441248231058105c606286730d26089431c86b1134224eca388bc10ac21b82062c225033e039434a8171018a35dcb158dd71c62268449d829b01ca0d9c20e824725262a1c170826d011a09dca4741718d6e048e08988c0818b089444a86e0811f0084004822508f6006c047811b0b5e00d4ae68639132e22fc2bb8123018a1d6c62141238c4a304a062c47b023600d42d795cd132e22fc2bb8225134224ecb028c030ce6265448c86390d26048c61280c50485048e160923101fe5b72047c02100120894339801b0246023c0b88c691886304c3498639081e116c2c44171844a11440b888df132e268445f893b2dfe1e6a0b8c6f91b3a250c67f408f803600240108123044a19cc0b886930c721ac44d0893b011e304c06f8c2503ee0e1452e82e5090a101420c8c030fe2137432e41f7844a19cc09181710d2618e435889a11276226c61a408f80420024112801b024605c433986930c721ac44cb88bf011e22ea0b8c22518d247ac67f4123844a19cc14b812302e21a4c31c86b1132a268448d893b05ba07dc5bf8c2518860b7c23a811306ba103c22d819d069a5de413194d483ef08943588997117e11440fb89c901720bfc22c845b2fa62f346cc82df02260d74bc7965504f90bfe228862e85bb1a4c11286390d62268449d82dd08a2135216ec225158505c63398123044a31a437c8d9d08a2103cbbc8523126624e46eb88bf12b625dc924816d0b5a151caf44123844a21140b886930c721ac44cb88bf05ba116c0918c4285bb089435889a112761b840558451186905c637c8170852f03ec14b40c5844a1ac44d0893b07920bb4b0280c5044a1ac44cb88bf011d03ee1c2847108960b84b4780fa8537581465942978ce60a5c34982250c721ac44cb88bf05ba090c3398693044a18e43588997117e0a6c4d0893b0d52044c160960513fd0b765e0953116fd0a6e687953118490a5e11286731aee31a43fe93d884870894339845d02e21a4c31c86b1134224ec37096ed186905c66bb8a5918d103ce3f883ef2fd1039e66c832b181d023e924816d03b5012636e8efc8077498451d402b984e30549188bf680430a5c004c6730036008414d80352a5618e40248bd9163a088c2d794ab132e266c4c0895b117a26ec073839301e600ac67480cb2bda1dbc2aa85530f7247dc17f813509424b3432c85370a721c6c047803b0486020446d86e7001205c41c182dc80571a3c1c98673006a18e4a958bd90b5e))) (q (ReplayFast.packedGroup 6 0x103c291813e848306b42f380f2835b03cc2e280368187171c2974037848204840798009003600dc01a8507035900de07986a7001209043e581210036221c42482f71d26001c3ff80370d26039c4ca899712f222fc03680c3052101b661d828918b100de01b859f00da1c8c07c8ec48483048407980090036171444181c32b821ffc12081ad846e18e434982611a9230b46aa867508a206b4290426193f630ec1a08c46848336443758c5b1ad224ac6d44237844a086462342078f6a0c043c09774830b248c49c41478ffe110a09fc22f1b910486b0c80f2823f29744438a63083657043b0882d040e04fc130870f2d1103ce004801b00ba3744349863901e636b4112811f1b2a178c0ce840f0a4e317c34781ff090a05b4466411f8012017400d8dd101e636b4112811f18be0484ab8831701ce268449d960519520f3c091412180ba002408f8c5f003637440798dad044a18e43498d6d089a10545018be702ca05ec18b85290155047e004805d003637440798dad044a19d446f8451132e268445f893b03ea4f64b02816d046e35b465487fb023d03ce004805d01e6086462f88ed00ba0024079821918be006c6e8822317ce16948f3953f2572541c6ca819d08d65f74446957f274a051c7fb40f38036002402e8dd123ce36540ce863901e6317c347846b03fe1f640b68d6d0b4a102c80986b481e7006c004805d1ba219d446f899708d622fc9ec87d91ad90176004801b0d2e01740798121044a08646d48d7d188e18e43fb828f2a0e35542e781851b4d0486004801b024204ac6be894d18760a5c24e867104810a5e34b81ad0a4a3522095c6390d2e118c405828f0c9204aa120c8ad1b1d04866d48035055a51c49848cf081e7002402e8697003603cc1128219044636a46238bd10c724ae4a9f847128e2059406a85a519c25b8c12c86ad04164b644ca80ff1a42241404540f3852e1a3c09080fb01e5048602e8009052e0e0c31c86970752117c090849d0ce20e2c5dc8505140616e44d08241094624ec68396cb05f6331a090c45f28e2059409043a98c7200241d496e302ca4ccc5e883bf8eca0ee62dc85130d690ea60048d5501ce265c4b883a91b4e379c1d8c7d1073a5e021d4d333073b1d94bf3438b8d2e22621c1c00900ba0a5c00d8da9006a117ca3881650246048214bc3830c7201740048471052e0e1452e841f01f60bfc426965107862a0c36142978d2e002414b8675188e2264616429781ce26544cb9261117e5e8414b438380ba002400d8da9055b1bac24e405d8012006c23591e707060e2c02e8219187622345a482ac871711ac1c5805daa0e4ae4a9f97dd159a23b4abf805d274a04e4105438b803600248f383832fba21240738995132e498445f941b147630ec6c78d1527b22a546a481b319a90e0e34b8d910b4a53244f489772fba0f8c4c38dc8861b03fc10542ffaf1e1fec3ae83c1061a4ba216ec6870ff65e6a147d41b033a0a3a156c7f718590a6e1728026852f252c623429190822092144c19d2509094e227845d08f908b620a88fc8377041c23c80fd2b824f9425c95931cda5a3a061c0fd2b821cd4353846b2c2206ec1f3810727ee0b8cb47885d2a8e030a0e1d5c5011d05beac5879f22920ab408882010cc2016a0b2c1b103860e72024c7c915150066238841f070a5234ac583c12d1e094cb9d81570091002600485c50031039e34992c680e304e495c40198012220c07380710032089400d8165089e586407e878102de18e42cc876f23ed05be1128c3f0d2a1f6caf441659106089460786932bd226544d0891b12765864ae08c070ffe103c22d819d253e5bfa073c0710032002400d888308a20894339961901ce237c4cb89a1117e24ecabd93d90e125bfc661934719ad039e11291eb044a039c34a8894823f1074a4640718036002400c822500e218e488440718ce601c423c9619020e06ec3648c2114b2342a038c883284a0c8c23c86a72c3203f4ae081bb0a9e21f439a806d27ee53d47cf402188ba1b8200cc019023616bc11180090d52008202ac6a708f25a5c87d40218b8e220c8384019801219cc00d86a90032008410c90fb01fe059427885c52676312c8c086930c7201c460c40218032002400d8021023e171433986930c721ac44cb88bf132a25e402a957b2c3230dc0ce8883284a57044fc8c4880ab19cc34986390d62265c4b888bf132a302402a822f19c5047e67285c523d6312a010c11f0012171400c80090ce6006c0b280210d2618e43588997117e08b460486730d2618e4358876f0b5a266c4dd88832c1d0596004801b011f1a9c23c974527ca43ec53194e72da605ba036c6d5186205dc630401980da0064004801b0b8a086433986a92676312c8c090fb0d2618e460c80ff0b3201c6356899512321cfa00cc0090036023c23690570d4e43ec9f29745035e059400c807084fb11841d8406d80da00240f9c479037506fe42190f88377220c3f895bd112e1dcc304411f8bce0022036c06d001219cc00d811f037e09f434986390d62266446581f317862ed40ce848703762f4a13ec1bf033e07ce07293e52a9a003c41041bf83e606fc16f847706ba044c2c2834d00ee50b422541f3806a2dcc4fd8bb4837f19cc01086930c721ac44ca8997123625e445f81bf033a220ca1295c10ffe4a146ab9531271a) (q (ReplayFast.packedGroup 6 0x51c47c40a9aa0e4ae40548ed52a11023e0ac808e848f1fbc2e8922084831fbc91041b98692157c6da4191862e04720a3c85124c22414492814710d104ee3458890826f105c7cc41238d4a145206ac69d0f2e214493089052a9e2492058d5c101fa2064ac982992e5901c6091807101aa33cc0588c112de6085c0be925b1a01048e06a80b118225bcc091813701aa336c65f807119e61a2c05896f327ca065409d9307199904ee283845d080e263448f893508fd04de06a80b118225bccb0c8123848e340206ac0b12de601c409d80d5037226f4129868b024604dc10b96cb126622fc38481910d4a145413c41918d16085c4de96cb126622fc38497c1081e5fa43b283ab04f211dc3fd81911b8e0ef42678361085609048b14191842e581c0b68190826f31ac620840f08ee0ac2091c9bd07ba085cb6589332f82103c09b812287bb31ac6208c330fee0ac61a48c6684a75bcc62e8dd3048f085c92d41b9a30203520c8d6eb017213d209bc1e30819035609d80b12de601c4b2c819101aa085c62081b9081e49c206ac2470d16596409b96cb2fd224c449989370eca24140dc88bf13761c2406a827924b6367c3c887b50562165c2d08cb5098e371a123cd931a6a374c2078f3b12620c3209bd659048e24c449981b903c6048c20a817314b204dc323837b038d06e66358c231e7631020c8c1b90d1611e4353813b110612c4ae094e5032214f426441b9827602c40388c5d1b2634d410b840f04a624cc45f8709045e372a09dc0b12de604ec8c081b9042e31ac22f947d13d624ec23f8419045a30020dcc07101620f74345813b08e206e41c297e9102e0fea0dcc0b12de601c41ee813b23025b7c0918415090a24cc45f870904f21fbc0dc422d82260d84138829724f20fa417392ae8373048c0b98933117e07c405c870904f224d446581132f720eac984822d022649d209dc07101620f7434584712de6586409d821718d6308c22f878f05b251f44f389eb121624ec196830d04c6101420a8c332fd24c443b8877702ad04ee03880b107ba1a2cb0c84712de6035422e96cb126224cc48288bf13021aac07f97b9027606e438483852fd21d9413c87fb083e22da13cd25b1bb106e6b0c807101620f74091841501aa1174b658935119624cc45f8931120a0b643d184712de604ec0f1870902e629640dc81370c8e02e41bc851f1bb637643c886ab065a03fc131847b0fde09e4116c195045a18ec27a8dc684f30fe4201842510720dbc13c43ddade6317410b961907b910360b9837b026d0fee3bb8207883e081a1eed25b1ba50ef64de8d9f196a371c20685a10e8a156a1cad0ad29a215ea186c47f26b2117c6a14247937a5b2a09dcc6b02761a6c63342078fe20e140ab861a838f367c28f8d1a837322fcac081f10c9a0e5209dcc6b0a3e308a09bc911117e07d40f883a3074e193417c82ef025d02c603880b1297e33ca058d4bf0161048e227925b1af1035622797b481631714227868f00e2374c22f9507257254fc0588d93081e11dc0e38dcf12620d2479d8d3481630354238816503620964105869d048e37f496c80ff0f1a239469a82d7003d01ee3bb828680e301c40588c110cf6085c0918d0108be2964666807b19b6103c19588d10a4624c40b68cf924c219f4a0d8cfc80f71fc42a1838514ba076c20f83ef08e2562c17f807b10c5048e60882172de6220cb0c84b12b82336c67e87ff08b6103c0ce83bd199a4d1c67c86351dcd02c603885c51a0202c466d840f2946103c219844d0abe33340378cfc816301c42e28d0108be150c23881650246541ca9f85350b361e349d2830d287501c622783dd00e226f4058813708763104207847f08ee24c46338f3b0692308a09bcc6b042e26f463589431b3d02c603883dd0ede53e495c80b92a0e26f43b78d9f081e02c46a1811308ea0d2496c815f0b3606bc03b844f08fe24cc49b89811376081a038c07107ba0fea096c67b14b101c63b7854308e20594091817b025a05a4a8392b9034223941058ec100e204dc09d8e71205a06e47f444ab882a4a3437043dd91061dbc227843b2c321714620845b081e11fc4988933126e246c4c089bb096211e4ae080fd18ce1ffc3c0819d271a0f743da8c33088256f49a387f12f3e1d643048c630a921c3431a920287f70fec21dc217087502c622780b087f70fec63540478d1e530402344a3889212861c4835288ef117c4d1444390ae12b221bc0ff07a1108634e88fa831b19ec0c643fb940e53e20ddc88303750fdebc88d7887cf0f1c42b95fe87c7339c0678c4c87a314d43c68508879f1a64a7f40b1a96e561405843b38cf6115c06794b7120224bc57a43a98d3a0e0e2cd9468862f11bc138842502ae0fea180d58b2f59090612093c880c31f4403042378cf61dbc11b42f781fa12ecae042ad86ba4a6214bc361269d04061d98100852319ec4684241a3c60902144c2df08de57d2130d7071d463a52120c73725c60d4211bd57b019e23544af8af48437117c10d413fa30a4f92090c36b270901b607981ad2cf209040048237048206b409080f3001204fc3498261033a220c983822f2b8219bc3ff80e7132a26844bc893b00da4a141958da684c304fc120812101e600246be8c3b08a2237c4cb88bf139208bc6c7413f8482048407980090036364462d8da908b6) (ReplayFast.packedGroup 6 0xfc141830b0e9a0222086c10d193102261159731011236fa0a0c16b082502a610b80a882130c84a1880e1021104beba28124821b30042918cac82134d1410740e59a4e308c69d96590a4503566c196591882148c6cb40cd80de007c1b387f108562bbca3a87c5070e0394070818b268e5e3c3fd83670f2a51d40928389011a09a413d948e8153148c4688dd880df007c07a806e8143002c0c4406f803e01bc08380a106ba0b7c35c811308ea5c4c1a68255093e4b62050c01f02260cfa037c0a91ab601bc6c1837b081636ac693801f014231340b980bf1b721e3c9138db5019a1e8c2cd80d5102a001a06acf991f4a10bc2e180991c4a074c7d540cd9a4e02fc6dc8d5b08160dec3c792271b6a2144626867b02e611540f1801f03ea234c46c891303ce20540038db10f463eac34e85df2b7d02fe0dd801e815301bc0548d6b1a9e103cb2c80a11866085c228847d126622fc4e48b5d1ae205b4117867d1af211dc6ba40a9882a1134037801f014202a410b80710376308c6358b45299102a600f81bb2abe02fa037c01f019a01bc6938dab28e211c4a96869d1b6a14d4626867b03c6119442895cb07a2278c07f88c50422082c2e685cf0cc209046d8406f819a028422f80a901aa085c0378c33089a57da06ad55f2dfa30ca054c0a91a69033606696191b710336b0c80bf803e374c6bc8d4308ba51c40968c6a8153308c0968d0c814351c400f408f8ec60a1a039c26d2a0d01c610b8c4080df105410b8c32803f01bc00f80cd009310a43ec87f1009101be00f94bb003e01bca5f8071199a304404781730f46585468091e719b60dec205922719fa02fc66d846b197e31c40398265225e02847c04071803e11acabf801f011e1e8c084806f297e0dacbee888d000e5854097406f803e52ec00f807108d61e8cb0a80cd00de33346798d0118e2105c2cd91e70152336c608837b02e6489c67e97dd111a18ac0038fa480df0334038801f0f46479c054806f1a1a308c68d8d3518f205cc067943480df479c03780d51ad631746c98ca703c60b6a06ac06f10a2479cb3982d92c2a5f74446800727da05040868c3303c6115c13380d511f104363b7967308a60dec4048de3021a033ca6e41419a9e3234404823b1ee104be7058fb3021a05d44048d708153007c235888d015101be635806f1ba504366118c01186631ac16d8c408213479c00f40cd803e02fe446940e80e3023c00f406f8ede0eca00fc07119ce04346dc812f1b06118c0a08d5b003e044c23a91ff06924b6433086911b6a0654bf4880b0f1a1d9443789e511424a146d888ad189a115c13c83610856094caae92a925563bac3ce83530e5a112416993db1f51007e03881411ab604346dc812f1b06118c6738b151a4e0b643c787a30d3a05740378c4d028e078c22b8dab01aa1a2c47c89b72fd21d943b88777296e0bf406680bf2e9a047438c94c928d2007c3d884a513ce15fc08486f507020dfc3ab86ca82bb36e434e878f05b2356c23188511b6a202c0ce889f0fe20c9c4f189e513ce260448f88a1121626ec1ef9285065a32646d8842b2f1e22b43b28c4d0f62078c22b83cb118623ec17e91d70702033437a838e828f339c62684570f1e0b641f88266828301c40978d83021a36e4205837b037201c40978d8306f6339c229810d1b72118c69381411b5652fc62681e30dc6278ca64414199ce0b64428876f02824ae405c84208283339c62683e303c64ad2097c12f14ba05048ff82e70cc25fa41fd877f0ff20fba0a0c12f070a2974038810d1b721e34a968db5036211c44288ce71a4e107c3f8816f189a078c22b81410d16051a0a0c1e31b560bfc29a82670cf636c41e788f8825f01c40868db92a5a06c46738d5b02ba36ac34594bf189a05cc09791ff25b2199c33481a1054208b464c8395047609040038a151edd04be0388d5b021a36e40ae8dab297e31340b9878d2a5a1e8c0b3922500e20434a968db91ab605746d594bf189a05cc3d1878d19ce349c0b387ef08ca0b640f1868b036211c4428816903420a840bd86670cd6084407f8111011613044838575025e05048d4417b80e2339c0868db91ab605746d594bf189a078c69387a32a5a05cc3c681670fde05a4345922082d3119416c84530f1a11c4428820b01fe022c19392e5120e1ffc1bc812f07fa46a4212836e82cf001c50a8faa82bb339c6ad84530ede14d42cd815d1a4e05ec62683e302e619eca05415d8b3614d4673876f0f1a1a7423882d908ca243407f820b0342057462683e30cf657c4133415d82ca05a2086c0710b8a1a9c23c918121f64f946269745021a05740fc84b102cd099e22b94ea82cf03fc6938ce71b6a06bc007869902ce3b841de96331b5614f4345866c83f301c40ae90fb01fe460469385c5189a339c98c952d1b5636d434c83bc82bb4604693879119ce0b642e28c4d08ae078c9f2819521f603fc6ad81732c32360c230840b06f64ecc97289071212193432d885310aa22fc488891f02ba07e40f383a307b2033405f86ff04cd0ef622b876f019e1cfc96594b6851f173c14743ab9a86367c1328cb4856358f4a6442799b06227c4f389bb13ca247c4f18981033a5bdc64c96692df61104a634253ac6a003c21583612cda06bc89e817f1f51051ebf487651b72349c23282d9070a11c43f8841f116e))))) (q (q (q (ReplayFast.packedGroup 6 0x54b8a912329a63fb200ad4290cc256f43f880fb07260c4c1e28015088a1f9a014c0cd003e01bc07d947100164d1cbce828302da5bdc17b80d52b7a1fc41c980e500ca0994891801586260c54176915d1dba429437f8033048a23844e387d70f761ef4134915f095e1cd439d8059228a04f40a484e68017033400f806f01f65bdc3f894711106002c34386ed0052005402886010baa01c4084807d050658ec03b965300c63d1c0e08e1a80fb3ddc88c81b7039a3f5cb958e5c80e332646008cb501ae32c2028cd831882367c6cd807108a21a6c0e340158052007c037800b0dda5e3c3b28687086a177444180cd01f65bdc3f89471072605b40bf818700ca02240288111021202a442191d3027226c4141963b00ee005403e85f7272a14bc2cb812f06c904e672593db1fae06746ed8dcf29f236d2054d16d22221b1c4d8828529e61ccc141963b00ee270c8b1871922de45a47378fe526aa184c27c84d08053007c037800b0dda5e3c34387f101f60c4c01483c5088a1804a4080538cce1322014c01f00de03ec005978f062600a437687650d0e220c06696f728e205b40bf806501120444054884300a2014c4d882832c7601dc03e93950a5e165c106812f8d2204bca348db8825f04bc10b8c5d29f231aa03ec0930cce0832028cd271a6a308c0288d4280a7007ca3880cd00de03ecb7b888300161bb40b6806501120424bc787f101520ebc41c937f04d20c24a0e884302fe0c4c01483150eca1a1c02985f7272a01f428b815080fb20e44218883003e01bc07d81bf00fa08240d780792c6a19b484d874080fb007ca388147025e36ac1d48db880a705fc088816d0bba0e4c04997fb0cce02dc013805327b60832029c0531072210c0df807d00f22ab40e98e611cd639a427583d71cc501f603e814709ae04bcbbb8da4825f491c498893324c222fca248c6b16ba374a084c3ab04ca5a7c6938d3f01af114423b40a9af1e0c4c18a85dd0fe20e4c17683c106f20e2413480d7015253cc399931281af0eac132855f1a7d02a68988edb212a1bfc3638033300902266c18c411b26367c038829080cb32646008ca7196a014610b829080531a1c3f881870cfa0f14007844524da083a005c883019a007c03780fb2dee1fc4a3880e501aa59cc08682650052002c0289243099610d43bc86610636111c0844051803e01bc06680fb0fe25bdca38888301ca59cc08680d504ca00a4005839300a2022405489b1050a53cc39982832c7601dc73c8065296614b4b298dc30c6a36fa032d16d22c23f947c3916300ca45ba054d111223e444c7bb8843107217ac88c911b224237642808803113902260c583b7002e5d8a028c01f00de033407d87f12dee51c444180e52ce6043406a82650052002c02883c5078e11142248387108620e418c81110172035c26f8089136258ec24f8e790a5a378462a8dbb031a3692044d093223e444c7bb911922364484280839680a34d140c58017070e0a0c1e0911f22263f5c41c819d22321f042f28dd48017002c070825105060c64888844910860f1401f8e4a8053007ca3880cd00de03ecb7b888301ca59cc3f880292fd21984337805101120c44921812f0272210c0a089b12c7614b42e18e9f18aa36fc6d281750151050600f806f28e21fc401497e90cc201440448311019a03ecb7b80e501aa220cb39810d060a490c337812f0272589cb2582390cca198c1328141032a081405b814302ba01fc15188f311ea498448d893704fa10cc1868db9283636d20aec15d142a059c0e481cd1c65059e51c80a918c5057680b8e65038a3dfa09cc06f2fd219847d48445070e142a097d2432dee039406a9673021a09940b6818b076e005c141912d224a3b6c2a68dab01523172044c089268a0f141e38445070e04bcb134089841e111c18f81390419014603780292fd219bc3308663003e51c406680fb2dee220c0729673021a1fc400580e104a2578c141831f0892111cb4483c5041e210c41c816d007e003c38b87cf037e189c8a384d300a202a4631864118a901466d886411b4900a600f9471019a01bc07d96f711060394b39810d01aa1fc43b28779062a0c4c01483e7078a210c41c8379088a0e241348051099602244d882832c7601dc296820f0b861a4474f8dc7070636ea044c01f28e2033403780fb2dee03944419673021a1fc41898029078a0de406a831507ce210c2228839071209a402883870222082c044807902a1022600f8315062601bc01483e728e2033407d96f711060394b39810d0fe20f141bc80d51086111441c838904d201441c381112731014600582830112003c352815d06862c04028415d8f46152a044c00b04ca083c3d186a50e8205a49778a15012a37849238931123609f40ce81b715c23e02014c01f06260c243bc877328e2033403780fb2dee039406a88832ce6043413287f101125f0c42188390052132cbd6934503161f3c00b87c10506057409e936302920bac0b38169037a3f8477c85871fb905a68a78fdf033a2b820b3d0192cca1eac80d415d908606fc0a38aac805301bc3f8801f062651c406680fb2dee039406a88832ce604343b9830901125f0c41c884304ca0e4c176800b005200fc0268283037e2ab40e98e611cd639a472487bd0bca27720a3c1bd03a638aa044d65511ca50740c593670016) (q (ReplayFast.packedGroup 6 0x2ea41118039006a04ac688868d2ae2348c338839d2fd100e65d4851910c21a2c01bd4a72fd1007e01b801f0072010400d88890385010601b81fd007300dc0328019007200246aa4037803e00dc3d1806501160da402080e5186a08643c8902e808303cc00f94bf28921e5c4f48977006e019400f87a3011611ac1b4848d10b210b42c0804117ee4474613408b811652fc079408b811630d410c87911699022e235808b01fe084433086970b4a4854a34408ba892279c485808b180a169433a8219146d00de032801901e6357451d89e912ee007ca5f80411851007e0328019003e00dc0528bb523f201b2052c03700ca007c05286a72f4e4cf44448e930d4e11e4b1882e30bd1029601b80650032007c05280f50b3e30a446f899b137622f44ca8919120a43ec07f84790d4e5d149f286390d2616e454886d701fe4f443c8859323ee1edc377832e814b49540d64037803e1a9c03280190b8a00dc0528bb4806f019400c801f0b8a1a9c01b81010d2618e40528cc52a3e30a2080c1fd09623562052c0a5006d039692a80f280af4e9437d93a2803f019400c8057003e2234adc80f2803f0064032805702c211acbee800701ea223408480f329ca064c008868b0eca1dc442f87d102021d240889385003e0392088c371085a1dec08885a70f662f02088c63f0d6a26544cb9261117e044454a81750bf6332a080c63f0d5216942e486b51f4e26540ba92610221007e0808423003e468414988a68223512461a410d89864012084cc2f199225b45dd4101a342007c14e917081eb08641118b6e81cb2e045fb896d18d9015e5da82231aba0d2c02b87650cea19c461487831aad03864cb846681bf18e432184f51b45035e3a287b681ab16943c891f681a30b2c71840cd8b4e04142c840c58166009a053c0ff09bd01960538064816325dc4b0925f0d59019600c8065018a3ffc079868b297e02c462740c580ca00647ff80c5189e01b45ec82230d161af4bf4837313bd0316036868b01635fa43b287b28113093c2ca40658cea0864036868b2fd21d943c885a52fc9017610c8457152a3b9c45f8195132e083c3488e30808319d410c924a8067021c2da81348033010400c803300ba171460a405d806600641128675249601044d0893b06560192020c0330032343c020805d011252fc60a40638d4e220c34580b0806700640d680330073220c213403381e6018c00c8041297e30d40198c31018a5122019c019008252fc1128c3508ba00cc2c68c2e80671a94720853d0d16091c48e401980da010401c8019014e52fc0198c210802031699295d0806712c4a5f86a5044a30940198c1f015319c424e40338d0a03442e883e12f1d006601c8033014e006406280a9132a265c93088bf0e12143200cc7f5019a006420f83852f1e1a040ed82dd14ba0f043b88bdd02ae12d4592884a819b087c33a924b2fa6114410f8675134224ec240840f093a3472062c6390c7e34e2019c039096254b410f80c5249205b406680a9134224ec019832b07490336062924902da1e8c019831d0d165fa43bb87712e9a1fc424c811d0e9a212c2a584d908560a0a062c21f017f19d4c0040a9843e19d4c0a40398072029e0f987f11106217407e84270aad026699a95d080fb06849954039808201f401c408988a2029a03ec6bd00d900e601c806d00c61a2ca5f97e918261d9411280df126e16943c892a280c7114410f806280731fc403680390eca1174a4240718fea17540bf861c80c719d4031406fa7a21612031c69500c50196b0c8d0280c7169426d40598cea11441134051903a1f8a020c22500da1a2c0208051174a1af49838b9326122ec2028c04100da117402880590b3e1df4adc86392666220c5dd8bc10ce21b4a02cc45d08f60dcc0ad84831262498451d876b1781014622e806d0d1611ec35e93072fd21d9402c80350d2618e4381805117462dfc2278355268202e4338962b17d9014631c869308ba1e3c095851f00a2463c227976b2ae22e5a02cc06d0d164c1c23d86bd06e61a9428a8051111640a2028c6972b96147c4f4844f12ee38c45ce404180da16e432280410b3e1df445a86bd2b9a4ccc3e889971a1222fc38485fb182a05b4b3740418c8a16e423d8041196e014401a86932b9a546c4d08c1512761714473824280a3113c258925b1a1d01062dc806d0d1611ec3f893072fd21d9402080350c7257345018997134210144c0893b00a23304062844f1dc9014634597e90eca117ca42404180da1a2c98397e90eca1a9428c85152fa6010449c89770a0a18fca428d3c80835b2c9238cb880671fd4abc40298b4e5732011c68b2851007e85b934b1e364d248d092831d0500569de83948017002c00f86bd003e002c45a80e90efa00a4190871300460b8417180bf28e20ab4adc9333107e1f8441e88310f4658540038015023a010412f8099011a0a9c47582950e82050c9914029817e007ca38800b01d21df4156868b2b7222d41b397e90f461fbcb0a883f000e005409e8149218e522c7a088b8802b005401481cf03ae3892014cfab03963ac200ad1cb1f320734746400b803e01bc00582df06ba1ae408984752e26595450c834d2d560384092873904e601dc13483e502021984431400b803e03d4014801f28e201bc07d80cd2dee002c9a382f701aa0394b39810d04ca) (ReplayFast.packedGroup 6 0x122084c4630f1a3d1207ac4630b65016634b845f00b1036634a951e816f1a5c22f8226814b280c5b840a38ce230f204ec6390ded023e22d8884811b1a54718408b88c619c431f85b280fb0b94087853f01b202da03dc5bd267d014e36686cf00f5008e354883a801b01b435e806d263201f40068843004500361c9800908ea00343fa80a30116023403e841f00a6044c04e836102a61774bc79591011e401496c907320ee1bfc04f93230d8e38fc82d89c5053e13e47e9408f8c8618e40528dc480fb028c1c9800923020e4c004800d0fea028c046807d06c2022c089847501ea04240a58053280607b404740538d0a12dcbfc97fb00a503d63fa884f02a25e3a03ec68500fa13040c386050cce47fa06fd70704c23a8c43a8eaa813b1a142608187001e5dfc302408d811a10ac20f839300120034051808b297e054c08987f508ea4d1cbc7822f0d021dc40388839108603d42518993027a1fac225810b023a59d4140816d0d2a027496c40a59b464c24676409d880a0654b959685013a15c42b68e9f014a169427e40a5824e327a04ed685029e165c2b3809d0d661ad433a86390c86314a04ec997133222fc46581d903ba3a8c31c80df2492314a046c3930012003404680a280fb044c1c2807d29420294013408d88ea1fd4089809d268e5e3c117868100e2128c097844b05ca009c046966d02824b9a04ec6850982061c12b809d029218142e983528117022c08641538852538a0a4c4c1030e556cbc540a380da0034bee86810d0e0e4c004978f0ee2081c0a483770b4a0034bee8123006a18e41c9800908561fd4051978f0ee21a049e2868708ea054c2248389070e047411882750e96084416886672e761814b039301167d054e091842b0fea4f1423a8071089608c425983391bbe25020a4c06d001a5f7409180350c7240a2091c6870245050613a874b05a50036006806c824f321c0958ca2801b0034011412586c20492086c11308ea4d0c0d481a309be029615080a48213112401f409d8892562a01fc7052d0100361c98009001a49fc1c2841f294208d420f8385280a0f0c32e400da6320e4c0048475007e10ac34597e90eee003408992d9297e0d8425183c2801b0e4c004803f0d165fa43bb87710fe210ac00680a3013a1d2c15d97350239028e15c814107820f1c3f4838727b612ca04ec03f001a0e4c004842b08ea02741058115022e0cf419b92631dc1027601f800d0726002434597e90fe210ac04e806527724ae43cf8ddf112615b429585a51b7a419a04ec03f0726002434597e90eee1dc43f8842b08ea0f0c2248389070e047413a810904620d5c310884a801b0e4c004868b2fd21ddc3b887f10856003441b874b0f3a0474b3683890de608d41808fa8801b0e4c004868b2fd21fc42158475014605043f487670202082c08a81171dc202741a384e50c723efc81e907720e6003480b4101ae564f6c1c38fa881471ddc215847502020b4c10584a300ee08d41e1403f87260024354803f25b247fca5f80c50692003c3309345008620fc42197e929c20f141c3849f2e56377c5569685144e522408640438fe25fa4a7083c6807f1af41c9800908ea00fc3ec8376807f0e4c0048475024e20fc4218839116a1a2cbf4815b0416083c08b86690d4a08d43b381532dae5bc4051803f008613942ba851b2d7205220a9c475041e1a94354815305165d4c513902882b71a2cbf487770ee2000c45a839302b60574b7880a30fba010c272903120465a747a8415d872600240ad811708ea054c0ae92812b5a0d3c2248167001e4c2ca7083c482cf5d342a5811c82bb1aa497185c90b4a5d4c64e906682a71aa40a9415b8726002423a86a904221a9476f80f502a75a140a941278726002423a868b0d7a5fa422187710eee11241c4811d024e1ccc396834e824f0e4c00487f108ea1a2cbf486bd08861ddc2518117070e08c40ad84490ee20e2408e92eb024d056e478971a824f1aa41c9800926e61fc4aad815b0b921694ad08127207622bc5e7415b8d165a14bf441538b921694813414982923e220a8c7f10886212c22483890c4220bc39e835682971d24a01873306ad05268bb91992d3a466a0a3c78d1b650506126971a825f0974221968909410496092812e827b0a6c2b9413988ae19d40fa412f883a5e92092c271052e069c20e81a105ca049401340f5a75e03d41a84125849a5e64543411182a615b40a54101822e045423a82d502020b4a084c27524c504061a3824d1dc103d61a692ab25521cdc2b140c5822611d41ae82df0bfe03a4b2a8a18814b0b940f7408b8ba25e32032c4750652521c118977b09bd017613681fa808338c463040398c7a16d4357401fafba307a00cd3d10189002600f801900720104004801f003200e40208d05297e3054235888d2fba57142488d09196e101431f805c808301947ff804080cb3ffca5f8c19043252fc60c86750d161af49838cbb1a52115c3c685a5249648044cb8d11117e269c0ed4039803e019401c80098012341a01cc01f00ca022c6878697174a16e401c8161111a3054adc951b196d022e0fe803880cb00e4032813b01e501962f38039803e006401c8d04808300246904039807212c401a86390d262ea42e28c192a3e07cc65d40399a5203cc34b8ba9007200d431c80411832547c35e8cba8083))) (q (ReplayFast.packedGroup 6 0x1ad432181a9816a3112098c697289227a44f58977127604c2062c021008218e4062862d00f6249a093c0cd0042119434b8009024e1e5ca98963d1e89033602080f3297e0104079802108ca1a5c00487971e8a27a44bb85a51c621ad406681998c7205ae09185be826338c430f8c48824f06a45b940cd83522f4a046c83503962b82010c0212fba023408d800900420e4c02080f3004a071c5558995132e246408186590f220332081c04101e61a2c09281c7117e25c4a988c652d7e026c2f84057808203cc4fd8c6500531a2c04d80d4804b11ac34692c103fe264402b4021804a023408d804101e60024354802101fa00d42cf83730b4a409c3f797610b910086012808d023601040798021024600d2010c025011a002408180290041040e31c86930236010407986a90b4e21dc3c886b52a2e47dc0588995133602e43b289bf123222f43cc8669020500960468009072601040128007024a046c00480fd0b3e0dcc7a8412582ee05cc63240fd808227ec31c80e7824e313a06ac17702610096046811b00120e4c02081250f4618fc012859f008e0dcc02085b90d6a266c4d088bd12760084674879101aa42c417c90b2804b05dc02080f30b9e04c427f80410c72009433881271b65009631c804101ce265c4cd8999134226044b889bb119624ec0108db319d205dc09885ef0b720b6422987d10fa603f4bc08765017a0bf43da816b0f0e1e2c0ee8199004902360e797dd0119073e0e780090726001c0f68173008207aa0f6c1cf00120e4c003804118ca05dc0f5c7a30f223d720e7c08d036f010407994bf02c1023602080f3001202340e781b703d600844988933123222fca988c690d4a390434a85330a7a174402080f30b4a1e442c584cd097e189a0f5c041001202fc62741b7801201044fd81b6839f010407994bf011a01040798bd9039e048c0cf41cf80120264010408d808200240f581cf2a6222fc4998997004202346d941cf838e01040048c65189e117434a81ce83d7010407994bf00121a540f541b7836e313a0f5c04117b22fb422e8671039d03860208bed16fe038495d403baa6200ec46741db8b1a31820e7c44d101d0736004804113f630920e3c0410cea19c463241c58c965b8204dc7d1111a217a020c1cf00120734020809b0b8a460410c822510ca220c25881c48083010405fc0bf2a6101060e781c700da171425882990d7606dc34a8040838f01b40be85c50136219444184b1038e312a0e6c06d02fa07320e7c17d00d9073635384792e8a43ec9f2888327a2435a098c67108ce173c318922a805324e44bb8028824f10540b840e1917e0382081c6870d5242c43c881030172033425b82030a6615e2053c0b901da037405381308137026c004888708da0e4cae094e70afa4f9487d8e6d106a112c4ed885c82071e4485880cd0f6a02e429987652d7619b207ec2230102040c438406f85da0e4c1bb87cd193500e61c982ed04764fb47a6403380725454019406381fa58c43af95c1103e4fdc0938f650d4e1a2c031885b0f8e01ba0e5c2b50f82276c4e541c7831630646278c290c7201b4b0895c1053230dc3ff8c49033a118424388c727190716627806d2c221a9c07e84792c621a2c38041818302070e0b98177189106fe6048c2904762fea03dc5a5036e00244fd86390bba01ec35a899524c2007ca2481bdafba313a03dc1b70b4a00244fd86390d2601b4bee96ad189e30643c88c090fee512427782d9186e279c325952308e206c445180ff0b16084410584cf0cd2068403d851c837730943fb8c168373053c60941b7844a0024088c6bb2ba10316112800913f6044404c86e0808701b4062804281d303a43be82ac80f70a8403d41af882a02aa0d6d4bf00d906a6226851e80cb019400640398ce200e2066c6950199069e33c975e83471b4418b409b813643ea0c6c2212c09062e1c98008831319c429d41878ce219da0bfc81b031d05ee342851482df35cc11d8cae82d70e6c1cc85fa82d3087443641678d2e24820aec39113ad056e146815384760ddc857415188a608ec0a840ab8d2e02aa05bc44d0ce202da055c45f01550546204932e829f30d411d8c02829730240a58c28829b4c24606414b83d62fea0a4c69529610506a3e8c34827b3e8c1d09222803f007c60c412f8cea087c1674127910603f4b18875928b5049669e86451b65047645f86168223117422f8c24821f169c5bf4101989e506c61b40e3986a506c613409fa836495c3444095aa5a00d2049c5a50f1a13ea038c38d29fa0ffc785827f0ec604743f696d48093512420040438092010c006806d00cb5a44456839300121aa4119823500ca1a4435381172a4200d41128a1504462f645e1828f17a5010e03683930012044c0218125070a107ca02405381c616f404a814c808700341c9800900920d2496c800f23fe1984bf48113020253843f894290cce52fc087805300865cdc9a24043801e010c1e28843070e5cac6ef852e80a70e4c004834925b2044c8ff86612fd20404a148053297e089433393230a3a027c038972b029a15c4049409f801e509c04f410f801a0e4c004804906924b648ff86612fd2044c0809429297e089433385bd0ace4c8c28e8093013f003c9a2809e820310ac1b081010221027e0218843013e037a085c3cd19d101261c9800924ba) (q (ReplayFast.packedGroup 6 0x226019847b012d00a60138011008203cc0148025001a022431c86430b7e359435297730936138c0c183e4811300940068041178200cc013801101e600a428281711342211420c893b190648dc3f78259011500ce0138025001a010407980330c72190c2df8089016a354a019c033004e023404840978022010417a80f281230094006804101e600445da80890bea16fc0958bb280670094006804102c23572013c025001a010404c80270c7218fc2cf8d7326123322013c02701322c9c04e4027813a0264008804101e600a4012868d001a1aa46b9850502e219c44ca89a1080a211420c893b19060bec2188ccf0b7e5b2c34985cf087a10fc02388f70a66009c6b2850f0b925404019402784e21d3c1688091012e0964b098026813b0264012800d00822f040548bba8133009400680990c7218fc2df80891aad0266006801108ea026402080f30d1a07fc2d392c1132202e49d2849504150266012800d02c22ed2012c04101e652fc0124029822a5dea012c02501da00a2012c0250b7d01fe04c861e804b04440124029835a00a401280499c0a187a014c029004a1054352801108ea00c4226804101e61a3400686a9009216940308931126624dc49c8911117a25dc35a863f141a211c6cc8bed08b60dec0538aab04061934327816d124a29241d182d705de1f440b78727026a5e043a7866d07c201fc2ae85308053009420a80410b7e027434980292f6238c2045c04101e60044bc080610ee21ddc0ab917280c300340208276805301040b88bec804b06dc04580250236010407980cd02d50096014808b023602f42cf85bf004a214402085a701aa18fc6bf8ce3028e118c205837b08a64804a6494850c9e278c3b288c313022444bc082f305e2018206ac04101e6003408d80110b4e11d40238025091226544cd9261117a042c1dc80a70eca5e04a84865706ee20c423a97812a121f8441e87ed107e1f041c8815d089609d417282cd05a20cdc1ed84de817b00a401287f71afe19c41d880d48053022c08d802901ca02f2076c5d1008203cc346832481cb00a4066808a81a71a3491a803a819b18e4012808d877e4cca014c08b0236003402080f3002200a42df8049af72045c0d5868d0d5220a4aa494330f820c0c2eb85ed04064c3cb5d85750eee1dc441585c88053022c02086390b4e00a4af595090fa21d9406a814723ed00a631c80250022010407984891332232c006811b0052011c046816d03c20334bc087650eee1dc40ab804910e63252066c01108de00343e88831107e20f406a824b192a0f6c49e408d8022010407986390b4e003408d8029008e080c07680dd04b20234bc0856d027a06d2046c639023600443e8883101aa45cc671815b1929022e02080f3011a022ca5f80bd808205ac079408b817a009402080f3297e2f0c0458bd2817b0234006804101e600440d2819f2f72045c08a80bd246e04a40698230817b069402080f305ea2f4c5cc819f008e18fc21880bc811b009402080f30fee0234a5f8bc2811b18e402080f3001a0044046816505ea2e6402392370d024ccc3b88157007602f60a98b84811b003402080f3002202345e980d508ce1f444cb8981122201ba046c1a5002101be17a80472f022e643b287770ee203dc0ab8b85009309c401d842503220f6c9864025804a01242d3804101e622342534049804a046c02080f300220bd458e8ce90b72114c0248d8508160dec03785bf024636cc31f81770d6a265c4cc89811222232c1d383a3090e1f443e9819b032e5e043b291f7017a1e143c4823c80df01046c280f3001a18e40ce86b51332232c2e581dd02da08a2024c11b009216fc02080f300220bd467492b92a7e02e406e806f11560ba2024c0410b7203cc008811b05ea33a431c86b5132e260448880491b6648dc34093330eca1dc407b81570076326a024c5b90c721ad44cd89bb0d260104079801102360bd4006804701aa061c3e88c9b2f0257ac13884250eee1dc410982d102ae0f6c01d40258b4a010407994bf009201045ec8bcd0816009402080f30d1a18e40ce86b51332232c1524049835a01048f38bd88077109401786e529f900a607882f50efa125a012c089033d008608e95308023010401087a301e61a2c012846b00120e4c44697dd00225fac42f80290db2479cabf8491011a4232012c021035a0104079800907265f74012402180120334010861f126622fca98803b008224c49308048804300ec0108009017e3062066c03b0042002402081cd1a52350461286752a62296434a88bf2fa6265c0d58e3110524f3c69e40c5889a06ba01dc04101e652fc066803b008203cc2cf803506e6048c01080410f460024062863f01c9033602080f3297e008402080091a52105401d8d4101e62ec40b881232d6900ee02080f3297e033401d863900821e8c1b980e58f1a465a066c04101c90316aaf8d22807718e402080f300420024694841502e252fc5d84029808203cc010800913f600a460f402180420df401d80c52fba01043d1802100120e4c00380cd024e05cc3c78f5c824f119434b944903b6279c4f482b5114625dc07f85a5038a1aca066c63928924c9424440c5807601043d180f30042093ca5f819f0f2e18e483a403b808203cc0108009019a049c062803b289204c44f489eb12ee24ec30f85a51896) (ReplayFast.packedGroup 6 0x14010801b004600ac013806d02ce00a2015c04101e6190c31c8d65016a35da011c0050042006c0118697004e547c0368029ad5a016466240278cea006c24e8bb4804719d40208bc10b7203cc0b496ad199d001601097dd003600940108041000a03cc32186390fde30acbb08c30800b0094020801b186a30a422f8b6f0b72008400883230d6a05c43068995133610142279261137630142b58f450b3e202c3c080e300564ccc002876516cd008601086970036008c013863f177624840308cc8804f008c33a80210d2e006c00880410d62265c4b880f3004e00c42cf812b005100c633a80210d2e1ac44cb88bf132a498400d80332a3e00c46644033972a2a545dd403194622722014c8b500661f440d38d4a804f008c0148025000e009a014ca990041009e00d86c11aad008e020801b004a03cc34580210d2e30bc3388b6f0b721acc4ca926109c2006c01280411852117c0a040218082006c5e085b9004a071c61a8d7301e618fc35a8169132e333c4b8859f116a1f440d3401b80460094008802108d2006c03680e906c62234bee812127da001c31f802702e63e3a013cbff275a303200dc021111a0044a5e80232fba009c31c859f23ce0094003802900361a2c42f87d12a6205cc31f88d31226079c66b8039191100a631c859f0d52289c0b9863f007233da013c01100422234a5e97dd0046009431c806d29ca167c12d863f181a0ccc5ff4021804e00844a68023004e00c40108639002201b4226868b0d2e009420a808b245e1fbc3c0876300fe1744910891c80430044018806d01d20084013869700460094024867508aa18e402b8089005219f2044c67500da36043218da319ca123c2de84c7192d015e33a8025030207d446792610c7e53246bf403180620e2c0134031804e1a5c011805700621fbc31c859f006a01b4bb0864319be24845e74057804a012631c80568043012433a80270d2e0082030c6390b3d00c63548a15006218fc5e9892119c501260138023004a0044044804900ae482c012806d002203a4030405780ae312a045c01100da03a4012808b0c7e0532045c6a900ae2852044c0490129015e00d863f0c8606a462440498c72008a002c687284a1fbc99984350ee6055c6fc884b000a09a2013c023017e009a014c16d023a07d2013c02500825afc07986390c8631a405a8c568047008c33a80290d2e0222011c029004e008c00894bb0d2e214403680250022015c327804908c60dec095840b00fe11d4089810d26860654045844d0c3e48bc19889310f02098cbba89248117249c2e884c10fde5fe203fc06d002203a40128c4b00c34c246074049804a012461b40578d2e009435889a11276187c07a8c368053009c0118029004a00440208c4308ea015c49f8c4e80af06143444027804e1a5c04580572fba008c036801101d2009c34b802500c2482c6078c4b08a62042030c02300da00440748027008208b403f806d004a16945fd86b502961e344cd85bd1376035c622405780460044552802300da004407480270d2e00940208489132a2684930893b0c3e31242d28c0908a651f421c822d17f606fc20b8188804f009c014c6751e2e54c2013c0410046009401381bd008200940088111241631a2013c041004a00440118027154a313a013c025038e3ff2011c0272fba00a434b808b0052009c02b80610fee00d400d87ef2ec2008a030c025186e10540524057804e5f740148697011600a402b802700c202540468b07134224ec30f408d8c961a5c01285b90d6a26544cc92611232232c3c692a10fde162c3ff84cf0c2631143c9875517f501860148061004a009c0628c09011a54b4625408d804a29042ee97e701261db43b4880710021b9c4e187ef0faa41da030c0272d5a01b202bc697004a5dac5b9844d156d00a601485a5136500a601397dd008200940738b7e804f00940138029089a1054c0980ab12722cccbb54029804e1a5c030808b004a00a4338976b187a118c5264029804a009c03080070d2e022c358899524c200a402b94c91879015e03680270d2e1ac44cc88cb132e24444ca9261004a018402b808b0b3e1a2c0088177011a078444694bd10be2fe42628bf4811b53245b840578d2e015c22f8703013e00945b880b71879015e4fd868b004a01040468995132e49844b88101283630f43388056811b00942338b0716f1022e33a808994421ac2030c02700c2113422f802515ce1834bb54061804a001c8f3802880af026c6f3403385be0d6ca4d85e0805300940e18f56804f009402081c7004e11340148845006654c445f893300c100ce0128041011e310a014c02708f60254013847b004a03f40704027804e22fc4cb8488804f00a4013859f00ae00442348025008254c46328c43182600cc0bb840b06f6114c35a899712220e8c53b814e80af00940208c4f17b203646744029804a071c78b8028806701040874029804a0104481953116fe2c8c012801108de01045bf8c65020616e4328818714ee300a013c025038e010434986b1132e22fc02b8902804b06b402080f3004e0664013804101e605ac019802901120094006812b01164c24661408b8112022c019802908be009c012800d008203cc00886810b4e1ad44d0933312761dc40c696cb02ae034c636408b804a003404580891729022e01493090065)))) (q (q (ReplayFast.packedGroup 6 0x4c2406c409195a61af4b5680d9013a02fc33c8a58811f023c04c845100e1023e226845500fd00ae08d80f900563b22041c10500ad01eea9f86a507d6017c106402b810601ec048400d810a0422004c00b0162032c004808f2e26002c06c800d0d7a0bd445a96ad013201fc94a80b702f24cb40038f572a5a2852006c053014e00ac0678009011e5c4c16f84750d1e08040ff953f0676204c06d83f304b200341a640d18fee0332067c0a700a6032c015953f096500ae00580d900fe00ac99680c11c260262015c1e30f1a1a74428800b01b2233c46c9261123253244339671019a00ac07f97b90155032e004808f08ea0a24b5580cd0132032c35386a500a61fdc05540cb88ea002404797692e250326004808e80f701ec06b80cf00dd01ee06580c700f502a6207841501a5026e0ba809a81070324065808280b3085402c40a3842a01f2025c07d0aee012201dc03b01a9011e3bb839e807715dc06840378e9e12dc29640098016036408580530012033401b807f2676115c06380c1013205cc15881f0806f0024066800b01b2042c029953f004202643fb80350fd2028a010c00b01b21a3c02980cd08c600da004c00b01b2042c02982ed2a5a00d4054868f2882015c00497e903ee0e1420f83d50095002634784712a7e541c0048047004200bc01d82110416209c40e83f51062199c9d289d72a965e02010c0d92f0602240108377256500ee2388425005e00ec125833505524cca054c00b01b2042c02980a900fe4cec22b80c7018202640b981f1119e235493088bd11fe26ec2db823f0f1a16a495087b70f6a54cc40388010e8e1da4254410b801602c644180088147510402b40938f1a1e4469440418146010405887f70125040ea6480cc8107170404141018206040444688ef01ef0d8c1ad848b0036042c3b2819301ed042e1b1835b0916006c04a810b0852006c0308469013a114c11d87d1084620d407a80e300de054448a891711fe25ac17e82d72fba1f8422580bf072219e46f387c1033d042e1b1835b0916006c04a80610852027421180e301ea01bc0b994b5019e560c06b410180160402084cf531c6e0554945410389e60dac1af810181c203f6446801a81ef537c06b876f012903d60b082af001503cebc08ed52571001600283f681e3001440440ed800a5852033c00500cd03a6002915881cf001418740e5800a26f2060c0050181038e0028bca81c300145d740d9800a2f5a06bc00517c903560028c4081a700146a740d1800a364a066c0051b0503160028d9e817f00145f540bd800a372a05bc0051b6102d60028dd88163001467e40ab800a36d2054c0051629029e0028daa814b00146d240a3800a333204ec005177d026e0028d70813300146ad4097800a35e204ac0051741024e0028cda81230014679408f800a339a046c0051901022e0028c708113001464c4083800a304203fc005189901f60028c6a80f7001462e4071800a30ca037c00516f901b60028cb480cb00146534061800a2e3a02cc0051845015e0028d2680a700146dc4049800a374a021c00517e501060028d00807300146e34033800a2f7a018c4571e0100ae33d859b0a6a162c308865e805359842088bc2804f00145eb8bcb080e2efa005c0050015009600285c10015008eb5c89fd000500860028ce7271e356a00fc0052c99006e0028082802b597c8754011800a36e400280112882339a008c00524aa07946d54009800a020c5eb4005800a08940048219000900260028223001100361da9764801300340088015003652ec00691e7001201043d1818b0d2e008460b85a518421e34a6482b513d203fc058863f003d0086002878f2fba22340038fb3039248ea004c0090d2e010431c87f70376169403d80a309dd006ebb591e716e253244f489772fba052431f8b78802b0034008869716e6012400d8c29002a30dc3fb8c4b069230643a18a3b13c6008460486e30c9e52c2010c04900da5ab449394b0802b001400d806d0d16012400680412a5a06c462585a50f1a008403e92d901d2044c8ff82590cd2014c28e92ef099e08b45fd81bf002a1d14871940321bd008600686970082306403d892709dd00460d681612a7e4ae40d68697008203cc92a80dd173200440cf86a50fd2050c1068ba901fe0512008c1ad008203cc0328bb524aa2e6402392b901ba1a3ca9f86970fee18e45e1825908e2082c07f85a50f1a02c44f48917120228ec9508ba90ffe00ec0378071170a0ddc41f93ac801b0014111800d008206b462780110037010c0c54011808206b4235806d0d1630d456997dd111a04840038125298606e47ba400d80822dfc0b08bd8800b003400880052976008c0108675000a006c0088025241616943c6849d24023512012c023004219d400d80250c7212746ac40258042008c34b8011000a01b4074802508ae034433a801b00821ac44ca89971336268493088bf12ae24ec09c816d11ce355c6ac81090b4a35143f79607045a354c63e84cf0a2100960108675003612746624023800a0044010867500da006c02080e9199e115c9258997117e27246b980232fba3572011c0210cea006c020924b134224ec0028011025e5814422822d1905008600d8025000a004401094bb1851008600d80250022001403680e9180a01049848c34800b0014bee8020800b) (q (ReplayFast.packedGroup 6 0x28a014c0f50136005401c8023085e046cb668064804703d404d801502364ae401c8023204200a471b8085008100a602795211d85008e238801502364ae401c803d0052010407a811b009a0ddc08d952d0b7e11c406d83ed015209641058e530045013608d80f500d5010607a811b01120234226804d008201ae075837680830964020404d81ea036c1bb404181ea02249f2925b00d900a695c8015023611c401e80f5007200a471a8085011100f6027803d1e42082a014c0f508e2026c00a811b257202e401c802901d6036c12c820b00fa03fc71a808500ca16744524029802a046c95c8039278638d4042971100c90056012953f004e01a434192b9007203d4137842f00525e5400a93a107a60fac9d281fe8053009c07a80410ade00a40708311204100e6012804d00fe005419d804d00fe01a407a9327008a0db42178038802b1a0c00a4061908600e601c81d100c101a6034806b0fba3b0c9484069a1d601a4ba0407f801601fc110802680ff03d402680c880fb5d040279520809b03d492a82bd0016009c110804d00861714053404d804e088407a800880834954a3d804517064b7c06d80eb0d0607fc15f847917222e2422c8041033e050c21b90ea80831fdca528b81115a2e2a01cce6f03a6459a019c0390069007600e8e3f209a035482d401d803a00cc06b9048807703348bf403982e6016a01ac00b007201f40688027006a0304047925b00fd00d6068933a8037036403b81de800b006c002888d0131001610a811b01025f7405f87ef009a00d402c80e5075a12140638933008222fc45a80050fee00ea026c7ef0d0e174433e80a1244217f402680f10036046c2d485c72076419c7de94b30382159471e40f182365d842e485a900ee21fa038c05b00e102c610a80de8103002c013801b111a02c400380670016009c2d48f550b92171c00580270036223404c8f53107210bc421883f00060a347ac88b51ebe1c743788f512e3a0b0c1558373135638547a783230f4a020413540efaf0a009a068c00b01fa009a016c359084a0b040688271005e03bc016874b0ee9033673b80d522ed02a60428e3506220c1ca2a8aac814f03c4053409981520334205809881e3079402940d3804e03340698221012903a61c487e5007d02de05b8c85081631f205bc417016d038e3be9298803b38ec00e8e3880bb01cc02e9058800b039403e8049000a4d6a056c0ad0fd20462070c83327e64efa06fc00b004d00ce281803281b318ec01940d789ee00ca06ac4ed006500762748032802f005c00e406f883201ba014c28d0051034636f81a2819f3a7400c40cb889a12aa048c0912f0502ce20c8415081e31ea050c017014102bebee80348157164c329858e814b002c01c40a3804a0dd204ec01b004d025606080268047008c16440878f1a01b203bc087006501ce2d1803280c3075473b40198016006202ec4cf0065016e07e8215018202640f4808f24b602fc04b4059813202ac068805280ab037c0194039817e009a00cc027003200e2021c22100ad00e60608fff265a1714110802080330e1401380c100320c8c0fb841f294201cc030933a803311c41c280270182006420d932d2a0e0eec079401994ba0b5c01380c12a5a0064a9f933b00b2047ca2c80a30ece1a6ca97401994ba0b5c23880270182015400c8211041619843488259015e080402c952f01450066b338018804f0294013809d00723a2c23986e900ee010c13686a7016602bc02d4043813a029420f803910463a2c1c2948d24d61f9402e8880807300e406c804301960254227869d013a029420f8385004e1a3c95c87f12fd202e41e0979b0eca1c3c47d80e1056e11bc40b819081970274052841f070a009c34792b90fe25d5cbf440a581c6029401c80270d1e0274bf48043019e032c04a40cf81b2103c2319622819702743f888b501ae1d94065409d8072036404e8415089a0294021845f08fe029402180391c0a0362065d4f901b102962e28026807303d40134033806600e42e080a4806713cc446803281770dd42b783768073170401280bb007100ce012801b006500e60128033007202fe441801a8177088401940b78822351204dc09b0832105c04c409b81121054046406781e2026c038405d8ec223a201cc0390016557c033401d803a08d4bd7805c8163002c99d4091a82a002a037c2212dd1018e2d4906a80c304049bc402780c6038c013806f00c2036499d845108b6103c048810713520382048c0d9252e010a030c06301c6009c2358091013a06cc21480e10bce010c3c797210b02018420882650f4644ba048c46b00c60244353815911125e1c09f409180de009c03180e302e60e4c23586332fba2234abf8061000e5084080858101da1e8c1328f8080c7009c037806301b203ecb0c809d0086117c048812d01ad018eb8f8043004e108c23880fb0c66517cbee809d00c20d6c00388b30f1a1e8c09b4027804e018c058810128bd02c601396190086025499d80b080c7009cb0c80430d3a01bc04a845723ce036499d851e804f009c235888d2afe124405d80f706e1009e05b80e3012a01bc06c802708b64cec05f8e7d1106035c0be8062816f02dc7ff933a817f02c402140b7816e010c05f931901ad02fe04a823700dd02de04a806f016211ac446813b01d2124c8f781008163) (ReplayFast.packedGroup 5 0x59bc03b84cd02fd001e07e80c1000212c4003816d0cfa002c00e4007800203f4003800baf42040a003c0c1000203f400180150d1e001425880c5012e014c1bd845b0d1216a406589370fa226ecbc088b50eca1dcc3da878101da11d412487df25b9001608d80190002000c352807b2a0e4ae4a9f96c7015a05ec37d4003806a00140384001814a001cbee800b004e02740118095000e17cc05780290012000400190210136005c00f808f0c0e0b02001c405084a20e424280152052000c4998935006a016c019860f117e232c3148e13006201bc05c808b01c60192000c00b004e001c0118029001202540008405084a121400a83771266023cb5688bf24b6012a000c0070046002c3f78029004a00040048095001a0d6400f801701de00ac3a792b92f0240fcb2187ab2075005e005809524b6005a015c095004e0144077802b096e581c3aa973f21ee209c02396ba801b002c0138095002a026c0438033001900960038687001602542f980af08e20d1410582110cce188c012801524410096343809d012a00943aa92210c425e02012c0270b920172000c0270792422401296ad06ee109413890412036000403985c920d50006146874f096e41f483a90510e424f0400085d8804b00940134029804e03b43d1902f06e65ab4012c5c700c5008e01180b10069008e003847102ca009c07a9333056608843b2869100a600243d08056800f11c40058007002a033c02f9507257254fc10586fb005e4e8a00ec0b502ee025a00bc415012d001e068800b013a009c052932d2a5a02540338007002e007445a877d107e20f47ad8f531eb21e9c04d8f5d005a1e8a00ec0d10016009c9968095000e019ca968f57142a3d440738377084a10547a940178016009c9968095000e019c04e8767006a3d5c31a8a15016a086c05e4015802a005c03f801d297e025200ec017001603d400b801500fe495404d809d06ee408421788392a5a40a400185bf0c1e182c7db902500f2068430a4017802a1a349c1801524aa009400e8017115a08d434681ff13224b7c06e82bf00d24ca42dd8569088a1a8435f802321d601d402a8843107a00fa011c6a10d7e19b40a180790bb6015442180e8803b005492a80f5004a1a340ff899125be0374162836d00d21a8401193290b7615a40b1866d0bda063c2e885bf0d7e0074875807901b200ea00ec07500aa018400e4023802a1a349c14015802a0af403f800b0129005601c80f5002a046c0118029007a10bc020902103ae40a2020c0f5017500f602280228053046c03480f5008a10bc71b80b3016d008e07a80150072026c011842f204200a40428e370122))) (q (ReplayFast.packedGroup 3 0x2c04f819d068229240ec81dd100a20343e8863513c25e043b2801b016a0a343a7800f1fea1ee425b85b10091003e378937b2e39002e000800b018900360048015000e030407e80010132046c04e80050ece06549ed800f274a057c6ef800d00b2121449a88cb00361d3c01b80c28023034ca0d8096801b0014000800f2c6a004c87d4009800e03040008002800f085401a80f5042a00d41108005000217140108058800b12c40028221042a00d407a80110012010a002c0050d4a0004258811b013a030407e809900060b1c00389e713d622f445189bb12761214004809300ae020c2d48213014e04cc05587c102f6) (q (ReplayFast.packedGroup 1 0x37c00380c10002000ca83800d27ca003400380c101fa000404c8009002a05b408d809d000a1d9c02c8485126224cc49b893524c224444dd88cb0022) (ReplayFast.packedGroup 0 0xb82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39030 : (runProg 6 (evenMask 217) (s39030,get4 s39030 0) p39030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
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
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 54] [12] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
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
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h39 h56 h64 h79 h80 h94 h103 h108 h120 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s39030 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3011,(R Z7402 u80 80),(R u1 Z3 1)⟩,⟨(R (R (R Z721 u77 77) u80 80) u94 94),Z3999,(R Z7752 u108 108),(R (R (R Z721 u77 77) u80 80) u94 94)⟩,⟨Z1411,Z5083,Z1411,Z1411⟩,⟨(R Z2185 u108 108),(R Z6573 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩⟩,⟨⟨(R u12 Z146 12),(R Z3263 u125 125),(R (R Z7478 u64 64) u80 80),(R u12 Z146 12)⟩,⟨Z981,Z4295,Z981,Z981⟩,⟨(R Z1629 u64 64),Z5347,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6827 u24 24),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z303,Z3533,(R Z7550 u108 108),Z303⟩,⟨(R Z1119 u24 24),Z4516,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1832,Z5502,Z1832,Z1832⟩,⟨(R u49 Z2532 49),(R Z7071 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z502,Z3722,(R Z7654 u24 24),Z502⟩,⟨(R u29 Z1267 29),Z4786,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z1983 39),Z5657,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2787,Z7223,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3031 124),(R (R Z7423 u24 24) u80 80),(R u65 Z30 65)⟩,⟨(R u12 Z794 12),Z4032,(R Z7797 u108 108),(R u12 Z794 12)⟩,⟨Z1444,Z5109,Z1444,Z1444⟩,⟨Z2232,(R Z6757 u108 108),Z2232,Z2232⟩⟩,⟨⟨(R Z191 u76 76),Z3333,Z7497,(R Z191 u76 76)⟩,⟨Z1009,Z4350,Z1009,Z1009⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5377,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z6849 u108 108),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩⟩,⟨⟨Z357,Z3577,(R Z7576 u24 24),Z357⟩,⟨(R Z1147 u94 94),Z4551,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1857,Z5533,Z1857,Z1857⟩,⟨(R u49 Z2579 49),(R Z7094 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3764,(R (R Z7677 u24 24) u64 64),(R u79 Z550 79)⟩,⟨Z1327,Z4808,Z1327,Z1327⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5710,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7255,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3093 124),(R Z7440 u80 80),(R u65 Z64 65)⟩,⟨Z906,Z4145,Z7844,Z906⟩,⟨(R u29 Z1477 29),Z5133,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2257 12),(R Z6787 u80 80),(R u12 Z2257 12),(R u12 Z2257 12)⟩⟩,⟨⟨Z258,Z3399,Z7516,Z258⟩,⟨Z1031,Z4419,Z1031,Z1031⟩,⟨Z1756,Z5430,Z1756,Z1756⟩,⟨(R Z2485 u80 80),Z6887,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z389,Z3633,Z7602,Z389⟩,⟨Z1182,Z4618,Z1182,Z1182⟩,⟨(R Z1920 u103 103),Z5576,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2626,Z7165,Z2626,Z2626⟩⟩,⟨⟨(R u12 Z574 12),Z3832,Z7708,(R u12 Z574 12)⟩,⟨(R Z1355 u94 94),Z4837,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2074,Z5773,Z2074,Z2074⟩,⟨(R u49 Z2902 49),(R Z7303 u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u126 (R (R Z3208 u94 94) u125 125) 126),(R Z7458 u80 80),(R u1 Z101 1)⟩,⟨Z934,Z4171,Z934,Z934⟩,⟨(R u29 Z1564 29),Z5172,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2313 109),Z6808,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z285,Z3493,Z7534,Z285⟩,⟨(R u93 Z1076 93),Z4468,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1815,Z5455,Z1815,Z1815⟩,⟨(R u113 Z2516 113),(R (R Z6975 u24 24) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3677,(R Z7633 u24 24),(R u65 Z440 65)⟩,⟨Z1233,Z4692,Z1233,Z1233⟩,⟨Z1956,Z5611,Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R Z7200 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z591 12),Z3881,(R Z7732 u64 64),(R u12 Z591 12)⟩,⟨Z1385,Z4869,Z1385,Z1385⟩,⟨Z2144,Z6191,Z2144,Z2144⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7328,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3017,(R Z7407 u80 80),(R u1 Z18 1)⟩,⟨(R u79 Z769 79),Z4006,(R Z7765 u64 64),(R u79 Z769 79)⟩,⟨Z1415,Z5091,Z1415,Z1415⟩,⟨Z2189,(R (R Z6651 u64 64) u108 108),Z2189,Z2189⟩⟩,⟨⟨(R u12 Z161 12),(R u124 Z3297 124),(R Z7483 u80 80),(R u12 Z161 12)⟩,⟨Z986,Z4314,Z986,Z986⟩,⟨Z1641,Z5356,Z1641,Z1641⟩,⟨(R u109 Z2362 109),(R Z6832 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u39 Z319 39),Z3539,Z7559,(R u39 Z319 39)⟩,⟨Z1125,Z4526,Z1125,Z1125⟩,⟨Z1836,Z5514,Z1836,Z1836⟩,⟨(R u113 Z2552 113),(R Z7080 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3730,(R Z7661 u24 24),(R Z506 u76 76)⟩,⟨(R u93 Z1287 93),Z4790,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1996 39),Z5665,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R (R Z7231 u24 24) u108 108),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3035 124),(R (R (R Z7427 u24 24) u80 80) u108 108),Z35⟩,⟨Z830,Z4126,Z7810,Z830⟩,⟨(R u124 Z1452 124),Z5116,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2237 u108 108),Z6762,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3351,(R Z7502 u24 24),(R u1 Z195 1)⟩,⟨Z1019,Z4367,Z1019,Z1019⟩,⟨Z1712,Z5389,Z1712,Z1712⟩,⟨Z2435,(R Z6855 u64 64),Z2435,Z2435⟩⟩,⟨⟨Z366,Z3594,(R Z7581 u108 108),Z366⟩,⟨Z1165,Z4568,Z1165,Z1165⟩,⟨(R Z1866 u108 108),Z5541,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2590 49),(R Z7100 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3773,(R Z7682 u24 24),(R u79 Z556 79)⟩,⟨Z1332,Z4815,Z1332,Z1332⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5719,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u56 Z2843 56),(R Z7272 u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 (R Z3101 u108 108) 124),(R Z7444 u80 80),(R u65 Z68 65)⟩,⟨Z921,Z4150,Z921,Z921⟩,⟨(R u93 Z1493 93),Z5141,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2298 45),Z6793,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z262,Z3433,(R Z7521 u64 64),Z262⟩,⟨Z1035,Z4428,Z1035,Z1035⟩,⟨Z1762,Z5436,Z1762,Z1762⟩,⟨(R u49 Z2496 49),(R Z6935 u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z398,Z3642,Z7608,Z398⟩,⟨Z1190,Z4652,Z1190,Z1190⟩,⟨Z1937,Z5589,Z1937,Z1937⟩,⟨(R u124 Z2662 124),(R Z7181 u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u12 Z578 12),Z3848,(R Z7713 u108 108),(R u12 Z578 12)⟩,⟨Z1360,Z4843,Z1360,Z1360⟩,⟨(R (R Z2081 u103 103) u120 120),Z5796,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u113 Z2928 113),Z7309,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3233 u64 64),(R Z7462 u80 80),(R u65 Z115 65)⟩,⟨Z954,Z4188,Z954,Z954⟩,⟨(R u93 Z1581 93),Z5182,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2319 109),Z6815,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z289,Z3500,(R Z7538 u64 64),Z289⟩,⟨(R u93 Z1088 93),Z4479,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1820,Z5463,Z1820,Z1820⟩,⟨(R u113 Z2520 113),Z7011,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3684,(R Z7637 u24 24),(R u65 Z452 65)⟩,⟨Z1241,Z4752,Z1241,Z1241⟩,⟨Z1963,Z5619,Z1963,Z1963⟩,⟨(R u56 Z2738 56),Z7205,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z671,Z3885,Z7737,Z671⟩,⟨Z1391,Z4883,Z1391,Z1391⟩,⟨Z2152,(R (R Z6303 u24 24) u80 80),Z2152,Z2152⟩,⟨(R u126 Z2979 126),(R Z7338 u24 24),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3021 u60 60),(R Z7412 u80 80),(R u65 Z22 65)⟩,⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z4014,(R Z7775 u64 64),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u12 Z1421 12),Z5097,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨Z2203,(R Z6736 u24 24),Z2203,Z2203⟩⟩,⟨⟨Z177,(R u124 Z3309 124),(R (R Z7488 u64 64) u80 80),Z177⟩,⟨Z992,Z4320,Z992,Z992⟩,⟨(R (R Z1655 u80 80) u94 94),Z5363,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2382,Z6837,Z2382,Z2382⟩⟩,⟨⟨(R u79 Z331 79),Z3564,(R Z7567 u24 24),(R u79 Z331 79)⟩,⟨Z1133,Z4531,Z1133,Z1133⟩,⟨Z1843,Z5521,Z1843,Z1843⟩,⟨(R u113 Z2556 113),Z7085,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z510,Z3741,(R Z7665 u24 24),Z510⟩,⟨Z1304,Z4798,Z1304,Z1304⟩,⟨(R u39 Z2001 39),Z5674,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7238,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3079 124),(R (R Z7431 u24 24) u80 80),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4132,(R Z7817 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1468 29),Z5121,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2243,(R Z6779 u80 80),Z2243,Z2243⟩⟩,⟨⟨(R u65 Z227 65),Z3375,(R Z7506 u24 24),(R u65 Z227 65)⟩,⟨Z1023,Z4378,Z1023,Z1023⟩,⟨Z1734,Z5403,Z1734,Z1734⟩,⟨(R Z2458 u64 64),(R Z6865 u108 108),(R Z2458 u64 64),(R Z2458 u64 64)⟩⟩,⟨⟨(R Z377 u24 24),Z3614,Z7585,(R Z377 u24 24)⟩,⟨(R Z1172 u24 24),Z4587,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1870 u108 108),Z5552,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2604 113),(R (R Z7117 u24 24) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u12 Z566 12),Z3800,Z7694,(R u12 Z566 12)⟩,⟨Z1341,Z4825,Z1341,Z1341⟩,⟨(R u56 Z2046 56),Z5733,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7288,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨Z87,(R u45 (R u29 Z3121 29) 45),(R Z7449 u80 80),Z87⟩,⟨Z926,Z4155,Z926,Z926⟩,⟨(R u29 Z1503 29),Z5148,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2302 45),Z6797,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z269,Z3452,Z7525,Z269⟩,⟨Z1039,Z4443,Z1039,Z1039⟩,⟨Z1789,Z5443,Z1789,Z1789⟩,⟨(R u113 Z2508 113),(R Z6944 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3649,(R Z7615 u108 108),(R Z403 u80 80)⟩,⟨Z1197,Z4671,Z1197,Z1197⟩,⟨Z1946,Z5597,Z1946,Z1946⟩,⟨(R Z2677 u120 120),(R (R Z7190 u24 24) u80 80),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u12 Z582 12),Z3855,(R (R Z7717 u64 64) u108 108),(R u12 Z582 12)⟩,⟨Z1370,Z4850,Z1370,Z1370⟩,⟨(R u109 Z2110 109),Z5806,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,Z7314,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3242,(R (R Z7467 u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z967,Z4266,Z967,Z967⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5322,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2330 45),(R Z6819 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z293,Z3506,Z7542,Z293⟩,⟨Z1102,Z4494,Z1102,Z1102⟩,⟨Z1824,Z5475,Z1824,Z1824⟩,⟨(R u49 Z2524 49),Z7040,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u12 Z463 12),Z3708,(R (R Z7642 u24 24) u64 64),(R u12 Z463 12)⟩,⟨(R Z1250 u120 120),Z4756,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1969,Z5633,Z1969,Z1969⟩,⟨(R u126 Z2768 126),Z7211,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z692,Z3978,(R Z7741 u108 108),Z692⟩,⟨Z1396,Z4893,Z1396,Z1396⟩,⟨Z2159,(R Z6333 u80 80),Z2159,Z2159⟩,⟨(R u126 (R u124 Z2985 124) 126),(R Z7352 u64 64),(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3026 124),(R Z7417 u80 80),(R u65 Z26 65)⟩,⟨(R u12 Z790 12),Z4024,(R (R Z7781 u64 64) u108 108),(R u12 Z790 12)⟩,⟨(R u12 Z1430 12),Z5104,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨Z2212,Z6751,Z2212,Z2212⟩⟩,⟨⟨Z186,Z3320,Z7492,Z186⟩,⟨Z999,Z4336,Z999,Z999⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5368,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6841 u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R Z349 u103 103),Z3570,(R (R Z7571 u24 24) u108 108),(R Z349 u103 103)⟩,⟨(R Z1142 u94 94),Z4535,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1850,Z5526,Z1850,Z1850⟩,⟨Z2575,Z7089,Z2575,Z2575⟩⟩,⟨⟨(R u12 Z516 12),Z3760,(R (R Z7670 u24 24) u108 108),(R u12 Z516 12)⟩,⟨Z1321,Z4802,Z1321,Z1321⟩,⟨(R u39 Z2032 39),Z5692,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2828,Z7244,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3085 124),(R Z7435 u80 80),(R u1 Z44 1)⟩,⟨Z883,Z4138,(R Z7827 u108 108),Z883⟩,⟨(R u29 Z1473 29),Z5128,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2249 12),(R Z6783 u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩⟩,⟨⟨Z247,Z3393,Z7512,Z247⟩,⟨Z1027,Z4402,Z1027,Z1027⟩,⟨Z1750,Z5419,Z1750,Z1750⟩,⟨Z2469,(R Z6873 u64 64),Z2469,Z2469⟩⟩,⟨⟨Z382,Z3618,(R Z7590 u108 108),Z382⟩,⟨Z1178,Z4599,Z1178,Z1178⟩,⟨(R u45 Z1880 45),Z5566,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2614 113),Z7126,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u12 Z570 12),Z3827,Z7701,(R u12 Z570 12)⟩,⟨Z1348,Z4829,Z1348,Z1348⟩,⟨(R u56 Z2050 56),Z5746,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z7296 u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u126 Z3198 126),(R Z7453 u80 80),(R u1 Z91 1)⟩,⟨Z930,Z4166,Z930,Z930⟩,⟨Z1553,Z5158,Z1553,Z1553⟩,⟨(R u45 Z2306 45),Z6803,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z277,Z3458,(R Z7530 u64 64),Z277⟩,⟨(R u29 Z1044 29),Z4451,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1811,Z5448,Z1811,Z1811⟩,⟨(R u113 Z2512 113),Z6955,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3671,(R Z7626 u64 64),(R u1 Z414 1)⟩,⟨Z1228,Z4676,Z1228,Z1228⟩,⟨Z1950,Z5602,Z1950,Z1950⟩,⟨(R u113 Z2708 113),(R Z7196 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z586 12),Z3866,Z7728,(R u12 Z586 12)⟩,⟨Z1381,Z4858,Z1381,Z1381⟩,⟨(R u109 Z2122 109),Z5846,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2969 u60 60) u62 62),Z7321,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3258 u125 125),(R (R Z7472 u80 80) u108 108),(R u65 Z129 65)⟩,⟨Z971,Z4278,Z971,Z971⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5335,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2336 45),(R Z6823 u24 24),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z297,Z3527,(R Z7546 u108 108),Z297⟩,⟨Z1114,Z4511,Z1114,Z1114⟩,⟨Z1828,Z5489,Z1828,Z1828⟩,⟨(R u49 Z2528 49),Z7055,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z478,Z3716,(R Z7646 u24 24),Z478⟩,⟨Z1254,Z4761,Z1254,Z1254⟩,⟨Z1974,Z5646,Z1974,Z1974⟩,⟨(R u126 Z2778 126),Z7216,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z696,Z3992,(R Z7748 u108 108),Z696⟩,⟨Z1407,Z5076,Z1407,Z1407⟩,⟨Z2180,Z6365,Z2180,Z2180⟩,⟨(R u126 Z2990 126),Z7390,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3012,(R Z7403 u80 80),(R u1 Z5 1)⟩,⟨(R (R Z722 u77 77) u94 94),Z4000,(R (R Z7753 u64 64) u108 108),(R (R Z722 u77 77) u94 94)⟩,⟨Z1412,Z5087,Z1412,Z1412⟩,⟨(R Z2186 u108 108),(R Z6601 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩⟩,⟨⟨(R u12 Z152 12),(R u126 (R u124 Z3291 124) 126),(R Z7479 u80 80),(R u12 Z152 12)⟩,⟨Z983,Z4296,Z983,Z983⟩,⟨(R (R Z1630 u24 24) u64 64),Z5351,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u109 Z2359 109),(R (R Z6828 u24 24) u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z306,Z3534,(R (R Z7551 u64 64) u108 108),Z306⟩,⟨(R Z1121 u24 24),Z4518,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1833,Z5509,Z1833,Z1833⟩,⟨(R u113 Z2549 113),(R Z7074 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z503,Z3724,(R Z7658 u24 24),Z503⟩,⟨(R u29 Z1273 29),Z4787,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R u39 Z1984 39),Z5658,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2789 56),Z7224,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3032 124),(R (R Z7424 u24 24) u80 80),(R u65 Z31 65)⟩,⟨(R u12 Z795 12),Z4046,(R Z7800 u108 108),(R u12 Z795 12)⟩,⟨(R u124 Z1446 124),Z5110,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2233,Z6758,Z2233,Z2233⟩⟩,⟨⟨(R Z192 u76 76),Z3335,Z7498,(R Z192 u76 76)⟩,⟨(R Z1010 u24 24),Z4351,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5381,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2420 109),Z6850,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z358,Z3578,(R (R Z7577 u24 24) u64 64),Z358⟩,⟨Z1148,Z4552,Z1148,Z1148⟩,⟨Z1860,Z5535,Z1860,Z1860⟩,⟨(R u49 Z2587 49),Z7096,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3765,(R Z7678 u24 24),(R u79 Z551 79)⟩,⟨Z1328,Z4812,Z1328,Z1328⟩,⟨(R u39 Z2037 39),Z5711,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7265 u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z3096 124),(R Z7441 u80 80),(R u65 Z65 65)⟩,⟨Z907,Z4146,(R Z7848 u64 64),Z907⟩,⟨(R u29 Z1483 29),Z5137,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u12 Z2260 12),(R Z6789 u80 80),(R u12 Z2260 12),(R u12 Z2260 12)⟩⟩,⟨⟨Z259,Z3403,Z7518,Z259⟩,⟨Z1032,Z4422,Z1032,Z1032⟩,⟨Z1759,Z5431,Z1759,Z1759⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6889 u24 24),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z391,Z3635,Z7603,Z391⟩,⟨Z1183,Z4619,Z1183,Z1183⟩,⟨Z1924,Z5580,Z1924,Z1924⟩,⟨Z2628,(R Z7169 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u12 Z575 12),Z3842,Z7710,(R u12 Z575 12)⟩,⟨(R Z1356 u94 94),Z4838,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5774,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u49 Z2907 49),(R Z7305 u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u126 (R (R Z3209 u94 94) u125 125) 126),(R Z7459 u80 80),(R u1 Z102 1)⟩,⟨Z936,Z4172,Z936,Z936⟩,⟨(R u29 Z1566 29),Z5173,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2314 109),Z6809,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z286,Z3495,Z7535,Z286⟩,⟨(R u93 Z1077 93),Z4470,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1817 u103 103),Z5457,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2517 113),(R (R Z6981 u24 24) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3679,(R Z7634 u24 24),(R u65 Z441 65)⟩,⟨Z1235,Z4706,Z1235,Z1235⟩,⟨Z1960,Z5612,Z1960,Z1960⟩,⟨(R Z2731 u125 125),(R (R Z7201 u64 64) u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3882,Z7733,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1388,Z4870,Z1388,Z1388⟩,⟨Z2148,Z6217,Z2148,Z2148⟩,⟨(R u124 Z2975 124),Z7330,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3018,(R Z7409 u80 80),(R u65 Z19 65)⟩,⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4007,(R Z7769 u108 108),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u12 Z1416 12),Z5093,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2197,(R Z6697 u64 64),Z2197,Z2197⟩⟩,⟨⟨Z164,(R u126 (R u124 Z3302 124) 126),(R Z7484 u80 80),Z164⟩,⟨Z988,Z4316,Z988,Z988⟩,⟨Z1650,Z5357,Z1650,Z1650⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6833,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z321 u15 15),Z3540,(R Z7560 u64 64),(R Z321 u15 15)⟩,⟨Z1127,Z4527,Z1127,Z1127⟩,⟨Z1837,Z5515,Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z7082,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3733,(R Z7662 u24 24),(R Z507 u76 76)⟩,⟨(R u93 Z1292 93),Z4792,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1998 39),Z5667,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2794 56),(R Z7234 u24 24),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3038,(R (R Z7428 u24 24) u80 80),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4128,(R Z7811 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u124 Z1454 124),Z5117,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R Z2238 u108 108),Z6766,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R u1 Z200 1),Z3352,(R Z7503 u24 24),(R u1 Z200 1)⟩,⟨Z1020,Z4368,Z1020,Z1020⟩,⟨Z1723,Z5397,Z1723,Z1723⟩,⟨Z2453,(R Z6856 u108 108),Z2453,Z2453⟩⟩,⟨⟨Z368,Z3595,Z7582,Z368⟩,⟨Z1167,Z4570,Z1167,Z1167⟩,⟨Z1867,Z5544,Z1867,Z1867⟩,⟨(R u49 Z2591 49),Z7103,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3793,(R (R Z7684 u24 24) u64 64),(R u79 Z557 79)⟩,⟨Z1333,Z4817,Z1333,Z1333⟩,⟨Z2043,Z5720,Z2043,Z2043⟩,⟨(R u56 Z2846 56),(R Z7274 u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 (R Z3102 u108 108) 124),(R Z7445 u80 80),(R u65 Z69 65)⟩,⟨Z922,Z4151,Z922,Z922⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),Z5142,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,⟨(R u45 Z2299 45),(R Z6794 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z263,Z3434,Z7522,Z263⟩,⟨Z1036,Z4435,Z1036,Z1036⟩,⟨Z1763,Z5437,Z1763,Z1763⟩,⟨(R u49 Z2505 49),(R Z6938 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3644,(R Z7611 u64 64),(R Z400 u80 80)⟩,⟨Z1193,Z4655,Z1193,Z1193⟩,⟨Z1940,Z5591,Z1940,Z1940⟩,⟨(R u124 Z2663 124),(R Z7187 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u12 Z579 12),Z3849,(R Z7714 u108 108),(R u12 Z579 12)⟩,⟨Z1362,Z4844,Z1362,Z1362⟩,⟨(R Z2082 u120 120),Z5797,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u113 Z2934 113),Z7310,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3234 u64 64),(R Z7464 u80 80),(R u65 Z116 65)⟩,⟨Z959,Z4254,Z959,Z959⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5186,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2322 109),Z6816,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z290,Z3501,(R Z7539 u108 108),Z290⟩,⟨Z1091,Z4487,Z1091,Z1091⟩,⟨Z1821,Z5464,Z1821,Z1821⟩,⟨(R u113 Z2521 113),(R Z7015 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3686,(R Z7639 u24 24),(R Z455 u77 77)⟩,⟨Z1244,Z4753,Z1244,Z1244⟩,⟨Z1964,Z5620,Z1964,Z1964⟩,⟨(R u56 Z2746 56),Z7206,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z682,Z3886,Z7738,Z682⟩,⟨Z1392,Z4884,Z1392,Z1392⟩,⟨Z2156,(R Z6317 u80 80),Z2156,Z2156⟩,⟨Z2982,(R Z7341 u24 24),Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3022 u60 60),(R Z7413 u80 80),(R u65 Z23 65)⟩,⟨(R u79 (R Z776 u77 77) 79),Z4015,(R Z7776 u108 108),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1424,Z5101,Z1424,Z1424⟩,⟨Z2209,Z6748,Z2209,Z2209⟩⟩,⟨⟨Z179,Z3317,(R Z7489 u24 24),Z179⟩,⟨Z993,Z4326,Z993,Z993⟩,⟨(R (R Z1656 u80 80) u94 94),Z5364,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u45 Z2383 45),(R Z6838 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u79 Z334 79),Z3566,(R Z7568 u24 24),(R u79 Z334 79)⟩,⟨Z1134,Z4532,Z1134,Z1134⟩,⟨Z1845,Z5522,Z1845,Z1845⟩,⟨(R u113 Z2557 113),Z7086,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z511 u76 76),Z3756,(R (R Z7666 u24 24) u64 64),(R Z511 u76 76)⟩,⟨Z1307,Z4799,Z1307,Z1307⟩,⟨(R u39 Z2002 39),Z5675,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u39 Z2801 39),Z7239,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3080 124),(R (R Z7432 u24 24) u80 80),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4134,(R Z7819 u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1469 29),Z5122,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2244,(R Z6780 u80 80),Z2244,Z2244⟩⟩,⟨⟨(R u65 Z232 65),Z3382,(R Z7508 u24 24),(R u65 Z232 65)⟩,⟨Z1024,Z4386,Z1024,Z1024⟩,⟨Z1735,Z5407,Z1735,Z1735⟩,⟨(R Z2459 u64 64),(R Z6866 u108 108),(R Z2459 u64 64),(R Z2459 u64 64)⟩⟩,⟨⟨(R Z378 u24 24),Z3615,Z7586,(R Z378 u24 24)⟩,⟨(R Z1173 u24 24),Z4588,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1871,Z5553,Z1871,Z1871⟩,⟨(R u113 Z2605 113),Z7119,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u12 Z567 12),Z3806,(R Z7696 u64 64),(R u12 Z567 12)⟩,⟨Z1342,Z4826,Z1342,Z1342⟩,⟨(R u56 Z2047 56),Z5737,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 (R Z2863 u24 24) 56),(R Z7289 u64 64),(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩⟩,⟨⟨⟨Z88,(R u45 (R u29 Z3124 29) 45),(R Z7450 u80 80),Z88⟩,⟨Z927,Z4162,Z927,Z927⟩,⟨(R u29 Z1505 29),Z5151,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2303 45),Z6798,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z270,Z3454,Z7526,Z270⟩,⟨Z1040,Z4444,Z1040,Z1040⟩,⟨Z1799,Z5444,Z1799,Z1799⟩,⟨(R u113 Z2509 113),(R (R Z6945 u64 64) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3651,(R Z7616 u108 108),(R Z404 u80 80)⟩,⟨Z1198,Z4672,Z1198,Z1198⟩,⟨Z1947,Z5598,Z1947,Z1947⟩,⟨(R u49 Z2682 49),(R Z7191 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z583 12),Z3856,Z7725,(R u12 Z583 12)⟩,⟨Z1374,Z4852,Z1374,Z1374⟩,⟨(R u109 Z2115 109),Z5810,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2956,Z7316,Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3243,(R (R Z7468 u80 80) u108 108),(R u65 Z126 65)⟩,⟨Z968,Z4270,Z968,Z968⟩,⟨(R u93 Z1592 93),Z5326,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2331 45),(R Z6820 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z294,Z3508,Z7543,Z294⟩,⟨Z1105,Z4495,Z1105,Z1105⟩,⟨Z1825,Z5476,Z1825,Z1825⟩,⟨(R u49 Z2525 49),Z7042,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u12 Z471 12),Z3710,(R Z7643 u24 24),(R u12 Z471 12)⟩,⟨(R Z1251 u120 120),Z4757,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1970,Z5637,Z1970,Z1970⟩,⟨(R u126 Z2769 126),Z7212,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z693,Z3979,Z7742,Z693⟩,⟨Z1400,Z4897,Z1400,Z1400⟩,⟨Z2160,(R Z6335 u80 80),Z2160,Z2160⟩,⟨(R u124 Z2987 124),(R Z7355 u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3028 124),(R Z7419 u80 80),(R u65 Z27 65)⟩,⟨Z791,Z4027,(R Z7786 u64 64),Z791⟩,⟨Z1440,Z5105,Z1440,Z1440⟩,⟨Z2215,(R Z6752 u24 24),Z2215,Z2215⟩⟩,⟨⟨(R Z188 u76 76),Z3325,Z7493,(R Z188 u76 76)⟩,⟨Z1003,Z4342,Z1003,Z1003⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5372,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2394 45),Z6842,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z353,Z3572,(R Z7572 u24 24),Z353⟩,⟨(R Z1143 u94 94),Z4536,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1851,Z5527,Z1851,Z1851⟩,⟨(R u49 Z2576 49),Z7090,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u12 Z520 12),Z3761,(R (R Z7671 u24 24) u108 108),(R u12 Z520 12)⟩,⟨Z1322,Z4804,Z1322,Z1322⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5693,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z2831,Z7245,Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 Z3087 124),(R Z7436 u80 80),(R u1 Z45 1)⟩,⟨Z894,Z4140,(R (R Z7829 u64 64) u108 108),Z894⟩,⟨(R u29 Z1474 29),Z5129,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2251 12),(R Z6784 u80 80),(R u12 Z2251 12),(R u12 Z2251 12)⟩⟩,⟨⟨Z249,Z3394,Z7513,Z249⟩,⟨Z1028,Z4403,Z1028,Z1028⟩,⟨Z1751,Z5420,Z1751,Z1751⟩,⟨Z2475,Z6876,Z2475,Z2475⟩⟩,⟨⟨Z383,Z3619,Z7597,Z383⟩,⟨Z1179,Z4602,Z1179,Z1179⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5567,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2615 113),(R Z7127 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u12 Z571 12),Z3829,Z7702,(R u12 Z571 12)⟩,⟨Z1349,Z4831,Z1349,Z1349⟩,⟨Z2067,Z5756,Z2067,Z2067⟩,⟨Z2893,(R Z7298 u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u126 (R Z3205 u125 125) 126),(R (R Z7454 u80 80) u108 108),(R u1 Z92 1)⟩,⟨Z931,Z4167,Z931,Z931⟩,⟨(R u29 Z1554 29),Z5159,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2307 45),(R Z6805 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z281,Z3488,Z7531,Z281⟩,⟨(R u29 Z1050 29),Z4452,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1812 u103 103),Z5449,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2513 113),Z6960,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3672,(R Z7629 u64 64),(R u1 Z415 1)⟩,⟨Z1229,Z4689,Z1229,Z1229⟩,⟨Z1951,Z5603,Z1951,Z1951⟩,⟨(R u113 Z2713 113),(R Z7197 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z587 12),Z3868,(R Z7729 u64 64),(R u12 Z587 12)⟩,⟨Z1382,Z4859,Z1382,Z1382⟩,⟨Z2133,Z5856,Z2133,Z2133⟩,⟨(R Z2970 u60 60),Z7323,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3259 u125 125),(R (R (R Z7473 u64 64) u80 80) u108 108),(R u65 Z130 65)⟩,⟨Z972,Z4286,Z972,Z972⟩,⟨Z1606,Z5340,Z1606,Z1606⟩,⟨(R u45 Z2338 45),(R Z6824 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z298,Z3528,(R Z7547 u108 108),Z298⟩,⟨(R Z1116 u24 24),Z4512,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1829,Z5493,Z1829,Z1829⟩,⟨(R u49 Z2529 49),Z7057,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z491,Z3718,(R (R Z7651 u24 24) u64 64),Z491⟩,⟨(R u29 Z1255 29),Z4762,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,Z5653,Z1975,Z1975⟩,⟨Z2779,Z7217,Z2779,Z2779⟩⟩,⟨⟨(R (R (R Z718 u77 77) u80 80) u94 94),Z3994,(R Z7749 u108 108),(R (R (R Z718 u77 77) u80 80) u94 94)⟩,⟨Z1408,Z5077,Z1408,Z1408⟩,⟨Z2182,Z6367,Z2182,Z2182⟩,⟨(R u126 Z2991 126),(R Z7398 u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3015,(R (R Z7404 u80 80) u108 108),(R u1 Z11 1)⟩,⟨(R u79 Z767 79),Z4002,(R Z7758 u64 64),(R u79 Z767 79)⟩,⟨Z1413,Z5089,Z1413,Z1413⟩,⟨Z2187,Z6613,Z2187,Z2187⟩⟩,⟨⟨(R u12 Z158 12),(R u126 Z3293 126),(R Z7481 u80 80),(R u12 Z158 12)⟩,⟨Z984,Z4310,Z984,Z984⟩,⟨(R (R Z1631 u24 24) u64 64),Z5352,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u109 Z2360 109),Z6829,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u39 Z310 39),Z3536,Z7553,(R u39 Z310 39)⟩,⟨Z1122,Z4519,Z1122,Z1122⟩,⟨Z1834,Z5510,Z1834,Z1834⟩,⟨(R u113 Z2550 113),(R (R Z7075 u80 80) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z504,Z3725,(R (R Z7659 u24 24) u64 64),Z504⟩,⟨(R u93 Z1281 93),Z4788,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1986 39),Z5662,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z7225,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3033 124),(R (R Z7425 u24 24) u80 80),(R u65 Z32 65)⟩,⟨(R u12 Z796 12),Z4047,Z7803,(R u12 Z796 12)⟩,⟨(R u124 Z1448 124),Z5114,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2235,Z6760,Z2235,Z2235⟩⟩,⟨⟨(R Z193 u76 76),Z3337,(R Z7500 u64 64),(R Z193 u76 76)⟩,⟨Z1017,Z4352,Z1017,Z1017⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5383,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 (R u79 Z2421 79) 109),Z6853,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩⟩,⟨⟨Z360,Z3589,Z7578,Z360⟩,⟨Z1160,Z4556,Z1160,Z1160⟩,⟨Z1863,Z5536,Z1863,Z1863⟩,⟨(R u49 Z2588 49),Z7098,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z554,Z3767,(R Z7680 u24 24),Z554⟩,⟨Z1329,Z4813,Z1329,Z1329⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5712,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7268,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 (R Z3099 u108 108) 124),(R Z7442 u80 80),(R u65 Z66 65)⟩,⟨Z908,Z4147,(R Z7850 u64 64),Z908⟩,⟨(R u93 Z1489 93),Z5138,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2263 u60 60),(R Z6791 u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨Z260,Z3405,Z7519,Z260⟩,⟨Z1033,Z4423,Z1033,Z1033⟩,⟨Z1760,Z5432,Z1760,Z1760⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6916 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z392,Z3639,(R Z7604 u64 64),Z392⟩,⟨Z1184,Z4620,Z1184,Z1184⟩,⟨Z1931,Z5587,Z1931,Z1931⟩,⟨(R u56 Z2647 56),(R Z7173 u80 80),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u12 Z576 12),Z3843,(R Z7711 u64 64),(R u12 Z576 12)⟩,⟨(R Z1358 u94 94),Z4839,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R (R Z2079 u103 103) u120 120),Z5778,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u113 Z2921 113),Z7307,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3211,(R (R Z7460 u64 64) u80 80),(R u1 Z103 1)⟩,⟨Z941,Z4186,Z941,Z941⟩,⟨(R u29 Z1568 29),Z5177,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2315 109),(R Z6811 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z287,Z3496,Z7536,Z287⟩,⟨(R u93 Z1082 93),Z4471,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1818,Z5458,Z1818,Z1818⟩,⟨(R u113 Z2518 113),Z6988,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3680,(R Z7635 u24 24),(R u65 Z446 65)⟩,⟨Z1238,Z4707,Z1238,Z1238⟩,⟨Z1961,Z5616,Z1961,Z1961⟩,⟨Z2734,(R Z7203 u24 24),Z2734,Z2734⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3883,(R Z7734 u108 108),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1389,Z4871,Z1389,Z1389⟩,⟨Z2150,(R Z6265 u108 108),Z2150,Z2150⟩,⟨(R u124 Z2976 124),(R Z7332 u24 24),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3019,(R (R Z7410 u64 64) u80 80),(R u65 Z20 65)⟩,⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z4008,Z7770,(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1418,Z5095,Z1418,Z1418⟩,⟨Z2198,(R Z6716 u80 80),Z2198,Z2198⟩⟩,⟨⟨Z173,(R u126 (R u124 Z3303 124) 126),(R (R Z7485 u64 64) u80 80),Z173⟩,⟨Z989,Z4318,Z989,Z989⟩,⟨(R (R Z1653 u80 80) u94 94),Z5358,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u109 Z2364 109),Z6835,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u79 Z328 79),Z3543,Z7562,(R u79 Z328 79)⟩,⟨Z1128,Z4528,Z1128,Z1128⟩,⟨Z1838,Z5516,Z1838,Z1838⟩,⟨(R u113 Z2554 113),(R Z7083 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3735,(R Z7663 u24 24),(R Z508 u76 76)⟩,⟨(R u93 Z1293 93),Z4793,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1999 39),Z5671,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z7236 u24 24),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3043,(R (R Z7429 u24 24) u80 80),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4130,(R Z7814 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u124 Z1457 124),Z5118,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R Z2239 u108 108),(R Z6767 u24 24),(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R u65 Z221 65),Z3357,(R Z7504 u24 24),(R u65 Z221 65)⟩,⟨Z1021,Z4370,Z1021,Z1021⟩,⟨Z1729,Z5398,Z1729,Z1729⟩,⟨(R Z2456 u64 64),Z6858,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z371,Z3596,Z7583,Z371⟩,⟨(R Z1170 u24 24),Z4572,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1868 u108 108),Z5546,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2602 113),(R Z7110 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z558,Z3794,Z7688,Z558⟩,⟨Z1335,Z4820,Z1335,Z1335⟩,⟨(R u56 Z2044 56),Z5724,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2852 56),(R (R Z7277 u64 64) u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 (R Z3103 u108 108) 124),(R (R Z7446 u80 80) u108 108),(R u65 Z70 65)⟩,⟨Z923,Z4152,Z923,Z923⟩,⟨(R u29 Z1501 29),Z5143,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2300 45),Z6795,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z264,Z3437,Z7523,Z264⟩,⟨Z1037,Z4436,Z1037,Z1037⟩,⟨Z1765,Z5438,Z1765,Z1765⟩,⟨(R u113 Z2506 113),(R Z6941 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3645,(R Z7612 u108 108),(R Z401 u80 80)⟩,⟨Z1195,Z4656,Z1195,Z1195⟩,⟨Z1943,Z5592,Z1943,Z1943⟩,⟨(R u124 Z2668 124),(R Z7188 u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u12 Z580 12),Z3852,(R Z7715 u108 108),(R u12 Z580 12)⟩,⟨Z1368,Z4848,Z1368,Z1368⟩,⟨Z2083,Z5801,Z2083,Z2083⟩,⟨(R u113 Z2939 113),Z7311,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3235 u64 64),(R Z7465 u80 80),(R u65 Z117 65)⟩,⟨Z960,Z4258,Z960,Z960⟩,⟨(R u93 Z1583 93),Z5314,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R Z6817 u64 64),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩⟩,⟨⟨Z291,Z3503,Z7540,Z291⟩,⟨Z1095,Z4491,Z1095,Z1095⟩,⟨Z1822,Z5467,Z1822,Z1822⟩,⟨Z2522,Z7029,Z2522,Z2522⟩⟩,⟨⟨Z459,Z3688,(R Z7640 u24 24),Z459⟩,⟨Z1248,Z4754,Z1248,Z1248⟩,⟨Z1966,Z5624,Z1966,Z1966⟩,⟨(R u56 Z2747 56),Z7207,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z688,Z3923,Z7739,Z688⟩,⟨Z1393,Z4888,Z1393,Z1393⟩,⟨Z2157,(R Z6319 u80 80),Z2157,Z2157⟩,⟨(R u126 (R u124 Z2983 124) 126),(R (R Z7342 u24 24) u64 64),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3023 u60 60),(R Z7415 u80 80),(R u65 Z24 65)⟩,⟨(R u12 Z788 12),Z4016,(R Z7779 u108 108),(R u12 Z788 12)⟩,⟨(R u12 Z1425 12),Z5102,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2210,(R Z6749 u80 80),Z2210,Z2210⟩⟩,⟨⟨Z180,Z3318,Z7490,Z180⟩,⟨Z997,Z4332,Z997,Z997⟩,⟨(R (R Z1658 u80 80) u94 94),Z5366,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6839,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R u79 Z340 79),Z3568,(R Z7569 u24 24),(R u79 Z340 79)⟩,⟨Z1137,Z4533,Z1137,Z1137⟩,⟨Z1847,Z5523,Z1847,Z1847⟩,⟨(R u113 Z2558 113),Z7087,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z512,Z3758,(R (R Z7667 u24 24) u108 108),Z512⟩,⟨Z1315,Z4800,Z1315,Z1315⟩,⟨(R u39 Z2003 39),Z5679,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u39 Z2804 39),(R Z7241 u108 108),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3082 124),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4135,(R (R Z7822 u64 64) u108 108),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1470 29),Z5126,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2246 12),(R (R Z6781 u24 24) u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩⟩,⟨⟨(R u65 Z233 65),Z3385,(R Z7510 u24 24),(R u65 Z233 65)⟩,⟨Z1025,Z4394,Z1025,Z1025⟩,⟨Z1736,Z5411,Z1736,Z1736⟩,⟨(R Z2460 u64 64),(R Z6867 u108 108),(R Z2460 u64 64),(R Z2460 u64 64)⟩⟩,⟨⟨(R Z379 u24 24),Z3616,(R Z7587 u64 64),(R Z379 u24 24)⟩,⟨Z1175,Z4595,Z1175,Z1175⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5554,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2612 113),(R Z7121 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u12 Z568 12),Z3823,Z7697,(R u12 Z568 12)⟩,⟨Z1343,Z4827,Z1343,Z1343⟩,⟨Z2048,Z5738,Z2048,Z2048⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),Z7290,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u45 (R u29 Z3125 29) 45),(R Z7451 u80 80),(R u1 Z89 1)⟩,⟨Z928,Z4163,Z928,Z928⟩,⟨(R u29 Z1506 29),Z5152,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2304 45),(R Z6799 u108 108),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z275,Z3455,Z7527,Z275⟩,⟨Z1041,Z4447,Z1041,Z1041⟩,⟨Z1800,Z5445,Z1800,Z1800⟩,⟨(R u113 Z2510 113),Z6950,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z406,Z3654,(R Z7622 u64 64),Z406⟩,⟨Z1199,Z4674,Z1199,Z1199⟩,⟨Z1948,Z5599,Z1948,Z1948⟩,⟨(R u49 Z2694 49),(R Z7194 u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u12 Z584 12),Z3857,(R Z7726 u64 64),(R u12 Z584 12)⟩,⟨Z1375,Z4853,Z1375,Z1375⟩,⟨(R u109 Z2116 109),Z5838,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2967 u60 60) u62 62),Z7318,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3246,(R (R Z7470 u80 80) u108 108),(R u65 Z127 65)⟩,⟨Z969,Z4274,Z969,Z969⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5330,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2333 45),(R Z6821 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z295,Z3512,Z7544,Z295⟩,⟨Z1112,Z4496,Z1112,Z1112⟩,⟨Z1826,Z5480,Z1826,Z1826⟩,⟨(R u49 Z2526 49),Z7051,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u12 Z472 12),Z3712,(R Z7644 u24 24),(R u12 Z472 12)⟩,⟨(R Z1252 u120 120),Z4758,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1972,Z5638,Z1972,Z1972⟩,⟨Z2770,(R Z7214 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z694,Z3980,Z7743,Z694⟩,⟨Z1402,Z5073,Z1402,Z1402⟩,⟨Z2162,(R Z6341 u80 80),Z2162,Z2162⟩,⟨(R u124 Z2988 124),Z7356,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3029 124),(R Z7421 u80 80),(R u65 Z28 65)⟩,⟨Z792,Z4030,Z7789,Z792⟩,⟨Z1441,Z5106,Z1441,Z1441⟩,⟨Z2229,Z6753,Z2229,Z2229⟩⟩,⟨⟨(R Z189 u76 76),Z3326,(R Z7494 u108 108),(R Z189 u76 76)⟩,⟨Z1004,Z4343,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5375,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6847 u64 64),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨Z354,Z3574,(R Z7574 u24 24),Z354⟩,⟨(R Z1145 u94 94),Z4549,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1854,Z5531,Z1854,Z1854⟩,⟨(R u49 Z2577 49),Z7091,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u12 Z522 12),Z3762,(R (R (R Z7672 u24 24) u64 64) u108 108),(R u12 Z522 12)⟩,⟨Z1323,Z4806,Z1323,Z1323⟩,⟨(R u39 Z2034 39),Z5697,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7246,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3089 124),(R (R Z7437 u80 80) u108 108),(R u65 Z62 65)⟩,⟨Z900,Z4143,(R Z7830 u108 108),Z900⟩,⟨(R u29 Z1475 29),Z5131,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2253,(R Z6785 u80 80),Z2253,Z2253⟩⟩,⟨⟨Z250,Z3395,Z7514,Z250⟩,⟨Z1029,Z4404,Z1029,Z1029⟩,⟨Z1753,Z5425,Z1753,Z1753⟩,⟨(R (R Z2483 u80 80) u108 108),Z6878,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z385,Z3620,(R Z7598 u108 108),Z385⟩,⟨Z1180,Z4603,Z1180,Z1180⟩,⟨(R u109 Z1905 109),Z5571,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2616 113),(R Z7130 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u12 Z572 12),Z3830,Z7703,(R u12 Z572 12)⟩,⟨Z1353,Z4832,Z1353,Z1353⟩,⟨Z2069,Z5768,Z2069,Z2069⟩,⟨(R u49 Z2895 49),(R Z7299 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u126 (R (R Z3206 u94 94) u125 125) 126),(R Z7455 u80 80),(R u1 Z99 1)⟩,⟨Z932,Z4169,Z932,Z932⟩,⟨(R u29 Z1555 29),Z5160,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2310 45),(R Z6806 u24 24),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z282,Z3489,(R Z7532 u108 108),Z282⟩,⟨Z1065,Z4466,Z1065,Z1065⟩,⟨(R Z1813 u103 103),Z5453,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2514 113),(R Z6970 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z429,Z3674,(R Z7631 u64 64),Z429⟩,⟨Z1230,Z4690,Z1230,Z1230⟩,⟨Z1953,Z5607,Z1953,Z1953⟩,⟨(R u113 Z2714 113),(R Z7198 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z588 12),Z3875,Z7730,(R u12 Z588 12)⟩,⟨Z1383,Z4861,Z1383,Z1383⟩,⟨Z2136,(R Z6001 u108 108),Z2136,Z2136⟩,⟨(R Z2971 u62 62),Z7324,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨Z139,(R Z3260 u125 125),(R Z7475 u80 80),Z139⟩,⟨Z979,Z4293,Z979,Z979⟩,⟨(R Z1627 u24 24),Z5341,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u109 Z2356 109),(R Z6825 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z299,Z3530,(R Z7548 u108 108),Z299⟩,⟨(R Z1117 u24 24),Z4514,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1830,Z5494,Z1830,Z1830⟩,⟨(R u49 Z2530 49),(R Z7068 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z492,Z3719,(R Z7652 u24 24),Z492⟩,⟨(R u29 Z1261 29),Z4763,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1976,Z5654,Z1976,Z1976⟩,⟨(R u126 Z2780 126),Z7218,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z3996,(R Z7750 u108 108),(R (R Z719 u77 77) u80 80)⟩,⟨Z1409,Z5078,Z1409,Z1409⟩,⟨(R Z2183 u108 108),(R Z6401 u24 24),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2992,(R (R Z7399 u24 24) u80 80),Z2992,Z2992⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3016,(R Z7405 u80 80),(R u1 Z12 1)⟩,⟨(R u79 Z768 79),Z4004,Z7761,(R u79 Z768 79)⟩,⟨Z1414,Z5090,Z1414,Z1414⟩,⟨(R Z2188 u108 108),(R Z6629 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩⟩,⟨⟨(R u12 Z159 12),(R u126 Z3294 126),(R (R Z7482 u64 64) u80 80),(R u12 Z159 12)⟩,⟨Z985,Z4312,Z985,Z985⟩,⟨(R (R Z1632 u24 24) u64 64),Z5353,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6830,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R u39 Z316 39),Z3538,(R Z7556 u64 64),(R u39 Z316 39)⟩,⟨Z1124,Z4520,Z1124,Z1124⟩,⟨Z1835,Z5512,Z1835,Z1835⟩,⟨(R u113 Z2551 113),(R Z7078 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z505,Z3726,(R (R Z7660 u24 24) u108 108),Z505⟩,⟨(R u93 Z1286 93),Z4789,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1987 39),Z5663,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2791 56),(R Z7227 u24 24),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3034 124),(R (R Z7426 u24 24) u80 80),(R u65 Z34 65)⟩,⟨Z797,Z4048,(R Z7807 u64 64),Z797⟩,⟨Z1450,Z5115,Z1450,Z1450⟩,⟨(R Z2236 u108 108),Z6761,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z194,Z3339,(R Z7501 u24 24),Z194⟩,⟨Z1018,Z4366,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5385,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 (R u79 Z2424 79) 109),Z6854,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩⟩,⟨⟨Z364,Z3591,Z7579,Z364⟩,⟨Z1161,Z4564,Z1161,Z1161⟩,⟨(R Z1865 u108 108),Z5537,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2589 49),Z7099,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3771,(R (R Z7681 u24 24) u64 64),(R u79 Z555 79)⟩,⟨Z1330,Z4814,Z1330,Z1330⟩,⟨(R u39 Z2039 39),Z5718,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u56 Z2841 56),(R Z7271 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 Z3100 124),(R (R Z7443 u64 64) u80 80),(R u65 Z67 65)⟩,⟨Z920,Z4148,Z920,Z920⟩,⟨(R u93 Z1490 93),Z5139,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2297 45),(R (R Z6792 u64 64) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z261,Z3432,Z7520,Z261⟩,⟨Z1034,Z4426,Z1034,Z1034⟩,⟨Z1761,Z5434,Z1761,Z1761⟩,⟨(R u49 Z2492 49),(R (R Z6934 u24 24) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z395,Z3641,Z7607,Z395⟩,⟨Z1186,Z4651,Z1186,Z1186⟩,⟨Z1936,Z5588,Z1936,Z1936⟩,⟨(R Z2652 u60 60),(R Z7176 u24 24),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u12 Z577 12),Z3847,(R Z7712 u108 108),(R u12 Z577 12)⟩,⟨(R Z1359 u94 94),Z4842,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R (R Z2080 u103 103) u120 120),Z5782,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u113 Z2927 113),(R Z7308 u24 24),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3232 u64 64),(R (R Z7461 u80 80) u108 108),(R u1 Z104 1)⟩,⟨Z953,Z4187,Z953,Z953⟩,⟨(R u93 Z1580 93),Z5178,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2318 109),Z6812,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z288,Z3498,Z7537,Z288⟩,⟨(R u93 Z1083 93),Z4472,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1819,Z5459,Z1819,Z1819⟩,⟨(R u113 Z2519 113),(R Z6991 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3682,(R (R Z7636 u24 24) u108 108),(R u65 Z447 65)⟩,⟨Z1239,Z4708,Z1239,Z1239⟩,⟨Z1962,Z5618,Z1962,Z1962⟩,⟨(R u56 Z2737 56),Z7204,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3884,Z7735,(R u45 (R u29 Z638 29) 45)⟩,⟨Z1390,Z4875,Z1390,Z1390⟩,⟨Z2151,(R (R Z6301 u24 24) u80 80),Z2151,Z2151⟩,⟨(R u126 Z2978 126),(R (R Z7336 u24 24) u108 108),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3020 u60 60),(R (R Z7411 u24 24) u80 80),(R u65 Z21 65)⟩,⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z4012,Z7771,(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u12 Z1419 12),Z5096,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2199,(R Z6719 u24 24),Z2199,Z2199⟩⟩,⟨⟨Z174,(R u126 Z3306 126),(R Z7486 u80 80),Z174⟩,⟨Z991,Z4319,Z991,Z991⟩,⟨(R Z1654 u94 94),Z5362,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6836,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z329,Z3563,(R Z7563 u64 64),Z329⟩,⟨Z1131,Z4529,Z1131,Z1131⟩,⟨Z1840,Z5520,Z1840,Z1840⟩,⟨(R u113 Z2555 113),Z7084,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3739,(R Z7664 u24 24),(R Z509 u76 76)⟩,⟨(R u93 Z1299 93),Z4794,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z2000 39),Z5673,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u56 Z2796 56),(R (R Z7237 u24 24) u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3051,(R (R Z7430 u24 24) u80 80),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4131,(R Z7816 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1460 u76 76),Z5120,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R Z2240 u108 108),(R Z6772 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R u65 Z226 65),Z3359,(R (R Z7505 u24 24) u108 108),(R u65 Z226 65)⟩,⟨Z1022,Z4374,Z1022,Z1022⟩,⟨Z1733,Z5402,Z1733,Z1733⟩,⟨Z2457,(R Z6863 u108 108),Z2457,Z2457⟩⟩,⟨⟨(R Z374 u24 24),Z3613,Z7584,(R Z374 u24 24)⟩,⟨(R Z1171 u24 24),Z4586,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1869 u108 108),Z5550,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2603 113),(R (R Z7111 u24 24) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3799,(R Z7690 u108 108),(R Z562 u76 76)⟩,⟨Z1336,Z4821,Z1336,Z1336⟩,⟨Z2045,Z5732,Z2045,Z2045⟩,⟨(R (R u56 Z2861 56) u64 64),Z7285,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u124 (R Z3104 u108 108) 124),(R Z7448 u80 80),(R u65 Z71 65)⟩,⟨Z924,Z4154,Z924,Z924⟩,⟨(R u29 Z1502 29),Z5147,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2301 45),Z6796,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z267,Z3451,(R Z7524 u108 108),Z267⟩,⟨Z1038,Z4442,Z1038,Z1038⟩,⟨(R u39 Z1770 39),Z5442,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2507 113),(R Z6942 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z402,Z3647,(R Z7614 u108 108),Z402⟩,⟨Z1196,Z4670,Z1196,Z1196⟩,⟨Z1945,Z5593,Z1945,Z1945⟩,⟨(R u124 Z2674 124),(R Z7189 u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u12 Z581 12),Z3854,(R Z7716 u108 108),(R u12 Z581 12)⟩,⟨Z1369,Z4849,Z1369,Z1369⟩,⟨(R u45 Z2084 45),Z5802,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2942 u125 125),Z7312,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3237,(R Z7466 u80 80),(R u65 Z118 65)⟩,⟨Z962,Z4262,Z962,Z962⟩,⟨(R u93 Z1590 93),Z5321,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2329,(R Z6818 u24 24),Z2329,Z2329⟩⟩,⟨⟨Z292,Z3505,Z7541,Z292⟩,⟨Z1101,Z4492,Z1101,Z1101⟩,⟨Z1823,Z5474,Z1823,Z1823⟩,⟨(R u49 Z2523 49),Z7039,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u12 Z460 12),Z3707,(R Z7641 u24 24),(R u12 Z460 12)⟩,⟨(R Z1249 u120 120),Z4755,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1967,Z5632,Z1967,Z1967⟩,⟨(R u56 Z2750 56),(R Z7208 u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z689,Z3970,(R Z7740 u64 64),Z689⟩,⟨Z1394,Z4889,Z1394,Z1394⟩,⟨Z2158,(R (R Z6321 u80 80) u108 108),Z2158,Z2158⟩,⟨(R u126 (R u124 Z2984 124) 126),Z7349,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3024 u60 60),(R (R Z7416 u80 80) u108 108),(R u65 Z25 65)⟩,⟨(R u12 Z789 12),Z4023,(R Z7780 u108 108),(R u12 Z789 12)⟩,⟨(R u12 Z1427 12),Z5103,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2211,Z6750,Z2211,Z2211⟩⟩,⟨⟨Z183,Z3319,Z7491,Z183⟩,⟨Z998,Z4334,Z998,Z998⟩,⟨Z1659,Z5367,Z1659,Z1659⟩,⟨(R u45 Z2385 45),Z6840,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u79 Z343 79),Z3569,(R Z7570 u24 24),(R u79 Z343 79)⟩,⟨Z1140,Z4534,Z1140,Z1140⟩,⟨Z1848,Z5525,Z1848,Z1848⟩,⟨Z2574,(R Z7088 u108 108),Z2574,Z2574⟩⟩,⟨⟨(R u12 Z515 12),Z3759,(R (R Z7669 u24 24) u108 108),(R u12 Z515 12)⟩,⟨Z1316,Z4801,Z1316,Z1316⟩,⟨Z2030,Z5688,Z2030,Z2030⟩,⟨(R u39 Z2807 39),Z7243,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3083 124),(R Z7434 u80 80),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4136,(R Z7825 u108 108),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1472 29),Z5127,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2247,(R Z6782 u80 80),Z2247,Z2247⟩⟩,⟨⟨(R Z244 u77 77),Z3392,(R (R Z7511 u24 24) u64 64),(R Z244 u77 77)⟩,⟨Z1026,Z4396,Z1026,Z1026⟩,⟨Z1749,Z5418,Z1749,Z1749⟩,⟨(R Z2461 u64 64),(R (R Z6868 u64 64) u108 108),(R Z2461 u64 64),(R Z2461 u64 64)⟩⟩,⟨⟨Z380,Z3617,Z7588,Z380⟩,⟨Z1177,Z4596,Z1177,Z1177⟩,⟨(R u45 Z1879 45),Z5558,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2613 113),Z7125,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u12 Z569 12),Z3826,(R Z7698 u108 108),(R u12 Z569 12)⟩,⟨Z1347,Z4828,Z1347,Z1347⟩,⟨(R u56 Z2049 56),Z5742,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7295 u24 24) u80 80),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u126 Z3195 126),(R (R Z7452 u64 64) u80 80),(R u1 Z90 1)⟩,⟨Z929,Z4164,Z929,Z929⟩,⟨(R u29 Z1508 29),Z5156,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2305 45),Z6800,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z276,Z3456,Z7528,Z276⟩,⟨Z1042,Z4450,Z1042,Z1042⟩,⟨Z1801,Z5447,Z1801,Z1801⟩,⟨(R u113 Z2511 113),Z6951,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3656,Z7625,(R u1 Z408 1)⟩,⟨Z1200,Z4675,Z1200,Z1200⟩,⟨Z1949,Z5601,Z1949,Z1949⟩,⟨Z2705,(R (R Z7195 u80 80) u108 108),Z2705,Z2705⟩⟩,⟨⟨(R u12 Z585 12),Z3861,Z7727,(R u12 Z585 12)⟩,⟨Z1380,Z4854,Z1380,Z1380⟩,⟨(R u109 Z2121 109),Z5842,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z7320 u24 24),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3254,(R (R Z7471 u80 80) u108 108),(R u65 Z128 65)⟩,⟨Z970,Z4276,Z970,Z970⟩,⟨(R u93 Z1594 93),Z5334,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2334 45),(R (R Z6822 u24 24) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z296,Z3522,(R Z7545 u64 64),Z296⟩,⟨Z1113,Z4510,Z1113,Z1113⟩,⟨Z1827,Z5488,Z1827,Z1827⟩,⟨(R u49 Z2527 49),Z7054,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u12 Z475 12),Z3713,(R (R Z7645 u24 24) u108 108),(R u12 Z475 12)⟩,⟨(R Z1253 u120 120),Z4759,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1973,Z5642,Z1973,Z1973⟩,⟨(R u126 Z2777 126),(R Z7215 u24 24),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z695,Z3990,(R Z7747 u64 64),Z695⟩,⟨Z1406,Z5075,Z1406,Z1406⟩,⟨Z2171,(R Z6343 u80 80),Z2171,Z2171⟩,⟨(R u126 Z2989 126),(R Z7376 u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u124 Z3030 124),(R (R Z7422 u64 64) u80 80),(R u65 Z29 65)⟩,⟨Z793,Z4031,(R Z7793 u64 64),Z793⟩,⟨(R u124 Z1443 124),Z5108,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2230,Z6754,Z2230,Z2230⟩⟩,⟨⟨Z190,Z3328,Z7495,Z190⟩,⟨Z1005,Z4344,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5376,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2411 109),Z6848,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z355,Z3575,(R Z7575 u24 24),Z355⟩,⟨(R Z1146 u94 94),Z4550,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1856,Z5532,Z1856,Z1856⟩,⟨(R u49 Z2578 49),Z7093,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z528,Z3763,(R Z7674 u24 24),Z528⟩,⟨Z1325,Z4807,Z1325,Z1325⟩,⟨(R u39 Z2035 39),Z5701,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2835 u120 120),(R Z7247 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3091 124),(R Z7438 u80 80),(R u65 Z63 65)⟩,⟨Z901,Z4144,Z7835,Z901⟩,⟨(R u29 Z1476 29),Z5132,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u12 Z2255 12),(R (R Z6786 u80 80) u108 108),(R u12 Z2255 12),(R u12 Z2255 12)⟩⟩,⟨⟨Z255,Z3397,(R Z7515 u108 108),Z255⟩,⟨Z1030,Z4418,Z1030,Z1030⟩,⟨Z1755,Z5426,Z1755,Z1755⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6880 u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z386,Z3632,Z7601,Z386⟩,⟨Z1181,Z4604,Z1181,Z1181⟩,⟨(R u109 Z1906 109),Z5572,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),(R Z7152 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u12 Z573 12),Z3831,(R Z7704 u64 64),(R u12 Z573 12)⟩,⟨(R Z1354 u94 94),Z4833,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2071,Z5769,Z2071,Z2071⟩,⟨(R u49 Z2901 49),(R (R Z7300 u80 80) u108 108),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u126 (R (R Z3207 u94 94) u125 125) 126),(R Z7457 u80 80),(R u1 Z100 1)⟩,⟨Z933,Z4170,Z933,Z933⟩,⟨(R u29 Z1557 29),Z5164,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2312 45),Z6807,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z284,Z3491,Z7533,Z284⟩,⟨(R u93 Z1070 93),Z4467,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1814 u103 103),Z5454,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2515 113),(R Z6974 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3675,(R Z7632 u64 64),(R u65 Z434 65)⟩,⟨Z1232,Z4691,Z1232,Z1232⟩,⟨Z1954,Z5610,Z1954,Z1954⟩,⟨(R u113 Z2719 113),(R Z7199 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z590 12),Z3880,(R Z7731 u64 64),(R u12 Z590 12)⟩,⟨Z1384,Z4863,Z1384,Z1384⟩,⟨Z2139,(R Z6055 u24 24),Z2139,Z2139⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z7325 u108 108),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨Z141,(R Z3261 u125 125),(R Z7477 u80 80),Z141⟩,⟨Z980,Z4294,Z980,Z980⟩,⟨(R (R Z1628 u24 24) u64 64),Z5343,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2357 109),(R Z6826 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z300,Z3531,(R Z7549 u108 108),Z300⟩,⟨(R Z1118 u24 24),Z4515,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1831,Z5498,Z1831,Z1831⟩,⟨(R u49 Z2531 49),(R (R Z7070 u24 24) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z495,Z3721,(R (R Z7653 u24 24) u108 108),Z495⟩,⟨(R u29 Z1266 29),Z4767,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z1981 39),Z5656,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R Z2783 u120 120),(R Z7220 u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u94 94),Z3998,(R Z7751 u108 108),(R (R (R Z720 u77 77) u80 80) u94 94)⟩,⟨Z1410,Z5081,Z1410,Z1410⟩,⟨(R Z2184 u108 108),(R Z6541 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2999,(R Z7400 u80 80),Z2999,Z2999⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39030 ok39030)
