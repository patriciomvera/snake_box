import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s32455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1711436585126035516) (lf 7969885242734605287460) (lf 57349)) (node (lf 999903581552459926) (lf 963877533915988008) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1466539) (lf 8265006123018195828766) (lf 1466539) (lf 1466539)) (node (lf 12691792317210438467608) (lf 1130531064315183192) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 13745036271623) (lf 3326247) (lf 9076843033735778336848) (lf 13745036271623)) (node (lf 101716168335497) (lf 6641602564839673528336) (lf 101716168335497) (lf 101716168335497)) (node (lf 11953940561512599404548) (lf 8265060175009817395246) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 141302345490649) (lf 1153035862943596552) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 87420906365067) (lf 3490145) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466419) (lf 6715389545532692463640) (lf 1466419) (lf 1466419)) (node (lf 8560262142083443753096) (lf 828739301008433164) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911047) (lf 6789149494732342476814) (lf 16040911047) (lf 16040911047))) (node (node (lf 47832447000599) (lf 963853888912646168) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 117659287601196) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085524113) (lf 16846274670) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105581) (lf 134152767569976) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1597579) (lf 17248821441) (lf 1153052357497307172) (lf 1597579)) (node (lf 55528894341157) (lf 963880284506996808) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058221) (lf 7084360464600666636328) (lf 12685058221) (lf 12685058221)) (node (lf 12765570287955020955674) (lf 140754334695542) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 110511187370119) (lf 3424567) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403964965) (lf 9297969740255699828752) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503909063) (lf 9298023804341949300790) (lf 15503909063) (lf 15503909063)) (node (lf 1990885) (lf 91268860657676) (lf 1990885) (lf 1990885))) (node (node (lf 9346855575561) (lf 3309933) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412517) (lf 7896017195049270280216) (lf 64324987412517) (lf 64324987412517)) (node (lf 121509793800333) (lf 1130511268139532302) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 7969732111551181389844) (lf 7449976939) (lf 7449976939))) (node (node (lf 118208171532423) (lf 12215148598) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558553) (lf 123157382692916) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443482329) (lf 828753601303609382) (lf 16443482329) (lf 16443482329)) (node (lf 8389566579) (lf 17181491270) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 10000343173) (lf 3293449) (lf 9076734934150581715000) (lf 10000343173)) (node (lf 88859811120685952419553314) (lf 9297843639466133225488) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575583) (lf 9298167911833444024360) (lf 12953575583) (lf 12953575583)) (node (lf 6510321741) (lf 107761266884616) (lf 6510321741) (lf 6510321741))) (node (node (lf 7379454317793767399556) (lf 3195205) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8707709974640019669132) (lf 9298077826646756917264) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874309) (lf 8265105227498765598796) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 7969732107153134878732) (lf 7047258149) (lf 7047258149))) (node (node (lf 14026940553) (lf 3416479) (lf 14026940553) (lf 14026940553)) (node (lf 134702591025317) (lf 7896125281440327368728) (lf 134702591025317) (lf 134702591025317)) (node (lf 14966907023) (lf 1130534358286712852) (lf 14966907023) (lf 14966907023)) (node (lf 15906726061) (lf 7969732112650693017622) (lf 15906726061) (lf 15906726061))) (node (node (lf 48932092846101) (lf 14362001475) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288719541) (lf 138551887888456) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106488855) (lf 1044936279022436408) (lf 48934106488855) (lf 48934106488855)) (node (lf 974903) (lf 135255500439656) (lf 974903) (lf 974903)))) (node (node (node (lf 4764852231) (lf 3359007) (lf 1153040265016705092) (lf 4764852231)) (node (lf 57728185999399) (lf 6641539514444890226704) (lf 57728185999399) (lf 57728185999399)) (node (lf 17248559293) (lf 8265060173910305767468) (lf 17248559293) (lf 17248559293)) (node (lf 15101321431) (lf 8707610875103090622472) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552868493) (lf 3342673) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384938639) (lf 6641539518842936737816) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035271) (lf 1130512367248523272) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041038983332) (lf 108861181181966) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1243022085866012676) (lf 878288798419763216) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 65424633258023) (lf 94569274638376) (lf 65424633258023) (lf 65424633258023)) (node (lf 12396644407632368042000) (lf 11140382747) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1958123) (lf 17181212708) (lf 1958123) (lf 1958123))) (node (node (lf 972878684850667668) (lf 900827138461597726) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499763) (lf 8264916051025648255006) (lf 499763) (lf 499763)) (node (lf 9076798002144061571270) (lf 140754334285892) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986815033) (lf 9076545771971115532324) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445872513900345131196) (lf 1153030367264423972) (lf 77978150488493595035746308)) (node (lf 303139) (lf 810742501865848876) (lf 303139) (lf 303139)) (node (lf 2056363) (lf 7896125284738862252062) (lf 2056363) (lf 2056363)) (node (lf 123709622509769) (lf 140754334449752) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 22541666230281) (lf 3391789) (lf 1153051260938453072) (lf 22541666230281)) (node (lf 101716168319113) (lf 8264916043329066860560) (lf 101716168319113) (lf 101716168319113)) (node (lf 125907571875973) (lf 7084369478396991160372) (lf 125907571875973) (lf 125907571875973)) (node (lf 141302345474257) (lf 8707908112678497615880) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 96217938927759) (lf 3195235) (lf 96217938927759) (lf 96217938927759)) (node (lf 3691405331) (lf 9297933715856727310360) (lf 3691405331) (lf 3691405331)) (node (lf 15772262603) (lf 972862741059141644) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 8707800029585975410702) (lf 15503777959) (lf 15503777959))) (node (node (lf 84023517546404981246148614) (lf 10603749406) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 100067235512366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12470512451469747699730) (lf 16846340214) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1908945) (lf 114362363281476) (lf 1908945) (lf 1908945)))) (node (node (node (lf 1089541) (lf 3195139) (lf 1153029267886997542) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 83572547584016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 7379517376979811090472) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 78074452492296) (lf 2056413) (lf 2056413))) (node (node (lf 92919001325701) (lf 3440955) (lf 92919001325701) (lf 92919001325701)) (node (lf 11068532857727317475340) (lf 8264961079325340647440) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1646665) (lf 8265060179407863906358) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 114358605185036) (lf 1990887) (lf 1990887))) (node (node (lf 1224988445433233416) (lf 3285391) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64324987297813) (lf 7379517368183718068248) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854109071898132620) (lf 1130537656418992142) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 8707908119275567382548) (lf 1941613) (lf 1941613))) (node (node (lf 7896026205551489900690) (lf 12885450816) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825655833) (lf 112162400469046) (lf 3825655833) (lf 3825655833)) (node (lf 16443449493) (lf 1130522264866586662) (lf 16443449493) (lf 16443449493)) (node (lf 16980549875) (lf 130855843250256) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 11074117765) (lf 3244303) (lf 9076897063737167347768) (lf 11074117765)) (node (lf 100617059360903) (lf 95667175669776) (lf 100617059360903) (lf 100617059360903)) (node (lf 864796144030826654) (lf 9297942734051098345516) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305037) (lf 127552476479496) (lf 15101305037) (lf 15101305037))) (node (node (lf 13624254603) (lf 3162439) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 94568200896536) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259970569) (lf 1130480481410842632) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 1153012773467504652) (lf 7852564549) (lf 7852564549))) (node (node (lf 3422740499) (lf 3539325) (lf 3422740499) (lf 3422740499)) (node (lf 134702322458773) (lf 9298167903037351002136) (lf 134702322458773) (lf 134702322458773)) (node (lf 1071971074081079438) (lf 16845553686) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 15906676941) (lf 8707800033984021921814) (lf 15906676941) (lf 15906676941))) (node (node (lf 10330573028832560971784) (lf 15033172035) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288719513) (lf 123159664394326) (lf 106115288719513) (lf 106115288719513)) (node (lf 103366625961301253300994070) (lf 1107986673805738040) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805995245751) (lf 17181802604) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 9597689991) (lf 3490079) (lf 7969930297422576746566) (lf 9597689991)) (node (lf 57727112224777) (lf 7526983229984559317008) (lf 57727112224777) (lf 57727112224777)) (node (lf 581699) (lf 7084360467899201519662) (lf 581699) (lf 581699)) (node (lf 14967038111) (lf 7305793433487435923464) (lf 14967038111) (lf 14967038111))) (node (node (lf 7527046280383705464964) (lf 3424599) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12953444521) (lf 7526983234382605828120) (lf 12953444521) (lf 12953444521)) (node (lf 128106595147913) (lf 1130531058946473992) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274535) (lf 129751902421006) (lf 7047274535) (lf 7047274535))) (node (node (lf 12147925139) (lf 918841536031588368) (lf 12147925139) (lf 12147925139)) (node (lf 93694038668630720082395158) (lf 105564391079976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027432081) (lf 16845832248) (lf 14027432081) (lf 14027432081)) (node (lf 16040960233) (lf 118758396592166) (lf 16040960233) (lf 16040960233))) (node (node (lf 1302683) (lf 963877533244899358) (lf 1302683) (lf 1302683)) (node (lf 516139) (lf 7379481342685233922078) (lf 516139) (lf 516139)) (node (lf 9076798002144061472918) (lf 1130522267014070342) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852466233) (lf 7969822192339821985828) (lf 7852466233) (lf 7852466233))))) (node (node (node (node (lf 1335429) (lf 7986864191) (lf 9002983975657512042532) (lf 1335429)) (node (lf 1351843) (lf 810743601377476654) (lf 1351843) (lf 1351843)) (node (lf 4362575925) (lf 7379472340983537303592) (lf 4362575925) (lf 4362575925)) (node (lf 15101272217) (lf 1130538761970434152) (lf 15101272217) (lf 15101272217))) (node (node (lf 79790579942186610048679940) (lf 3440943) (lf 9003074085033454960744) (lf 79790579942186610048679940)) (node (lf 15637749897) (lf 7527055287578597376016) (lf 15637749897) (lf 15637749897)) (node (lf 1630279) (lf 8265042163909842763828) (lf 1630279) (lf 1630279)) (node (lf 1153045214564942040) (lf 1153056753664835592) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 10671480971) (lf 3342691) (lf 10671480971) (lf 10671480971)) (node (lf 12148170899) (lf 7527055291976643887128) (lf 12148170899) (lf 12148170899)) (node (lf 1679437) (lf 1130537656284774412) (lf 1679437) (lf 1679437)) (node (lf 7047258185) (lf 101165002326036) (lf 7047258185) (lf 7047258185))) (node (node (lf 100615985504407) (lf 11544059948) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651826838) (lf 117659421818926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16309215443) (lf 1130504672546062372) (lf 16309215443) (lf 16309215443)) (node (lf 7986896979) (lf 135253084520516) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 4630585349) (lf 3293443) (lf 9076770953051996094502) (lf 4630585349)) (node (lf 125906229502117) (lf 6420151563962208682000) (lf 125906229502117) (lf 125906229502117)) (node (lf 532543) (lf 7379562412976084877352) (lf 532543) (lf 532543)) (node (lf 2056415) (lf 8559928836122088685576) (lf 2056415) (lf 2056415))) (node (node (lf 110511187435657) (lf 3375425) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611234445) (lf 8265006115321614434320) (lf 11611234445) (lf 11611234445)) (node (lf 40136939708425) (lf 8265042170506912530496) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925283) (lf 130851279847436) (lf 1925283) (lf 1925283))) (node (node (lf 79724190736521) (lf 3375481) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740181) (lf 7379562404179991855128) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027415695) (lf 1130494775867523092) (lf 14027415695) (lf 14027415695)) (node (lf 68726792429645) (lf 127553416003606) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1253401) (lf 13422362691) (lf 1253401) (lf 1253401)) (node (lf 31339638497305) (lf 109964048269376) (lf 31339638497305) (lf 31339638497305)) (node (lf 1098999269854691524) (lf 1130534359494672422) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 139104664461493) (lf 127557845188696) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13221798021) (lf 3195157) (lf 8560181070686570725444) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 109960827043856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1441187619047702584) (lf 7896026213243641315372) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16980353229) (lf 6125057697579801018376) (lf 16980353229) (lf 16980353229))) (node (node (lf 1155085) (lf 3293511) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 105563317338136) (lf 11745452199) (lf 11745452199)) (node (lf 57730333745161) (lf 10402988040) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241477) (lf 1153022669072302092) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 98966650126366) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1712209) (lf 1130512368188047382) (lf 1712209) (lf 1712209)) (node (lf 15906480301) (lf 108862657576996) (lf 15906480301) (lf 15906480301))) (node (node (lf 119307280507017) (lf 16913031292) (lf 119307280507017) (lf 119307280507017)) (node (lf 101716973658265) (lf 7084306415907579953182) (lf 101716973658265) (lf 101716973658265)) (node (lf 119311441748167) (lf 1130517868833275972) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805928128694) (lf 17181868148) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 10134610055) (lf 3227941) (lf 1153040265150922822) (lf 10134610055)) (node (lf 10920940896786378440712) (lf 6715371526736136437776) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1630403) (lf 8264961095818015064110) (lf 1630403) (lf 1630403)) (node (lf 53332555800657) (lf 8707745983091911983112) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 17043571204107) (lf 3391835) (lf 17043571204107) (lf 17043571204107)) (node (lf 1433745) (lf 6641584554839210524696) (lf 1433745) (lf 1433745)) (node (lf 128106595131529) (lf 1130538755527983112) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798663) (lf 6125057700878335901710) (lf 7986798663) (lf 7986798663))) (node (node (lf 12147925125) (lf 13087473688) (lf 12147925125) (lf 12147925125)) (node (lf 93696104730989123407757334) (lf 123156577386536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843409) (lf 16845946950) (lf 1843409) (lf 1843409)) (node (lf 1958121) (lf 17181229094) (lf 1958121) (lf 1958121))) (node (node (lf 10551816850382935736334) (lf 819747502097350696) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564861) (lf 9297942726354516951070) (lf 1564861) (lf 1564861)) (node (lf 6510288983) (lf 1130537660177088582) (lf 6510288983) (lf 6510288983)) (node (lf 1693418338057388088) (lf 9002839860469435924516) (lf 1693418338057388088) (lf 1693418338057388088))))) (node (node (node (node (lf 1335431) (lf 210014103650366) (lf 9003056033251550101540) (lf 1335431)) (node (lf 1351717) (lf 963877534855512118) (lf 1351717) (lf 1351717)) (node (lf 8389107765) (lf 7895990182247599030312) (lf 8389107765) (lf 8389107765)) (node (lf 778333) (lf 140754334613612) (lf 778333) (lf 778333))) (node (node (lf 79791760605869320014209030) (lf 3391797) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15772000427) (lf 7084360451406527102992) (lf 15772000427) (lf 15772000427)) (node (lf 14430052551) (lf 7379562420672666271798) (lf 14430052551) (lf 14430052551)) (node (lf 843877) (lf 81373255860236) (lf 843877) (lf 843877))) (node (node (lf 11745222791) (lf 3309929) (lf 11745222791) (lf 11745222791)) (node (lf 1482805) (lf 6715425574329711493144) (lf 1482805) (lf 1482805)) (node (lf 59928551661581) (lf 10403037198) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257865) (lf 135249863294996) (lf 15638257865) (lf 15638257865))) (node (node (lf 118209782161559) (lf 13087653934) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813353) (lf 105565196386356) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564352149) (lf 1130534359360454692) (lf 14564352149) (lf 14564352149)) (node (lf 16577880275) (lf 127556637229126) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 1153056755678101542) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 7379382255796850196496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228243487) (lf 9298059825442386935848) (lf 4228243487) (lf 4228243487)) (node (lf 2056395) (lf 7305586267904576503816) (lf 2056395) (lf 2056395))) (node (node (lf 7379382255801213173892) (lf 3506497) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906218149) (lf 8265042144118633463824) (lf 15906218149) (lf 15906218149)) (node (lf 57730333745223) (lf 9298167925027583557696) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876069) (lf 6125057699778824273932) (lf 1876069) (lf 1876069))) (node (node (lf 14026940559) (lf 3187075) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447589) (lf 9298023787849274884120) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040730767) (lf 1130517865612050452) (lf 16040730767) (lf 16040730767)) (node (lf 13429788191944845590604) (lf 6125057705276382412822) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 31337759301641) (lf 13690830915) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543145) (lf 138551351017536) (lf 4362543145) (lf 4362543145)) (node (lf 1098999269451923604) (lf 1130511270958104632) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2023543) (lf 135254426697816) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617319431) (lf 3277079) (lf 8707800059272789360708) (lf 2617319431)) (node (lf 31338833174565) (lf 138548129792016) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953575609) (lf 7527172396562072010796) (lf 12953575609) (lf 12953575609)) (node (lf 6510338079) (lf 1153011673687425032) (lf 6510338079) (lf 6510338079))) (node (node (lf 95117487743115) (lf 3244363) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040452263) (lf 123155503644696) (lf 16040452263) (lf 16040452263)) (node (lf 119310502125765) (lf 1130494775062216712) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676901) (lf 90169483231246) (lf 15906676901) (lf 15906676901))) (node (node (lf 29138736029701) (lf 92369916026920) (lf 29138736029701) (lf 29138736029701)) (node (lf 31339772698647) (lf 112160789856286) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750363153) (lf 1130537656955863062) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 129753378816036) (lf 1957999) (lf 1957999))) (node (node (lf 119309428007061) (lf 810737553727979550) (lf 119309428007061) (lf 119309428007061)) (node (lf 833265998702641304) (lf 6420241643651337650206) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804250415255) (lf 1130533261996294212) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986913385) (lf 7305658340891777351716) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 13355901063) (lf 3211559) (lf 9076770976141740277840) (lf 13355901063)) (node (lf 92919941079177) (lf 7895963147455695224848) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940561512800755778) (lf 7527172397661583638574) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1585320401457348688) (lf 8560181037701221892104) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 25840603750411) (lf 3375457) (lf 25840603750411) (lf 25840603750411)) (node (lf 1581225) (lf 8264898033328603856920) (lf 1581225) (lf 1581225)) (node (lf 8560262142083443769540) (lf 9395462156) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 7969732108252646506510) (lf 16577798375) (lf 16577798375))) (node (node (lf 47830433718291) (lf 783709901133471768) (lf 47830433718291) (lf 47830433718291)) (node (lf 105015777091751) (lf 100067101294636) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101206733) (lf 16846094424) (lf 15101206733) (lf 15101206733)) (node (lf 17248919785) (lf 118759604551736) (lf 17248919785) (lf 17248919785))) (node (node (lf 86441664369572064459407374) (lf 900827139132686376) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056381) (lf 8264961087021922041886) (lf 2056381) (lf 2056381)) (node (lf 6510288969) (lf 1130531063778312272) (lf 6510288969) (lf 6510288969)) (node (lf 2056427) (lf 7969876235535350530084) (lf 2056427) (lf 2056427)))))) (node (node (node (node (node (lf 90117) (lf 14020088509751603462204) (lf 8560181053094384680996) (lf 90117)) (node (lf 999903581552459918) (lf 1008898686447255592) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1466523) (lf 9298023791147809767454) (lf 1466523) (lf 1466523)) (node (lf 15101272279) (lf 1130533263338471512) (lf 15101272279) (lf 15101272279))) (node (node (lf 22541129293831) (lf 3375401) (lf 1153049061915164752) (lf 22541129293831)) (node (lf 12416524453) (lf 6715389541134645952528) (lf 12416524453) (lf 12416524453)) (node (lf 13758963909) (lf 9298077843139431333934) (lf 13758963909) (lf 13758963909)) (node (lf 141302345490641) (lf 8560262102494514708488) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 9731956875) (lf 3514795) (lf 9731956875) (lf 9731956875)) (node (lf 3691421747) (lf 7084324427007554584600) (lf 3691421747) (lf 3691421747)) (node (lf 1663051) (lf 1130504670935449612) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 7674593210272011567118) (lf 16040911015) (lf 16040911015))) (node (node (lf 47832447049751) (lf 963853888912908312) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802102669463) (lf 123156845821996) (lf 135802102669463) (lf 135802102669463)) (node (lf 14027399313) (lf 16846323828) (lf 14027399313) (lf 14027399313)) (node (lf 1941713) (lf 135252279214136) (lf 1941713) (lf 1941713)))) (node (node (node (lf 1335443) (lf 141304157438144) (lf 8560118003799113007142) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 963882476215304227) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091061) (lf 7896017203845363302440) (lf 16980091061) (lf 16980091061)) (node (lf 1827037) (lf 76974940848136) (lf 1827037) (lf 1827037))) (node (node (lf 110512261111943) (lf 3277113) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926403915789) (lf 7084369458605781860368) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430036103) (lf 7527172402059630149686) (lf 14430036103) (lf 14430036103)) (node (lf 1876163) (lf 101164465455116) (lf 1876163) (lf 1876163))) (node (node (lf 44531361898509) (lf 3162479) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638464533) (lf 8264952076524132401176) (lf 31339638464533) (lf 31339638464533)) (node (lf 130305886822541) (lf 1130512367651176462) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960491) (lf 8560027921910960783380) (lf 7449960491) (lf 7449960491))) (node (node (lf 118209782210711) (lf 12214362166) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543159) (lf 138550545711156) (lf 4362543159) (lf 4362543159)) (node (lf 14832836757) (lf 1130504672680280102) (lf 14832836757) (lf 14832836757)) (node (lf 68727329415221) (lf 118761215164496) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 11074084997) (lf 3326217) (lf 9076770962947600744504) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 86871082516496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292335) (lf 6641611587432091074604) (lf 12819292335) (lf 12819292335)) (node (lf 8389402717) (lf 108860778528776) (lf 8389402717) (lf 8389402717))) (node (node (lf 1006739467) (lf 3227973) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 9298167898639304491024) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 9298167931624653324364) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 8560027917512914272268) (lf 7852630117) (lf 7852630117))) (node (node (lf 936828446616682632) (lf 3441021) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 103915996881045) (lf 9298077831044803428376) (lf 103915996881045) (lf 103915996881045)) (node (lf 16040648847) (lf 1130537656821645332) (lf 16040648847) (lf 16040648847)) (node (lf 139104127639757) (lf 8560027923010472411158) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 48932092846089) (lf 14362894422) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107974313) (lf 117661435084876) (lf 101717107974313) (lf 101717107974313)) (node (lf 65426915254295) (lf 1130531062167699512) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986667575) (lf 17181769832) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2617434119) (lf 3408159) (lf 8707908145663846449220) (lf 2617434119)) (node (lf 57727112241161) (lf 6715326490739862650896) (lf 57727112241161) (lf 57727112241161)) (node (lf 17248559289) (lf 9298077842039919706156) (lf 17248559289) (lf 17248559289)) (node (lf 1843423) (lf 1153012773199069192) (lf 1843423) (lf 1843423))) (node (node (lf 112711552835717) (lf 3277139) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959233624260750) (lf 6715326495137909162008) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912455614601) (lf 1130517864806744072) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 114358739402766) (lf 1892455) (lf 1892455))) (node (node (lf 1243022086067363844) (lf 878297594512916496) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 65424633258007) (lf 95668786282536) (lf 65424633258007) (lf 65424633258007)) (node (lf 14027432137) (lf 16845684774) (lf 14027432137) (lf 14027432137)) (node (lf 1958119) (lf 101166210285606) (lf 1958119) (lf 1958119))) (node (node (lf 972878684850667656) (lf 918823944785068062) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 499755) (lf 9297933719155262193694) (lf 499755) (lf 499755)) (node (lf 8191327264458147414166) (lf 936857579513495579) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986683961) (lf 1153012775078117412) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 1106053) (lf 9445872513900345000124) (lf 8560262117887677497380) (lf 1106053)) (node (lf 319523) (lf 864785697394393132) (lf 319523) (lf 319523)) (node (lf 2056347) (lf 9298077834343338311710) (lf 2056347) (lf 2056347)) (node (lf 123709622509721) (lf 1130533264412213352) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 40133852274697) (lf 3457325) (lf 8707908156658962727000) (lf 40133852274697)) (node (lf 128104447385737) (lf 6715398548333900709904) (lf 128104447385737) (lf 128104447385737)) (node (lf 15369609413) (lf 8264961099116549947444) (lf 15369609413) (lf 15369609413)) (node (lf 141302345441489) (lf 1153049057083326472) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10671497359) (lf 3228003) (lf 10671497359) (lf 10671497359)) (node (lf 7717969971) (lf 6715398552731947221016) (lf 7717969971) (lf 7717969971)) (node (lf 13758980235) (lf 1130522263121756172) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 8707836058382994440206) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 87421443301523) (lf 13087522846) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925158) (lf 105564793733166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761491) (lf 2097307) (lf 1761491) (lf 1761491)) (node (lf 2105553) (lf 118760409858116) (lf 2105553) (lf 2105553)))) (node (node (node (lf 872488965) (lf 3219847) (lf 8707800042780114944038) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 5829855753602429288464) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592311) (lf 7896026211044618059816) (lf 4362592311) (lf 4362592311)) (node (lf 1810587) (lf 6051171642093026263048) (lf 1810587) (lf 1810587))) (node (node (lf 110511187370117) (lf 3506491) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068532865973856059404) (lf 9297978747454954586128) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535120453701) (lf 8265105215404137693238) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892547) (lf 118756651761676) (lf 1892547) (lf 1892547))) (node (node (lf 1225023080250851340) (lf 3342703) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93091568025198314593337380) (lf 7896026202248525037592) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854107422429315212) (lf 140754333843470) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792478797) (lf 90170020102166) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7896026202252887867526) (lf 13087801408) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953542185) (lf 117659958689846) (lf 35737953542185) (lf 35737953542185)) (node (lf 16443482309) (lf 1044926383417786406) (lf 16443482309) (lf 16443482309)) (node (lf 139104664576181) (lf 134154378182736) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 13221601413) (lf 3375377) (lf 1153056756886061112) (lf 13221601413)) (node (lf 127005875364007) (lf 98965710602256) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581121) (lf 8264952087519248678956) (lf 1581121) (lf 1581121)) (node (lf 16980386013) (lf 129751499767816) (lf 16980386013) (lf 16980386013))) (node (node (lf 11476787339) (lf 3211591) (lf 11476787339) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 95667712540696) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 57730333810761) (lf 1130481580922486792) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852564517) (lf 7674674273965792755724) (lf 7852564517) (lf 7852564517))) (node (node (lf 5570224147) (lf 3359103) (lf 5570224147) (lf 5570224147)) (node (lf 6936804533563976614036) (lf 92369580261406) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1071978771065159822) (lf 1130494776001740822) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 15906676909) (lf 91270471270436) (lf 15906676909) (lf 15906676909))) (node (node (lf 84122774184073) (lf 15033983072) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107875993) (lf 138552827412566) (lf 101717107875993) (lf 101717107875993)) (node (lf 103367511432038939215151126) (lf 1130538758749208632) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805189939383) (lf 135255903092846) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 10134560903) (lf 3522847) (lf 8707800060372300988486) (lf 10134560903)) (node (lf 57728185999369) (lf 7895918111459421437968) (lf 57728185999369) (lf 57728185999369)) (node (lf 614467) (lf 8264952088618760306734) (lf 614467) (lf 614467)) (node (lf 1826975) (lf 7674728314962298044424) (lf 1826975) (lf 1826975))) (node (node (lf 918828891648401546) (lf 3490135) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1433769) (lf 7895918115857467949080) (lf 1433769) (lf 1433769)) (node (lf 128107132035269) (lf 1130533257969762312) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986864231) (lf 130851414065166) (lf 7986864231) (lf 7986864231))) (node (node (lf 99516071190661) (lf 963877532305375248) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 109962437656616) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101206729) (lf 13154607172) (lf 15101206729) (lf 15101206729)) (node (lf 17248936173) (lf 127554489745446) (lf 17248936173) (lf 17248936173))) (node (node (lf 1269907) (lf 1135014319085289502) (lf 1269907) (lf 1269907)) (node (lf 516123) (lf 7527055295275178770462) (lf 516123) (lf 516123)) (node (lf 9076798001593970114710) (lf 1130531063107223622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7047159865) (lf 8560118002699601379364) (lf 7047159865) (lf 7047159865))))) (node (node (node (node (lf 1597573) (lf 210014640652382) (lf 9076770951952484466724) (lf 1597573)) (node (lf 1368227) (lf 918829992434565166) (lf 1368227) (lf 1368227)) (node (lf 4362575917) (lf 8264916056523206393896) (lf 4362575917) (lf 4362575917)) (node (lf 14564270233) (lf 140754334580840) (lf 14564270233) (lf 14564270233))) (node (node (lf 79791760533807327459983364) (lf 3457327) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118005452542083208) (lf 8264925050528321617936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12027736550504451858498) (lf 8265060178308352278580) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1153045214564942032) (lf 78074720927756) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11745222795) (lf 3178857) (lf 11745222795) (lf 11745222795)) (node (lf 16308936883) (lf 7895990173451506008088) (lf 16308936883) (lf 16308936883)) (node (lf 59928820162629) (lf 1130538755796418572) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047258153) (lf 108861583835156) (lf 7047258153) (lf 7047258153))) (node (node (lf 118208171548823) (lf 13087637548) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 123156980039726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430134419) (lf 891802896575283236) (lf 14430134419) (lf 14430134419)) (node (lf 7986896947) (lf 17181474884) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1409392645) (lf 3326211) (lf 8707908129171172032550) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 6641512492847125954576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4228309039) (lf 8265006128515753967656) (lf 4228309039) (lf 4228309039)) (node (lf 1826971) (lf 8707502788712033533960) (lf 1826971) (lf 1826971))) (node (node (lf 110512261177481) (lf 3408193) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906218155) (lf 9298023783451228373008) (lf 15906218155) (lf 15906218155)) (node (lf 48933703852103) (lf 8265060184905422045248) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990851) (lf 134149814779916) (lf 1990851) (lf 1990851))) (node (node (lf 9731956877) (lf 3408249) (lf 9731956877) (lf 9731956877)) (node (lf 99517816152213) (lf 7527136356769936703512) (lf 99517816152213) (lf 99517816152213)) (node (lf 14966988999) (lf 1130504671472320532) (lf 14966988999) (lf 14966988999)) (node (lf 68726792429613) (lf 129752439291926) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13745439023113) (lf 13423370312) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639465) (lf 112163071557696) (lf 3825639465) (lf 3825639465)) (node (lf 990910679371776148) (lf 1130537658029604902) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16980549813) (lf 129756868477016) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1105927) (lf 3277077) (lf 1153030369411907652) (lf 1105927)) (node (lf 8486322021408760414342) (lf 112159850332176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 175926223028284) (lf 8264961094718503436332) (lf 175926223028284) (lf 175926223028284)) (node (lf 1826911) (lf 6789140484234552836104) (lf 1826911) (lf 1826911))) (node (node (lf 42332338626571) (lf 3342663) (lf 42332338626571) (lf 42332338626571)) (node (lf 11745452175) (lf 109961363914776) (lf 11745452175) (lf 11745452175)) (node (lf 99135164195684672269221896) (lf 16845438984) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241445) (lf 1153035863212032012) (lf 15638241445) (lf 15638241445))) (node (node (lf 14161207443) (lf 3473791) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 100066161770526) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750395977) (lf 1130517865746268182) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590605) (lf 114360215797796) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 119309428007063) (lf 756694358199435294) (lf 119309428007063) (lf 119309428007063)) (node (lf 7084382990303170461848) (lf 7379454321087469649950) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 122610110881991) (lf 972885282054144068) (lf 122610110881991) (lf 122610110881991)) (node (lf 1112522164304265398) (lf 17181884534) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 8560262142076933308496) (lf 11208351879)) (node (lf 10920940896786378424328) (lf 7084306408210998558736) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1663171) (lf 7379562416274619760686) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 1153029265873731592) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 17043571204103) (lf 3440987) (lf 17043571204103) (lf 17043571204103)) (node (lf 1417385) (lf 7084306412609045069848) (lf 1417385) (lf 1417385)) (node (lf 119311039013001) (lf 140754333794312) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986798631) (lf 6789140487533087719438) (lf 7986798631) (lf 7986798631))) (node (node (lf 810731505810817156) (lf 878288798956634136) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957927) (lf 138549740404776) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101206673) (lf 13959913552) (lf 15101206673) (lf 15101206673)) (node (lf 17248936145) (lf 107764488110136) (lf 17248936145) (lf 17248936145))) (node (node (lf 10551960965571011592206) (lf 878301994170105896) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548467) (lf 7084360459103108497438) (lf 1548467) (lf 1548467)) (node (lf 53332287348761) (lf 1130538759688732742) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693417238545760312) (lf 9076626836764408348708) (lf 1693417238545760312) (lf 1693417238545760312))))) (node (node (node (node (lf 1597575) (lf 17249050849) (lf 9076843009546522525732) (lf 1597575)) (node (lf 29140078370853) (lf 918841539252813888) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107757) (lf 8264925063722461151272) (lf 8389107757) (lf 8389107757)) (node (lf 761939) (lf 1130537662861443182) (lf 761939) (lf 761939))) (node (node (lf 79791760605869320014209028) (lf 3424565) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11745452171) (lf 7379508356586416799760) (lf 11745452171) (lf 11745452171)) (node (lf 15503794375) (lf 7527136373262611120182) (lf 15503794375) (lf 15503794375)) (node (lf 106994141370981130044981282) (lf 6051198665889813790732) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11745353871) (lf 3342697) (lf 11745353871) (lf 11745353871)) (node (lf 31339638579237) (lf 7084360455804573614104) (lf 31339638579237) (lf 31339638579237)) (node (lf 112713566560397) (lf 16845488142) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241481) (lf 17181081620) (lf 15638241481) (lf 15638241481))) (node (node (lf 100615985488019) (lf 12080021539) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772813337) (lf 109963242962996) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443400389) (lf 1130537657895387172) (lf 16443400389) (lf 16443400389)) (node (lf 16577880243) (lf 129755660517446) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 7969930289725995352120) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 7526956208386795044880) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 516143) (lf 7896125290236420390952) (lf 516143) (lf 516143)) (node (lf 1663131) (lf 90169080578056) (lf 1663131) (lf 1663131))) (node (node (lf 7379454313395251101828) (lf 3522881) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12684992653) (lf 9298059812248247402512) (lf 12684992653) (lf 12684992653)) (node (lf 48933166964745) (lf 8265060189303468556360) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315726437) (lf 6789140486433576091660) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731940489) (lf 3219847) (lf 9731940489) (lf 9731940489)) (node (lf 103916265447573) (lf 7527172385566955733016) (lf 103916265447573) (lf 103916265447573)) (node (lf 16040681671) (lf 1130522263658627092) (lf 16040681671) (lf 16040681671)) (node (lf 13429720636300764741676) (lf 6789140491931134230550) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 48929945346057) (lf 13691805772) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543129) (lf 112163608428616) (lf 4362543129) (lf 4362543129)) (node (lf 1098999269854576788) (lf 1130512370469748792) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 974963) (lf 17181638744) (lf 974963) (lf 974963)))) (node (node (node (lf 4764803079) (lf 3326231) (lf 1153035866970128452) (lf 4764803079)) (node (lf 22542605918217) (lf 6198817656675055681552) (lf 22542605918217) (lf 22542605918217)) (node (lf 17248559295) (lf 8265042159511796252716) (lf 17248559295) (lf 17248559295)) (node (lf 778327) (lf 6789149491433807593480) (lf 778327) (lf 778327))) (node (node (lf 112709673787531) (lf 3178833) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040452239) (lf 138548666662936) (lf 16040452239) (lf 16040452239)) (node (lf 128106595147973) (lf 828747552714588168) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 91268994875406) (lf 16443547845) (lf 16443547845))) (node (node (lf 10182836929063844724740) (lf 10939924496) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 65424767508519) (lf 117658348077086) (lf 65424767508519) (lf 65424767508519)) (node (lf 1513262256791060552) (lf 1130538756467507222) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7449960495) (lf 130852890460196) (lf 7449960495) (lf 7449960495))) (node (node (lf 119309428007049) (lf 878300893987373086) (lf 119309428007049) (lf 119309428007049)) (node (lf 864792845495894168) (lf 7084324430306089467934) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 135804116164807) (lf 1130534361507938372) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913369) (lf 7969741127546529169444) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 13356032135) (lf 3227943) (lf 1153040265822011472) (lf 13356032135)) (node (lf 12416524455) (lf 8264898028930557345808) (lf 12416524455) (lf 12416524455)) (node (lf 11953832472922519257092) (lf 7896107279136445759534) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1585320401457315920) (lf 1153030365385375752) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 25840603750407) (lf 3408225) (lf 25840603750407) (lf 25840603750407)) (node (lf 1384593) (lf 9297915701458217795608) (lf 1384593) (lf 1384593)) (node (lf 7969930299079227113608) (lf 10403020812) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 8560027918612425900046) (lf 15638257863) (lf 15638257863))) (node (node (lf 17044108140551) (lf 864774695634100248) (lf 17044108140551) (lf 17044108140551)) (node (lf 105015777091735) (lf 105564659515436) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085556881) (lf 16846225512) (lf 123709085556881) (lf 123709085556881)) (node (lf 15906709713) (lf 127555697705016) (lf 15906709713) (lf 15906709713))) (node (node (lf 105014031999119) (lf 918826693899681832) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564851) (lf 7379562407478526738462) (lf 1564851) (lf 1564851)) (node (lf 53332287234073) (lf 1130533262801600592) (lf 53332287234073) (lf 53332287234073)) (node (lf 2072701) (lf 8560172045895129923620) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 155653) (lf 139104664527037) (lf 9002902910864219226148) (lf 155653)) (node (lf 8191210140077751713934) (lf 1134999476013858856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056371) (lf 7527172388865490616350) (lf 2056371) (lf 2056371)) (node (lf 14564384969) (lf 1130537661385048152) (lf 14564384969) (lf 14564384969))) (node (node (lf 40133315338247) (lf 3457321) (lf 8781713142954398154832) (lf 40133315338247)) (node (lf 11342749833) (lf 7379472327789397770256) (lf 11342749833) (lf 11342749833)) (node (lf 15369576645) (lf 8265105211006091182126) (lf 15369576645) (lf 15369576645)) (node (lf 123709890961617) (lf 8707836055084459556872) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 87420906365063) (lf 3539297) (lf 87420906365063) (lf 87420906365063)) (node (lf 3557187603) (lf 7895981166252251250712) (lf 3557187603) (lf 3557187603)) (node (lf 12175328511995280900106) (lf 1130511268005314572) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577781959) (lf 8560036925811680657422) (lf 16577781959) (lf 16577781959))) (node (node (lf 84022336846697872777953286) (lf 963877532842246168) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322647) (lf 138550008840236) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101206673) (lf 16509747227) (lf 15101206673) (lf 15101206673)) (node (lf 17248886993) (lf 17181376568) (lf 17248886993) (lf 17248886993)))) (node (node (node (lf 1597587) (lf 3162371) (lf 9076626837863919976486) (lf 1597587)) (node (lf 88255274414894044227608610) (lf 963882483530252364) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 16980091053) (lf 8264952085320225423400) (lf 16980091053) (lf 16980091053)) (node (lf 1810643) (lf 6051162634893771505672) (lf 1810643) (lf 1810643))) (node (node (lf 84122371432581) (lf 3359035) (lf 84122371432581) (lf 84122371432581)) (node (lf 11068316684945203691532) (lf 7379517363785671557136) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15503777927) (lf 7896107283534492270646) (lf 15503777927) (lf 15503777927)) (node (lf 1876131) (lf 107761535320076) (lf 1876131) (lf 1876131))) (node (node (lf 44531361898505) (lf 3211631) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325255864357) (lf 9297969744653746339864) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898132676) (lf 1130531059349127182) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 9076626827968315326484) (lf 15906726059) (lf 15906726059))) (node (node (lf 6715326495144419672198) (lf 12885426211) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772715033) (lf 105565330604086) (lf 31339772715033) (lf 31339772715033)) (node (lf 16443449541) (lf 1130511269750145062) (lf 16443449541) (lf 16443449541)) (node (lf 8389566517) (lf 127557308317776) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 13221568645) (lf 3162383) (lf 1153049060304551992) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 92368640737296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292319) (lf 6715398563727063498796) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 114358336749576) (lf 8389369933) (lf 8389369933))) (node (node (lf 9597722763) (lf 3293509) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 86871619387416) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333745221) (lf 9298167937122211463254) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693637) (lf 9076536751577721241612) (lf 7315693637) (lf 7315693637))) (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (node (lf 134702859460773) (lf 8265105198911463276568) (lf 134702859460773) (lf 134702859460773)) (node (lf 1071978771065159878) (lf 1130538756333289492) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 139104127639725) (lf 9076536757075279380502) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10330428896601853558792) (lf 15033172003) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101717107974297) (lf 123158993305676) (lf 101717107974297) (lf 101717107974297)) (node (lf 65426780905495) (lf 1130533261190987832) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896951) (lf 130857722298476) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4764917767) (lf 3440927) (lf 1153049061109858372) (lf 4764917767)) (node (lf 31338833158153) (lf 7084261372214724771856) (lf 31338833158153) (lf 31338833158153)) (node (lf 1153027620231151800) (lf 8265105209906579554348) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321375) (lf 8560117987306438590472) (lf 15101321375) (lf 15101321375))) (node (node (lf 774698310208405636) (lf 3342675) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11745468585) (lf 7084261376612771282968) (lf 11745468585) (lf 11745468585)) (node (lf 128107668906183) (lf 1130522262853320712) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449944167) (lf 118756785979406) (lf 7449944167) (lf 7449944167))) (node (node (lf 99516071190675) (lf 900827137522073616) (lf 99516071190675) (lf 99516071190675)) (node (lf 65425170161703) (lf 98967321215016) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101206733) (lf 12348489755) (lf 15101206733) (lf 15101206733)) (node (lf 1958063) (lf 108862791794726) (lf 1958063) (lf 1958063))) (node (node (lf 972878684850651272) (lf 918841536971112478) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 499739) (lf 6715398556030482104350) (lf 499739) (lf 499739)) (node (lf 9076798002144061571222) (lf 1130517868967493702) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852597337) (lf 7231952429390097743908) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 1138821) (lf 9445872513899808129212) (lf 8707836070477622345764) (lf 1138821)) (node (lf 352291) (lf 963864884028997667) (lf 352291) (lf 352291)) (node (lf 9224227824150015983770) (lf 8265105202209998159902) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 119311441666201) (lf 1130534363923857512) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 40134926016521) (lf 3359023) (lf 8781713147352444665944) (lf 40134926016521)) (node (lf 12416524425) (lf 7084333429808762830864) (lf 12416524425) (lf 12416524425)) (node (lf 13758931077) (lf 8265006135112823734324) (lf 13758931077) (lf 13758931077)) (node (lf 9445746397716005191888) (lf 8781713103371979554824) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 11745239183) (lf 3260771) (lf 11745239183) (lf 11745239183)) (node (lf 92487031301390908245950482) (lf 7084333434206809341976) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1925323) (lf 1130531059214909452) (lf 1925323) (lf 1925323)) (node (lf 1908841) (lf 8707908115977032499214) (lf 1908841) (lf 1908841))) (node (node (lf 100615582834835) (lf 11275624488) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925142) (lf 109962840309806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990867) (lf 2097403) (lf 1990867) (lf 1990867)) (node (lf 1153052362330144976) (lf 127556503011396) (lf 1153052362330144976) (lf 1153052362330144976)))) (node (node (node (lf 1409359877) (lf 3227907) (lf 1153035864956862502) (lf 1409359877)) (node (lf 99517413531813) (lf 6198790635077291409424) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592303) (lf 8264961092519480180776) (lf 4362592303) (lf 4362592303)) (node (lf 1827027) (lf 6124958618387998687240) (lf 1827027) (lf 1827027))) (node (node (lf 110512261111941) (lf 3522875) (lf 110512261111941) (lf 110512261111941)) (node (lf 11068532865973856010252) (lf 7379562399781945344016) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48933166964805) (lf 9298167919530025418806) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892515) (lf 127552744914956) (lf 1892515) (lf 1892515))) (node (node (lf 1225023080250851336) (lf 3482023) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93091568025198314593337364) (lf 8264961083723387158552) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8707854109071898083468) (lf 16845537300) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792478765) (lf 108861718052886) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7896026205551489900678) (lf 13422362659) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953542169) (lf 123157516910646) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832672917) (lf 1130531060959739942) (lf 14832672917) (lf 14832672917)) (node (lf 16443662517) (lf 135253889826896) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074183301) (lf 3457297) (lf 7674737355146901635140) (lf 11074183301)) (node (lf 6715398561535624495238) (lf 100065222246416) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1441187619047702584) (lf 9297969755648862617644) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810637) (lf 135249057988616) (lf 1810637) (lf 1810637))) (node (node (lf 13624270987) (lf 3227975) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852390) (lf 98966247473176) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933703852041) (lf 1130484879457419272) (lf 48933703852041) (lf 48933703852041)) (node (lf 6778560549) (lf 8560117989505461846028) (lf 6778560549) (lf 6778560549))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 94568603549726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1071978771065127054) (lf 1130504671606538262) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16980484301) (lf 101166076067876) (lf 16980484301) (lf 16980484301))) (node (node (lf 101715094462613) (lf 16912769148) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288703145) (lf 138553498501216) (lf 106115288703145) (lf 106115288703145)) (node (lf 103367511432038939215052822) (lf 140754334187576) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135805928259798) (lf 17181818990) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 11208302727) (lf 3178789) (lf 1153035867104346182) (lf 11208302727)) (node (lf 10920724715757726105608) (lf 9297870661063897497616) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 680003) (lf 7084369475098456277038) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 7969876220142187741192) (lf 1843297) (lf 1843297))) (node (node (lf 918828891648401540) (lf 3211609) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12953444497) (lf 8264852997332330070040) (lf 12953444497) (lf 12953444497)) (node (lf 114912455598217) (lf 1130534357481406472) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927751) (lf 135249460641806) (lf 7449927751) (lf 7449927751))) (node (node (lf 10268876933) (lf 10939990040) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407855638) (lf 112161460944936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1712329) (lf 16845930564) (lf 1712329) (lf 1712329)) (node (lf 1958125) (lf 129753513033766) (lf 1958125) (lf 1958125))) (node (node (lf 1269899) (lf 774711505823563816) (lf 1269899) (lf 1269899)) (node (lf 417835) (lf 7895990176750040891422) (lf 417835) (lf 417835)) (node (lf 1777753) (lf 1130533262130511942) (lf 1777753) (lf 1777753)) (node (lf 1693418338862825528) (lf 8707691955289546227748) (lf 1693418338862825528) (lf 1693418338862825528))))) (node (node (node (node (lf 1138823) (lf 210014640652350) (lf 1153040262869221412) (lf 1138823)) (node (lf 1400995) (lf 918841538044854318) (lf 1400995) (lf 1400995)) (node (lf 8389140541) (lf 6715398561528040243240) (lf 8389140541) (lf 8389140541)) (node (lf 123709622395033) (lf 1130534364192292972) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 79791760605864921497911300) (lf 3506479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154485291) (lf 9297942718657935556624) (lf 3154485291) (lf 3154485291)) (node (lf 12027736542807803314182) (lf 8265105214304626065460) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1153045214564909264) (lf 6124958620587021942796) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 96217938911367) (lf 3211625) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282388627) (lf 8264925054926368129048) (lf 12282388627) (lf 12282388627)) (node (lf 44535388872717) (lf 140754333827084) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047028777) (lf 118757188632596) (lf 7047028777) (lf 7047028777))) (node (node (lf 100615582834823) (lf 11678277678) (lf 100615582834823) (lf 100615582834823)) (node (lf 1515577) (lf 138550143057966) (lf 1515577) (lf 1515577)) (node (lf 14564352197) (lf 1130512369127571492) (lf 14564352197) (lf 14564352197)) (node (lf 16577896691) (lf 114362497499206) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 1153049059096592422) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 6715299469142098378768) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228309023) (lf 7527172394363048755240) (lf 4228309023) (lf 4228309023)) (node (lf 1728715) (lf 8707529810309797806088) (lf 1728715) (lf 1728715))) (node (node (lf 110512261243017) (lf 3440961) (lf 110512261243017) (lf 110512261243017)) (node (lf 12684992677) (lf 7527172381168909221904) (lf 12684992677) (lf 12684992677)) (node (lf 57729796874311) (lf 9298077853035035983936) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990819) (lf 135249326424076) (lf 1990819) (lf 1990819))) (node (node (lf 9731956873) (lf 3424633) (lf 9731956873) (lf 9731956873)) (node (lf 134702322573477) (lf 7896071238244798824472) (lf 134702322573477) (lf 134702322573477)) (node (lf 16040730823) (lf 1130511268542185492) (lf 16040730823) (lf 16040730823)) (node (lf 59930162339885) (lf 135249997512726) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 31337759301653) (lf 13690830883) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825639449) (lf 117660629778496) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269854691476) (lf 1130538757541249062) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16443547829) (lf 130856380121176) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1006706695) (lf 3162391) (lf 7969930296323065118788) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 117657408552976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 175926223028280) (lf 7379562415175108132908) (lf 175926223028280) (lf 175926223028280)) (node (lf 6510338135) (lf 8560027915313891016712) (lf 6510338135) (lf 6510338135))) (node (node (lf 42334217707533) (lf 3424585) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819226791) (lf 112160387203096) (lf 12819226791) (lf 12819226791)) (node (lf 99135754527527676485861384) (lf 1130493675550572552) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443613413) (lf 8707836057283482812428) (lf 16443613413) (lf 16443613413))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 105563719991326) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 44535388905489) (lf 1130522263792844822) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127393965) (lf 118758262374436) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 101715094446217) (lf 774708756708950046) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495992488) (lf 8264898036627138740254) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135804250415303) (lf 1130522266879852612) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805122822326) (lf 6789149506826970382372) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 8707836094666878156880) (lf 13355835527)) (node (lf 11342766245) (lf 7379454313390888255504) (lf 11342766245) (lf 11342766245)) (node (lf 1728707) (lf 8265006131814288850990) (lf 1728707) (lf 1728707)) (node (lf 12986944728738600517712) (lf 7674737322161552801800) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 25839664226311) (lf 3539291) (lf 25839664226311) (lf 25839664226311)) (node (lf 1581229) (lf 7379454317788934766616) (lf 1581229) (lf 1581229)) (node (lf 128107132035209) (lf 1130481581190922252) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 7231862345302922264590) (lf 6912794663) (lf 6912794663))) (node (node (lf 1237015) (lf 756694357796782104) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 95669054717996) (lf 101717107957911) (lf 101717107957911)) (node (lf 1712273) (lf 16846028880) (lf 1712273) (lf 1712273)) (node (lf 2105583) (lf 108863999754296) (lf 2105583) (lf 2105583))) (node (node (lf 10551960982613777399830) (lf 864783498371137576) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548459) (lf 8264952079822667284510) (lf 1548459) (lf 1548459)) (node (lf 5973401673) (lf 140754334302278) (lf 5973401673) (lf 5973401673)) (node (lf 2072827) (lf 1153022670682914852) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1204363) (lf 17249050817) (lf 1153049058962374692) (lf 1204363)) (node (lf 24741763391493) (lf 918844288233209928) (lf 24741763391493) (lf 24741763391493)) (node (lf 12953559221) (lf 9297942731852075089960) (lf 12953559221) (lf 12953559221)) (node (lf 761883) (lf 1130538762775740532) (lf 761883) (lf 761883))) (node (node (lf 84122371432583) (lf 3359031) (lf 84122371432583) (lf 84122371432583)) (node (lf 8633859947400709554314) (lf 7527082309176361648144) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512007) (lf 7896071254737473241142) (lf 13490512007) (lf 13490512007)) (node (lf 1892581) (lf 7231790286609372577804) (lf 1892581) (lf 1892581))) (node (node (lf 6420178585566483398790) (lf 3178861) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325255864371) (lf 7379508360984463310872) (lf 64325255864371) (lf 64325255864371)) (node (lf 130306155323589) (lf 1130494775464869902) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638012073) (lf 7231862348601457147924) (lf 15638012073) (lf 15638012073))) (node (node (lf 118208171532435) (lf 12080930868) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655861) (lf 112162266251316) (lf 3825655861) (lf 3825655861)) (node (lf 14161584277) (lf 1130538757407031332) (lf 14161584277) (lf 14161584277)) (node (lf 9224480056519836713138) (lf 134153707094086) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630814725) (lf 3178761) (lf 8560226100085774745656) (lf 4630814725)) (node (lf 1368103) (lf 7895891089861657165840) (lf 1368103) (lf 1368103)) (node (lf 516127) (lf 8265060171711282511912) (lf 516127) (lf 516127)) (node (lf 9224371956932425629850) (lf 91268592222216) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7379454317793297612932) (lf 3547567) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15906218125) (lf 7896125277042280857616) (lf 15906218125) (lf 15906218125)) (node (lf 57729259986953) (lf 9298077857433082495048) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 7231862344203410636812) (lf 7852597349) (lf 7852597349))) (node (node (lf 114908697043081) (lf 3375485) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702859493557) (lf 7896107267041817853976) (lf 134702859493557) (lf 134702859493557)) (node (lf 13624729743) (lf 1130531059751780372) (lf 13624729743) (lf 13624729743)) (node (lf 16980484331) (lf 7231862349700968775702) (lf 16980484331) (lf 16980484331))) (node (node (lf 31337759285257) (lf 14362001443) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825541145) (lf 117661166649416) (lf 3825541145) (lf 3825541145)) (node (lf 1761367) (lf 1130517868027969592) (lf 1761367) (lf 1761367)) (node (lf 974951) (lf 129757942218856) (lf 974951) (lf 974951)))) (node (node (node (lf 1543626759) (lf 3424537) (lf 8560262135479863541828) (lf 1543626759)) (node (lf 57727112241189) (lf 6346391609265000529936) (lf 57727112241189) (lf 57727112241189)) (node (lf 12953559225) (lf 9298059827641410191404) (lf 12953559225) (lf 12953559225)) (node (lf 6376054815) (lf 7305658325498614562824) (lf 6376054815) (lf 6376054815))) (node (node (lf 95117487743109) (lf 3211601) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384971431) (lf 6346391613663047041048) (lf 131403384971431) (lf 131403384971431)) (node (lf 110514274869385) (lf 1130504670667014152) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 101164599672846) (lf 16443547813) (lf 16443547813))) (node (node (lf 1243022086067363858) (lf 9664225296) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 65424767508503) (lf 123155906297886) (lf 65424767508503) (lf 65424767508503)) (node (lf 1513254010118275088) (lf 11007123492) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7449927727) (lf 134151425392676) (lf 7449927727) (lf 7449927727))) (node (node (lf 828746454143238280) (lf 900806791724818462) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864792845361676440) (lf 7527046288075924013086) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 118211661586583) (lf 1130537660042870852) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913337) (lf 8560036937906308562980) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 7305658333200028598407) (lf 3260711) (lf 8707908152260916215888) (lf 7305658333200028598407)) (node (lf 11342766217) (lf 9297915697060171284496) (lf 11342766217) (lf 11342766217)) (node (lf 97926681079912863791333380) (lf 8265042160611307880494) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401323098192) (lf 7969930263337716285448) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 9961376916589078724614) (lf 3440993) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1581201) (lf 6420241640352802766872) (lf 1581201) (lf 1581201)) (node (lf 8560226109437932765320) (lf 16845471756) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 9002749776382260445198) (lf 15638257831) (lf 15638257831))) (node (node (lf 30238650343447) (lf 900803493190197272) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505339063) (lf 109962706092076) (lf 135802505339063) (lf 135802505339063)) (node (lf 14027432081) (lf 15838961772) (lf 14027432081) (lf 14027432081)) (node (lf 1941737) (lf 129754720993336) (lf 1941737) (lf 1941737))) (node (node (lf 855771350710796430) (lf 918841537642201128) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564843) (lf 7527136360068471586846) (lf 1564843) (lf 1564843)) (node (lf 6510288921) (lf 1130537660848177232) (lf 6510288921) (lf 6510288921)) (node (lf 1711436585663037500) (lf 9076680879959936892964) (lf 1711436585663037500) (lf 1711436585663037500)))))) (node (node (node (node (node (lf 548871) (lf 9445872513900345131228) (lf 9076689887159191650340) (lf 548871)) (node (lf 1335331) (lf 783720904101576748) (lf 1335331) (lf 1335331)) (node (lf 1400987) (lf 7896107270340352737310) (lf 1400987) (lf 1400987)) (node (lf 14564384921) (lf 1130538760896692312) (lf 14564384921) (lf 14564384921))) (node (node (lf 40133852209157) (lf 3375405) (lf 9003074071839315427408) (lf 40133852209157)) (node (lf 15637749925) (lf 7527046280379342618640) (lf 15637749925) (lf 15637749925)) (node (lf 13490495621) (lf 9298167915131978907694) (lf 13490495621) (lf 13490495621)) (node (lf 141302345474265) (lf 1153040260990173192) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9731956871) (lf 3162467) (lf 9731956871) (lf 9731956871)) (node (lf 7717953587) (lf 8264916047727113371672) (lf 7717953587) (lf 7717953587)) (node (lf 1679563) (lf 1130512367516958732) (lf 1679563) (lf 1679563)) (node (lf 16577781927) (lf 8560117990604973473806) (lf 16577781927) (lf 16577781927))) (node (node (lf 84023517438318590189256710) (lf 10940039198) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135801968320663) (lf 98967723868206) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728595) (lf 16510050422) (lf 1728595) (lf 1728595)) (node (lf 2105577) (lf 108864805060676) (lf 2105577) (lf 2105577)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 1153022670817132582) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 1135024762163740739) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1135012671898681516) (lf 9297969753449839362088) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1810635) (lf 7674476113383164837896) (lf 1810635) (lf 1810635))) (node (node (lf 110510650499205) (lf 3391803) (lf 110510650499205) (lf 110510650499205)) (node (lf 11068532865973856059428) (lf 7527091316375616405520) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8486466154191170060422) (lf 7896125297933001785398) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925351) (lf 108861046964236) (lf 1925351) (lf 1925351))) (node (node (lf 44531361882121) (lf 3244399) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864341) (lf 7084369463003828371480) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117504253868195217548) (lf 1130533258372415502) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 8707800032884510294036) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7895918115861830975622) (lf 12886237248) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825655849) (lf 109963377180726) (lf 3825655849) (lf 3825655849)) (node (lf 14564237461) (lf 1130512369261789222) (lf 14564237461) (lf 14564237461)) (node (lf 68727329300533) (lf 129756331606096) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 10000375941) (lf 3211535) (lf 1153051259327840312) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 94567664025616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819226783) (lf 8264925065921484406828) (lf 12819226783) (lf 12819226783)) (node (lf 1843421) (lf 118756383326216) (lf 1843421) (lf 1843421))) (node (node (lf 11476770955) (lf 3342661) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810471) (lf 92369177608216) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933166948361) (lf 137997836312584) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693605) (lf 1153011673955860492) (lf 7315693605) (lf 7315693605))) (node (node (lf 1543675923) (lf 3506557) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460757) (lf 9298122867041077215256) (lf 134702859460757) (lf 134702859460757)) (node (lf 999913480043151502) (lf 10066550806) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16980484325) (lf 7305658333195195957270) (lf 16980484325) (lf 16980484325))) (node (node (lf 10330573028832560988168) (lf 15033720928) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288719529) (lf 138552156323916) (lf 106115288719529) (lf 106115288719529)) (node (lf 103367511432038939215151174) (lf 1130537659237564472) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 135255768875116) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4765048839) (lf 3473695) (lf 1153051260133146692) (lf 4765048839)) (node (lf 57728185999397) (lf 7379409277394614468624) (lf 57728185999397) (lf 57728185999397)) (node (lf 565315) (lf 9298167914032467279916) (lf 565315) (lf 565315)) (node (lf 1827031) (lf 1153022668803866632) (lf 1827031) (lf 1827031))) (node (node (lf 918813498284261508) (lf 3359063) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1433773) (lf 7379409281792660979736) (lf 1433773) (lf 1433773)) (node (lf 119310502125705) (lf 1044920334828765192) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274567) (lf 127552879132686) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268876947) (lf 918823943845543952) (lf 10268876947) (lf 10268876947)) (node (lf 65424633159703) (lf 100066832859176) (lf 65424633159703) (lf 65424633159703)) (node (lf 1712333) (lf 12349300792) (lf 1712333) (lf 1712333)) (node (lf 16040911023) (lf 114360350015526) (lf 16040911023) (lf 16040911023))) (node (node (lf 253979) (lf 963857187447791646) (lf 253979) (lf 253979)) (node (lf 516147) (lf 7084333437505344225310) (lf 516147) (lf 516147)) (node (lf 9076770979996205891734) (lf 972886381565771846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852597305) (lf 7305739405685070168100) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1204357) (lf 9335178535360133824700) (lf 8781623046772594769956) (lf 1204357)) (node (lf 417827) (lf 963864889196724268) (lf 417827) (lf 417827)) (node (lf 1548349) (lf 9298167906335885885470) (lf 1548349) (lf 1548349)) (node (lf 15101272265) (lf 1130537662458789992) (lf 15101272265) (lf 15101272265))) (node (node (lf 40134926082057) (lf 3408175) (lf 8781713156148537688168) (lf 40134926082057)) (node (lf 15637881001) (lf 7379481334988652527632) (lf 15637881001) (lf 15637881001)) (node (lf 8412634141899923931268) (lf 7527172400960118521908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714764496) (lf 9003074032256896827400) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 96217938911371) (lf 3309923) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282405043) (lf 7379481339386699038744) (lf 12282405043) (lf 12282405043)) (node (lf 1663115) (lf 1130533258238197772) (lf 1663115) (lf 1663115)) (node (lf 7047274537) (lf 90169885884436) (lf 7047274537) (lf 7047274537))) (node (node (lf 118207768879251) (lf 13087604776) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076626847213796245654) (lf 112161863598126) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728659) (lf 1130494776941264932) (lf 1728659) (lf 1728659)) (node (lf 7986913395) (lf 129755526299716) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 2483101701) (lf 3260675) (lf 8707836071577133973542) (lf 2483101701)) (node (lf 99517413499013) (lf 6346364587667236257808) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592287) (lf 9297978760649094119464) (lf 4362592287) (lf 4362592287)) (node (lf 1827019) (lf 6789041405042750504968) (lf 1827019) (lf 1827019))) (node (node (lf 92919001391241) (lf 3350935) (lf 92919001391241) (lf 92919001391241)) (node (lf 11611234469) (lf 7527136352371890192400) (lf 11611234469) (lf 11611234469)) (node (lf 57729259987013) (lf 7527172407557188288576) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925315) (lf 129751768203276) (lf 1925315) (lf 1925315))) (node (node (lf 1225023080250834952) (lf 3252619) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 101716973740197) (lf 9297978751853001097240) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027415751) (lf 1130493676355878932) (lf 14027415751) (lf 14027415751)) (node (lf 59930564993069) (lf 114359276273686) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7896026205551422750854) (lf 13423108168) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362543157) (lf 138550679928886) (lf 4362543157) (lf 4362543157)) (node (lf 16443285653) (lf 1130533259983028262) (lf 16443285653) (lf 16443285653)) (node (lf 16980549861) (lf 17181573200) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 13221666949) (lf 3522833) (lf 7969885260326791331908) (lf 13221666949)) (node (lf 8486322024707362447522) (lf 105562780467216) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1441187619047702584) (lf 7084369473998944649260) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2072797) (lf 17180983304) (lf 2072797) (lf 2072797))) (node (node (lf 7453250302387237781643) (lf 3260743) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 100065759117336) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57729796874249) (lf 1130485978969063432) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443580645) (lf 9076626823570268815372) (lf 16443580645) (lf 16443580645))) (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 95668115193886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1071978770662473870) (lf 1130511268676403222) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16980484269) (lf 107763145932836) (lf 16980484269) (lf 16980484269))) (node (node (lf 101715094462601) (lf 16912449603) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703129) (lf 6715371534432717832222) (lf 106115288703129) (lf 106115288703129)) (node (lf 103367511432038389123694614) (lf 1130512371275055172) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135805928259766) (lf 135256305746036) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 13355786375) (lf 3195173) (lf 8560262136579375169606) (lf 13355786375)) (node (lf 10920940896786378440740) (lf 6641584550441164013584) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1614019) (lf 7896026214343152943150) (lf 1614019) (lf 1614019)) (node (lf 53332690018385) (lf 8560172030501967134728) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1171471) (lf 3359067) (lf 1171471) (lf 1171471)) (node (lf 1581231) (lf 9297870665461944008728) (lf 1581231) (lf 1581231)) (node (lf 119310502109321) (lf 1130537656016338952) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927719) (lf 17181032462) (lf 7449927719) (lf 7449927719))) (node (node (lf 12147957909) (lf 10201096216) (lf 12147957909) (lf 12147957909)) (node (lf 93696104703966975552176150) (lf 117659019165736) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14027399313) (lf 13288824902) (lf 14027399313) (lf 14027399313)) (node (lf 17248936169) (lf 135251071254566) (lf 17248936169) (lf 17248936169))) (node (node (lf 1302559) (lf 783718705078321192) (lf 1302559) (lf 1302559)) (node (lf 11584834534455200006170) (lf 8264925058224903012382) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 53332287348809) (lf 1130534361642156102) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693418338862694456) (lf 8781478931584518651940) (lf 1693418338862694456) (lf 1693418338862694456))))) (node (node (node (node (lf 1204359) (lf 210014640521278) (lf 8707908128071660404772) (lf 1204359)) (node (lf 1466531) (lf 963870381587324982) (lf 1466531) (lf 1466531)) (node (lf 4094074925) (lf 7084333443002902364200) (lf 4094074925) (lf 4094074925)) (node (lf 1008925627905540248) (lf 1130537662727225452) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 79791760605869319544422404) (lf 3277107) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745468587) (lf 6715425569931664982032) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821732469624815622) (lf 9298167918430513791028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153045214430691536) (lf 7674485122781442850828) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 10671480967) (lf 3228009) (lf 10671480967) (lf 10671480967)) (node (lf 8929043885775664726162) (lf 9297942723055982067736) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 59928820162573) (lf 1130484879860072462) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282128667113555558440) (lf 129752305074196) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 118207768879239) (lf 11677491246) (lf 118207768879239) (lf 118207768879239)) (node (lf 35737953558581) (lf 100067638165556) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443449555) (lf 1130533259848810532) (lf 16443449555) (lf 16443449555)) (node (lf 16443662547) (lf 118760544075846) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 1153051258119880742) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 7084234350616960499728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 516151) (lf 8265042157312772997160) (lf 516151) (lf 516151)) (node (lf 2056403) (lf 6124994647185017716744) (lf 2056403) (lf 2056403))) (node (node (lf 6198790635083801870468) (lf 3473729) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11611185293) (lf 7896107262643771342864) (lf 11611185293) (lf 11611185293)) (node (lf 44535120453641) (lf 8265105220901695832128) (lf 44535120453641) (lf 44535120453641)) (node (lf 8929278100447367282850) (lf 17181016076) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114908697059465) (lf 3449251) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573461) (lf 8265006119719660945432) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027382927) (lf 1130512368053829652) (lf 14027382927) (lf 14027382927)) (node (lf 68726792233005) (lf 17181098006) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 48929945346069) (lf 13691543628) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953443865) (lf 123158187999296) (lf 35737953443865) (lf 35737953443865)) (node (lf 1098997070428668052) (lf 140754334040102) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1135041812513980596) (lf 134154915053656) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1543577607) (lf 3211543) (lf 8560226106682844512324) (lf 1543577607)) (node (lf 1384489) (lf 123154966773776) (lf 1384489) (lf 1384489)) (node (lf 175926223011896) (lf 8265006130714777223212) (lf 175926223011896) (lf 175926223011896)) (node (lf 794719) (lf 8707601867903835865096) (lf 794719) (lf 794719))) (node (node (lf 42334217674757) (lf 3457353) (lf 42334217674757) (lf 42334217674757)) (node (lf 11745419407) (lf 117657945423896) (lf 11745419407) (lf 11745419407)) (node (lf 114912455614661) (lf 747682759421771784) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676933) (lf 82472901722126) (lf 15906676933) (lf 15906676933))) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 109961766567966) (lf 1499191) (lf 1499191)) (node (lf 53331750395921) (lf 1130531059885998102) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298226494919463764140) (lf 127554355527716) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 119307280490633) (lf 878297595452440606) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845495992472) (lf 9297915704756752678942) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441649815) (lf 1130531062973005892) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 7231871364596804927524) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 9002983999846767853648) (lf 11208417415)) (node (lf 101716168335525) (lf 7527028265980833103888) (lf 101716168335525) (lf 101716168335525)) (node (lf 1613893) (lf 9298023799943902789678) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 7969885227341442498568) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 25840603766799) (lf 3318163) (lf 25840603766799) (lf 25840603766799)) (node (lf 1417361) (lf 7895963151853741735960) (lf 1417361) (lf 1417361)) (node (lf 128107668906121) (lf 1130484879725854732) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 7305649321597894688782) (lf 16040927463) (lf 16040927463))) (node (node (lf 17044108140563) (lf 774708756306296856) (lf 17044108140563) (lf 17044108140563)) (node (lf 135802102669491) (lf 98967589650476) (lf 135802102669491) (lf 135802102669491)) (node (lf 14027432137) (lf 14496784472) (lf 14027432137) (lf 14027432137)) (node (lf 1958097) (lf 114361557975096) (lf 1958097) (lf 1958097))) (node (node (lf 10551960982613777399822) (lf 900812295390167080) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548443) (lf 7084369466302363254814) (lf 1548443) (lf 1548443)) (node (lf 5973401625) (lf 1130522267685158992) (lf 5973401625) (lf 5973401625)) (node (lf 2056435) (lf 7305793448880598712356) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1335435) (lf 141304224555201) (lf 1153051257985663012) (lf 1335435)) (node (lf 29140078338053) (lf 963880277192015939) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980123837) (lf 6715425583125804515368) (lf 16980123837) (lf 16980123837)) (node (lf 778267) (lf 140754334679156) (lf 778267) (lf 778267))) (node (node (lf 92919001325703) (lf 3408183) (lf 92919001325703) (lf 92919001325703)) (node (lf 1417261) (lf 8264952072126085890064) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 8265006136212335362102) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925349) (lf 90169349013516) (lf 1925349) (lf 1925349))) (node (node (lf 1187857) (lf 3244397) (lf 1187857) (lf 1187857)) (node (lf 29140480991253) (lf 7527082313574408159256) (lf 29140480991253) (lf 29140480991253)) (node (lf 114912724033677) (lf 1130504671069667342) (lf 114912724033677) (lf 114912724033677)) (node (lf 1049465172316979368) (lf 7305649324896429572116) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 100615985488007) (lf 13087703092) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558569) (lf 117659824472116) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832836805) (lf 828753594659684379) (lf 14832836805) (lf 14832836805)) (node (lf 2007157) (lf 135253218738246) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9463472261) (lf 3211529) (lf 9002947957855609290808) (lf 9463472261)) (node (lf 30239724216359) (lf 8264825971336519286800) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575607) (lf 8265105207707556298792) (lf 12953575607) (lf 12953575607)) (node (lf 1810525) (lf 101164197019656) (lf 1810525) (lf 1810525))) (node (node (lf 7379454317793767399558) (lf 3178821) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130303739076749) (lf 8265060158517142978576) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852101) (lf 9298167929425630068808) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258181) (lf 7305649320498383061004) (lf 7047258181) (lf 7047258181))) (node (node (lf 14026940557) (lf 3391869) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 9298059816646293913624) (lf 101716973625493) (lf 101716973625493)) (node (lf 16040845511) (lf 1130533258775068692) (lf 16040845511) (lf 16040845511)) (node (lf 15906726093) (lf 7305649325995941199894) (lf 15906726093) (lf 15906726093))) (node (node (lf 48929945329673) (lf 14362632278) (lf 48929945329673) (lf 48929945329673)) (node (lf 94298575369917379513745432) (lf 123158724870216) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 65426915254343) (lf 1130522266074546232) (lf 65426915254343) (lf 65426915254343)) (node (lf 974935) (lf 134155988795496) (lf 974935) (lf 974935)))) (node (node (node (lf 2617368583) (lf 3490073) (lf 8707836088069808390212) (lf 2617368583)) (node (lf 31338833174537) (lf 6420178585559972954128) (lf 31338833174537) (lf 31338833174537)) (node (lf 141300197728441) (lf 7896125292435443646508) (lf 141300197728441) (lf 141300197728441)) (node (lf 778271) (lf 8560036922513145774088) (lf 778271) (lf 778271))) (node (node (lf 112709673787525) (lf 3244369) (lf 112709673787525) (lf 112709673787525)) (node (lf 131404458746023) (lf 6420178589958019465240) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311039013063) (lf 1130511267736879112) (lf 119311039013063) (lf 119311039013063)) (node (lf 15369543845) (lf 107761669537806) (lf 15369543845) (lf 15369543845))) (node (node (lf 10182836929063844724740) (lf 13087408144) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 30239992635415) (lf 138549069316126) (lf 30239992635415) (lf 30239992635415)) (node (lf 1513262256791027728) (lf 16845668388) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1648378493627318318) (lf 135250937036836) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 972861642219094152) (lf 900806791725080606) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516157) (lf 7895981169550786134046) (lf 516157) (lf 516157)) (node (lf 135804116066455) (lf 1130538759554515012) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986815065) (lf 8707610890496253411364) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1122313) (lf 3309863) (lf 9003056057440805912656) (lf 1122313)) (node (lf 15637749927) (lf 6420241635954756255760) (lf 15637749927) (lf 15637749927)) (node (lf 11953940559313576148996) (lf 7896125293534955274286) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123710025179345) (lf 8707800026287440527368) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 9961448974183116652550) (lf 3473761) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 864786797510852752) (lf 6641602569237720039448) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 8560262142083443769480) (lf 1130494775330652172) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 9076536752677232869390) (lf 16577847527) (lf 16577847527))) (node (node (lf 47830836387863) (lf 900827138058944536) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107859607) (lf 112161729380396) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101206729) (lf 16846258284) (lf 15101206729) (lf 15101206729)) (node (lf 17248919761) (lf 130854232637496) (lf 17248919761) (lf 17248919761))) (node (node (lf 999886538786652302) (lf 963862690173468712) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2056383) (lf 7896071241543333707806) (lf 2056383) (lf 2056383)) (node (lf 5973286937) (lf 1130538760359821392) (lf 5973286937) (lf 5973286937)) (node (lf 1711436585662906428) (lf 1153029267752779812) (lf 1711436585662906428) (lf 1711436585662906428)))))))
set_option maxRecDepth 524288 in
private def p32455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23028d0c0310bd1467e018847ea33b082c37a8244a33723448c88242a333210c8cbc8af11a644ca8cac4690de216fc24b42bb83b60a3405f42b185760ac42065193a1a2232a8c8c8f710fd209e41388bea31f0af429180e8a31b446448945e988ce1b2423f45e78bce18b42f4518b8c0e44028c4c0570312001404b517b86ce45ea8c3c6f10b8a125a8c2c919012e210647b8840a307074403580bc87231c1403784a6871f0e3c1fd8390a3031b3c38f510b8412442a8bdc20b22f545fe0d581a9001e042c05c487b90f621264978848a2fb175c253517b8dd2018c12251798416051c0da8359048a062443e8859925221621aac57322190d461aa83f306a145de0f38657087a205c84a81f4a2eb199c24c85e0a2e7191c330868ea19f01ec8675171832619a42f2516f8ae245b63318692989b10542088413189906b601f80b7002a03a20d4c1ad002e06a28b5c3ab22c545a68b4916b1eae09947bd516b84d209ac7a651699c9238fc1338e3aa2cf08440248232a2cb10bc32c90e2a2c70ef41dc8b1aa2c3141c2a3515f829a05ca8aec6470c1e1a3a8adc81b0d25456632280d521e21cdc1559157928a222e496888aa2ab15342a280cd0239454e36f823a8b3b167431e5151818a03928a7c111004d4536323868ea297110c1c4507f829a069a83bc0d51789246e457891aa0e7209c489503fa07e41fc83987e92079089e10480350546089a81fd03f20ee1f9c81d503f8fd61f9481f5149818a04728a3c6670c79451606280e88fab1fd441147d18fa21aa43ea42558e0e09528a1c6230c4e151234bc64722191a5634b86230d2922b64ab83ef117a22b28a0c36d12a2228649b88a08407111c101513f8f9e1f341c385e2a27b0e0c2f1513b8cca1a3a89cc35b0489232641e8827904e232424a51378b1a1e7289ac0190d6d44ce37a849588d21252898c46900ce125a897c2130e061ada896c877107944ae3318546a2530a04381806d04a1449e49d883ea24b21dc4895123a232236a890c8c9127220f288fc4cf096a33826a1cdc70646350a88ec6b70fee1e6431e50c78412431c1154943885a113a49ac9430fde20de41b8934a23710543fe447d88ce11f274ec035007a3a72249c4690925446649c88c8a22f18ac31d8526a22b0d6c61451138412089a2cbc5970c791e5e3fb8796a223119c35f84c108f9443e2838526a21b198c34747978f2e18f2885c3230d8200e41145109852e032c08e51078f66202a076c1930cd20812075c0eb001a03b2882c5570255429e22290a6a1c7438c33b51038c9a120c293417d83ce10d40be81f4a0f310b483c50f38f5e1ea435b48138f7e204a878c41b0e6e2002877c67921c7114c7b2c901120622e2100c1e9040121962e5880da1922192144c6511019030610880430dba0d041448238817f030400580be9daf01ac05f482b8a6e178a414c009105620a242ec67909c3206413fc94b11f1021649b885c8103015c02c805b00aa014c0408ee11e5a3d9416b821321f23e6404287071f3e1f847ba827b06fe0932042d0f91f32084c87182551eea0e1c3f08f9e81071b041134081824e015c02a80811e5e14dc76b4081824e016402a805301023b8c7b382d70e1243e486b90e31f4a0e1c7bb87e11f5902060418081010a016402a805321de1c2427090e304fe14dc87c90f11dcd09fe38490e309c20b5c13f90f19dca1fac76e50e38426440a270c47121c509fe109870905ae3b9c270827f21e243ca881c27b06fe094a878d0f104a544062c585e4a1ff175425350fd8b3616ac31e50fb8dfa094a87cc2130dfa09fc12850f7870e439a87ac64d0a5143ce23884e10df6129a840c30f071541e620a8452a08341e481d903d0fbe410283cd07920e61f8c84050798fd61f8483c50f183322bd2451c929114543be29b8edaa1db162c31e50eb8c9a18f2428c93b10a1248e49c8922a1d31b7c028848e918b23dc462486f927621ba873c7950fa5439618c83d6a1c7175c26f84a690eb17543e94835906a21d2870c027019f07b406750df85aa0b4420650db8c92141c2b28526907721ac33c883b1209218686d8860a1bb1c1c12941a5829a069286dc94d11f105b60b3816d004d436632685b2840719ac0f4811b0405435e109870904a9214e4948852a1ab001c00086c508fa433439c491f925e247a869c7f51019434649d88c0a19f1c2412950cd923e24bc46148e7929a239a444c9411111432e49f88fa91d7240c47550c9906e23a2863c8c511ee21ca862c8c112762452639c431087631ca861c7a508321ffa860d0c10fca1f9c7bc50c19ef61fa47d84fbf9f023edc3f58fbea17f1bfc3e750bd929624f285dc39308020b8a85cc215042e103285bc7f5084a1d5440750b584ba3d7a41cc839109a04aa859d0ab089d22664a08898a16311cc23a863ca15b0c3c85650af882a2f02856c29708421032855c93f116542a60b781e4a14f07a40c88200a14b21b443bc93910ed428e4ab844f117720ec45d4907904e241c34d50a192a6224e4968892911b2534446509f829a009a84ec1e90405426e2c585b4927f250449f50999162425e4a68860a12b2554434c90310d1252e4a6894aa1271a6c4898939120d115e4a5894d1161115622b83df08a919f60f38659085e07d2284c5090a4919ee33e86190cf5101e39384070c79) (ReplayFast.packedGroup 6 0x483e7f4920d9fe61f7c7f55191a3224672905c51522212536035894d230648047df85490ede3d824a6c291129a01ac90081d10172482c035827d02763b648ac8f511e963a7c0308145029a11a4105913301863c3c46580331051482e2ef92079eae1f847af501b8fc61fac80d52019eaa1fac7ab51ff829a45628fcc62d0c6a151a4a6c94d00d607448f1c2fb0171474e7ab84b51ea125364a68f52a3873d542598f50929b095c148827d220e177c4a684cb1ead46fe332909c90f703fc43d8242a20f441c80084b5201546ce2a4919b85b2461e3818250a2ff45fc80084ab1ff145fe25f84b31fed45ae3319160929b3be48058fdb2026017c4a6809aa2b3069c0d58445227f19ac84e494d8dd2017c43f88d1129a400425a8494a20f132c2599002a1831c242534fbf8df6129a4a6c5df0fc2404a4a0c1b7237d24e623791d2926f1c1c89f454d89ba1532497c27b23c524b6038917e8ddb1bb48cd492988364562203c7f9080d24468608fbe921f11bc903490d80e64802485c03f23fd240e03491f89203019c8d948f788d2461a47ac067238523c6225916a8107082404148ef8fea441a409c65b102507c60f381f083ef079c0fb422584120892115c2090455088e104822284530824114447988ce11e223dc46708f51206233848083f3079c0fc41f583ce07d20f9c1e703e5091e1058246892f11a424b42438416090a120c20b048122f6262912890d722f4435484f917a213a457c9031201217e481885e906722bc4194843915e210a418c8f71061234647b88d091af24b446b4885925a2212426c92d1099235649b88d4913724dc44d48a9928222a2417c941105d22ae4a688aa913b253444e48a79252229a186c92906191416497850491bf24bc46f48259272209234dc9110d352396487869a91c7243434d48d992161a6a310c8f50c4122ae4778620915323c4310458991ca1622453c8e30b11141646c850487df22ac1f7489791520fba417c8a707dd0c3644b830c801320bc004482d905a0022412c825001120c64188008906720cc00451b180c246c28b9c60322e54676033919c872311c41c851538422454a89bc7f7226d089e3638226a267019c8994e9d80723a72076c1e901d90a263fa8288a217099c885415583d605523cec7f70f390a7610a829c84a3084c128424f8426093a11dc211047508e61088238846b084411a4237842208da126c21304991c9e3fc872690171fd440548098fea2022403c7f5100d129e23884a6862f085c18b4233842208ca0ffc1e903fd08160f4820483fb07a40fe480f8fea203a247c46f091d0e1e03b83868bbf1c142ef42b3842a0aca8dac0732369435e03d90d6a1d311bc87450b78ca242da904c06100ce3bc2903c51f091d481601386ab04a1480e2c585e09daf09f409a8ed6a40309f409a80baa3ff0a348fec13b016d47ee0e7828d1dad433e14090ce8b5701b4109827d05ae09422cdc6270a95153602284710db6123c2d5859b0a9947e61468135016d23ce26288f2a3ef04d415d5129807623ca856c4e708e217541c845218c46189c2a342df8dae148216ec4432159094e140806d042644a438182dd05be094a8d2c06d05024692440c8af11011c961308724a3eb030c07e425384a60dce1b9840ca3e7047417f914901961e0416051f18a0e14a28f7c6ff0f9944968928716a3db01142779182a1bb1b9c839485d8cae21721c3c213070e43728c6d18d0e2d47ae31a85eaa3d3084c1c08707049d479e33591e58a0e15128f1c21304a609441b990dea34b084c8d251d784f6433a2d6c46923ad16762d6859ca37b082c164824288ff119c23f519f88ce1afc8cf424584160912392c20b0dd246f2159c72505654786211840ca3bf09ec1bf83daa337082c8d882c92335232637388c884ab01dc109838704a947763738494a19f084c86751db805a06fc04b51d98226009a8ebc5c1092d23ce23386bf08fd23a62e3862111d224dc47950cf86fe433a8d2c7072349246e421891b0e2d472e0a381b7031124ee0ea91ca89cb01e427245998b3218f22a0c5410c79177e23880790bbe129a484c75f0d36249449d8908a2f3018c8bc51d58c9a16d28e9c04f091e16b42a651d18ee215222a6c5070c7915262a4862f0a99473e0f781a6908b24e44224927925e249a8e6c1d72397010405e51c9910222bc49551c78c0e1f32452c94d114a0fba296c64d0a590ac6105835705620f0412382c305fd47163ca87cc90b722bc42d46998d3212528e1c359233947060eb80410171465e0339197233943ee10990ce8c4b072c05e45bb842643ea2dbc5b70c4a16ea8cac0672329465e8cb8880a34f18d431785e09183230449d8067234d46a627891a8a37f00ec0a3847f031222fc42ac93910a946f61ac82448a4311bc0258520a3770b0c3af5195a32a464404d51b980b646668cc809686fb141c2a5409b8416026a1bbc7210e750ac61bb837d056146de2de87d0a2fb051c0c444e58df611c4272917ca36b0b5c87c51b388d20d9c8c3919d2323464446845218a46123a28dc5210a3618f287fc4710df2139487f51b18dda1252159c2d30566032c14e51af9276242434d51ad8426094a8d5c6fb09b646a6368871ea34f232c89951398416016404dc6f32271026604c8001013546961c08252a347119c8cf5127a24e)) (q (ReplayFast.packedGroup 6 0x3f748cb8357035606a400e866b22c20bcc0744a8b851a028c05a80b3015a095c2548ef91fce3f543739133232e44641ab8913035600748c78a8b1fd93be62778a6b09de028c05a80b3015a095c25491a90fd64004899919722320d5c48981ab003a463c8068a8b8d761c5a0a9c9dd013e028c05a80b3015a139c26e9159003a05340a985b30c9a039a535c7eb1fb5287e374824510ee3d124eec28d013e028c05a825709523d4c4ee8a8b1df23bf49058a1f1fb23fec7eb4a1f841629ac50f84671fed482e75f8eb91d7a474e37391b3a2663f8688c8f459226487a50fc0c300be46a45358ff7006e287a77ec4a904ae02d454584ef0fd63bd277ccfe71faa29ac75d4ef5a0023f6c5358ec09517400c7ee8ec314d7017c06181232266465c4668357109206a40f780fc93bb0a3404f80a3016a02cc7a984e709ba277250fc847117e21dc4128245028a0d5c0d549df8a0e440a4eec9dd23fe3c3c7a681c11ea927769159159029a054c7a785b30c9a48bc51d497d8e2e487c35e87eb1dea3bf42d28ef8813f027c036897d218246ca4bec27d013d25360b48154908f00dc90541798f2a47ba04fca8b013d03fe8628478813f3b647a5809f01fe05e405f811f02763d445358f532266233446f8e9f0a92157428b876d1eb105e607f8a6b129a0a3412b8f2b1ea23d2c8838f4c81ff29ac04f894d1ea601bc90e8f45017e02f408f8029008a00fc0208eff1e56017407f8847180e277c0bc89dd01863a7a423c05d1eae3d2c0bb817f1d3e3d3c1058a1f018648c207fc05d12fa3d2c74f8f5b246e030c164884701fd3d1614683911fc120b641680fe94d7027c7a28a6b0c2e191c8e95217808a4846368848ea3a71e1c8b751c38c5e1a4a8d4c6e90dea400a7a2cf5323a601bc7df921d094e1a745358f53242e027c022848f0a0e48842a54ab78df21c7a535cf53238601bc7df9210813f2adc7a28a6b013e25348e8803f235204ec900c06d04fa02ea8d4c1db235131ee22081fc8bd300ec2f44ab79db23d14535809f129a04ec2a48eff156e480407b92350eca31ea90cc7eb1df1481e22281fca40348d4603510786b2465a7a2c06f07223efc7a281db1fc3481c7a640c98192039a7a2c06f1f7e441a535cf5314d648a491c8f52956b1be48e24a6b956a29ac8e84ab5a43229ae7a9806f1f7e29ac908409f9d3e3d4c4a6809f1fc2076c91d922b1e8a3d3c90085151ea6075c91585490a4247e437b910f156a02bc8c085b8a4033a7c7a9809f1fc248ac4a681db24763d147a78515240148c6918920aa4033d4c91585490a42443c55a80af013a3d347ab8c35233609847a54f4580de0e447df90c1071e3d147a68f5724023d2a4eec0fd13ba20b291dd22924733d442558f4ea45301bc7df9216905b21244164fe19db22a2c7f04827806e482c3738826a2ff09f4036919a9ff71b9c0308037104e482a7f0d22903aa3d4c915917f013e3fec4a68549156e3d34057809d23363f847a55229813e45fc914523391be230a8bfc09f129a01bc1c890c122fd48061ac8261185202bc5524f459e863cec3f08f44a2ff45fc0ea9200a2ff3cac7aa805d1eae3c3c7a78e9f1e9622f40a3803308ce030c10592309ff745fc0378fbf1ff63fe4260900a813f027c76c486b90d6188204fc09f15172a2c8e8409f94d6027a1fec1ff0c5a0ff2535c1db0b4a3d5c7a687e71eb9027e535923303aa3d4c915809f129a2adc057809d0a9248e48cd8f4aa4733d442349133119648de02f820b1e1e3a7c79581470066030c41452339ea648ac535809f246601b491b80af236548de4a68ab7956e48d67a88f550b823caa919ca6b013e25348d4cf4b1e9a3f868d48fe1232e3d42909c6d723e148367ab87eb1e9946a61ac8f2aa1c33fa480582611fb529ae04f8045129a3d4c037839121824874253869d091e141c2a5866b220e076c91590e114d5406e80d920ca20f0e449094a6b871e29ac55b8aa503061f1c7a250e1815e441a545c06f1f7d027e870806f013e2a2c2a486f7235143865458fbf008a1b44247864d0a921da48f843fd83fa07fc1fd83fd0c5e05548704a8b9ea62a2c03791d295173d4c54591d2a437142c0674a8b951625347a983912182441c0ed9210a177110c85d5107871e3d347a592331fc230ac3df8f5e9fc309847ab4a8b9ea62a2c24891d29dff19ac0ff4a8b9ea60a347f0839115163bfc77d87e11de53f868839003243616943f3900495173d4c9158045129a129c1c8921d0d5a1a7424785070a9618b413e828d015e01142379235004e033c14d8a8a94d70e3c5358a630f8e3fcc9198fe0a46b0a3413e80af02ce05541fd840105c62a2e1c78f4d1e9648cc54582c91eb548ce1ac835b1e8948b6868847aa41f145423e46998d3211f24a6c94d00d6483c7df922ca463209445f522f8a2a3a7a907d20f129b01ac4a6800f22b1483e907922d929a011402081d1245148ae76c81231d3d48a629091f90b65483e4a6800f00d645642ef81cf03a24806900920ea44f431490f4ffb899612fc7fd5225a43e1afc01d89152447434423f52218cc6185a59ec5f10bfa2cf290fc6bf0e2d487638084a6a4373fac25a8fe6a433474c7a952179eae13047a75215a246157a4a6c94d00d6485405e81cf1e9948561468f4ca4273d5c7aa87df1ebd48467ab84cb1ea9) (ReplayFast.packedGroup 6 0x3f660d9809682a71b940a94fd78da213ac487c04b121d150629e85409ebb0cfc11c4f4f8d9a11f279ec6ef0056048479e4f458d9a483a7a1c30f0719057e0af885310f930a61ac8c289e8301ec4974f3f8dde01640928f3d8592025489682429e77025c911883e9e733cac497869d047208dc19782af21be10341bc824c9e570ad419c82329e471c241284f21855e103278fc055236244840494f1d80da02f2787c47d218a1c5a77ec03b064608a277cc06306b2091277bc6dd04713bd60b7909a9de3063c0aa4ec380d6073c05e4ec18da608da50fc6c90076287a75fc58b228d3af632691f0815b02b438b4e9b8b1e055216ed1ad04a208e416e82369b271b7c11c4d5d8dbe08da545c2b7046d29ae03581cf016d28f6021823289d301bc27480ba943f230423f497d8cd60802480c04509e202ea466c03d08fd212637482630485211641f883d10de21dc11491130486091420b831f052a10cc417889f06d920a602c826323b5209688785070c461512170c2e1230d2016013819b0239168e91388468b33168c2cc45ad80ca16b2392c70721ed000e0018ed88de31e5440287b68d3300dc28a814484a719dc45488fa828b157446e88db21a2446434c40b38e0e094204fc62d0c6a152a001c003013e02cc12981450f0e3d820a2c061095246947af86f1092a232c8688f57028a1f647aa8f5d09de3d3c35f85a908fe00ec787425381661244001809f1e9a094c27b8f550fd21f8c41442539e9a3d5c3f087e71ebe06a47ae41798c6618ec2a3414da32646c2059c003013e05340bc872508ee1c340598d931b2a13e441281db0502469480387d9200a40242a4825308bf0cf422f83dc904b3f9c3f087e7200e40140d4c707238905360a681a91ea11c96392900309ee4002392c4e709d2402a059c0b3013d05160a28f568563211c28a80fc8353027c2748f56829b000c3868145a41a1f7c8d28f5e8167139c7aa40039db2027c00184e923a1026e8e482468007026c04f80b3000605140a68f4b1eaa3d5c04f84ef09523d4c89988d31102232c37a806108d2209408f81231e9e3cac158872503523d32412c09f09de12a47a99133119643447a78847104a04ec74f4825813e12a47a991331196434403088d3110213bc7a788470dea11a44128f4d108a06a62d48d5d1abe3a7c7ae87d91ebe3d8423181a8908b3d4c158d0d1246e3c3c01d91110a22144c15848278a264442412c261232e0ea4516414d9e960184254913311a622047aa81db12fa3d5a0a2c09f028a139c7a8414581663d5207ed2330ab9000e059809b013e12a47a9806b029a2114915882500c224040018fdd104e3ae2001c09f08ee01847a9846900d6211491584a904161bd489988cb119a234c8688849110229ac0a286bf01fa000c23f490192023f6c2778fd692030184248846900d62114254820b0dea44cc46588cd11a621244408a6b120213bc75e814523e9240677a8a3d21c120964128fd909ce3f6a412c179029a01ac105805f104a139c5459002904b017c105900b104a3b020bcc17909ce24020bcd00109ba3fe20a6c4a903a2073c8058fdb21c23fa43f386e900be1f84808901302f2403c37682c92002090c26e88771e8a3fe2059ca1f029a027c2f6847709f23d5c3f287df1ebe02cc7ae4a1f89223d5c3ef87e51053287c2a4414d9e9e027c26e90030fbe1f940a6900685633d6415e81ac83530f6c15883dc828b434402f820b03de069c0d4907f028a0d5c12380f910523afc75e803b1d353afe42380331e392a2e4128ebe947b01ac0e7890b1d82030c07e81ef034e41fc0a28a3d1e4129ae03588451d86030c07e81ef034e41fc0a28f23147b00cc4194a1f9ebe05e47ae437586ea06aa4eec0630e49209623380c3108e00dc41288be908b00fc8fe4825908a209407e8145239d0616078818492fb3d343928f2a81370a4404d490189de3fda0a6d00502f21522059c7052389028e2fe85f11479026e04f825709520a3404d80a31fba3fac883900309ce402c80d87e90e0a471480c40a381360a3412b809f095202cc7788ef306b2465c0518ef68167026c146809f01663f540a686e71fb2139c535414d851a3f540a68fd70d7e017412b84a90fd63f6c2738fd902a7463424a414d89de29aa059c28d04ae12a4059814d02a63f9c48091971fe60d5c3e8415389ce3fa480d87e50e0a47147f8414d8dd2017412b84a90e4a0d6443f887711a2244c89987eb029a139c90f8ff6829b287c7fc40b380ba0a3412b84a909ba13bc0598fe71fd2240437691971fe63fbc1ab86ff0fca439c7f840b380ba1c9443f88d122661fac800409b851a027c12b84a901363bc477d8ef30dd2028c77b920920e625f2056c913223244ca051c4e72431026e1468257013e12a404d8f431e723cec37480ad1e7e44cc88c89130146487c79e40a389de028a056cf43051a3cec27380a38fd63d0204dc28d013e028c05a80b3015a095c25489dd02a62a2c27c8ef904ae026c7ec8fd700c21b9c7f084948137095c8d4809b1fce46cc7f2409b80be095c04d81ab06ae091443f8efd11a244cc3f385a92009026e02f8257029a3bf4122809b06ae3c7c89991191226487c3e88ffc9e3f1f448034efd90f221fc86888d122663fdc8948f1e9517054c4ee809f014602d405980ad04ae12a45458ef9a006))) (q (q (ReplayFast.packedGroup 6 0x44b29a1c65b08621efc94d8d0aa683141c2b2854aa67f104c226533d888e046c102533b8cae19da909d2130a4d4ce647c86769a170eec22a4d099a16342431e53378346481a99ac6490aca1a32432c86503e94cce4a58819102a187c1b088a49cbb07dc72e812ca66319740bf81f4a65f19944108692a65b19ac995c10b21394ca633b932784fe205a992c191088a0e22991c5070aca14a2990c5710d190f9e1f3854aa63f1d54144531d907607da98dc56723e10f9e8a480750a890dc63208678857f010c14293048477012415f823a86df0dc41f3836ea63319342838ebea62f17543e85315865208a2989c06702a54c46141834ea61f120c2805223807a488a892d12504854c2e2b191609b5735f40238daa9aef35ac6bb84ad1add1bb603386eca26b006c89a4efd8d9a3bf2872c1b121c94c2635f847c8daf135c36b451d89ae147487453078f5a1e726e0c049260d3686028930499cf01342db4cdb80e64c2a66bcda119ce335c1308cda9b5707b49844da19b5637041318da09b5709ac12f8daaa61b06640f0530b83da07a416b811ca6130af407253078db20afc11b5305857249ca7f7c6dd1fdd4c0e3b8854e892b12c424a413d827a4c0601f80baa5ff18ec31581ed01d6039497ec04b0a494bee0778546a5f3096c04a52f78dde130412e85a2a5eb3fbc11c92f3867e16d243dc2c90dde21ea978c65f03ed4bbe35d82630e2d4bb63c08d8aa5d702fc2738544a5d342642284f2380f63c8a973c4cf0d8209a47f252e5911622da971c65f247e42540be50198376170480c52e188e2151296fc6e524494b760f581ed08de011401351938cbe464a8e8c04d23a14b6e02d84968daf1b5c28e848ea5b3097c0e18096a5af1a9c3ab435b86b6307a96ac6dd0b714b4e02280410b6503f607e847ca5a31464264847ca5671964959517d8b7a0d5c02b81b322f94b3e2ea838ca59b10bc22848ef8c9e108c47742dd8e1201ec16e4749868208d239fc73f0e921ada965c8a111694b260ce81a1004d4b1e2bb874d0ca2162c3028483093e16c428490f2a58b162c30285b2a3a30d248e847b18e8e1cf435b47ab8f561ec435b52c38cae492413f8676a1270224097472f8e6a1cbc84952c1888a19a40d18200a57f11140c881fca57b19a40c981fea57719a40c98200a57311140cf81fca56f1d3429552b58cf604ac427c84f1209127e38c849f09f118be31a862f0bc94ace0fb82ad90c219da154c2ad07c60aa2958c94b212e10f493d81f70eb203bc2a751eb8cce47ac2a752af8b16199c24c860522ea178c956c7b902ea45da955c56706f9419626184c11d15416e82d8e73099e4192954c2fb07b9424e8498716a54f22cc22752a58826498a7efce57202e098c7ef52a38ad2443a8e8c6dd047543c632091d121e14a863a68524a53f1ee41c5462191761882923c64b248d4a76227929b88ae205a927c821249d4a66308924ea4e3192c9385297911a0b2a94ac707049d4a4e32190c2a5230a54494528f8b260552946c4a322c14a2e20f881f20354a263088690a50f107c8695285883a0f3c232528380e60932940c295047e0b3293fc5df21820e2a93ec57322e549ee21e92798cbe206293bc31b1149226e44d832aa4eb143c06752738db208da938c81f21a522b63e08303115a205a937c41d08c949b64528887054d49ae36c8234912b21a444a5269847e0b2a933c64722dd43de32390f6a4cb08d436e86d9101d498e14a82aaa4c3193c40548038e6e1914401525f8c8a43c292ec5070a49496e1f3832aa4b319843495247903645ba3a5c50f248d0926124914a8e831d2c3a086b6a4af10c4918c65b246149563df92538862205a928c3ab1285493e2b88694a49b23ac2e5524b9296492632b9120a46b04d406740dd884a48d206cc0dd01b2009a923c103019d49163178528a48742cc3ff52418f7205d41c7523f8cbe448291ec44f247742ac40043558c8e0d5291ac64b246948e6381824ea46f198c2b8868ea46b206c8ed52318f7e205a917c93d218548a6116834ca44f162c2f1521989421ada907c23f06d5483618187c1047e0dac4508951224132963e08ca4a41715cc8b652098c1644328fec16f069d47d6323861106a947863238692a3b71d3c86951d1928e22bc33951cfa2e62ef28e4c665214d46b68ab82a6a35310ec21e8be8a20b111c88251a58be219ea8c9c43d102e42540fb518f929e463649f90c2a30f42f43ff51478fde20dc4a8512d8f8e205a894c18106d9448621b87c1102d441e18188a4a1ef198487b5105821246fa87bc6030d211bf637e824e91d723ac4aa50e78dba08d2870c04d0465427e0ba87b9071941fe3698234a0e708d4119869d0016094280dc43f079211927a3c0d501ee07dc8828e5d909a219a71cc44306e60b8a71bcf471c72019c0328e369c733d1c72e80631c713d1e02b805900b63d1a80cc05909761bd404b9121092d4046369900f808608da49cc6d11271402e038909ea00f0c3c8f04081812e020404c48f3805a476c89388f285c301cc1705005914a221c15550038a0e123a800c049046d233636688cc9ffb19a484e4ffb801608e216ec6df00a20b727fcc04d0dba0d2411c4ff7853a10327f8c031012d3fbe141834104713f9601586e5024e3f8648d80948a6714cc31e4849859221227edc4d7121d) (ReplayFast.packedGroup 6 0x4d162098b828fdb0fec188914f21391c4e9a2836b05ce1d3c1e283d1072a108c21881b102de115445888b5212e252c44e8837175a2dc45c9912d0f8208fc9db9373241e20541b780f50602083c0a4830b0eb61d740c3885727a60d4c3cf87ed0e2627248d753d388460d049d3c64f101d136e3ac84daa68b05bc1b5937905ce0bcc9a25351913a252c45287c123b3476440a5345a68a0dac5d68b93273a1154458889d084610c45b8935106960c049d3535184324e7422a88b7110a2dc411f826d276e049415b8ecb9da21e2c7655345a73a10c422a93451162425c7c2878b1eee048c97893ad17f22fbc11f8bd4a68b0dac9ce80d10e9e4d445d6934517254e9e3e0920ea68b115410c88b1129644b49d381930cd24edc077820507f64d129dbc8b108624f4c5b853a7916e22144588431187e1f0411f93b7274d4f8633390c0a6a310849a8834a86d70dac5e6530d878a4c320c5c18b229d4f7e31d85e2a7bb4b9495253d9893213ea0f8c0f703e14f5e1e29379861e4d1238dc64f08461c6a37ed3790dfa3b6a99fd33f17054f2e3a68288a773108c9bec74d0ca21c6e3d9880e89b703bc955436b8e361fec411836b072a105421884511162252c1e28bad246248fc9e58bc886d710541ca843108a222c44a588b3127e0f149c4816f113a0f4426d8b7127ae2eb49be8b93047e1f04210836b06020d4c87493b90c0e16da9ebc415086211445b888b11296425c5c993d926e603bc9eb92ab0eb220549edc7c117594f665d68415086211449e988b089b70f4420a839508621144458894b116624fc1e2938902de2dc49b384daa7af194c335912117f1136e2b6894b086210549c18bad1726200439487c1102a4e9c30985b70eb203bc3c684db0a914f560918faea7a71f049d353cd983603dc5ea53bd83a608027a2c4990a91058e9de8c5282bb2514401400582c600140ae471b8e3610542188f45061e4f3422953d1a6824f3e84a81f4a79b110c458909712964e6c5ae865f213f4d0484f81f49e8b3d1438d53c58cd61d949e24f458862105422988b112962eb48968bc91e8a197c9e5d3c116b93d16218841508a622c44a58f44a79305bc18893b0a78f0ee422a53c582364aaa9e1c21726a94f060c99216a48b188c92253898f3e1ffc30c8f45a2422eb238dd3891e8a2e4c218841508a622c484b937316ba105421884531162252c1878445264a064411e838d0f72205c329820501de1c6a7a2cb93271210b420a8453116222cc84b894b127e3d149ddd3b327753d161878445264a06441c687b90e0e205c3298619040a1ffc08b879f1e8a09420f8c1e7212e22340f888a4a77f199c95553bda47e2f829b9c65f26e54cce99982cca7132eb43fd882327114eee9788b5ca77341e4458894b225a2f229dbc12104d94ed603480baa7672d7407b8b928e371c6c5c148399072219a9d8c18b1d35453e08b914ea74f2274446823f073e4e9a9d7c08d0e2a09ca8ecc3ed058e0daa08cc43903ed045608c91d8821f045408753ad9dba4a0c7b153ab847e3d8a9d4c16f06954e761dc939ca74f483c1f682caa74b0e8c5d653a38f3e1ffa94bc07704a11c6e2169079052a4a5c45846e18e3608c437053a1a19a1cea9cfc3bb07462cb29cec3a318594e6e0c89216a73319349b45397a132114a9cac4830a594e4e1a88d5d0b6d4e461dd8ea2a71f42640fb538d87720eec57c538b885a10bc5f7538987463e12087c10f004d4e1e189879ca70b0d341a7804d046d217e42f88b8a70719145e247278a1a1c9a9aac311004d0d7e326848326aa16c20f8c2cb06be07c29c0c64d0a4918ee31a85448c5718ac31d92ff0a514dfe7d28f5304ba3d9a760c0491d814dde2169376a6fb11544598bc5127e497c5c1537b847e3b6a9bcced91dce09a412e8e2926da3b6a9bbc42b18e14dd6189840ca6e703dc0fb46e1890a1ed43705371a6a20d4a438c91f10e14dbe20690b905321ada970c47325c13c86210832f1e411e663cc86b6a6db01b4126536b82ea0db29b4c4830a494d9e24186130b6d4d961dd8f84a69f1cdc9a7412b81aa04aa859c42b21654d8e1c18200a6c308a48528244a6bf158c88143e9882a497c494894907d24d7645d8452a6b711142064a8b80922a2a9acc1830cba07d29abc8bb1a154d5631a8524a6a70edc22a535188020b029a7c0d505554d1e3b087630d6d3f96333854a9e8f10e47a34f39899e3f9234cc4ab0d3109de13b8f38a62b01440725313896a4c4a43dc05f10f54bbe37492eea5b3016496c48f3898a23ca7a0c7091e81054e25a81528b4713042d14f3d80be3cf2909c50724254ade3659314892b016c24a52298ca24ada040c02b01013d16210922890531344414484980b221221bac0351e8905460a88374967b17e459e48a788da229a2c4c46d0b110c36107830c8a0b11ac28253418cbe4d1a896c43722594cf63319340a66b198c99a53238c924c8a7a7c03d1e9d1d2636e8748a343131c8d048038836200a392c5d90e493cae1418f2a91ef019447b5271888246fa90bc66b267908ee36c823a9abb01446ae5011883e49c2145c28b202113c62789216a18301ec860515380a2454a9a5c43d212e252c9a5534d88824aea9a5c65f268e07d43dc81750bc94a263329288a69322ec83c5347887a205a9a2c42302de1ecc1a7512d8cb6)) (q (ReplayFast.packedGroup 6 0xc4c18787b1175a509c3e083a71d9d509e31386230e0a1512999c64f0e9a203a975c95510d24cc289fc7f52631225644a913e925308f41c54911887622349994895a84e2b6420e8b930e6a2e0c14a8bcd02c6047c44a844108ca0be43c587870eea2dc449483bd01122f144888e3f0cd6141c97553b38346502244ad42715b22e4c39a8b83052a2d749d992e3175a10fc44a542797261cd45c182950876509c220934d17920be45b892310cd6254c853909d11262eb40779268a84f2e4c21d841d179a1cd45c1841b052a058c5ae81e726e6218c417830123f9509606887291d7b159c75e53ff8862114a9f6c3bd011207228ecc433129622748ec88a4a7d305a41a753cd852a0a929c4d1f10a4a012c8a8534f8cd208120b1c7b302c644fe5db818715b244fc5db526fa156114a8abd1490016454289fc82326c93fde20e8cd7903a11920b1c7b302c5200e2898f4e8dfb110484e454d8a0e4e020b1cb9302c62f3466b8ff7227e0be43cf8bcd0e6a2e0c5c9829510062f142b3850702c6045c33586fd15b207a408f8b7101120ef43ba87811ad238fc2a294030a9a14b289fc44124dd3fde3cf873517060a544018bc50876106c33592ab0eb20b3c4478893127e254c3ff86191031335e2208cd69007106c4019157269d3c1679185489d2b19ac9554e5f8e0a1f3a716c66b214d335e077913e8dfb0be437e416397264ecc0b1843f19ae0a5444ac43b16ba4f449b9823d1129335e39a8b8282c72e4c39a843b175a4ecc0b18cd716ba106c14a81f126e624f443489552711335e9ff8c0e82c70c24434895502c51bf666b841d0dfa110489f8b931c5a06447824e2d81de4a0c72f46fd99ae107437e830f087e0d2c7168f05039611943c38e949e0b0c3ca048d1b071938b637e843f19ae10749d98b7108ca3b6476e878704ce3b9a37eccd7083a38b437e80ef25062e4c72fcbad16e208fc72f4f018c7203342868ff6912b22541654e5f88ca4eb47a5878727d1396e36a86cf0f19394672d8e5104ce397a37eccd727662e4c5d686fd16e13a568b48b709c63159c2a587630d6e1cfc36d85249c5b335c20e83fb27511bf611f86fc99af1cd420e86dd046e0d24007800b0086509466b846503ba1e1c0c8824d227e03bc5b88cdba7da3dec9d682631c7d335e716811f0dba1cd411b800d001604741a4800f0086509419a841d2766335c12886a7053a336a68fc6370c5216ca66bc73528120e2c0cc87950f9a2ad4353829d279a335c7188d1f081938c666b8e311a3a1032718c26104be38c2716c11f0dba1cd411b800d001604740218049049a50045c993b3175a08fc7808e950f1238b2781d09726e538b611f8f0504d638b274ace951e06049c7165425887e11040f281dd0c0e06ba9d3d3ed1c7e3d8c1318f7a8e6b1cd43a793a690cb197443254238ca247c2a0cc05904894e9e39a84210f664e9a397c72f283230caa10c25d1ec5507e07b93fea83b252c91f538da71a30cc1de8b36a83711042325419874e0ef459653d18cbe10f4187838b28121ee40ba93d0a82f207447754158f72462aa09d14f1dfd50463df9192a81f126c2a4540d98e22fbc9718b148e4f1d0439386b6a6f703dc9bd53cf887a197c9e7927aa8171efc6555409861e0e220e3c08b0bfe071aa03c20100e24272a02c94b2259500e01f80b6a79b1ee49e6919317a9500661693cd17aa4ffe3e09192a7fb12649fdc6670a894fe64118fbaa7bf00fc05c4ecb9d96398a717c66727bd38ae7158e2f04ce38c268dc70700e6094266dccdb1a3610329f9c06927e602da9fbc6f90f9d4fd603480bb27e7003408e53f18cba10f48968183279d4fbe9f7826504be3d2a9f7ce3d04b238ea9f6d3ed04c2097c72453ed9ed609ac71e53eb887648c29f4c2671ed50cce199840ca7cf0c44206473585ea1cd29f2c30f03fb06440fe93249a33409c73182651fc5062e3358201031642720fec38d0e0e094403981fc8e6b1cd45db4cdb99b634629f1c00f03554f4e1d38f628e6b112c39a53bb86020d4a9dbc1a307194e6e0ba8200a6f3022c2ff81c89da348e476853518cbe05f29a1c6450a2e200299fc07723d54a7e8fc85e29da3435c94185489d97396412e8e8a938b10ac1d084508e6b0b9c21881870e6a27145a48c871a164d0c4588cc5212e4b049b98c0e938b271439a83950862061c20a844d1162425c4a58ecb27763b36960934317913b2e58a937324622bb4680d2c116891cd64e281870e69271641181871f0a0bcc9c6473585e60f6a397c72f076e0e84616472f965a0e7c57c4713882a1ffa1b5c7d51b190c2e30f881686132f849b98c46830f1c4c9a2843103620dac1ca83d1078a4cfc458894b27a62dc45d687c1268227245e28b8316ba061c1018b92830f0354458894b116610c43e088170c3e4d0440a9231111222749a8823f276e1d6c3ae820f06120c2c1b780f5030e215c8d7873525490dae08f871306d61cbc9dc80eb268a108c3fa843108a622c44a58bc5170603544e2830f08864e6c5ae8cfb2682437c94f49c586d61c4c9dc8bc51706035408f80eb274a3a8a397c713268a0dac08f93d301d62e4c9bc93e304ae2e0c2188453116622245e280d5254a27244e28bad1162252c9d287c11da234047659351102a1e1c2aa830b0eba1cbc76653e3823e0bfa9e9d3b906d5) (q (ReplayFast.packedGroup 6 0xeac64f452387320e7c646433d801e005c05b4187803e00440734163a8423dea04dc1631692110c1878357030e108c3fa8735067a148c44a82c319f610343c087870eea437c1698eaf1d5a3ac47508e930dd21c8402f809b0ebd148e39a8523030d4d7e7d18e47024a3b9284ac25d1d590cf639a818708464f2c19e811f01d63ada5a4c16304062d22781c7c128152d265a48b5d087a197c5d68ad927b642525a4d35f030e108c3fa81630e6a0f3c17493d5169219444078f0308060c440b7931906a24c14021800b035e07725a4c3cf0e6a058c1748b4927154f563d98186a6eb104c1535311a6220d4a074d37527c603a2781c4231e06203a9cfc34f009a0d329bac015001603a2825c7d120954bc6010801301c94b7e32f843d03e9480601f9200a1b310f49784b4996e20e9c5d6418782c6080c0c3433b891a05c486c43318c9a14ac31a85b8830f0cec9ba8cb9030e2d24607842f0e6a319c209939f072a11344589097266233144a592df07860cc40b1811f1046197c97887651c9e4d040fa80ef017e1ee40ba849923d54e7e0b192df08860c3c19d93751972061c5a48c0f213e50b296fc33b26ea32e40c38b49181e10bc39a8c67082632b41d093508e5f41dc021834a86774dd4397939f10462d746c5836b0e6a0f0c1e2816308860c3c08f865f087a4b7ca008ad9212e252c97881f5268205d43dc839321be0cec78d81b3036e393c7dd80bf061213cc9ea8eb6a5bf10f408f8c5725be10549ff8e4f116202fc18490970ada3adc9ea92f0a73f4dd40b1872f08860c3c39a8b5d273e427ca00c41b11624ffc5db539f98ae10542178453213e22c2397c72f26ea4d7c0b182eb07b54e2e08f80eb067a3a8a397c72f05d6058a9bed39f176d4d46228909926a11cbe9be93750e5e208c7c2537da6be4dd61778162a6bf061c5db53178eca4aaa731c2611cc54bf630d85ca8ffb10ac22642a185421ff2367c6d30d9e0d4294fc49924eb199c94f52338c0a162c124c48321b1067e0cf8248a3d3428c40c510f853649d284ad351212a205a876c50d1d7d41de1a59427046d3b3e2c586050c9a120c2d84363886e197c9a0836303e907c63fb937482c71cd408f816303e20f041e182fe9c7b19348764b2d8a0e4d7a1e8ce491c7a097471d43619d423ab471182631d9d07c60b18735063207c41b0825704f60a3c146828307a22cb43c587811d9e508c19e4ecf9d423ab47118e9f1d523abc01786c10452133c437891525dd2cb6211873527960cf475b43d1823e1cd41e881f0912b0cf4425c6510e9a4c6a1e8c42307a1148e211811f07a34df407543618a46058c23188ef03e10cf683b8b8283e3058c0f88339083a0cec19e836104ae208c7b08f1b1fa200e436592b704f60a3c146886d10e621bc7b88fc31c9e21dc420891500b21ba4122882910961c5a1b0c16303e210741b041f18e6a058c18c81f1112a0f44596825710463adc13d828f051a0a0c7b88fc31c9e3d8437486c1024e00ac1148faf10de1e0c48a8fc90e2e0a8c0458b06965b058c1b0889582c60f3c1e6910f03e22254220873502c60f3c1e68ecf0c460804596811f08c6393c05f8a6b0952010c0228f611f2615b47d785150ab648cc1ba4ecf9d9e443e56c808916e13b3e2208b2d023e118c72780bf12fa29ac0228f930ada443c7d790770a2a3182596c4631d6d22560b183cf281a22545d692e316b907c60f88735023e193407541f182c60c640f8852304ae208c13d828f051a0a0c7b88fc31c9e3d8402c86e90d8200bc114886d10de21dc48a82450e2e1344425c4bd0f823eec7d093171fa5148e0b18361a86a0f6a198cecf16910c26a01803f002a03920f8c11f01a207c4a1a8163079a11041b084631c9e2cb439a80d103e250d40b183cd023e11041b084631c9e07a46c690b9172603ac97e8331065e3c6c7b083090eda1df429187831f9a3f0c7c991e91f5d0c266c6811f0e6a03ac18486690fa2212c7e952fd9b1a1cd408f840d018e0394005824d286e3dc296fcb070112304a596cb2d011230b28f4c4c304d24b7a425c7c317910d864be806b28050c260f490b10ace141c97e87ec83e31cd40b1839510960f441b0938b08aa0c24458841328560a545d681f116b90d8663a8c571972327c600843b052a106c1b043d182c61cd408f83d09097058c1e783cd281a500444a884b17f21f0411f84631fa647a47b853dda7ba50baa1cd2ab01d550de11f8b70a86b058c39a811f079e0f461e882fea2531f0c894543391d6171aa18c5930c794ede1878445276d50be2098452a85b22c468552198a9615242869218a003509c800834a86c3079c07b93732326218c433882f11260d84165542ba716104c22988b11296425c6438bef162a0fa499892f124f63204642942981de1d649df509f8cbe10f484b894b213d509e1a586dd069d507e3dc85eaa72311141c547ed8cd61fb2718c5070ace152c3b08e30a6b70c3c9ad43ef87de4dca184cc5718ce10549ff909906110fbe43483ee9e070d3436c93849d9f0224620484b81ee10ec7819401109602240944895965a507c576474781ee464a0b1c73502c622542118747176e061c56c8b83023e4ccc0758bc501aa4e423a3c895103a22540b1842310121d1c39a8b83101619445e280d5023e03ac4e589c705f21db43c18b71270a) (ReplayFast.packedGroup 6 0xd842f6915701de3ce40658cda9e7335d46b48d7f19a635ec67e826b0a2e2db21b0d15701de0c64854938901964a0c79c836109fd032e1879491023a07b4065840ca71335e46b487eb1af54e163218a58a56b190c5e047ed88424ad41a68351042e05c43f652b58842045c0888211045e453c9e193e89e0319b478094cf0c9a159c283878127113c0608d866b299a03bca65841d103a110456082010f021e1c3c582f905ea53042f68f0129b2336e9418cdaa0ef155c2ac8bba99b7336c95a94ac9e030c4408b86130c0a3c040d54311801e0c440b490769e03046c33581e9061e3c042a28f2309360e2c3e686a127095306075811b01de42a4a6b94d925063ce666d94c11e7153663358201022e046c0f4830f25823c0493f8544a9af046c18c84ff1e460d8295ad2b50aae2db2a6ac71b1045534e2fc94d2929b163c4a654d38bfa28e2a68c64114a5533ea6282f51045533623194cb8cda208ca64c7810e354d6e0f4935aa98f208ca62c74f0e35530653a8e451f4a3ddc26881c315e925964b4855312c941be32b8678a0bb530482e84b120dd530e2578e76a98312f4264904ea7ff10549ff54bf8db21d5aa5eca4f148e520e20993fea7a317e44d94a778bf22e3252dd3d114b518ee31d85ea94eb29dca418a749677155c2ac85fd1675529632894a5295552ee32b90f0a9734264a1754b7886249baa5ad0cb0ffd4dc60289370a9671f045d554b18c824b0aa57c4230f56203aa56d2c314e14ca632b9328a957194429240fda35603f40188f8a81fb1de48d58fb31f16144c36280fca95309542f054a782ea0ab2a52c529091a4542a51c21104260a4a778c58f1de152868748350a93f196441d81f281bf037c013549d8a0e4e048d58544929b0c444a6549b8c862dca60bc439182d403e36c900e9de30c4477852d78d3a4b5a560c6430c822f1a55ec6430c822b020b1c1631e9929e66ae85b3069216c21b0c5010932120c6ae80eb06c23ce4a4d8a7926fe2af428b8f6d1f7a09747ac4abd8be22af2a4dd49b26fe049c1e853858f5a4e122d0c00d001604722cbc5a10b2d4ad695a949b96da03545b04caf8aae32ba893d12725b14dbe210936e9e733ec47238f3904c63da2a4ccf4d05463df2a4bc4510bf242ba5e8cbd107720e8c5e7538f882610545c250239dba3ddc0918ea29c5338a48118ea90242391243dc0c304ba21ea811c123024a388a7eec06f008602ea430c86103e938a67718e93024e38a2156c659055a07d27eaca431df703545ac4e65885e4e3a72acd5d1df61402728ce551faa399412e82691ca13f5672a826b04c23942732ce5304c63f5272ace551cca09641328e509ccb408c12d8e649cab3fac7ee825f1ca952560b58165229d29de2ac855314ed4dc6210804b009e4dc279cceab1f623e8c7da8f691f66391c35d80591e71176e2ed8540a927064c30685e2a92301c40399408a91f190c3208c0aa91b190c3894a8f8bf22a3a65ac6430c8232d265ec55919794d5685c93550819522e4578678a4df105493787128fe71c543f954898cb210bc98e54878bf22fea5fbc43925652f465e883a717ed52169488bda98f315642ab8c78a907155c61a520f8866483a53cc5f114f152062f88bfea8ff17c4582547d8c6a153aa3dc3b7074229c2a3cc8af0cf5134e2fd808b0ab2134aa3bc6550b8d51d608592bca8e7042c95f40e18a0e03842b490f4a8e310c4a37d0a324614cb6222932ca5fb4bf486142cd852a0b32a36cd5d24d651ae8b3852ca8d3193c879880aa65719ac220932aa8cf162c9a5546586064baa89ac6dd0f6d3bcea278ef30d6d148e2918c2d184a0e5c6194f07839e080277dc043016d005e00e801702391e6685887990c793bce89a8021023938ae715826b1df5201e7798f0704d238aa29cc5430a7213e23cdd0e724d6201a18bc79b062d518e10d8c32a877079c5ae522fa87648baa30d0a32259517e8558942a73719ac9cd520d873210ec906537388764dca9d5c39927555176873926b22ce454c8708330a8b73d84404d0e724d62022a2cc6672695515e2088413189547660d192168617252c18591d8a8ab0684251807ca8a71054400543b8832187e4a5943b0c3e448288ec705223951462aa812ea5d70a5420b882e925310f49759230864322244178321054d219e4318867105e224c180892905954c7e212931ea89f007c00c811ca89b18648c6436d87360db2883c433220d512e1cb87fca893115c91f5427a892509c6465449875e0e7464f5351887a4d42195c3030655166e311859aa3d310c48f45447a5761f42a22c64f21a5510e2089434a8171d3c40e940aa8770c0ca1d54418fea193c2c586070a82178aa1fc03f01cd50f60c09140a8771f048ec543782ea50529edd3db116150d621894009137425c4a590d924f603bca1a48979136225a914c46f08e64bc491454358eb20b8a3cac7950f9d50b637d86b6a85719443a685072711509e1d18c8aa8430fc484e52618f3e4982a06c7292817193c94354039b1a362c98c5401875e11421f6c3ed06360a928a0c4370f8e450489653e38da608e29edd09721b14e562bb93949df7099477d53d583324e2e333918aa6b31b442db432d8606253c4a88899114220dc196836d036e1fba6c9c04102e52d2621a9358912b1a743db473580a2364a291c5231916))))) (q (q (q (ReplayFast.packedGroup 6 0x210446887d10b7a178ca918deb1aa233848bc81b91a6e462426485a71b9d548e1428257092e548425e8d5729de45e42d38d3caa430a1412b8ce9199e12bc8bc8cdf0b4e3332637c7bf18dd547e6f084b119e554766788df30962377aa8dccd91b4e12c46d24a198f7e2862a8cd51919ca37a42588dd4aa33546466f84bb1b9d546625684c719c14fde3fb93f6aa27544c6ea84c11bed545e6df84b91b7553cea798dcb2a2b1f9c70e54f38fc253caa89c4c509963742a88cdff2a1f1f846de550d8fc236e2a85cdcd0fc23882a84d509096a13046e755099bca12bc6e85507aa0e12bc25c8dd4aa0f37a42628dcea9fb18a431b94fcaa0b1f3c6da40679b76019c6d155038d1e1f52a80c7e10fbe36fa496c4e70bae074449654ff8ff21fdc108846f0dbe1adaa7ec6dd0b6153ee3f38db2a9f31b9c3748da6a9ef1fac3ef8dcaa9eb1694a79c7d91b8d53c66f885a51bd153be6f58dd7096233a2a76c6bf0d7a377213cc06d008609e405d54eb8db6426a39dc72105461ceaa74c33f22cd44963749124a9cf0f4413482631e951ff699d8f650ff95396324916e9b5710c43218daa87c7114c1f182cea1d710bc32c90eea0e30e8c3fe506d8cca110410050538a0e43aa823c0310d8a11fa73dc6cd208d189603580410c4939ce73990531cf541861ab919c9d0f3a1c8309071096e41ea830c4bb099a41b2743ce871d0212cc73d4d199a32097c12c8e58a0a7414c26390709ce739cc74384b120c139ce25684bb1ce5538e1ab88772339538603480b8a5f300bc97c5131856e3572760c2b71d811bd637a9130a9b73d347b1825b1c7d08ae01e822aa9a30a8c725529b8862196c94d93fea97b01bc05e54a58c9a14aaa45d48b24a551e632c867904fe4d02980ce4726014ed69da854ea86b195c99350c78c9a16c2823d0c7090140de823901f04b240da9d8c5fd0cf5426e323860321354e16181943ca3fb15ac8865137a7b611526d5c41526764ca447d8905127e22ec38987dd08a124d618783c523f91d5649a87128ea736ac22843f3883e20749e542898512159ca684289a9a24e143a6938507e6293c20f94d1103a0a221f9d4d108620fcc9c2863f0ea6291c85b87550f664974525848308220ebc528844f0bf236aea3c88b88ea70fcc9c287f529a250bc45c88af234a29546b993188e8751b410d8f528df7104452544618cf63d94a1a43f38df611842a8895b12be4e14a68863f0e9a4974245875314861d0c1f986670f331efc52a43f38a0e0fcc2a247538cd60fcc8f3474392b6257c8c9934101de255c2a488bb268e1ea499990b7083e52f237dc4610aa2534428387630a8a15248f3866701de290c29fd41114a911862a8938529a214fc3a186fb094229543a6878d29c21c6c230840f1496536c52747438a7e15444ad895f270a534431f87430e9a4c6c92e848b0ea642dc3d482988ea7141ca528e471c551d0e28387f512b6257c24184992206497452a87290ea61d0c35b90f30b1a4ec42d88dab0c2618f4514866b1252290a29fd4d10aa24e144ad895f0c7e1c0429f83f38a0e1fd43a6876124ba43cc2459333268e0fcc1fb8799226d53863a6871b14964f2c40e94df949e537620894db875e51c2a66c43d246150062089400a99719542f88676a40f1efc2e64e2ba9b6152268dcd1b240d201e7158806a95b10ec9944ffb849e093434e8ffaa8ff22ec22a53b18b7216d426c82dea40304ec900538382ce4ec295bc64327054a263239288a21f00e495b41138226443a422c03910894ac632f92b0915b10dc456414589560512402c071100925062338940a4ff01e493f53a7886e31b2270c65709c219da97fc5d71ca9028e3c0871b0cda028c17e8822a40b17f4a3f5081a5862eba778c41b0ffd336e92f8b7a94b7084c90246fd82ca3bc222dc94b27d506be92588f8819719045b640a3a996032c3ba878b261e166c2a487870f02028c2f686fd0cda107440e82f508c60bbc17c845b1e4606bc9d3949b14b603ac97f925d2632336a0d7cf23035d296e79193a71c52296a0d7c16f0c0e184c18881dd0bbe01e484081aea8fb16941a74bf781ee2fdaa1cc801128e22bc99d535f885e4cc2983c313260d046607b811899b7136430b40a399b6028a987c6310c72152a7dac66d298d3cf63c2876f0a913b9633385e28147533485480a28c5b18b4a3e4e5580f2129a723c0150016039207ec7090d6d028e3ba878b0196533405180fd167a534c33394391c5103f637e80cb26be391c7bc8fa30f0e3ec42678a6714721f840dc9176814715b42a48499093a03f40518e290f0e4c3c07540fd89524d7c7238ee51ef23e8c7da805501fa14047d8848304d603ac75592e71e7a3d547b482751ca903f6254871d01f9296e7918a5b2959536e7f284a68e4f29cc1dd8a2c870f0e1c2f042998d6e0a6439354c38cae43ba741ce6d29863a0a37ec0cb0cd61bf4a6554a1a94216e2a6cc657102d535e10182fea917522c4aa5327a64e19e2a67c65724a5481e1c39207252953062878546a923195c218841321dd4fa632b843121dd4f0e33d93899eca1152065c7750195455e28c8ea89e73184c27f4f0188622172065c0cb19b719b4a6743618c6218e42a240cb8f1619b4065878105de5352065c7810f0e3c048ab94cd0cda1c6c411845b05f2107475e871b1582) (ReplayFast.packedGroup 6 0x460c8e68155004e03643a551b7828237da8d9d1cd03b60d3a8cfd1950982131426484770952026436e807919c6544c6fe804300de02f40ed87e71b7901e636e86d90d7e119c29b919f00a601e403d806f199e33646728ceb19de332c374853519da1c8416491a11e7633c28d0c20b0f1e0d9c34d8881048d467e34e84a70dba467c6728cef0baa1f64678519f813246660a08fdca32b35ec8c8c2110da602b243ac7f70e0a21d28c4d0fb259e43020dcc057037238da8bccd830fce35a28a2cdc70fca36fa89ac031104d03f63fc87f708e203f286ec5a728f9026613a8098a033176472f4ff1907e3f668688d369cbf1fdc38387cc9b6b397c6d482871b663cec3ec8db49e771fdc6f94e5f88e21fe431c840b0c6218a410887df1b6a447436e87e51b65386e3fb8e5e81330a0c04c4df5850e33ba6f9c7050baa1f3269bc6bf1a6d35062648dd09a6f13248d142878fee1fd41434d17907a44648db86f4850f0d0489a413f8fee1f343e785bd06ae04fa04cc099050e35ea468c7851be904fe8c886f4815b1fe43fb8471285902666b488d1050a02640568cd9027e337a376c049056e054e0999144827f0a1409f8ce10fd633942eb8df30fee34da09fc6e904ae12bc8d940ad813235a446882570fee1fd410887eb0fc21f9c09f86dd226a0d2468f8153015a147c26491a3117e231c43b88430dda17643e887cd06ae1b8c38294191b4d1bb66da8d4500b206f471b451f8ff218e420586310c52377c6e784712239054e35f86bb1bc21e046ec40ad897a016c12b88d1013235a43f587e10fce04fc3fb87f5226a0d240568d311b4a00b40de8f3a815b12f43738257015904fe3fb94ed1c0a387470f8db30bb247bc02c87cd1c361c146f881530f1637f204ccd6901323fc47ec813f0fd60b7e3f38e04827f16bc09f87eb1b5104fe8bc84bd00b61244a7f870d050a095c09f84ff233212f401690191a7634e416f91951a7e351435d86ff2626350209fd179097a53fc02890dd005a406469d813f056e147c8ca91451a8a345c37f86ed1a8145e60e181bd1a753f662d283f9080a169c7ec50dd897a46e280cc02b005a33da7f8cd691fe2169414287e719dd3fc614287eb19c9026636f846f050a35a43fc8639081618c431482110132338488e8df38fc233c204cc0991be637b43c08df49be702646b486df08de1fe431c840b0c6218a4108911d1be61e04a854df38fc23f1a04ccd6907f2101404c8df30b4e16947ecd31105e6454a6f9c6310dbe084423786290ff218e4205911d0fc253dc703409984ae35a4a7f86e311a2369c02c87e11be61bfc6f78fd91226246443b8841048a21241ab8d231fe237a426881c301020264683811f056e031498a4ff18bb21f427ecd2ef09a21f9ca784d5b8fb254042d28dc69aaf00ac09380949a6f1c143e648d1850a095c3fb83ff080a0e2414388d119ba368c6e18d4d00b21ba469b8dcb1aae356c6dc921f12323f644208dbb1c6e1c140dd87d70baa36fa7ecc6e900b2244c48c8877223221048ce8497030238da6adc28519ba0a1c6e18d5700b21fe431c840b0c6218a4108846f0dbe44746dd90dd050a33741438dc31aae095c3fb87f51fb2371c6ad822d22693f6637486bd0e2d356e318821108de18a43fc863908161b7c88e8dbb23a234cc01690190b4a36fa6abc4c9097a36e46dd870529fd34de14288d119ba368c02c8d4d050e370c12b83f9080a45ec43f88411a6e355c26884c91b7e36e42d3947d22a5355e3ec8dc723a234cc0168fd89a6f0a1c4688dc31b46095c6a6917b10f243441428cdd05720adc6e28d031a6e36e46ab84d129ea36fa6abc6bb1b4635348bd88771226352e37487169a6f00ac35d92d091eb146423e48d1850e095c46888f51a6e36b46ab8059227206e443f88411a96375c0188097098637e46acc78b1c25352e14387dd0fc6383c2d28e009a6f1f8446848f5850e0a143f08ce891a30a1c20283ff07120a1412b87f711a223d472f8cf091eb11c43fc86390fee102c3188629042223d46d68d4b1b6a015c0dc8705223a53fc3eb86dd1b4a17546d98e371b52356441f48f580b223d43828e111ab627740dc887f108238dc6ef8d3709a2381c2d295149c6f13247f848f580b211c43fc87f7042253fc35b86dd11ea54543eb85d50fee18c431b87cf0bc923d647a87f71aae38446eb8e0f03721f5c01880970baa20fc7008d59a1a2468247ac7f711ea38446eb87d7098e175470048f58fee13442648ddf10ea3752468c287080a0ffc1c4828504ae1fdc46894ff11ea5474a8d94ef2a321f5ca7c85bd1ab212f42648dce9ab30a14a908ce091eb38dc3fb88f50f9e33c247ad17911ea35628bcc7f70f9e356a47ac359037245e447a89dd1bd545e63fb887d10fe21644209189012e16f401887d71bbd35663fb950491a30a1471b8287080a0ffc1c482570dc623446d68cd91a96369c6da84bd1ab220f488c91b7092d35660dc84bd0102025c67f802d056e34c48e894fa91a30a1471b828704ae234437f8e1119e2356c6f984bd13ba06e443f88411a6f020404b87e71a2600b470e82b723a23512468c2851c6e0a1c20283ff07121c2c4688359199e355c3e88d51097a1b8c31886370b7a178c24b88cb21a21f9c6ac85a5233e353a468c6e3050e0a1412b86310c6e091443e887f10b2)) (q (ReplayFast.packedGroup 6 0x234604c93051a1d1dfe3f38d0c8ef7019c69c88d10a4a007404c86290c6e16e468f86dd0efe1dec69e48d18132144c28a8d3f1b8233da3bfcc350c0a30ec55a87bf1a891dee373877b0b4633da3bdc09915150f663f283d880cf019c2f684a500ce17b4392c6290c6e16c21ecc7eb1b8d019e617806707b2125e3c587e71b99019e3c48d7b00ce1afc35d8dd90efe3782033c497122a244c48c90d110821dec6c1911907b2234400e809904221b747fc80670e4a377c6dc8d35126e13cc66f8bcf80b600b450fc1bd012d24de88c87f90fee27e435b870722663692392c01d08fe00048ee4137813218e431886290c6e1e0c09b44978ef61b9c1ec801d126e1c5c033c0991ff21b9c1ec88d1003a25fc6e58db91a6600ec23f88bf2232019c3928e5f1a9a16f4032849680cf1b9c248801d01320ffc20280671b46125c13185bd19ba1f445e7838892ff09ac1308d6301323fe436e801d0ff21fdc1088c1519e2333439287071cbe333c35b86050c0e06d44bf4937803a371c38b826b04c233bc60a8db287b323446c483d9126d0e063fb870707021f3a1ecc78b050e18a431b85b90f12007404c87f711460cfc0ec90e10d721a7436c83d90f9a0e042de8d23143e375c6748e0b1b5a00c437a88cb21a20adc23e85191a19348e279813c943f33cc6db8263027d27764ee8716926f2344248801d01321fdc31886371baa381c1438e05126e34ec451869d0f9a44f43e7493789221fdc31b8631126e287c6d44d098c5218dc2dc41379c062a2c09b48d191a230ba3e2c7c5235d30be3c48d7a91a31e243c588d0982b13cc0a08278979f010c279918293bb33cc1318db691a31ee42a782872a15228e0268f5c90fb1f643bdc4a51c09153e70987d91c3d14a612f9138894b02647fc8d1e826f1464684401d8952007409b852921d212942a787852a3d153e2a784b7096237422a7cce30956337a252c01d095214a487484a5026e33846e784c311a23792294c137013218c42948d5d29fe1bdc1ac87511fae5272294c1370a4a026431c86290f063b042954525813218e431485271b8214921acc0990c7218a41ac8d5d0a4e1dec29543598c7218a43a887890a5104de6bd84a5003a35c425e8cd2819f447c67184bd1bc9007625284a90132010c00e813727c61cd40678deb2a12541c09e806d00d635446d380691a4618e431883ff080a02740ed83591b75033e2528099026e1cd402193e3019e0074034806b00da05042a784af1af5153e25486390c620ffc2028dd71b4a34846a7950705760d646dc4137803a01a431884a50c7204dc2a343bf9be643a2067d509019d04de2548099026e04f60a080be826f00740348631003612943fc86390fee084409e83bf1bd61b4c09b86b6877f007403584a51aa201b46d380691a46027404c86390c620ffc20283591b76076c6ac4359840a0e541308359071229c45e780f7182a1d942a7413d803a06c418c83ff00d218c4035820500da02643fa8405027a12e42578d5b072a0e2445183bf07f210146aa887d1a9d228e1fc84051b52369443ec1d728f90efe1ac826113ba30bc5e7887d0fc210f44519341077e255c20a935c9ab70fe42028d5903b6075ca3e8db89ab3129431486372a2e0304979413d827a35ea28ec6310c72153a09ec01d00d2129431c8631260504de37b854e803b010c25284a9013202f405d801d08de1a8c3558239028212a41fc84050a3a54248d9918101b337ac067cdd7095637e200ec4a90132010c05d80bd081218e41fc84051ab6033c00e8e211ab21cd200ec6390812026425480430176356c067801d017a12941fc8405042214748e681db026e03648008232826f026402184a90c72102405d92351ab5033e09e8137019d356e04c8043095202ec20286370422009c0aa8d5a9c4312a404c80430176129428e82f71ab9356e25284a90c7218a415f8141027614a4874851d8a3a356c6f484ab1bed356e25f84ad1bc914766e78dd109663752252c4a90132102431c8629080a18dc1088471094a14740218fdd00de465415f8141027604d429480cf21d2009ca898155a30647340aa4d598b4a46ca252c4a5232212a46ad8dd721d235646f9c0990c7218a46d091310a5135666ad91911ab1356e25284cf09a224ae388892b0fc21f646ad82871bfa1e2c70f492b8c6211c410886290ff218e420586df223a37fc48ec78b1c411c463fb8dd50dc637cc6ef46e38fc21f646dc82871bb914768c88ce90e22129466f863108e2084431487f90c72102c36f911d19e24644674851d233e338a28ec51d094a337ca7f863108e2084431487f90c72102c36f911d19e203f466c84a90dc64644674892b123a21dc38a80070f82091228ec211094a337c36f80fd19b2082ca7f870119da18c423886290ff218e4205911d19e21b8c2548051232233a48cf8ce30a3a24ac675891f0e4223643c78cef1fde1f8466e519f899633942d287d919dd24aea7f870119da43a428880991aba0a7c28e837719d5129623887f90fee08448cf86b7094a08443fb87f908e2467c35b87010dc618c431486390816447407e91950982131426486bf08ce12a48db8ce319b233c4676853719960b2402f820b0f0633ac390875f124a24ac8d788810f1e090c6778261050e33728dbc21108e2026420484050c6e010c7ee8237236e) (ReplayFast.packedGroup 6 0x387447b87050e81147e23887f90c72102c31886290422380c70286d90fb244747034497808601e42a88525003a02641ff840509ce42b428f8497230643ec28a8d491946358c1b38d88892f02646bf8dc119f9102603380790aa214940aac77b1c15019e03384091af635b4021809907fe10140aa90fb0a3e125a371d19b0a9f0b5c987451f80de139c85680bd2306076c1c6449784220554a7e80fc82ab360403c85131ac608443fb87f908e21c0435b86dd00f21544292801d013218a431b849704c2055461a449784221fdc3fc84710e021adc36e806f0086026439284e7017a076c6b4440980ce11c43fc87f7042233a467687010d6e1b741c0ccef0fb21f946788f3b19c9019e03c801d01321c840338ce919be1aec3728513070233242d18847117e230c48f88df0e722344665840919b20b5c791440999be119c1058261120e33743d08df4870301e43ac85510a4a1bb4987406780f21d642a880670d3a0e0403780990c723f7425381351fc90e0603386dd0c6e18a40aac4e70b61019e0338043013208dc15b804d04221b8c0218099046e0a7c3188471042218a43fc86390816447435d806f00f2144c1bb8921118a211c4138d1300761f7c43e8cf709ce4732033c04300f21c8400e80991bae1b142898155046e2a2c14f80671a190556037804308e2026420484050c6e084436e872509ce05547ee8027026f04ec3a5407980f224dc02681370f1237aa09bd19500f301e449b8c2f0a6a360203cc937070230bc61586e513fa1aec00e80990fea01e42a790d1092e04dc2f684df1ad209ac61c878b125600c447a93090e6e304415b8d14826f27f435d804d003a084448e826b0e2e244c48c8877108204dc6ee86dd01fa147c2948da4826f1aec00e803111ea4c244bf8e050dba04da4bfc01d00624c24288826b038622f496c8e3700aa25fc68886ed1a5125fe04c82110dba3fe455a491d813236e46df8dc7117a3fe46994497926e0e0424b454f8dca1c8435d801d01322454492871725de09ac60a8da280f327f435d801d19ba01e448a87170fce1f843f58cef12fe339203cccdf13fa1aec00e809921a223d46648a8b0fd601e21c0cc2f18561b944fe87210d76007404c8381122a244c868887712460a1c67a854f19be33bc47a85e9199224746664cf5813230568dd8f228a9f0a1c86889fd0d76007404c854f109236946d988f50bd233fc698891d856e53a22a7c6e5182a098c02c824506ae43444fe801d0a9e386c8238dde87030a1c23889fd003a1fe431c840b0c6218a4108854f19ea1f9448e911d1e760e046d492ef00f21c4267accef1c3a4bbc1c08db28a9f0a1c386878b0a9d30be0268d70985701346158141185e13cc6f48cf50fd636ea67ac04d01821f946f84c2f80861d6404c86390c624ed2615c09913f101e667284df00f1305629b8d1c956b03f46984a1f9c2e1f6479d8fc693fb1e0c3c58e1893f3138c8cc49dd9bb21b64371c6e30a3d24de0268de5232237e437b804d1bca46446fc84710ff218e420586310c52084436e911d050e544247bc7f90fea52fa37bcdfd0fb21f946ff8f3b1bed019e9d088f4809b24dc47b877113ba23dc02680670a4a124404c86390c6213dc4fc89fd143e1bb467f826304c2332437b8d02943f347467a8263056e332c09d80ea93fb124431c863125f527e624886390c62343402482b702a6151a4eec8f71ada019c248801d013218e431889f90eea13dc4ee8e0b1b5a1b1446088f493bb18c431c80990922019c47b84f71ada018442388bf21a2446448a801d0fee36dc37a85bd13ba47bca8549dd9ada1afc37380670922007404c8d2b0dee27724fcc0670d3314943bd406180c2048c34c48f78922019c1b048d18a2e048c2ae477b8ff21fd436c877a8def010c0348135120602ec0ed84f8809b01346b646c980c2477227bc2e10a8d06b637b8360809b019c292801d01321fe43fb82110d9206b43698c2f035a1b4c36486c5009a00ec0ab8067003a02644688d1f08fe0a1c45f88c71b7a446442189f919c6010c27b9183156e354c47b8dfe93f3016c50f48d182ae34220d6c04d02ae18a431b92d503591dfe41390c511a106b6026801d035a1b24362804d0076019c2928491003a02643fb82111bf2144c61a89fd08fa13f44618043123e08dc14f8377268e3832364c04d02ae347c026815700ce149400e86290c6e16e40d682110c621fdc31c87f90132007424886dd0d9218144fc86b70ec61512364c2870dba124404c87f90c721fdc31883ff080a1b243dc87bf14021f04615838b225e1512364c6dd0ff21fd4364877b85721d5a364ce0b156a3f1a0d6c6e7244901360338525003a026431486370ef63fe42d88937009a00dc28a8c3513fa11ec30288bf187621dc3df86c9035a1b9c2d146c98ff21fdc10886d3182906b67088e5f0fa241846d6404d926e02643bd8ff90c6e18a42d880670a4a124400e804d0d921dfc2898c3508f213f430990d1122a23440d68d0c91a31b9c90f477f81321dfc451833f0db2438415b8d0e8eff02647fc88d1009a348c6e0877f1a05348e6e287e71c15234604c8e171b823442364c6bf0d92383a026c04d1a461b4c04c8a8b11a1348e369801d01321fe43fb8211185f144c61a89fd182b1c6435b493780ce35d20d6c2b7027606b247ac03711e9))) (q (q (ReplayFast.packedGroup 6 0x490a2dfc6692925157632785b28a4b0c3c1e0834e8a3f0c3c1e0843f071113ae2388fa10a4a12bc7e144bf9c9e096c7b844bb8aae19e2259c27f0ce512b6238846f0b0613aa252c47308de4a821b9c6490aca44321acc4411ff90d061a084ad096612941b9852506b10dce1a084ad097212941b9846f0f0a3e32256c46f094a11c47c344a5868212b426284bf08e214947cc4373868211c42378fa1095a3e4a1acc47108de0d6482884cb20990d6625c84b320ad0d061ac834105223ec41b984af08de3e2a1b9c4711f2d0d662388f9709521aac351871f08de3ec42578f8a868311bc238835906820dcc3c28e7286e7417425d84d1098e41421acc34106e61e141ac84a486e711bc2388e7286b311c42378373095a12e4737434186820d6227bc03d1cf51296238846f1d050dce73484c51cf10d66238846f06b239b473b84ab1cf90d66238846f06b212dc261904e86b311c42379055096241a204cc64722de0dcc04c835909ee147c252847108de13e43b7866325c1147e27b847108e618c46c687750a8913de2b58373813226ca1acc9b30afe18cc8ae409988e211bc1ac84f7013235dc6b784ab06e513de2388d71095e12ac2928d7a813313dc1ac847308ea157404c86810d0e18f204cc4710a3e149404c455d88e611d434186890c7913de1ac84711f4213dc25683731f750d661ac847108de35b47c98f871ad612cc2528f8a8a4b1e1c3c48fae8a3f12fc2558f9689ef11c42378f9309563e821a0c34108e211bc27b8e69096639aa27bc4bf095a39d21a0c4c706810dce1b98d731aea12947d744eb816213ea1acc4eb06b211bc34186891ada35ac85844eb88de3e22252c6870d0242c224bc47108e619ac085854688fb10c422843d98a2e3e3a1dfc5f10bfa28944c28557016225aa1bcc9610aae27921b9c68b1b161a2c33f86851b1a42c21acc46f1f250d06238846f099a12ec82642df86f20dca145c06d127502460908090850f015409284cf0129070e3608716835b4724a2341558d8a23d204cc0991f623e8c25a8f9681fb03f479685c31f3d03f62e085bf1e69026604c8fa509723e5204cc4cb09663e6203cc4ab1182200a026c5510a91007607e8079003a37dc02694ff01321cd40d68dbd068237f43f287db02a906b63f187eb02ab37fc37c8df8803b026402687350dbe06b41a081c3003a43a4487878b06b20a2a00ec04d035a070c04c873506823fe4a7f801d09da13ac26b8155009a13ac0e1878b050d05566998dc319ba36eca7b87071b4620a4131815485173734143c7eb1c25070e07e878b1c1106b604c804d01fa06b436f88a30c5218dc2da41ad81fa01340e184eb035a45146e141ad809a070c27580fd050e03f40d642878fce0f6470241ad835a383a0e1c099009a1cd41fc8405069e05bc07e8789050e0a2c04c813d01fa00740e1878b19e5070e1358af503860b7a145c78b1b990a1e7078dc3035b1fa470040fd81fa1e2c6c640fd813201346ae83bf0c1e03f203cc099009a368403c8d7e82ab20f4a718d1680f3154402694ff00f246440d64079809a15441df807902aa13bc6694155813201346ae82f502aa154439486390c6218a414584f7050d0a2e2a8804d02aa53fc14586ff06c1102631886292a050a2e026815529fe1b7c23787f704224d1c3854155809a15441df80790dbe11bc3fc8639081618c43148211223a136426e8ce502aa53dc67440798e52154402694ff01323574318862900fe01e41df82f50e3213fc3808287aa061e320aac04d0dbe014404c86290c6e4bd203cc04d00f21b7c23787f704224d1a07ec2f506d501e6026807909b215441b040798aa20efc026c09900f21544617804d1e4601ec37140678bfa36aa026c067185e46440268079003a03f46eb80310d8a144c23e88c311be15746179191009a01e42a88525024a049c69286ed1a1903f6033804d00f21544292801d01fa369413192ef122621dc0aa85171a0a1bb469088491bb61dd46f04155985e4644026807f00f21544292801d013230d428085ed0e2103f603c8067185e013400e913521a2245497780fd04d636d46d140fd803a01340338079226a434448a92ef243e1b946db87751b61019e617919108e2013403c85510a4a007404c87f90fee084403384a51bb2382c01885151a1e012407e8e150e021adc36e8e1702aa36bc13180590dda0adc6938233024a025441f90d10bd21f9c69f833f1b8905562528c2f01fa385404c807b233503f62528079185e03f46d780991e461d642a8854e81fb129403c80671bb214546878c2f2322382c02680310aa2149400e82631e7e1bb4693406780f2154429280670ef63762033cc2f232201e42a8852502aa0134018807f185e464403c855100ce140488888bf10ee12941438c2f009a03f46d786e900b209141ab87c110ea3f1a07ecc2f042203f436e8a1e850f30bc02680790aa21494135877b1b8a0a1c50f4067985e464402680790aa2149400e80990c7230d43bd8e0b04c636bc791870900f6466c16b8e2a809b019c026919119c20a2c14f8dcf0da601e42a88525003a02643bd8a8b1bda341c362851311ea230c48f83770ee237ba033c04d1ae201e42a8852500ce102424b877b19d5129603c85510d31125e026821113ba125c23880790aa214943fb8211094a147c3f287df1c2e) (ReplayFast.packedGroup 6 0x367223ac059003a386c3e885bd0dea36541b2c02f0452439404b40e98a9e102400080630f82001a031c01d04c609a46c74007800210241c08d8d0a9e1dd400e80631b3236c43748059000d018e00084090702363400e86e501d20164122806310ee244c97782418f02365a074c54f1ac5018e3728007848a21dc48981c28003004c23a8409070236342a78775072a00746718cd919da3354663846304161ba4360825d03864c4c48a891319c2434443788770dc6332c03a877301a2031409980e9000e000403182290106333c20b85df19e20d9412082c70e460b0c8a481a30f02129c67586ad100620140258cde8e473264408875b089e46bc458879311490d9620b800704160d9418187c50e461c8480240e9803a335412e86e90386245443787730266031448b88df122621dc671824506ae386c678917b199e118c31886290faa19b4347855b03a6175c28883db05e603a23b9c01d19aa3324113878119d511d620483811b1a153c3ba86390c6211d42a546e38592017c8924475803a0fe431883ff00d211d409a8463051a35241008d631abe018c8f986c104ba0b0c8924475826a47ea204c4751af50e0623a8d7b1b1a0e04231840887031dd437183810b4a1bde37b84cf0982337a37bcd4119c50e060678381099e1bda371c6390c6247dc2a5467f82760aea2a7cd8d0eea153a06cd50901b1153e13d83610a9e3c8a07fc0ff0e2d129690f9223122911d63c38d8c88e30a3409e446f8d3a1f32230c3ff080a1ee41c5911487eb0eb43bd43bf8b16180c2d84379a0f242649b94341894247aa154c40107ea0d2a06fc21b0551036e00980db01bd026604c8af3075e2bc204cc3b507763082009c01308de12943038341136501362088460802711bc04c89cb077e004c252804d13c227a42fc94dd1b56276c33f89ea809b1b8c8c980ef1386013404c85f11395013604c89cb0026195c9298955115e0de4238804d0cf511be1bc84710ada1524077846f282211d2239c5f1265111be23883790ada1524077847327fa12942378013077e27a450086ed877244da23ac98b077f0efc23a81e9002612946d589d10fea193c85886691386537433f899e88eb129423884750be24f442df89c2894b12941df4013802626aa252c4a50bfa25c2359c8b12599129600989ab12e20eec6d589d127124cec252867a8d5710441d684508d4710548b24699a77a506a0d7c43f035d1a0e7b78fcb05923bb2009c2f5002512ee32b84ba89d7195c27544bf8bfa4b0a256c4b32491004e04c89cb095a154400984bf0d060fcc376895f12e2264c4dd865701aa19e447f884d21260be44c746838132272c25f92f1095a154432b899313a2190c33c88fb127e1a6492f872911a226ea25fc575095906be1e08f4282a31efca3c40259d96096c1349034804312fc7b0401b82a21032009c68300261a8c17c8237095a4d3422085510132272c35586b30cd6429c3eb801b004a004c010820314b621f40d78f5f1ede096412d8f831e0e39320d7ca0113e606bc8d246c59d4e3d441518f9a8d070bf425685510132272c1bc847112be264c4c58659087a1b144e886430cf223e484b894b21b207d4918934101de05d434189c28d8b02644e5865905de207436289991e8e26ea371c7bf13850fbe0f3843d07dd1a6649f869913a11abe0ed81cf0bcd11be238846f0e3a02d427e46999002106c4c944eb8bfa19da256c2fd08e20de42a484730a8a19ac35786ab0d461acc1778ef2892f42f492f43e39042499a1bcc379077f02644e5437986f21ddc3ba8fae86f31ddc1bc849709d61d641df84ad143a27941a0843d0bda0f8a256c3bf0eca195c3bb875908e219042a989e1235249ec27089550bda21a445781f703ea03bc0ba9275299628821dfc37909d61d643b283bf13ca275c320843b09c217b425685fd12e50efe1bc86570eee13ac3ac847108e649ec21e895510d207dc07785470cce0efc1f1c6ed09c10efe2f684ad0dc50de632b877709d61d64238801b08e600841bc89690c821d944b1843b1032255445783bf023a151c33394cb12d50efe3ac865706f213ac4b4876512c610ec40c8955115e19043bb933b0d3211c400d801308de11d42f684f909f61c7405b85bf077d0de632b877709d61d6423884730aae1d9450a843b1032254c4aa8957112621a445d937306f219ac2a380ef0ee60f8c50d47738aae13ac3b28a150eb2195c21d881912aa21a49b983790cd61a643bb8441040211c400d801308de1dc417c84fd09f2074405b469992ca155c2ac8a1c89d713ac34c87730d8913ae2758657120e1d64239846f13a2190c42e867907be23ec487c93f10021ca49c044eb920e1dcc2bb84eb1365241e239846f0aa21db49c048f78a2a144c75748f5885e50ba468c47308de5292460c42d08a5228e7c491571f4d21f63e08a188f0b419482d477ba6be426496647558c86105487544eb88de13ac7c9474b875e1e943dc87548e6b3d94228472581aa3ada388c4250e9e5112362c6c5263e48a2252c5510c7e1294376470ba31a23ea383c25b1ea51be61e084648ddb19044dd46e38bfa17c44c246dd888a06447a146d3884a476a362c57d0d331944252467f82de19fa343c3b31e991a1685592cc8a4b107429246838f7247aa33fc46f08ea1ecc32785b88c6708fc81245e9882a)) (q (ReplayFast.packedGroup 6 0x1df43c487872111058e4c3811f0032084400f8e3b02423b640f9811d212e0ba445888f5134d02de16d811f0d5a084c35a821702c64b0422284270ed202da213c2570426004400c8217042220920b1c4f502c6035412b80d1023e084c10880b7078a0f2417f8443084e25dc09387070f121e0ca738fbd05463d5a383c21304221c1c7b3442784ae047c00882150032085c10880bb136e15dc213899d0436264c6af840c93274bb431544278aee109c3a69422816f095c08f8011003202dc4c9899f087e11744b6808919a6334485c4977842608441e88e3b0efa534227ac257023e004400c84f513aa058c4cc80b712ee02246698cd11356264c4cf49ab887e117485c499f84ae0f724ccc11f042608541e283c914120bfc5058443085e1044226889b116113d612b811f0426004400c8217042213d4412d4db264a02da27ac44525821ab410986b5042e13d43b4c1910f9a0e4a27ac1e904ae047c0088019016e25dc0448cd321721174a6b42db932203544db8257023e004400c821104264fbc05d80d10ed23d2c1308f5709d2240427a82db0a591da612b80110032084410993ef0176034412c826705463dac7b684e9120213d416dc7691049058e12b80d1023e084c00880190422007c0b194db09d2240405d8f7309ea408c7bb811d0a2a0b6c41289b69327266412b811f0022006405b89931c9d2666109821100fe02249f794db078a25b24c9c21304221e1c1e8436d86060db24c7c7b31de9262e3e08aa8930b026c55c4465813629ea159c66709324c2a00dc4410cca501c836927103d21fd420f9011103e1194159801a92ff4ba40fa4973885e4e5c08c49718ad247c24b5c17f0be60ab24b4c10b1dfd259639b890692c7104c87543718aae0dc24b0c5592761257e2ab864121d524ee3309466926f49d42a481750eb24f3a496c5f302fe24ae21e82ac9243213c096491d8be619da48bcf650ced244e32c8118920f105491d845291a31264772487d88621aaa43ac1c910be1142430c58b22e920462189328900b0dfc9b647ed8156028401340c5896a156c89191dc8027031402380128fab3574807852c8123015401580908f8b3eb477681251c991ec629691531ea51eae32f843d212e252c86c881901de1d6499e477f8cc2480a0cac18d032a036a33ac65910c219d2381c70305b20b7c12747738d7e1b9428c8f0e8027004c805474180264dba14cc01305311cfe00994ae8e47004c3f646ff8026525237bc01326a91ade00994688c63004ca09454f802638c228ec013243111d600993468317004c0c5411580260452230c013229d043e009810e8813004c3a043ff80264b220b6c01302d90ff600987b087bf004c963438d80261cfa1b2c0130f550d6e00983fc864f004c87942bd80261ada013c013004d054e15e815285bb1ba40e14241896a4854364413f8a0e43a206cc04500de13742539319091d033e13a82dc800f0a144fc40019b1a0004204854f071a001c3c584750e1a007431c83f90c620ffc20280cf01b2177c97f85d707161c042a5892d05261bdc2d3834b0b4a0c9c60f835b1846133c3e38dfe81b3033c1ff8405071221d406c85a5027e37fc2608dde827f04fc260950e827f1694a8640d9819e0ffc202838910ea53ca067c405019e1c3406c85a5008a0ffc120838929e61f441b2813f0faa0bf430380be848307441204365a2e61f420d6c6430cae4ca433b83df2969001e1c6854f08121c340008d8d003a06b41498007027f0be43ea400788ea00743458d751ac6357c6b486c10fc236248568d712626001c09f41ad835a0004204838d08ea18c41ff84051ac635a484e846117a6255421e865f10d207d40ba836488c30004204838d08ea06b431883ff1ac635a484e846126822f4a0d6c00108120e3423a854f0bda1c3400e87f50a3a0a4c61c81ad186e190c6b18cd31abe35a402c86c108c252b489241ad800210241c684750e1a007428e829301de153c1ff8d6319a635a423091931b122f4c0d68af50fce06f46c185a91a591b5632194388a3b01a4000854f003a0fe4202813523820d2c6af8d691a5a0c8c5cd438d8e4600042a7838d07fe101436a806d04fa45fc37f851d03a23b5a36ac0010f8a1dcc6c684090a9e1b54193877f203253ca3bfc01d080a0fe41a581dd1a922c7466981b31a591b5600e840507f20d2c1c6870d0fee1fd43c587b70b4a1b548b4877e900716a41a6477f803a35c46af8cd31ada35d46bf802f0efd1f5e036827d23991f1600084090a9e16a48bc47738e46363400084090a9e0e3438687730f16033a3b9c3ff080a01b413e86ff03a247b409e80d88e4700042a7838d05b20b5c28e438d880a43042ea83ff0e124bfc1c690d705d6462237fc0b3071a093237ac6bb0dc518de36086e288eb007431b84751b2118de00e826704c2363a2a7c4090002153a314c7f70c521fd431b87b70db616ca2a7cd790fd635a223ac26704ba368a1adccf1003a335466e83ff080a33641c5825906b50e061d09350864f00741c08d911b360c9c69743819a860c941948d3286cb0e24614424180d6478c05e40e984fa3c72031c05925f1001e37f8d80800336343c58d8d003a102400086c10d760902000c0011b1a153c1c0840900c6001c6b1805906ae00740748d4b122a244c48c886f22322104231847506ca) (q (ReplayFast.packedGroup 6 0x7344df9071280a22c20e6c29313420e8c4e6842b082a0b6c0ba8193130e073430c897e839b273420a8293134210ac1d182db02ea064c4c38323138e07341fbc9cd082a41c4459909b127e4e8a191c65912fd0b6e4e682930d0a271c32183231342085c10882db0f3e05bc1a983f707f2181c35686a50a5216dc06c81de85b7105416d948c8d0b198414986ad0d6a1f3c8c54323852626844e68415133a430c16dc949117641c2149c9cd0d4a1ad414989bf03320b6c4c3842f0d0a1edc4ce83af07120e4c4e385e90c16198431f9227077e0c8c90446858426085c10883c528120fc49d443938c8610541d7868521850b6e14992c1137d0a4e4e68213042e0a4c4c393252392064422283c5138e0e4c4ce86430be21d2a149c293078a0b6a365d0cb29951b162f882ac852719742de89cd082a0a4c0ba842f272e07d2359c6090d2918de32c817c8bcf17dc3e187ee8a531ab435a87cf0bcd146e32c85fd09eb190c33b44e98cae206223fc64324dd109e2ca851a87a315dc9b443c78afe183c34a438f89823c3a1c5c82129c90e263d289cc868f110420f90b8834f084c00c8023042e069c9c881aa864b539c1e88f6b04b63d5a191c6a500221b5c26b8fdb2646123a174c7c706d90b7633193208383264406a89b682e7004400f80e5263e061a05bc6630ad61a3203cc82f254d00d608f8011003e00d403c8173038202dc0728ea305221f9c75642938d5a084c35a87cd071d02de0b98079023e084c10b80b70712452c222944f068d02de1088079042605cc14981c104ae00d400c8357016e3a7c7508ea31c461b2c192802f045221b44398877108246742948ea71d6a43fc2ef8eab09524b620e0c17300f200d417481c1088a110c08f944f07e20b742d4811f04260044108801f0646004400f80e51d460f1c7554347823e084c0088211003e0c8e149878901ca38a216ec11f289e004410b8211003e0d2c0728e9f1d463a4c74c832305b90706174817300f2095c01a811f0426004410b8211003e0d5c1c5838901ca3a7c7508ea3038216a42d28e991d4a3a743668efd10da21cc43b88c5233a11fc75384a90bbd070601a811f0022007c17480e519f6085467e807902e6085c1098389081a3a8c75082111d3e3aac1a38e99038225b40f283c78fd60a447564347868e16bc8af8ea5039600f43668e23098e449c8d142e9823e004400f803501ca3aca16ec9d901ee28420b9c11f0022007c1ab803500f20f0c1e580e502e5088e48b845482c3214c0b0417384263a841088e9f04ae004401181731d3200e411183291d660a3c1468ead1c461ba402c824510f221fc86888411a6e20a475285a51d55088e1098ea104223a7c12b828f051a3ab471186c10dd201649b041238426084474f8ea104b23a8a03cc035023e084c0088019042202dc74f8ea1131a097412d8ead1c4613a448087890efa3a9c7528ea900f23aba05bc11f0022007c0724035816e2634111811f05ba07bca278123006a3b740f9c0f7132900d611182dd006a047c0f7944f01a208441468e290f061e2c18d81f285bb0ba416e431b8242393a174c445130d0b764c392c105f200d406a8123016e084417482dd084e5262174c9a7016e084c10b89cd137e0b741c587b92535088e01a8123016e080c4c682e9130e269c209842f089a22c4221822285bb26344df83c70786269c16dd4dd133907ce76c82a31dd1058e7328454806b048c05b89ed006a0f0c1e38a09141610440b181f30406275435982238426085444d41f3824602dc4f68035078e282c1e18a090822281c216844d1162425c0f992c129ba283a0f9ca0726e627520b1c4450886275450380f7226d00d6091811f02c6281c01a844513aa513c07b8edc806b084c0918f6304223d346b38d69016e27b4352821706ae0e2c1c490b9006a21b44378877122a46747ba85df09521c7416e8f7a806b00d4113822322263df418c86cb0de23e020b1c0b705d627b2091c991072a02dc109821701aa058c091838b071207cc16d80d1272a26da16dc21101a2047c00880190172177c36282db0546392c0938fa70f120c6a16dc2111c76049c7a9878929460b6c7ab431ba9463ef416dc4bd13ed07ce0b181f305b6047c008801901720354213855101a20c6a213c74d136d0c6e35886a513be1d5a16dc0b7072a1df4a51898c83e71e0c3c08fae824702dc08f81f3024604844c682130022006410882db1e9638ec7a9829101721e0c3bb8f5709523d6437a8f5a85b70a8c10980110032084418d80b905b60a4a18dc21309521c7418d8f6d1f7a3e9c36086e30eee3f1218dc7830eda3d9c7d286371f5107ce2228443289e10fc10980110032084476c8edb05463ba417f831b0f061db4a518ee71dc63bac05c86c125ee4c4c76f84dd1dc1058e1ca8213042e4c944c3816303e6452c1c789950f721d1a0f9c213042e4c944c3821102ea06644df865d03e64ea218dc443289e1df477441f3883a269c21794b903e9058e05b898d072a084c10b9325042226740b180b5135e07cc0e5819903a226fc2fa8f5506463c520f9c417130e0e5408f8213042e08448a5944f132a03dc14a8ed906360fba0b1c3950d5a084c35a8163071e471c0f14163816e26341088213072a0a4c10b9325130e05d40cc89bf0cba058c15181f305b71df472541f3824e) (ReplayFast.packedGroup 6 0x135c16b87c51fc106de37486e51ede3f2c03d827b2335056e41384e31f81036678c8fb9007239344138fc109a2016c06c8f8304d623245e740d9904e3f0478c8fb90072393406c80fd9ebe01447f7890081b30e5402d86e7092206fc268802d1b0a1b041348097107e20f47e9886f2232118c11492db0b5a0c6407e88451ede09ec1bf83d480733ee44138fc11e3221c47af84b901b23e7c3f58f831fa60a3436d84631196233c469885110b2220401c8f35039e477c1ed8f6f06ae09748ce40398072051c03281b70b82472c1ab83d50632056a36dc8271f821b9c02285ad1e6a3b0c53584ed026a13767d686c91dd903667dc88711ebe209c7e0804509ba01bc6c38d890fd61f947c18fcf051a1b6c05d848f01b2047c09a813b11be1c047768eb51ede21ec7e544b9808a209c7e084a90972132c7cf8fad00de050443980ba90e3209c7e08fb910e20304480c7e51f9d237e98c90c090ab3c7c7e548278f0e3f4a3f3c66320a51e862d28f19221e3f3a3a4c5a50fce3f3a35dc5431dd9124e29a8fac871f14d47e54345919a3e4219ac6e504ae130490f891521a21afc1c78f4f00623d7c1428e4c8417095c249820b1f9e1d248738345066a3e0c397855b84d63932105c6e50d7e119c3d088e5041630547b744939ff243847e7833f0fce3e0a23cc5130dca130435f84790e4222fc46191191246247c46f84930ebe1ce42ad843b0c8611ca2afd17f1f963e0c13e82671ebe010c15f8fc709c613bc2798f911f5a144c3f38fcf1ff23bdc1a283351e321cbc01d829f104e433435d44e38fd63ee20c2c06d008609da01ecf910d7e119c7dc82570e1a12a46c38d890fd61f947e98f831f9e03047af8209007a09747b789171dda240427190cf21f63d047d68f3506ae117c02e81b103aa3c644668941028e22fc46188c70be220cc42a88df030a157a480c70d1201245e2d5870912031e2c27c48ed8f163f4a439c28d10e31fac7c1485380263c6241cc58d20a51cee1e487d08d8f003c00581aa844f145c363822710e21cea412c5f309c1032e1d782148023032c22580108fa7196c90343d18c9a0f423e6c62724151ede303898e87eb10441fa40cf803a033a366c65724a9120601d8480837309ac0dc46bb8d760dda1cdc39b27090efe32392588517191c1df428185020a2a364c4b50d9108ae366822a8643105c190432d873a0cb23bfc66728811476333851c8ed310b49ee429988ea0a623a5c3a922510fb61f083ec8e6b00747904277803a09da160c11728a90046a4d82c11162425c4a580110e690b0621782c1216e1ecca008b6480230044144898d085e526c3fa861903ee03bc0bcc569263205e40f681eb0946036c013848d222d1cd6a668b6e868f162c30288d0802319045b68347293600441ef87f52632159c5b585591ae50d1e1a38b6e8de3199c98b43478196526c3a683f329361c6c5b494dd16c90c8e8d2830b91f2252ca6642c196c223d45b44217a55e000498c42158e6a19da0f9c42f182d04e61ce8138838316140c3c66523c105ce2fe86d482730c0c8a0412384263dc41088f6105923bbc17b82fb026a04cc09c8e4f1d6e3ebc12d805925ce27b47e182a30efa3f22073c01112b5007e3e0830a803342d47b7401181ce491c08f87f50022085410b801f00320b9c07289c702e6070467d82eb0246108c2068429030e155c4db418784223a7c1098ea11d521d2c3c4909482e70064173811f0022007c072884a8247047c008801f01ca00d44c683d50245006608f87f50022007c00c81f301ca05cc0c3874f0ca242dc3c581e924ba141c33590fc83e70b040739247109626444db89c7134e155c32094908033047c00c8323058207cc42581c083e7047c00c8323289e3a4c0f989868647004400f82f301c9006608f944f064605cc0c386510eea0062191c11f01ce0bfc160c215042210943a782c081cf491c08f87f50022085410b801f083e0d1c1f982ef289e0bd407381c105f233ec749840d064611640918a0313de1bc44e947578426084474f8ea11d263ab475882c904ba27ba378c5570de100663a685670a0e1ab400c83d11c551d2e50189f513da27ec209864129851d1e1d189f0868f07a43fa83468e0f1694a5546f58822257a378c91301ee20e236bc1d307b5008e77f86ad0032008c0a185490dae06ac05884a68daf004400c8193093202f2342c3b928e118062318f708a530e7c22843f9a49622c21fbc44527650e26308914c8647284c4f180f712cd0b6e308837285271efc94d4005939a1054002896d077610c4149946f137d0a4e2188293139a00144b683bb082a198430186470b161144458934b130e07a416d81a3266e178c2a0849900010b6e149858b0cc22734002896d0c06105421883bb08a222c49a5898705b6256c45a808512961ab435a89a10f9e44843bf861909320fdc4d7815726f10b6e32386030b0a44ea149c9cd000a25b403389c6839b084c1088324800b0a4c4d081cd0f8200120e6c2930d5a1ad43e740058646073414989a10746273421581b1042237246e582db0632181c0b7904306a23c943cf800510a223b41c486430bd10e262c585bd0d4a00444e386010cc2191c25485b3200618f2191c29313420e8c0e686ad0d6a1f4c4df87c31f050b6e35286b50f6e26741c49048839b273414989a1082a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1064138037007200f402384fd1f5a3e447268031002a3f0404080cf0092245448c90d110824c2489a8847012a14447e38eb500821f12024c827007202047c88015243e3f02023c03d1c9a00e47c888271f823fc401e8e4d002a00dc4138fc100723e4402384df0a6e126424e8fb91dda01544798e371e3206c40dd91ff1e69011e01c8f91007a39344138fc11f3e016c8ee8fd91195010e02a86ba807b005401c8f91104e3f0435f803d1f8e23b47d6851301fe209c7e086e90dca01447b7403d807a1db47e5403d80723e4415f8f5f002a209c7e086bf0dca129200ac0151f8e010c01e8e4c8087010c7b78257104e3f046c38d8904d609a47c180471ebd00f600a8fc700863dbc01b8257104e3f0401c8f9100da01247af82671f0600f427384f303b63e7c7d6890b1d6a0dd403088bf1dda446416b91dd100a019479a4049802a0532021c8271f82098c12e8e4d057e3d7a00ac257006e00e47c888271f821afc00a8f6f04c609741308e4d1ebe3e0c01e804303b6139c27989031f3e3eb477685130d9201844658eb521a20adc8b38481067e3c6200ac03700723e444138fc1002a3d7c1348e4d007a45fc27384f31f963e7c23c8fac802b00dc03d825700723e444138fc10d7e361c00a919b1f961b94390818504ee39340248eb502aa146445f88c3118a4464491891f06ee1ce414f820b017901ee4138fc11f06157c2ad401584ae209c7e080391f22361c6c48015001601cc036807b1dda39347cf826b1f063cac07482b7055e3ad438180fd02a903a67958233046e0cbc34e869f21be093c14e82de808f1b6415c9305046a00340058339065e24bc86f86a7053a0b7c126404180723e444138fc102a6011c9128f18806f00dc72680391f22209c7e08fd9008103664138fc10dca0e3a020c0371c9a209c7e080391f22232c492804104ae09ac13182690e1e3e0c7b78f5f017a361c6c48f231e820b0c16c82b506723f2c935875f0e423f1a067c05900ae3dbc8eb8f34817b12547cf4081904e02047e04041922a20fc01c8f91104e3f0435f87170dce1b947cf8fcb00723e4401b8e4d0062209c7e085431dda0a1c24940378082209c7e080bd1ede00e47c8917f24023f2c75a80370ee6030e7e387811fa501060208f9f017a3dbc4138fc100723e4412b80cf1ebe099c7c192011d6a03647dc81db23ee04f406140d9817a3dbc4138fc1019e3d7c1338f8305023c648bf8fcb00823e7c37380391f2222f445f91190b5a46c479a8eed039e3b5a067c0411f3e02f47b78279008600e47c89201121a050475a80c39dda01847d64041817a3dbc86085bd0e124f84036821300723e444138fc10d7e09f490085ab21f63c8c7768357022603047dc80411e3222f446388350186010c7af910b1f06433c79a805d1281030e036821301d2009c0cc8315251d01060208625004e053c2f240c1a40209f4791811305aa0b0c87d83570e1216ac77690c10b7a01b410988271f821f5c2eb8f191e6a051c02e80c11f0646240da83150312009c42b804310de442c7af40c1a4023ad406180391f2200dc2338d87030a0aec7af811f041220b205ec8271f8203647af8043027e095c1308f8301823f3c0ad8f9f00de02f40ed80ce82b700e47c880d91ebe209c7e0813f057e3f1c0ad8eb502aa22fc88c8257008609847c18ec31e6a1ba42d68fb9057647dc0a084dc82b703647af88271f8204fc1308f8301823f3c33f80ce827f03647af813f029b0afc7e3413f81b23d7c4138fc10dd200e47c886bf0e2e245486881551d6a04fc7cf828502763f7209fc0391f22209c8e98fc081b3209c7e086e900723e4412e80d9122a487a07ec14d1f9503668688039068901468bf8fca807300e44138fc0807300e42d78fcf00a2033e3f28fb880a3169c01cc03900a23e0c41387491f8101464138fc100a2020637381b71f3d014601c88271f823c646c38d8901023dbc13d80fd1c9a03640168f5f00a21b7c79580cf04ee2a2c11b8f9f00e601dc75a82af097a3bb479a8703024206cc42a40d981023dbc0ad88271f8200e413d80fd1c9a09a478c80d9027e215a0adc0811ede09ec01c80fd1c9a209c7e082691e32070c48a813f90de04fa07ec04509de076c78e40d9895209ec25e8f9f23ae43ec860917d1e6902060408f5f104e3f0412e80d90d823c6407e8fcf221e21bc48a871681fb169401c40d981023d7c01c88271f8203f47268045051a036207ec8271f82097411e8059097a133c7cf8fad0a6a056c436887701fa090a0adc7a1007104fe88785a51f9d03f629b868281c31a7424740818072209c7e08d871b12014414180810952167c2ca80d91c9a12f42678f9f027e14cc7d640d98952076c05e813d00de3eb425a8f9e8103014414193050dbe08dc01c88271f8202041318e4d09de0aec07090e88103014436f8283046e361c11c873508b22a2c75a8fef1f9e00e44138fc11e32020472684ef05ee0aea040c6bd01b2246c04040d9836206cc1ed837b1e6900e64138fc11f72056c7c180fd104e3f0406c8f9f02b63e0c0db8fb90072393478c802d1b0a1b04134837f1ede01644148845107e20f40ba886f10ee077c114824506320d5c1eb84631fa50dfe4138fc10072393413486c101b23e7c0ad8f83036e3c647dc81bf09a200b48eb827b1e6a077c57a8f2300ae) (ReplayFast.packedGroup 6 0x65c2519226871b0554013848d0b650e1e0f581ed08ce11a46f38dd309460dfe246802686f7170c9a042118a0e19240f48663242e046c99e82110ece39542ee8377800218f214cc57105321a5a1bac5f506710d7e95e81930b1620aa16bc7a5075e19142f442998bda0a6416b860306ea0d7c4e040d986ae036216bc5ed0c160b5c33290a70fa2001c1a287c1142d0b5e1a289e68533197c2f686110c060dd414c83bb05ae491c51342d783ce11b423586450c420b5a1bac34513050a6632e8299101a4d7a0e3c3bb1a16217c0e3436583261dfa1afc5f706890d6e24392c4868b10c419c40d98fa2036219cc46d08d20ce219fd43324610ce63df92310cb650ca19ac4991dca38bc93a85910b261dbc29c81a709120692197c431082a0eeca3743258b020c92193c79f10021ca41af43258cca457218dc50901fd0b7e23684690f7e173a16cc499234e4ff216bc41525990b563949398857f143c01342bd8932270215dc50b02a90ae624c8936856f105438987dd25990ad6323860f23f9091612290c912a25332157c7ab11610a66236846902fe1722143c669244d0a0604d8ac284f317f49e142778cf6213c849407988620a54209807884eb4114745825f206909a665e8cc284c32e0c5e6925f17890976219926884b7191425d424f8aca45aa122c61b0c321efc2e3424387460ea41ce8b1a846f10548598712812f01d47df4047808e025a11ac643231e4922114c431082a36ac32184510fc61fa48c394ce8427190425d42118aca4582105c98519210056331856523c90016002801482f300140bc4013800a004a103c0050fd90656002819481b7001406d40ad800a02b20ebc00505310736002873e837b001437f41bb800a1ada0dcc0050c6106de002854e836b001428e41a7800a11d20c5c005031504560028114834b0014230410f800a043a0c2c005081105b600292dc82b700141ff4155800a05b20a9c00507f9053e00283de829b00141c6413f800a0d9209ec00506b5048e002832681ff001415e4027800a009a07ec3d10c6a0922074c57f0d29039e07b8e9281b31f0c00340cf8cca030e325858522b503062fe90e2817b3f7c05e903304b63a2205ec26904ba398204bc8f71d49025682d8785210613247404047914623dc1ec40239a32409c7fa825b1ccd00867b08fc304ba3dc2002c00505e226540108023000a084c1088f711ec2048c12e8fcd0ee23f0a010c023004200142ba82fb05e2084c10887750f021e1c2cd8095027625c43ab937f000a0bc44db89950a2e011a04ac787039a008e00282fd05ee0bec17889ef13da27d42168413012a008c458844f265a1d1a011c0950cd6001417d82f113de0bdc4f6829505fa27d420980210aea252c011809713e22444896875913fe1524955854b093251d44fd87cd13ee25d450185fb074219043fe4097812a4cb40024023812a19ac00282fb05fa27d417889ef05ee27b401085750eea4aac4fd8097140a497c39b894511164a9499680d10045025e40d8a0327d649244ff933713e1025604b80951161025e00282fb05fa27d417b89ed08260bc446089ee812b001404a878705f6274c0f382f113de0bdc4f6829505fa27d4209842d212e252c452865f085a20643ad93410f261bac4ac8213040e084404b92df06c603ec16480f902923d2c7b586c111ca238c418821f0619025600282fb13a60bf44fa82f113de10b417b89ed024650bc458894b24f1008604a8005021603bc17e82f705f60bc401089ed13a607cc04bd3db285d025600282fd05f600844fa407b8836497c39b91ac804b00947658fe304c64072010c005026a084c108802080831e9493740359296425c32f804103e9001600282f505de256c35886ad0d4a084c35a807b1de6025401a898713424dec4ca409585f2263203dc00505ea0be44ad86ad0d6a00d403d89f10f9e02063e0800680f7256c00282f5006a11040f482ef042626844ca823f1ac642e422e93d280cb155c9f440618f7e001a02ad187299901463238665251218443c5868e809305d4a0f400581ce00144d34047842608447ac8f6d1dd209741648fbd0ee23f12021c643120d01069209340807b162c30185e480430c943c380208073105432185fd22c900de777831b1d6d00666ae8ce6802b05b40d2400fa1f60e1a003c0391f22209c7e08015095212bc26084c9098a3e7c7d68e4d1f72003c06080070031003e4138fc100723e4400a84c91c9a13047d684af1f3e003c0038f5e801f00dc7c18015095200e47c888271f8213047d684af1f3e03642628fb90992393400781d103ae3cd478c910b10da21dc77c80c11edd003e01b8f83002a12a401c8f91104e3f042608fad095e3e7c06c84c91c9a01bc2628fb9018205047b791c101723c64007910b10da21dc77c8f350bae14dc8ac4037904e3f0401c8f91002a132472684c11f5a13147dc84a903b611c200ac0391f22209c7e0803d1c9a011c7d68015107e434489a80c2802b01047c18827007200f401b804709fa3eb47c88e4d006200547e086bf050e06e47768f35009201647b782130e120b5c94b804304ea3f2c7af86e5066a145438b8eb5122a004c437910b1e3101264138037007200f402384fd0a0239340208f831f223f040dc8f350bae00c400a8fad050e3bb404b8d57036206f475a81a710a5)) (q (ReplayFast.packedGroup 6 0xce01c801700662f0c52a83e9170100ce002803314aa105407a8c7f17da19141dd92cd116222cc45b9097129624fc44294530e261cac39882f31832022486c92df24f64d0407986eb0fb2468413840f580662954069c37916b500ce5e18b910ae2191426e866514aa1054225907924de22cc45b88b50f3e24fc426808500660eec32382f30c1e2dbc04480d3088a03d4077820502ea07140ab8485090e16da07ac12d268604a2069cb6f0fa22eac76883db0f8218ca019c00520f222d404288b7109a19144de8bbd0776010404581c70aaa4de4252812d028e00cc06980f502c2002226ec42d1721005e00b8bb489af165482944678f562f7a1f3c8211d6d011e02388a2802f00e426b846710424cd4177801596b6197c21e85070cc615e43248a5517224dcc434895510321d64955801507ce168400b807521b6009c26c859503da00042a044d794aa2f0c26982ef1721134e94882f51701131628385790c9219940f487511d7a49749cc80e3091600041b78839034e4cf2252c08b28a100e601c8bc8864324fca298321223512162db85b5090a16342c781d7034e0694a0743218c3a0c821aec65706ba36aa24ec4150c864fa2249c75923d10b56246836e80732b5c5e582d514aa124c01c44958cae1272249cbb50926105432190791b564fa445985ed0bf615442ab893f177a0c9c5e1449384062e4223ac303241d0b565e482d5040600e216acbcb0072295456b84750aa2155c2ac82f517022f0c5de85fd0836141c16a86d488eb195c321867911f624fc24982f51722190c32b867911f2252c21d88170f7221743ac88fb127e2e042fe92c325223bc45d58bc30fb21f741e081af0ace479c81e84e5207500e652a847500722d146068cb7013632541d68cc5082a10bc32f838106f247a44bf86ab195632143ac8175116222dc84b894b110a43649a080ef0f720bac85d8c3f047a0224136821b05ce319201cc4c5179611d424a84a5058600e44c084d305ce2c12269c0050c8610bc9ff890724de22c4361872d1296533c93d878f0dd6242201ccbcb08ea129401c84c588ea2ed2193c3270ffd12e6002841b087a190c33c885d11f223ec4a5893f26823bc4400878f0dd61b0c3968908894b195c3218bff15d6105424ec4310181125652a8bcb092a2e441bc8bb4892b190c5ff84150862241c9f487290aa2155c2ac8c090a0e4e64603447588ea2f22231c4631e99124e8618b9e88eb0bbc52a8ad716b62f2c23a9373172111d684b8474891310f40f3937301ee0a548c987b910cd1206321870b0a3511e6321834488eb23e428d4471847e40e2236d0271ff63fd2235d283049a01dc63d4469a4b6205a00dc6650882107c40f801b0d320f7a233c6490af24cba13cc3bb04f1118699d845da6ae2412203c74f0cd61fd40f490b70a0e159c87e94aa87d722c447c893d08a213d43f4948c86c748747239212846710f40f3909712960d8c45240198466439c00c43e5882a448422b907087b31f44040437f8bda0dfa0ddc41f03750e36068872912e10e1e2c59458867f16449c342bd8a1a1d1420342498c0e072a0fcc7db0ffd072e326838c82ff1264283856327f5001619f800502fe17e44d88643139e19044dc85f1029e2702002c38702fe17b42fc85f11362270415e856d0b163b942df8175031e06640cb89891346196421a80050396189c28792c5090e009a0e5c1e70cce15b4236846b0a8e03bc43581f8800b162c7728197033216fc33385e1039600149ec8f3903da143c9fb859c8027162c15985070492004c881438782fe17f44b7437f8c5e3f921bac4a31dc90d763ed881685b3205c40c87b90eb20b621a2c70b0ced0b7e30393f8856b4c6428385670fee00041e8814d0c0a120c24f4299a8be497a0bfc17f13820a644e4846708d20ad432086431372273c3fa82df070e181430389b112de1564269867b11aa23f216fc95d0532272415a8643139e1fd432089b902fe2704233931902f207b40f58d6b020e0dfa15ac2991392195c236846b056a0b7c1ae834513110d760f783d885bf0ad44d482991392195c0bf89c108ce11b4234846b04a619dc1f581e711fe13844c488d70eb24d344b784d313620af42b691e71bc6155c4dc42b58532272432b83e5131205fc4e0846d08d620441298375056a0eec4b742b58cd2064c8538d4706ba268a0bfc2df131205fc15a8e2d13450ad632d846d08d20ad2082c1050202009a0c5c441031505fe0bf896e85bf0b7c234824488b3041495c43e588da11ac1a2c1e704a505fe1a2817f131206044d1844527350dd6236846b0cee0dd447c83e511551026222897c87fb190c36590c286df0dbc829437588da11ac10a83eb04a50d161a2833e86df163c0d243458b7a0dbc1a289a886df11a423686550b92432447e86770c82190c4dc83f3139d0cfe14c89c8867308fc1b742df88120fac19c42b5886e1f1c19f429985320ff415a89b11382262421e837485330a6422c83fd20da05d44e082df2192254410193eb132d11661fe865b13811026236846908d6196c3df88e887ff19242bc868e87fb0ff414cc29913510ff641090f687bf192c40f869087b325744d4932b13110a6614c89b907b20dcc2f68345868a27021ecc60306e50e3e0458874870f0e1c98c403d8cc200f21c6c5071d7e162c0f681eb071a) (ReplayFast.packedGroup 6 0x18bc3dc854e8247048c34786998c9e1e2c369468f824615442f6800103d24c64173858b0cda208c560868322e2173e3dc84a38bf2173a091c5ed03d200042c586670d1e534c0c992270942128c09186670bda1a3ca698193244e128c250858b22e219b441186990d1e17b4a69858b22e21ee417983fe8d1f17b400081e9263218bc3a7864f084a203c3d787a903ae128414381a303260f5c347462f8cda208c31786828d334cdc3e481110a86075c0c281550f1a396c9ac462f8b1645c43dc800103d24c64173862e8d2f17e4556468f9676090c7bb4683a58219761eb82431f0911fe306847e897719e425d851d255e2ff2319ca9d153629842a984de8c6328cc53085fb05590ffe21883ff0cae494c4ab88bb0df61142317cac10cae494c4aa8957115e22ec33c866d0aae09a483c8c78866b15b424c8667066a056c08894c08c5b425c4a584dba1b2136c93d462592e63012091c64f0c7a193c286850f024605542da42bd857a048c4074621885a50022f2c1eb2861178e32b867911f24d2c5ab45cf8cae31cc99345c995462a5c531842f28010ffe2e483ff14dd17261d5839f152d171e1eb82431ef116de32c931c8b5b090c1eb8f768487090c2d6447f8ada126423f45af91f223ec84b893f12262fcc8618c028487090c1dd83af163116b61218b27076a32222d5c5fd1455167e2fe8a3a8b270e7c51a459194821aac550458fa9a62af42c744e3a5be49ec0ba84e28b1f195c33b890511764b0c55182291555153e4088ab30a9e2a622c6cdab14d9160640894ad151915fe55694431535096e12d82748af30c3c3e587408667248433d401d803a0cca2afc43b274d156e3ca8352825f19ec427812e8a9f1e940d645398916431a032c4310cae19dc6d590e3120a104445d806526a6309a28ec559195d13d628e862d09ea47e2299c5910f39147677285eb0bda14663dc88108a2b15042f5450b920a22ec5e884548a13155ca4445018822512a0c7c197031d13d63ac85511e0113be0cb85e300de077a272c6671dca4ab42f044e38eb247aa26fc67909bb0e1c47c44d58c0a0b62032cb1f164a105403244d3874e483a0c7c18f004d131692487c1073a451a23fd155032e38ba231c56d05b10ffe1cb8a7087b34aec1fd8193270606e219ac56d06690aee004940b018d09fe063881d00110736924827f276106de1d9821b08c5031e0049247018e2f22072c5070f2e06da063ca55176a0f641ff81cd0cae0aec004874d0ca2159c98d850724ba012c0729151018e1d942a484310e9a2e04a1788b1129649245d58b5b0886226c9cc90c085772e042098b9112e62d6a0e6c3ff07b22ed432b81cc81fb4e541e880fd1c8e0aea0e6c43100121d343288567263619ac92e804b22a24aac3ac87630ec220640e68957043e4d721ffc00907b22ed452a82e70cae101c5c88b5b12e6531410f43d9976a29541ec83711786155ca488b8087b32ed41ff8a5505ce0dc41ec84770cae19e49f488f9120a087c4a588bb299e11543dc94b3072a1b72233c7831f5d0f6623b83d887ff2ed452a865707fe0dc423f821308ce19da23fc431120a22eca17845507762c121ffcbb514aa0ffc23bc55717850ffe1ff82130cf6119e2fe8b4087ff241445d827908aa0ee41798af6843f10445cf40f3843e088407943d986e22e445ad80f7291100160c4885900090dc63208bc286bb1f0464e42db8cbe0f92004c00917950876489909711f219641b840d394aa02060758051843a3ada004c00905de0204004838b001229545c884d3178500265da80090102014416d82c3040626f45ad8017178501465da80810012295402880d3172102065e48081040b10c420a84531162252c1ae847e810302041778bb481e703cc10243638c8619e4865925e810300240408bb506c62f2452a82f51722190c5c08b5b083610e407b89132566218c2b385ed0bf224fc1938bbc87031f0462843639c5a1f44a59800684b709ac7314081976a02045e48a5504b62f0a16ac7c118dd02060048bc914aa0bd4075821d059e3aa42ab8e2d0fa2020465342cf8f163ada12dc25b11f2425c5c8891316b508765e180d5170100ce32c883b122500265e5800915ad005e32f842f0c8a1054483926f08a61cc439588b11296494c93d86eb0f1e0d8a00ac3d91655002600b80390066002400a821d08620b3ca17421da7fe119c458416188ee1352004ca55002e00cc004820305aa10c4161841508a622c445b88b5212e252c44280850eca0e041f48a23181243649a092df01de017407887b902ea05dc17590bb187608f404483b704e209b43ef821b043a4fb40b08004870310c420a84531162252c62f8a0d17be191493d9341120e49bc39086eb0f1e1cc41b1c75f124e121216ac41505aa0fa4653838118110b56628838117bd0b3e45887ab16b500ce1738008802b080c004c017007200cc0048015172104a61578452802b198c094801507fd04a6283842d0af241e445888b7111a21345c0812922064e6406887290ed104a65c082950cca07a42bc864914aa00045de8839011604a4077933d22c20d8c0d341298cca07a416781290eb2034499e82d521b5002601980390af219242628015221900160028008894b00144194485800a2362102c00511c9071e00291ae838b001434d40f5800a238a079c0051061))) (q (q (ReplayFast.packedGroup 6 0x159c3a8866d10461c1c85b40b380c6181c031860501c6003403181d70bda0a2421088ef0b1e0c3c32b8677120a22ec059822d0786200c1a540b388aa0ee43934063816619b41b580630cce072a076c16f246502ce03180e3001a19b4a63851106320a7c7dd94d31d9e120c1a4923280c70034031816f261a03b4179858b0f72075c7dd8d8b01c60a24210866709de06140598f710892051424c856d08fe1d8c85f879503e216d48848520828b2a3c0148145047e29d20c2d2c107fd03b60eb800d000e3eec07687b50fb63f42031c0e3001a19b41b581d71f76534c0ff84a91b16162c24c88d11f4209547b891331196234c437884300c608943e587c9070a15e40c286e0844b0f6c7c2947b0b261c9a0ffc0e303ae3eec43094d283af3ed4006406386320a7c12b822d1ec208ac11280631f261b0472784f11f8506e61e283f6828b2a942a98aa681c700340a280e283431ed429c41458cda0daca62842881c70b9c07140ed8cce162c2f084a1260e075a071c66d01c60034a6288231b16199c1b58ac10b1610c407685ed0c0a4ca499d82690f7224147d788bb028a0c3c0b885eb02ea19d41148b5e82e3199c21084a10a5e16642cb833f06a608c40eb4145801a53140718ac10cda03b42f6933b11f2425c411860504d210c499487b90cce162c0a285eb02ea19d4179850a828b175c86b8f371ee20d9c0a240eda98a10c432b866d104603b42b692af1f5e0b642ab895717d64d2460540ed8cda208c7dd86570cce2b042c580ed0cf223e44a594cf0f7205c488085e10332068486b8f7081db156485780ec83433eec32b8faf1e0219e429b88f91dde0e1c16485f917d105c633688231f7610c432b8ac1167619e448288bb0fc6525a071c66903d20034a6284210cda080c960882306d606842f6860504d23ebc07185d9129a08040dc81ff07f608bc0b885310b2e0d4a134c66d0aae36ac13440e38cf6241445d88f912962b04071865722422e220d0c66d298a208c334858b1f760ffc1c1856d093223448ba819d03420afc3da87ad0f2a069c0da849f090e069215fc56d08423f443f28fc30e321c743e783db06261c8c9cf82bf0a8d0ffe2c5842102de1bf40c992bb22e206e414383fb045e1c142ad43838cda208c7dd8ac11676173c7dd8b3b1f5e178486b85350a6e3dc47e68eef059229da1a4c3491f2613dc7b0414596a6244c5c440e3a0f211541ca92c3276e2eba05ac5f9178101963218bb880771234071852c8053195ca45400d807600a40068065255e2992032c66d00761814014800d0ada162c46881451046199c24c85e105ce3e843dc84a904aa3dc4032835703320e0c8cb88f11f09019632e83ff016a1c7479c400d8ada18142c588d1002612642df81a30d0616b41eb82430b8e0cd42cf800d090e4f6427c8f73287e1de447b4029807615b4302858b11a200a403281458e9e193c212880f0f5e1ea40a2406580761814014866d0ada162c46880130932208c7d7855709ca2d62014c03b0c0a162c33384990bc223442b684a905ce16fc0d182550d0616b41eb82431ec60cd42ab8f75226600a424388cb245a3dca01dc0650076293a091c607070d00ee032803b0cce048c3a7864f084a203c36987af0f52069c0eb84a106ca147425141238cda0004214812300ca00ec560851d0cf623ec2d7893f05ce31dc8618c688247019401d858b0bda521c091874f0c9e109440787af0f52075c25084e482470194336803b000210a4a4386590bda2b0428e84de80cb019414481230076162c33385450e9e193c212880f0cae1ebc3d4867703ae241425088bb0afe14642e487cb27aa17ac0ba8431288618c228cc2890cae19dc48288bb085614622a2c2890cda208c32b8fbb0cee10c43038905117636ac2c84519a802292a032c03b0cce01943a7864f084a203c36987af0f52075c0d384a106ca41dc251c78b0cce1d3c212864f101e1ebc3d481a703ae12842c581b5028a35cc2f5877f0f9616b2032c66d00020194214d3190727208c6c54065824619b44118fbb0c0e2b04179806486cb141c2b385448247048c3a784250c9e203c3d787a903ae12842f68667244e1b4c01d878b028b075c25081a70cce06d4173807122a9048e2f6866d007600044118d8b26322b0409186570c6617e455d839314cd048e3368823007600046c593190b16199c0918ac10bda17e42f141238cda155c2ac8269191e0e4c60240ed8cde155c63c85590c4900ee00081e9263200ec09180ed0e9e193c2128699101e1ebc3d481d7034e12842a483652582171c0a283d70486169428e8f7d1ee6144c55740ed800207a498c858b0cce19b44118ac10d06181c0c99171244e1ee42a7851d0cf641ec47c8537129603b421494d8824700ec00081e926320b9c2c586670bda1a5c28e81230e9e193c212880f0da61ebc3d481d7034e12842f087cb0f1605162a483650b59048e34b85ed0cda208c09185190d05048e560851d094500ee00081e92632048c01d8699028914663dc9170828b162c336882315821a0c303851922e100ee091800103d24c6431787fb0e9e193c212880f0f5e1ea40eb81a7094215241b292c10b5a171c1eb824320ee16a42d28f751efa3dfc7888f730e4212ac289803b21aa05121b2c1e906c918be091800103d24c642c5866d10462b04341860722e2) (ReplayFast.packedGroup 6 0x2dd20acc43b15bd019e327835a8087104c20a8c62801b07fc00681710086019c5e340138c0a004a021c511008500761a1801c81b316f406c41538fee20e2053c437014d018e208806282970fdc15d401f8866007a09fc42f12fd029e0c082e8810b0ea42f3400d8296029c0218171001a15440ff83bb027e2d645dd8659171e0214043c0ef02c502162fe89b50c9e162c32c81e70776199c0da822316fe104ca41807912fe47a489b88b1116a0c040a4817b0eb21d743ad80f912964d2c04285490a96533c2ea84a10a1a1eec29980ff02a61ae438d81c5173a12940ac80870391088e212874f101d06d63d487af036907fe0218ad4829700340b88043014e2b545dd85590296042c529414b88624cdc5c78ba908ae49245bf8957298a22ec3558b9c814f010c05392af16b104fe216842f17d5029e0068551014e13dc960822711dd010e02181710bfa190423040b38776196411140a78c0a02ca021c00d0aa62b4c02192af1589010e320800d0aae154c0b88551027e195c021810b014e4cdc59f83e51651010e1fb8a41145e010c51840a7893210c4333810b1e8a151c27a87590a1e056c27080a70bda1dc427f413f801a154c5698641001a155c0b88551159604fc1fb82690a1504fe32b843102164cdc0ff8f450eb21d843b1814b103204fc4ab824328fd0dfe321837e842b190c20a8214889310545e3437f882a030215ec659129e218c47d934124f64b7c86c86770f721d640ba80ef06fd05ce20d873702e502ce33384990216151c2878f45253e056c3b880b282e32ecc006855102e2154c3208bb10cae0af42fe834b087610f45f3434b8cee23e44a584d4857b4abc57242b7a5661384077834a82e305c45d9426983460d1a0b8c00d0aa2154c2ab8ad10c8219a40b88a8d155a10ec2fe92c3093207342c08aa30eb21ee40d1863a82e300342a98ad10c82042c99b817102164cdc006855115a219047a287590abe07362fe84e0827f108c09f880a82e312fc64c414b887609a4256400d801a052c15e81cd02e22b2c22486590cf223ec4828029127e22ec15b8b94889311245f842bd801a0af41a0c641171d0af6006814b057a10bc56586590cf2241445d86ab170e139420994c516e90af600681cd169d052e5c5800d801a09e40a586411765052e0a584390cae19e447c909703ea05d42db80ef00662174a1a875905921ee452791eb0aea3d9c17d8f22836b069c0da414b839a2d52006c00d013f190456a400d839a052c00686590cf200cc3aa89051176520c04f8a4105ee2c2204fc14b039a003415e842d0cb219e447c909703ea05d448288bb29065224077803308fe2bfc04f8a32857b196433c89051176188204fc74f084a3c0401486670aea1d643dc8341013e166c15e447f8cb219e448288bb29065314564400d95d2190432b8679120a22eca41800d15b9052e0e685bd0cae2ccc57286670c8210ec42e943503ce19e42db80330eb223e447d80ef01f628dc2ba9097013e3f940fa934b0a0622a43c8814b0bda10840c4885b0b11003617b800c808710b4021445594fe13bc5484449886213a20e6c455089211fc1fb8431039a29fc518841309c911fe0859337159617f45c794b11711073696081cc88ab11fc22492c107ee073422a86410975115632b842d08a9142e51a8457145d13e65648457159d11fe0859337089209e456a8acf0f8219040144449971611fc96081cd15462abc219844888ff042c99b8ad11766190423f44f78d064b0411344ef8cae0d8a021c737008513a620a84e58bfa0eec3a944e399b62ee222bc3a32492115c26fc41312850a6620a8298895b12642ba810b066a3cf4059447f974a17f4210c657095907361fb82270842073426f855f0c8211fc3e09434839b108464d81cd1665108611383f70842137e477865c8853492458044218842524424e8428897709e451d44a396662c349488b3888ff313c6508c9b252231b222ad0ef0cf2104c4829357145d11263e08641286910863218641084110a613c8b08884309e45a143ff948228bca5d8a3a844f19b43c094d507ae090c1fb82ff04ae1e1c3c587750f0203ac2d68f7b1efa3dfc75186e5044e168c7a691531ee50b6686b82d91dc90fde17a800c870b534c95785aa87071ee4a1a434b8eb23d121a4c6350a290cfe270927b0876297a189c43f0df10b6686b94a8857f1fe487642758c9a122c2d942498cce000412442698bda13820c7c6671a363c8c31d4145831e051212dc199068d09563fa864f1d7d08c62c5855c845f252c274422d8b164b4c05c822b80d601bc91342258cce09220ffc4990a4107c613a825b1cce098c81341d78c8619045a141cba1ae4a0c91c824d252a4cfa0c2c63927fa00020b8c6430c82320a0a2c60d11a1018e20c8bb8801b075ca01814500c60614532865903ae36346c58aaf0512003447792af087a2ab42a986791f5e16dc47c80ef212e252c1c393410c0e1ee4271858f061e05c20c2c1450512018c00692c115464b0c2f685fd030a28da0a2c1d72806075c00688ef1582018c0a28657097623e484b82e71716244c5aa414583ae00344778ac100c64b040a285570a3a326c30292c307fe17f45994145801a075c96088ef1582018c7d7856d176217e49618ba481c7193c3db40b389f2011427f406385ce018c05994030a0e)) (q (ReplayFast.packedGroup 6 0x2b3a14ec64505390c5e1cb830300f10ba6a24944285a32cdca6e8d00859308cc45842bb94520354564429d885a259214dcb45220a2c4a13bd3f1165d019e44888a100cd06b62f98657086e1f1c0d6861b2651090e21a87c310c906b68968181053905ee2fe8344803b00a4006801d02f60dc45608431035a531412a83bb21461b320d6d4dd173905ee00e8029001a0aec5e1401d8052003400e863f0c320dc45608bb30be6107ca0b940b103a202c5ce8b7f0f3e1efc1da84170fde0be4498893316da252c44c821b08d100760148277048605ec00e819fa99223ba00ec17b1766073447c894b0be607a4220841d178e44b43df93eb035a2ea45c7879f061e0f04292834d033e4e7c0b4801d0536009a0bdc2c9176607343df88fd106e17cc40e841f173a0ed40bd42c9978e0ff45ce4277848600a44948b58848700340148bc2845308fc7a541cd8caa2472059c655039900a6114844b0c82003401482290c820aec13b8229001a2954059864105a219041218381240a2042059c229001a1904168864129064cb45ef9205016509de16494c504ed0b26114800d0592190415d42d1917222bc27542c98862195c1bf8bca8053047c2ab80c70f7e00a213bc2290c82003415d8277173d0aee2f987bf102109de3208411092908a615d8277045203ac5278b7b057f155c06a81b5836a3ada15dc00d04ee08a406386410cae17cc33b88f912964fac1738b8a853b1f1c926422984ee0a7404082f5045203ac40e87250c82107c40e82f916c2195c2f9867711fa20dc3df83bd02f508a6320822905de292214ec27705ea02042f986570c8219dc47d893f053a155c52382b7a4be296214ec27701020bd417786570be6190433b88f912964fac32b8b7521e22e52040c00d14aa09fc0a5808084f344b413c40618fa2018213bc2f10c8200342fe82fd04ed09e69f58be484ef2ed41138b8a84d34fac5c542298bee089e3df94ac83f310e44b5400d801a089a0e4c4150862195c6d5822907d622cc4a5893f03f2533a043c3f920e1003613481c90256294c00683bb04f2154483b82030eca2d647a28659010d09a60ff812b176509562098b7e84870eec209847c844f04ac56a422388261044540412b801a080c111812b1589088e09581ff03920fdc11185530aae4abc51c42238cb2190433c890511762b2447a8ad082fb155c1b1412b839204ac32b86410cee19e42ab8384825707241fb80eb02fa290c2ab812b02e206d63c58ea882fb11740e4866d03fe0dac47c90970cb205f447d893f129619040068ba5087a49ec9a092df21b2110c2fe87590f7205d407782eb2176088c16881b50f16089c2a9855706962ab20dacd8b200e06d2113c2eb0f161e1c6b98fa50fc21f647bb8fab08be38e2111c3f709c507fe177800c839b0dfc5f141c985e200320ddc413169906d61ee8f8501320ec48b1419d88664a020bdd2610fdd05ce2a985571509019e1d28338809310eca32400d80922e3c0068049036a019c52986670c3a186431f83f715822dfc20f881d282e434c2c58295173a1cf420b88ad03762ea43e584a10bc2181483b846680cf012456a81b50092294c32b85fd258619dc5d488f9212e04649608b58809306d40ce80490aae019c0bd8a9502e628c20bdc1b5033a01242ab85530aa2019c320843b0392290455d84990cce10ec2fe81cd295a0adc96187590f7229b40bd8aaa8393195c20d925f0e6e24f436a894b0bda118ca69419d8092155c2a985510c8206d41fb8a7f150a28bc21d866709320fdc2fe81cd295a0adc96187590f722974541817b830a3d149fe914303d2068c1a44049809206d41fb80670c82003432b867911f223ec49f819d02f60d8c2fe8b1682f7019c0da83f7009205ec32b800d0c8219e447c88fb127e067406a90f1162e09dc17c8c1c833b252c9248c49188a4a4c21f8c4307820c3c84f92c117b105ee22a8a94825705c475b4049836a0fdc0338641001a0674024817b0392190432b843b042650d447c88fb11fe1ee44a5884d08c604ac0ff9291016907fe2fe84288393199ca6984990b1610ec1c185e082f706740e44049836a0fdc32080eb00920e14019817102f615b4754419d801a06d403385ed033a0fdc0ff867b11fe213447d8641295a1ee4095822325224202095c1a3266e06bc077812b170a24fc9498b76844719042108b7883ff0fdc32b8a4721e229620cec5ed009319ec47d893f036a0fdc0338641009200cc0ce417181aa2d32024c1b50cf623e44a59097001a0fdc03386410cae290c1ff833f009243640be82c9149a10e417c8f230c0205c20e4cfa30f163eea0e2c499009106d617e800c833b2d7c92f8b4c82f717e42fe8ae682e323e401a8f230091019e006806702e2154c2ab82fd14a105c6006881d083e193c23390d282b717f42fc8b0e80cf1264006841f103a15b4033815b0bda193c869880b05f20bf43be81b527e613fa0adc64100ce126432b867711f201240ad843b169d056e32b867711f2252c2b684d480cf056c006932b07ee019c99585570ada190432b867711f2252c0b88a4882b715b4006881d1f5d019e2f680668093252c84b866725624b7c9a086350091019e2c59175068e193c20f87f503d211040ce81a304aa0afc287829d02b610342438067062e0cdc2d84171887613520b1ca4901aa) (q (ReplayFast.packedGroup 6 0x49b4153831d11160572012c39505e20bec17e82f7003e0d0c1db80950862010c17b82fd05f60bc40128141003e0e541a183b7012a10c4626844f116e221451e807f04363d4c139882307ba02c40ed835b09964052012c39505e20bec17e82f7003e009438687890f0e1df43b8907f06860edc04a8431189a113c45988b7111222141ea835707ba06c4021821b1ea63964137823d005612dc261900923563ffa021cc6705ae3182015c11f0436407c72c90211fc60ef402c86ef11b6238443b8843048e024c01593cc804b0e5417882fb05fa0bdc00f8251004a08f4791907306860edc04a8431189a113c45b88850086160c3c5835b01be086c5c140df84de09b425e90088087007c1ca8343076e02542188c4d089e22cc44488b112963c8c41183dd0f1a0b8479c835b1d0e181c0a180d10086037c9188c6481bf0ec406f409598ae086c1a4402584a20bc417d82fd05ee00948a991670aea02521a4cc57069a32ca04ac01f104602543c6834906b5009600f82f705fa0bec1788395104600921dec01f023e086c7a985610a2e0ec21a4c34909f9094617882fb05ee007c3b6878325ae0ef4791825100e615221dec01f05ee0bec9358781072a0bc417e802481bf498c06f8c6a804b00941dbcc41182630cc61e829918350ec620b821b0e6e32e41d88c868087318465980431902086c1d8c4df25ca4f320dfcfb31c9606fc78b43159d0a422c131902e85a30c541688c3286b732fc62d8c7d19760a74658420f991a083c1a141d383a63d4a1a6cc75197201ee14a807a8687325c6258c9318d60a64646433797c20efc5fa431587620edc64641d39fd609047f3401f85ee007a0ccc3030685041695e86fd020903ee4b48ed1204a074c81840af83ba02bc397401f833e0bf407d8c4b003e06c462b841103320bec1de8c130d0a31920ccc33718ad03ee5d082fd003e06641a68315193e03ec1ad920d07f10c5600f8199284e0f6c3a6857d05f60f5418a83bd05e21f447818ff3043630b401a8c1a87b706c419b434d85e20d340cc8c0118ea0a5464f841707b50d36178801f03320d340cc8c7105d22fba18ad15328d5059e18a81671d350fe617d8c328333007ca39801f16ba06641c2c2f1172506660cc8bb6868720bc44f84d28213199c2f280da803f0bf45c18ba1003e2eda07dc2f118e900d620b80fb09bd007e1a1803515b20eb45d6801f0212111c181842b288653743e088b1179222749b5934e803f0c0c1d684171726007c26f4343976e0bc401a943b070900d617e82f1006a2eda168c3ad184900d617d938d006a3b34168403585f60f749c6811f08620b449a2844d11622d749b287870f163dec7bb9137006a09041a142d1800a2c1c5918b1505a2137ca6e8aed11622d1484b894b0cce136a168c2d116450d16058834487b7079c32f88ac85930b24a4143bf84362f521c6d15324d614aa152d375071a0a921dec7f504490ea60818107004e036c2468526841f0ebc10743a5852a520c9729374870b2e4c18b8bac87071f447818006866f0bc45c98005066e2e0c5d68413274a1f04a3884df179222c44a5934128ea2d721c0c15503bd0dc610d8c2c869b10441d794dd09be22c4459834d0c3e32aca3a8bf8869b079c0248bac82cb51cc5fa4101820202bc0b281dc866f00141a6800503320cdc002419983322e0a1b1cf530a2e3fb20ccc411075e137ca3888b11792252c0cc8667282a4d021adc65b28ea32da1a6d47316b90d2e21894608693150c0a143458c2607921a1cf231ee90cfe04e802685770a5415d4337a7ae2e820b2c16502d6009a107c3b918490836106820f11490cd61ce922e82b310f40ac40558f4a106402a42dd892e48c215dc07b24ee24f200fc01f11610aae10d87bf1d8a19ac9b1400595b20f8c002429b812e152a06bcb3f011a2bea04cc7bf15ad0106323932e800b00141738ad9000a010406e8b43162215c414d8b3280832b4456c800501ae0bcc56582ab01ba02643228a2920f222c44a58431120e1ca4a5b879f008248c40638661158a2b340f485710c060a2c1df858b21364dc40b48335034a00045698939266e15541ed903e8557037456d4099813225e400b8b1681330aac20a8379145a4f1c1dc88b128e2026406342ab94822bec07b86ec81af0bdc00240998c060e1a002cad9000a2b545688ac9248e0bc451483e915b5001656c800501322ccc218924716864ffc458894b0ae2035a04ccacb01322c0c51b92470945026604c829d159102665648a2901322b6c325857105ba0aec07594831da622c42aa894b15a64fac30480c68133206c56d400595b2161404c800516662c4414dc43120f222c44a580d7a46245cc5a0400595b202642c280050c8a035c5868afd082a1cdc2188801127a25244a588bb246241c414d92c11615035e06b82ab22e62c12155c0d9265a2c0207dc61f1161035e14e8ad0800b19140028b0d15fa10c44b240059592106c39b8295053a25ec57281e70872497c49e8945212e252c11988a511164b7c86c92310556052407d80f901ae001204ccad90132033c56d409995b2026456d881b11de2b3204cc58501322ce4a6e9173168d0266562833710360c6417d833f0766026219fcacb06320f740f38ad115922b1c03c84df04360c044588ff5213e0fc4404433783ce2b445648acb062e) (ReplayFast.packedGroup 6 0x37c5dc42618a0e19ac21d81e90c86106c2b393c9056a06445da80fb24621234487894e84a710ec18792bf0dba4c9407787b9047a205c85082ca83ff0c9c5d84099812a02649958ad10086007204cc09503fe094c04c865714520fcc0068ad515ae19042ab93eb02ca12ca12cc3f30039094e0ff8ad084a317c425993ea83ff0264072d3b90039026604c8ad10132039207dc1a51d2903965dc8643003a17f425f8251174a4b045da409983d2039404c82b503fd026622080090876195c0f48a2915b6026491881650c8625444aa90c9115e19cc2a8855715aa19ac07d40e581ca007400485f30cae11040f487bf27d619ac2b38951219203ee10081750b9a064407d425183d21efc9f594ad12a2186c8649477092219ac117c56703220d92072c66901ca0072113c2b50071010e2be81e90085083e1e68d5c83a703d424288a70a0a094a0c2c1e90569004e2b18013068d03ee248836481cb07a406dc567263206440c24095812a03945c3409581ca025406d80e5012a03ec085c01d159903ee216857d03d203ec56683bb0cae042c335837d02d61d6420791e881f703ec0e941ef8be2089a06dd47528e60bec17b8b65173e2e5c5bb841301b5074e085866b0ad20df45d18acd173e1d64321882481f719a4085856905660df45d18acd17361d6432185fb09c1039604a80e503a6083c0808341171e2e241d18101171249243e08951106e07bc5c887d10be210843f885510aa62e3405882fb01462d8c07d82631d21083e0e981fd803a2b2a0f9c7d105aa001a0f7c6070209074e9dc81d283231d8c2838153034e0534245938081cb039404a41658bfa17c456b40e581ca0404a3a816505ee2e045bc93eb0f7e0e8c4a888a112d20bec0ba833916c10596209845717561a140b24101888a0c3c95f83c5032207f422c810082cb0bec5b340e582ca5314072801d265a13e2072c165084603920b2c2f7085a0594006801d15aa2b6c56482dd15ad05969c7842d0216059474a419b833625320cac41327990396328933303d2042c33580e482d719440729332820b04140b58105032602940ef41658eb2114c11788b0812b02545c3809503de05940a58407068206520b2c66b089607a40f98b75082610c422988b1129648c40b241f39596037c00e41ef812a074e1028b94812b074c04a8a4a83a702540e981ef0296101c5ce8641032b0654a6541ef88962ddca4188b11172252c45781ef03e31b3406341ef8fea07a498c82131739075e3218ba283a702540cec2051745065647c894b0d99063e225815c82cb038c063415d8be2031a04ac19f0129037e32884232796212c99980a301ca00fc8a840c59046412a04ac09514b20a240e44095812a052c21692310be21efc4aa8957265222bc45d8ac1234a230428385510ab2031204ac095085a4e3c22988b11296037c366800881bf19ac0c9842d271e114c458894b282a533a04ac44b0cda10b441180df07ee057404a801d03ae072456d40958a0e158c04a415d8cda2cf430b8fba81bf19b49c784531162252c06f92310071037e336844b06d607a498c800c81b70e7c1a540c5a71e4ad404ac7512731024e3d287ef126224cc473893f25f9016e18184171166016c44c832a80f706540b380da80b722c445988a5127e0a82024d1670719008e17e8022804b3d4c93587b080472e8401281e9004615f4021c64d021619ac0a992ab0eda069c245925c80574f34a1282a6804b2edc17d8b71003e0bdc62682f100460eac23e88b11166425c4a58889004a319c6438c0f04360a54152862309b5009617b8b83075610c400f82f7189a11f445988890046086c1c28295279a5094190402385ee0bec17e82f10046009400f83b7265a148a012c2f105fa0bdc00f80251896010c62b4025804607bc17882fb05fa0bdc00f80250686148c168816500090096011932d003e0bdc17e82f1012a0eac20b847d116624fc012842d11622274446821b05f6008c015805b195208fc181834b009206741b4846d1982367c3ac81750f16063a02dc417003e02541d5847d116624fc012925f195a35940244043988e10b4021402b872a007c1a18095189a11f4459893f003e0982012cc8724be3202011c2f105f60bf417b801f00561e1c3be907f004631046098c25187a2f5460d81f3076e106492f873703ce0a5449e9277203d008e17b82fb005641fc3b8877d0f0e1e2401282f105fa007c02d82d100f6001412c8023027613c404e90f9206e40b48148ec90a260a8c6304023804646d4782405b86863fd404a821b0862010a015c2f105f60bf417b801f005631046098c25187a2f5460d81f301be0eda015c2fd05ee016c0158c4b0756315a015c2fd05f6016c00f82f705e200ac107405b80b60bec17b8a3d004a0bc417e801f068602540498f4c80b70bc417d82fd05ee007c02d80c51882304c6128c3d17aa306c0f980df8832497c0f382ba818b01ec133826510463a2a03dc3490756325c6258c9300f631aa02dc02505e20bec17e82f7003e0d0c1db80950126016c3c581f120e63fd202dc02505ee0bec178801f05fa0d0c1db80950126016c839882303e1024e218801f0436010a02dc2fb05e23944791811f1fea3fac7298f5303a63f9c3c0880700b604cc75d8363018900ae10d8417075632cc63a8cb9180210ec14a873703ce))))) (q (q (q (ReplayFast.packedGroup 6 0x6065e9867d186103065b383a316d1025604a831905ce00fa04ac0c10be2025413b40c1812a060412e4095837605940dd85ed012a4ee40608251040a17e459881c9167d02562c581a10c9a02520ddc1bb0cda4ee4060825110460dac32c82050cee23e44a58d8b299a4c6456b41bb83022b14060c5fd018224a4128866d2772090c0fc8d8b042d03060608251030236ac5aa40c184a206049dc8c03059610c432b81bb0181094618c82ef007d0056128801484bb007404f86570cee007447c894b158a533412e42d1856a002215bc251001109e66ae85a706a109de00e825d801a2b5a03bc0770b7509462de806084874ee441141f9854a0b845da41818632080c01f412b8b160cea01fc12b007e036c130803903f20f04187843f0486060484f88f9040a532a0c0c18115dd090e1e0843f1fed08163218ada83f304ac01f80db04c200e4a0b8205087209dc32181f8840b2b8c577843304a107e656781830d8907d65a48183212e23e48d294cb0c3619c412141cd8c9a141c1d44145883a0c4a095c0db007e098401c8929003a0fcc16581ee816723e44a58278807f098406d80b3025600e4562803f15b605149dc809e828b10b406f403f8be200fa095c261016600e457280db087204ac1288b3882574ee4072c19b166502ce06d826100720394095842d016607e49988643212e22c4a41935329360bcc5c240b381ca04ac21686550596073448288bb26a602cc1bf82f317ad02ce072812b290610b4059412b80ca07e45aa40db840a0bd406d820502560bf4004412b85fa20741f980d281b7081406d82fd007209840a2941707ee19041858a470c82199c18584390cb21444095825d212e252c0fa94372681097649e82b6828b0bf4a0b83f714862d349488b5e81b7081417e80db04c2051410282d5282e2b045298033255e41da06dc0db04ba003207ac41b01e9051601c82d1028a2d62168c20505fa036a12ec2b52806102c051813502f1036e006866707ee159c4c980da840b097406382d100720b74186831d16b6190417094c51702190420990eb0aa608145de431d80522b5a186c25d1769081610288ee85bb09741688bc2859300745a042a396fe2ea414a82c884bb0b74186826105a2003415180e304ba0034190831d0bda19042fc81030656072462e432b853a02d2190d38f0c820c2c8b285f9255e294218ec6410cb219dc48288bb278e19643208677120a22eca4182fb16c10a8e16e830d05a20a8c12e800d0c0e112413084390cb20e1c458948307d6318a186c2d1001a038c65a82dd04c22ecc1858a4f0c0e0c34081831b8bf22ec2186c6070cb2137433b430b8aae00ca16ec2d100720b7418582a3291e0722185c2a316bd0b7601c82d117fa003413082a318060b74303866d0aea040c4118bfb0bf2154c83d42dd87ee521453242d185a20b749dc82a505c307245e542dd85a22ed207ac295087219640f38677055a4b0c99484e10daa23e43de87bb0eb61ccc45280f502920c3216bc29524d10b5633380db08160892168d3b90cda199c1c980da8597190c5af40958aee3b3c24187ad093e025215dc1bb21c50a9e00e8aea854b190c5e54249803a2cd20a2c0ed0491040e2c58667093215bc05884fb090e051428781030a8d0a8e071800c8543199c2b4928c84df0ad4063426183e62e1a102c0b1014507ce13082fd007207cc5a78643040a052c133c30b2995081601c820503e609845ba8b4f0cb2190c3fd8a4902fa2e3c13394cb0cee00240768a7684cf107432188f911f6252c49f8ef10f3e24d491f8b8884cb17c4004426183e6190c0e48b8a84bb0bdc0a541f3840a2e5407193d703e508161028b86844f1384a1492b2840b00e41028acb003a0fcc5a78b950a3610f432c88f9212e252c31b881725be1ee40ba81af1711081601c8b8b040a0034113420597164ee412e8205162d09765a78659085e0dfc5ca4227803a2c4c56f8b11085e066e32080de812b053418d403f8c861a8a01cc03f012a00e45c5934d01f738b40f9403980724cac1134039807e089c5c381fd07e62e54565866d07e6061401c82f50c86073447d893f11f2252c20e8b751de206b4409879f17121d6418783c103364e7c07d4227807e02545c5410b8d52225201fc03f2656089a01fc03f0296042c1fb82539c5a018201fc10b044e4d3401f8253103a107ca0d901b05f22e7c5cb873b08d62d943df847084a7089c17c82270882042c01f934d001219ac84e80ef1c5a2ddc5b28b97052a44b4850825c844f00fc04a8b9883a3141c1e8410b807e02540858acd003a0fcc5cc410b821607a4336825303a2089a129c10b03d219ac2fe843b0cae19b45d186430cee23e44a5923101b600e2128c64301bd074659281818be21efc32194ac820307a41b7409983021f0c2e5403f812a026401f932b020251d40c5c7d1000e1efc1ae403f8132025401f40df8f7e11ca01fc0df08824a149a683cf0f021e1c17c878b27ca1f440c5866b0146080405581d1008a00fc296804714a641dc82040df949e195c06f8bb30c82155c12983f704a22ed2129c5570c82195c5bd829525222ee41298ba5084217c40718bb484a70f1412940df81be0fdc2038bb527d6255445787bf0be2195c3368bb91046190c33985510cd60bcc8538b691da22e943e8847081bf07a45bd866b04c2) (ReplayFast.packedGroup 6 0x1d649df80e3a9ba031a06dc05100da290c32c80110446292c07680c7075e124c9df40af851243aa036c05300da008617880210cae2e2c5d984390c82037c5da860702060e1c18d93388043014432b8bdb028e2ff401086790cee154c2f68bfb0206520203ec0f90dd61d6c079407b8872037a036c05100a60bc45aa857d16f62e2c21c82d5176a4fc45d2826901be17c43df895300ca09148bb8893109612440ba807b0a92027403e8759047a0b32029c2f100a601b406d80af0c26040c32b8431002204dc071812b16ed038e32081e708260a54a4190eb22ca22c408990971296082433e81f700ba03e4a67927b114a1bac2e1875b02921e4c0798b9e815f184c0818011015e2e7206dc61302060144008812716a101b6178805300da036c32080e3082204fca4190eb22ca22c42f885530bda0e1c5de413f81c610443208b7d0aa643aa071c64100222e6c5bb855312c5036e12a801116fe2e3c5ce82a3290622c44a594cf0f724f54057d4dd178501b6028805300da051c5ab8b4d0aa60084837406d80a2051c6028bdd0042195c03640778bf22e6a029c2f102ba0b5432c81e7086206c40088137015e07e410f8b81173e26f403b884b28860ebc14a8bab01a201ec458813f23d201e4071805301b61d743ad83070442071c42b40af802202bca6e8b76826f04dc130415d80a22d34a4188b112960b54a6787bf16b5051e3208b58826f53745c8412ba9ba2e02093d4dd16b5045684b894b06f64b7a065cb7b01962e62089c0e30a2e0e9206dc1e704662294182818881971d0c5b440878822195c21880ca80a3021c06d8113022a4d340758a5504fe014208ac0db010e031c303858b03260dd400892bd0222055496081df03c20f6405483d48227036c04381e9056a00241f980c681fb4f1401c40f58c2603f2076d4df1495036e2de8252810f51d406d8087265a2eaa06dc0db010e4cb417e8ba481b7080ca6e8038810f51d406c8011173e021c059c2fd1769021e208808680ef115c5c0402d8ab2154c5344021920a22eca418b5480230c640088039005a008416580db03de07ca016c02d0c82008418c801100724ee45ac402d8632004406d85f10632004401c8021012a4f5c06d8655016619da010c3190022036c2f88077004200b418c801103e6036c03280a3015f520c22d88b080ef0c6400880db0caa19dc48288bb03e60084016807729062ee44d280f480ef2e146d58b7a80430c6400880db0be20c6400880db03e6008417e80ec80430c6404a83cf083a00440f9843902de0ab40ba8077068a00840578001014a02741fd8401080604dc37b40778632004406d81f308720ab40ba8095083a16f403b8935035e06a428f402d86320254a0b871b0e524f5c3d98423002207cc21c81e702de036c2de802d02260a54a418413074a22c445282192775044e0fa8b7881db02ec14440e3a9064b940ca40bb81ee504203bc439055a2fdc0c18a4c80db17e433b4057975e07d45e5401185e20042016cba503ea2ed2008c2eb002100860f281dd0bda529a008c19f00ae02540b780210bda0044016807701761964071841d079e0c449c9872f0f3e10142f8800901da01b405a40ed812a190c0be8ef1128e22bc33c8559044a01b45dd40e3812a099437e806d063502ee04a8021002200b41018b55083a0f3c18885f10bf200240368b5680ef0084008802d05de01da051c643170901de04a85f10bf2002462a86fd00db02ac1038113022a0acc07540218042015e00882ef149d0086008802d04060bbc04a816f00fe01945aa8659177219dc47d88ff127e235c5bd841b02fa3bc44008bb316d21e7c394936726022ec419887150ab20582008c44b005a025433680110bda015c03b8659031e05bc2c5930d01c604ac32680ed04ea29e405d819700de01b40f086af1046028c55b802081c710bc9c78453116624fc52c8a4724be294a03bc0570512080c0e48a6c80af0044225866d06d64e3c04a8057085e114c45890970cfa05d42f8800901c64e3c4af90eb0ab208941a38bba80af0044225866d04060dac04a815d044a01da008d38f00220a248b282030b190046225866d06d64e3c04a80110012015c8b280e3844a2b0202bc0110012112c016809500ae194c07186070b1608ac32680ed25a602ea071c2030cda01de075803710463ada008d38f0caa015c8b286850021015e10182cb08620aea01bc1711df62f72016c095005a038c02b85ed005a025403b83cf072a051c32c816f03be05d40af8a4f00ca02540b781df02ea19b41b58225104603ac72780371d6e03bc093949e82bf4e3c09f4147812a01dc1e7820316aa02541018077079e0b2c016866d06d64e3c112882301d6290c7278eb7024e4fa202bc02d012a01dc1e7866d05bd00b60cf8319012a01dc1e780c7078a0b0c33688230fa2393c00385f103623eec36b81d91e6e3c6c0a380570b8a00b47d090fb1ee20d9c379815f048d028e5388a7307ca29f203bc095215217b410182ef030201dc05188ee80ef025433688231c9e3e145e881a103ba05d40dd825f04d63dc403b8fc28377526c49541a182de02520c0c2ef012a4f5c04a830f088617b4101866d1046393c7c2816f0c0e184c0d081dd0cae49fc7c981751f4212c495a867711f2425c0c0825f04d63dc47e1824b0d9e1c7a0d0c5a504f1)) (q (ReplayFast.packedGroup 6 0x56c5248b8b009a15645c6405d812a502c1f9801900b902562de809480f701ec05d813701a720741f9800d01a504de21c8659018e00340a78137122621a44aa881902871d6409fc02b277d04de006801908720a24a698226817710e405d811280f7052c05d807b02950466489886912aa0462097c2b50019049e21c801901be052a091c91310d2255421c9230823300649f5814a822b0ad452a41138512037a03dc28900f5003600683f70031043600c8ad082130ff452c410782960062081c48116b504061fe8ada81ff441c45840fd88224942024c0a5028204d402440578ca21fd4425850700ae042207cc10d0de102be181829504360e6444b407d875a10b410a403f80fa02bc07c803f12522d4207cc01501fa02be1fe80ae81eb17cc32a8677120a22ec496887d16a902be03e80af014224a49958b5e815f01f405780f3925202d6a6e8b54815f010c00a4095826e2e2a03ec2fd01b6025456680db29ba2b4200ac2fd002901760368266802b0bc400a843d01b6007402e8b33033602d202ec015087a036c04a81e7001a00740578b131642027c4c084110c8243ac17b8b0529060a5408988b1212e252c452867d21b2533c93d8307060a017403e40af81b6025400e80af29ba2c7a057c01501b6003400e8641015e0bdc0798095015e2bfa00ac0f505da036c00a801d15d219040068aeb02b2037a07ac0db002a007404a8ae115ca0034a6e8aea81e7537458240ed96260ff458b401581b6003400e932d0029036e17b801881a3159c0c840998bee0262066c00d054d02d60068248806b0ebc01a40a38cd60402010c669004102860d88258813f0034164407788660b5a036c01d013d015e08382a0807f06c404a4033863200fa014c511005100760d8801c805b197c25c40218c0e0d7a00cc019004200b40288127169a10f4019805702e62a1c2ac8c5880af4abc06f8b80806700640108051169a1964016867911f2048c1918b80805b19045bf4021803201440088b4d16ee196401080a3170a0ff49498b81128e22bc33b85f900262df2010c3f30041006601680190022049c02b806d0c861fec32c803302fa26d45ce80d100aa430c2a880ec8067190c3fd8a4b00aa00ca036c02d0aee015c20d86130c860c9c4a388af024e1feca65813e80af049c01686130032015c0368ac1178e29642ab86590cf223e41c38151001101b601680210c9e2074943873d083e202c3d787a901fe1c64093861300321964028856d034e126c27f82ef281e01fc050811d01de03349fe853f087a464c72e87bf08ed015e093802d0032008400880f507e62e8c20b8a590c260b54596800900ae08ec2f883c9087e12240818b9505d62dca019d2af001100b609380190cb2004401687fb006629445cd817d17760ff409f4033805a190c3fd8127003219640288011006623ec49f90c301b500ce33c86770ab2154c2f7813f14a500b6093802100a200b45288bc107e62eec3208032805b04540088127005a2e8c52c80b516e6156433d821b11fe2214036402d824e008400883f3005a15640798b6500ee2e7404680d5025d03ce01685590c9e008420f881d10161e7c00c85f90cf60bbc47c88fd212e20dc48980f916c500b601080111496291410d841f103a516a00cc02105f200440168613003203cc0a1802100a22d7c11a8b4b16a6096c08c414380a200445a840f380420be4079402d80a22d5c016811585f20082016c01100a2049c5a8811505962d7c861802d128d0456093802100a2004420f881d07e620240758fd5022a3b1a016c051059622bc32b86790cee00b42f7813f85aa0022093c2fd0041046610d8b5b0f7e17c4809873b0205045610d8b4a81e700840288011083e193c9328b511696086c079410384360ecc7f440f987661fca076c93f01d903ce0db8f6081db0af4004403387e62d5c177803281c7086c1d98ff480672e3483b803281b72e8c5258b9b13362d442ac80d18cb200cc25c40cb8ab20132057c4132906459408a88b080db0ecc9d74049a4360cfc0a140378ad20732010c037009201445aa8021149e00445cc8b7b082e03bc21e90d910c6425c49f88f904262ecc2b3802b00ca2ee42db92b30ab217b40ff402b8ace50aa010c0370042014401b8b5500222e645bd804901de43644318889021a2e2c01582fb16d100ae14a8417043600aa029c18d02cd00de02480ef00a201b402980370cb210bc0fb9097116223d45238b7f0c82142201bc0eb006e290a036c04902ba1964077842f03ee425c4588011290650045bb4049815e01b45278b7b009203ac15f8bb2809301440578b550cb200445cc8b7b082e01b4527856700922e2c14a811901ee0fbc4318eef0f021dd417f830311124aac5d29245079603441f68edc8093159c2838b7b1732293c3b286f10b360bac5b480490196086c76c8003024a38ea057c06d00a2036c05780eb006e00440718b770dea2dfa071c41311ea257c4588b9d212e252c33e94cf02ea1ee4a6e938b018d00de5ac80370aae06d2057c0db00da294c00880511486088c05785510aa6294407680c70c1a0ae206dc0f30cb2036c036801101f22ddc208897316ea1bc407140f981e6196406d806d082623d44b988b1129603e4316866701c503e613086f103e103ce0288b4d00222d440368657086250bc458894b1032) (q (ReplayFast.packedGroup 6 0x105491e400d801a007a002c00d000905460068280829f0034105414d801a11920a5c00d131505260068240828f00342914143801a50ea09fc00d26f904de006939c825f00349bb4127801a2aa2091c00d152504760068c46823300345e64115801a2ac2089c00d157d04360068560821300345d64107801a322a081c00d193d04060068cac81f700345e440f9801a331207ac00d16b903ce0068bf881e300345fa40ed801a3002074c00d197103960068c4a81bf003454f40db801a325a069c00d15b103360068a888197003462940bb801a318205ac00d18ad028e0068af8814300345ea409f801a30ca04dc00d170502560068bb6810f00345df4081801a2f1203ec00d174101ee0068a5680f300345b84075801a29ea036c00d147d01960068ac280c700345c94061801a31d202ec00d181d016e298837680af00341c14055801a2e4c5d68bcd066a2e82028c00d18a61f1c632404d8cca16141c4403f8c8e48da01cd1f5004700340114037801a315ca318c8c8067003419b402d801a515a014c00d153e2a4c561922f1551007630a80e8803310ac20c844f0bd2187402d4015801a026a008c00d0021004e0068f0280230dc4629400d801a00e4008400d8026003400c8015007e03e45cf401980720034014801900260b0c4cd8acd16ee00740508ba3006e00b40194037802600dc5cf8019159a0074525800d0ab21d940bf8b9a806f004c0148019159a02840eb801d001a24b4019d3c516a100a60098b99002610c40ce801300322b3400e8a4b0e9a00e45bb942f117222bc4b081d11735004e0098029002a036c01b8164802700a4019804d02ca02042fe85f900262b4a019c033005101362f88028806717c4019402980520bc4006402980ae00a432b8479009a2b6c52c8baf035a002400e9249098a25543cf88af1d9e25845e0404d80660ff401980d9175d00a602e806100ae003402680510052021c321820510fa22e4457896117824f140098b5f07ea0a92014c061009a195c02b80631772019456886d50cee23ec49f87ff0f4e1e8c02a800900524b045aa406180ae00cca6e83fd1771015e02b805d85de003202bc0390032195c026805100ae1044a6e80c7029e01741d6814323d101760658ad280af00640288039001a015c0638765027d015e086800d278a03ca02ac00d040603d2028c01d00da021c568404d8512021c52740298cae19dc47c894b212e06c401481e7087a436496f927b2682083407881770dd61c840e9403b9252299200cc01900730b9c00640338032036c0a5400d806607a401d801d001a00e499580a105a100e6006803b003a00cc0f4804304dd003601d801d0ace00cc335800d007207a42f9805101422e5432680d108321b549558729009900ee01d8033001a00e42de805100aa03b400680fb00650156006803307e603ec0fe4051801a025201dc00d006600ec08f814b00a100ee0068057007501460288aca807700340838a30801b00ec08f800d003a00cc01c81e90cd601542b380a102a6193415a80d100124aac1b285f301de0134394814d0936017420c86d480bb2f042ac808b06650156019866b0076047c006801d0876195c01c81e902a6193415a80c70be6159c068802b23ce0df4031804d0e521d440a686d5170a126c5dc90e317820eb41d2861d071e0c7c03c404da4ba074424680548077003400e803303d200ec99581150066003401d932b0142042401c403b801a00740198043001a007432b8033007207a4015826f0be6293c03e8a58801b00ec026811f001a10ec019803903d204bc56b810101be0fcc036403b8066003400c8e2d009a047c0a5934d00c1003621d8657006600e4335804d007601742088621116222cc4a5893f10321d64006850700ea190c24e8dab120e15442f6872906fa0c9c9c090f50002012c05140758066047c0158ada801b00cc01c804d0076003202ec03b15a100ae33581e9080e00aca10816a8077013402e8507003200cc33581e90ace1d4406893990075017608f8019029600cc01c94dd023e00640a5843b03362eca026c033009a0174021804d1451017600a8a28807700ec74a80558002028a026c43b01b6017400c400d823e0034063843b29ba0392019c033169e013402a8643002a00dc01981ef16b5015e06d8aca8067015402680db0066015c321892d002a00dc5cf8643125a040a02bc0db002a00fc01b8ad680ab013406d8033002a00fc03a8055002a1d341f9803f01b619b402b81d1173e2ed430b8b3d075a4aa47bc407595b6015c56b4055979600de15a81eb081600dc0bc404d809a2d3c0268075006601ec562805516a101ee03a804d00f62d7c0508ac480f7013403a80330cae027c03d80cd018e2d7c5aa8ac516a22d3409f8413075a124a04fc14b00f72b140798b5080eb00640a5804d03de0b2ca0594c5016a2d4202ec11302950156321865702f50136026805500ba2e5403d8009001a052c15a856700ea362c3b5862a80f7190c4968aca80bb017402a804d0cb210e4489821d10d2255440c875900f6002404f8075856a141c2b393bf27f607b403a811c80f7048c02ec055009a29640198a4b090228a202ac04d0032052c02e8261172a190c02a405d823200640a5804d00ba09841fe8a9480bb0a24093404d80f6098402e814b0032034c063800d029e) (ReplayFast.packedGroup 6 0x21c9608b570cc2026c56987fb215e0eec04c92cc8137021c93e8087009a2e9c8e48b570cbe1fec8578bbd0f7e026c1dc82fb16d5013604385850ff642bc16d8b57009a2b4c4e288b1129644b48e7404d809a021a05dc2af1775029e87b805880cb53ac24740598fa2001c3df8ca480af02ec03d801501ea042403e806505d2464c04a80f702cd00ce303858b044a18a48ea402d883e335a014c109047e018a008c02901a60464016805900ae004417a802d002a00cc02ec07d08220252019c02d002a01f4016811900b2015c008801500f2051c1738063012a042408f816b01fa22c484b93730f8e03d401080c6802301e400a8011028e0f5402e4011802a028408f80eb103a107c177816710123a7c01980111d4100ce235928301ce00ca008c23f0022041a02bc057023101963e0810880b3046402c80578fea089402b4059805200b4032811f04ae0bcc07580a1051e0a0c146827b1d5a3a7c7118ea100b21ba405384cf0369029e01791850385019601682f900c9028608f80a680cb047c0b082f300bb047c07580a71d4500b60668118805751c4063402980ba0334016805d0052049c00a806500fa042404a800d003603d401583ad0362005407580d51d4633e41e982eb01f1019604a801501e206c400a83ad05e60b9c1e993ad00c608f4388877500ae05ec02a80f2805b00a4093802d036200541eb801505e60b9c03180f100ae01540798065014100b602e800d0052049c0d88015027e0f5c07481b1027e00541eb8d65010e022c71f80bf05d609f47b18101016a0394065811d025e00b422682c501fd040604a81b1027e00541eb8d65020203c605d80f08203042407cc31700c503a600680e91c7e04840928ea31eee15dc07540e9802a03bc006807f01d205941848157204613b4279823100ad03a625480ef04ae1c74142827d1ef63d347b186c10dd21c5c37189151efe43443bb88cd20463dcc24180ea81b7017c43b81148177015402b40a780da044c05d405d8052049c02e810101d20e8402a810501f100a60938029103a040402e932b02a2036c1cd80a6805300a408c40a780aa03e2014d4172816006c084807d07e60034089812701ea503420b802924c6059a014c3f30102221c44e8029014e03ea093d2e30211048e1e7802280730f1401c41178d4211ba085c10b2389044e03d80d581aa0202088c29f02222eea007c1130bba4cdc334829705ca003c17141158dde46f2089c05501be15c42a440df81be07ec143860300a9013e145804f213504460368a5081bf037c1b080550ad6000206fc05522e601548df81e90a6202a63238ebe80eb15c48a1916e80cf10c421d806080ab4b040bc818500ce4adc3fd807505860152033c1e900ce046489f808080db035400d406780ea01f4014c067012a046417a92c10052006c06a8511023e03ac03a810902ce207417c82c3083e01e40e58809047e086c75c406780421444014811f00ea112c10192c10212018c03382f3003603ac18b80d519f1019e031810907a601e4032c1cb275500a603a802303d202a403a80df004201b40338115019a01941d6864504064b0401440cd801a01ea03ac15f05ee01d40af82f100c501d60af932b058600340c2815d0101019e22080210cd201b41ac8203258208040778123024e05d40a5806705ea0332033c06705f201d2033c06700ed02a615a81128043181c054866900420e22054d2bd0222045c0aa92bb07f64b0495e814f029a064c9a681e1251e0f5405481a4829f045c0888193070105360a68193257a06f40ef414da57a01fc37e9475278204440d2820701524d3418c8161002a053c0a6811502464f1c38a88b7110a09c411e823f0372049a0bdc397082214046b28f631efe22c4163910681fb11d496580fc82f3080c03141779e66392c0d98f1682e7183c87441718c4e470a0b5c42b0a5104ae47587d2820b50f41f09470813710c494e4093876a024a04cc8b10b16180c9a5405b8c16041200dc05b0136006c0b58b4d0cca02645bd83df170a1064836817502e22b240b987a501262e049608b79086e1f041b6832d102e513444f40938cb61efc2fb80928133016c0b88ac9075a10440b58b4d1a1651c44588b812582080c5bc861f16e9006e04d801b0d1617b402d816b169a19948b9838917022b2432d839b02e61efc5bc8445040205d4049881b1709006e04c8b7b0bda05ac5a6809b20da05d402d90f71702006c0b9865b0f7e024c5c2409980b6026c87b812a80b7026402d8b848133026440d809a80b7016c0b58b4d16f6026c33284150ae20e248b98ac9170203661dd94708133026c2b8816b030e2d3202dc09b16ee016c5bc88210289016e02d80d9170102161ab841d036202643a580850356161c180879f02d20d4c1a7820f0b71016e0b58b4d013649c433281e902ee191c2c5805b22e505de04d8821013615ac359417382d62d3404d83b5073a2b248e48b7882d705ac56481718136184401f416b92522e0404d860302d62dec217809b077605c49c7877b08a22e0449d88b082e306c404d881b1592026c49490f7170105ae1f1809a82cf0bbc031410f83d20b4c9f3810e82cb3c4471f833d1b25058e0b18b8e82c302540af83af00f9057e00a807a82bb046404d8063053a02520adc3a702050566030823f0205054e297863c803f)))) (q (q (ReplayFast.packedGroup 6 0x4d340168017003a10640b382f50062032c0288433033100c6016802b002e007420c816705de00a4084843306060e6488392eb1106221c447826d279a048403b402b85f200ac03c4021804200b617c807880430084015c01d0436008e17a801a8043007418c800305ea0be417e802128da008c71d8309165a02fa011c0790112034a010c01d0632000c17a82f905fa15dc05f802128ba38ea010c08d010a028a00ec2fd02be01f200bc00307e60462001c003002e059c01582f5003a4a4400d401d802e0462001c0170006110417a802b00da0bf407582f90ff6016420f881d005a004440492c1003601f403c82ab01f5005e00185710081000e17a82f9002e0084410802300720074029803f0062012400140538ae2008201cc0210ae2005c17a802b00da0bf407582f90072011c6ae8e9e8073005c17a802b05fa0bbc17c806d01d638a42d092731d3d008e01082f5005601b417e80eb0072388c17c82f5004601260388a3c8047008401c801705ea00ac03682fd01d63894011801d90420bbc17c82fd27e600749fa4023802e0bd417e80eb004248ac2b88f528043005c17a802b00da0bf407582ef05f201e40af8e9f20e641fc51e8ea11d5a098c7114017802e0be403c857100460bd4015806d05fa03ac331804901d2389c0428020809320841e340318c1212640434023802e0bbc17c82fd00f2208401f8023003a4fca011c01705f200c401180f7169500fe17c82f5005601b403c882105fa03ac0748ed280630be417a802b00da005c03c82fd01d63a5c0748821007d005e0188821253200c401c882105ea00ac03682fd01d60be41e380bf01d2005a01fc69502e2139c895403990420224046801d000900c617a80150036086c03e402b87c60202011c2f505fa03ac177809307ce059a00fc0990fe1004e39b801e801b0bec17b82fd00260bc404080670036003408c925f129222eca17809480270bf4011800d05ee15f4018813b0faa00fc0b7802b0552012437e80530072004a01fc13b0afa04d417e800d023e208c7d78eef1d6e3af43be8fc3011e05247c98fa109061234a5e403185fa0034411857d023e3ebc727803101ca029c0668f931f8646ac7d040318a22120c07c8f9311ba00c486880f2807304dc04f813702b500de39b808b177100ce0748ea8805700ac0ed803e8057015c7168057078a0f2401980b1015600ac0768039018e01ec2b687bf000e045c11c919301de03dc001806105ce00da01cc1cf068d00ae02b83c5079200cc0588395039e01741a3802a806701e402b83c5079200e403d809d258202641ca807f006602549e388b1116e2134442827304e208f403e80f50102086c074801b025a03dc0318443052e226a019c057078a02740ea8032813b015c1e48039018e0f140ed80d5013a027c04c87bf1f62001c052c117156d027602e839528e100e601c805780ae01ec091805700f60bdc02b807b05e2015c03d809d014a02c403c81cf03aa0e5403f80fd020602d40308159013209c4441888d00ee03bc07f941d01d903fe09d813c81fb076c03c805700f602c49b6800d072a01fc218806302824e3c084823f089e22dc442827104da1c3410c937f01363da202bc11f00ad03e6254810c81e712a423d400f898e003a078c4c9001d0236046800e81d3155400740e78bfe003a072c4c3001d037e260800e81bb133400740d58bea003a067c4bd001d033625b800e818b12d400740c3895e003a05dc4ab001d02de268800e814f133c007409b8996003a04cc715001d024e08f8162811f1304158405f80be0452045c0c30019021e2b58521016d0216045800e80e30f8c00a4059801a057a009c0130189013e047800e809b01f4a6e8094807b18440024027886204a2010c3890009005e2b88e26801f021c0078bc11036005c5ab8087001e2f040108bb1004e4a2c569803d12522ef201ed0f7010d009e0538086804300840438b9b29ba43dc5de4021801e23bc5e04017810e003c5e0881b010e003c5e080dd010e19940078bc10c961a4c00b801b004203ac0888eb6804315940434017801e2f040678086801f021c3238017177a196c01e81b100422d5c0078bb1004e2e6c20e906d24e201c42208001009a2e3421d93eb12a22284864883710420bd40a28085174d013608782d326b61b1a01ec02116ae021c00b8ad323920162013c00f1762021c0108b5720da05d400b8bbd004e2b4c8e48139174d009e0078bb1010e00845ab906d02ea005c0498bbc8043005c5de802127e22e9a010c017177a003c5d887fb010e533449487bf12aa2b4c43483c925be001c0ba861103c607841c8816f1736042c3d28fb70b823e7200bc0870c06003c5d8924f010d003e04380990cc20134000801716ae07a401e8ba707ca0e8c30c82370f3e1e9401086470c06162c054822d2136013c5cd800f05b2143c0b482c1004d003e04d803d174e005c5ab84310132013452887fb215e021c22392bb15a62714458894b102a084490b811b0eb22eec00783e90035026e01e87c1174d00f600b8b57013200f48ec8b8c807b026400b8b57266e07a40008431010e41e4458894b007a1ee440a875901be191c2ed403d810e005c5ab8099034600f200bc04d14a20de44d6808727fe005c05d409985262ef2026c04d177a026c56987fb215e0362026c04d174e) (ReplayFast.packedGroup 6 0x39040078e4901be00cc011400f80da010400680bf001e00cc722400f80ca15443c3805a80173344720806d006e010402e8e45001e037c7248097010200940684005808200640008595000a01b400680bf006e09fc030806300163344049400b802628a404680d705262bca002c041001a01b4002801300da010400680bf19a2003400c80710082000400d8041003200340108a5300da02fc3c0800b003a145c7114021801a00640388041000201b402a80bf003a007c06287871c91007e2ca806519a2390c2a08e290037012c00d401d80da010400680bf00320154722401b8b2a019431e84270191006601980650071005e72480c51c85004e02780851489003e00b80bb01ca390a005c00b0066392c0668fa680173e6c019800b001e004c73f400f801603947d3400b9afa003c005801d0032014c033805d0a0e007c03f801b1d7e1dbc14d401f80ba00fc2a64019801e006400ece0b1bb21b44056401980663e3c033800b001e35f400c80951afa00d4032907d0c7a03742ca908a803343a4005800f0a7a14ec00c90c1006a41f405e80dd211616942d390171e1a423c81990911e52017c852910e8033189c005800f006e006400dc05120f90066033878700ad002e0078d7d1ce23a2467586d10032123c032800b1f7e3afc01b852f00f500666758d7d0a0e024c2ca801d012e0082007cd7d001e39c467580191d0a026c73f801b1d1e019c29790fc803700643f28e84803300642eb801b0b4e05dc01e401b803217446758d7d01250066675870d1afa00fc8608e6119d635f487485a71cae02f471a80650b4a165403385411d1e18f4719910f0a7621b406d8e8c801f35f4053800f0036013c01780732182016487485a700ca16942ca801f1e4e06cc00c401f80ce14bc00f4019814e02dc2488d7d1bf640ac7a990870032150488787011e1221b48428877109101666be805880e7006c2eb85a702ed00be007801b014e02dc83a8e031afa019c297859d037d006e05380b70e1a022400d907500e6430418a902f0a6e017429a8f0b21d24234806884910f221fc437802f1082020c048829f01d63b52039c0b7014e022483a8e031afa01cc032858b02a502260538d7d007a016602c8dfb007d016602a8088801f1c3400780a720b20154833401180de0114008404980de012201fc5950125007e00f863d007e0162008c0e1002100a6032807a802300a4008401f803e0042016c02d002100860108010803b0074008403d807a004204ac0a90021024e3f3801080eb01d4008408f82e60042045d24700210226a728010810f45340084081a67a004203fd335002101f68b9801080f744340084079a2ba004203bd0db002101ce330801080e31a04008406d8c220042033c66300210196323801080c7206c00840619042004202ec5650021016e349801080b31a4400840578d1a004202ac68b0021014e324801080a303748454049802200041b9804921b60134098921d267901360088649254604c412740498022010c09a824e80870044331806f02da135a020c60f002100fe008860f000100e68b68010806f180c00840359f7e002c90840338ae20042016c6470c1e169c2ca85a5294100ae3e88799000d00962e99220803f1a241bb40179c8203347c3401381ca392a006c00d05ee0bf400f81b1002600ac3238025002e0bec1788b6f172200cc5e1829d1796067c40d8b9f07ba1e6c071402781ca3e32012c02b0166004e00f82f700260eec01294708027004c17e8b551252007e006802d0c220bf45688035003e0bdc0068025004d00d60098ac48067141c00686630af653943c08775264604cc2a5402d801a0dcc00fc00d23ea001200dc3550019003e007905f016e418a007c0f1001e422a009c2f70036010c9968203006610c4006866501160bec00f8b89172a2e3c5b1839f0c8a004a00fc033001a199404582fb05fa007c5b98b6d01820a6200fc033001a16141dc84df116222cc4a5893f003e497c5d4912d22e62f0a00fc033001a0ee426f88b5106e104c332808b005a2ebc1a587c1006a2f2c5d1801f00b60012019c0330f021e1c006866505f600b417e8bb316d200dc04c8fbc806707040064013972a004c5c74031819e3912016c325001900ae0159173001900ae2b9800c805313642d38065094d0096209801a8047008c7224019a0ea41ac97f8f48802b00a400a8f8d01763e6200ac0df018a3e1a008c00d000601ec00a801101ea015402680fa8023197c001807b002a0174008801b012a25cc17380628023004403e800d02bd00460068003012a10c4008810908260a7c0b094dd089e03ec45892c100f603d40e286670c5a020401280a101d600ca008c357002200ac0018095002a01f41cb8003012a1e9400c401f81ce007a015c00d00f500a67ca8f8901863e92012c07b014203ac16740239f4a03c47c44021a67a1dbc99a401d8cc238f200bc2f70035000e00182fd07c601ea001c0170716000a00bc167002e0a54011401785f20bd4001801d063200b4010801728ba0f240158686802f007418c800305ea0be4014945d05f20bd40018167002e00740158143005a0bbc17e831900624db412680731c8e48ac012878b0aee023472c403180721e9401840398452032a018c419021210cc0574029805a0bbc17c846b006200a46b040318042)) (q (ReplayFast.packedGroup 4 0x3c4c19480e91739002e0068067002e00cc03c801d010a022c04380370012019402d800b0f02005422480d8803b003403380330116021c01b8009004a0a4c56d400180ce004c00d8001002e0214005804319a2135a005c0130036009400e800a8037019c6b7822e8023003403380010022007a00cc00d0116008c15b401780ce003400b8033010e00dc015401780ce003400c8025000a0be400b808b0066021c01b800900360cbc514401b801a00ec51b4019801a001417c8a4f00ce003404592c10012111410081750066021c03c85ed002604ac92b4017801a022c52c4015806603a40238e450cfe3dda002c067006600140434013801a004c00180c68027124400980170066005401280188027124400b801b09e20094019800d008a123c08b80070b8a02e403580128037005c006849100660094033916100d25384022801a802f005c2488020802f12440198016804b00cc0368028804700cc03e40218f0e1dc403a40178042005c06680a71f3100867ca80311f49006e026801a803b01bc024801ba7be01da00cc00d052202fa009cf2d1e620314797400f861e430493f9408800b003403680370082003c00280070f32021404687bf15ed0016007800500da010400680bf006e02940198023014e009a007c06700da010400680bf000a) (q (ReplayFast.packedGroup 2 0x1e401b800900261efc494800716aa10242ef801b1f2a03a45d9400580ce021c01b818a8003006400e8001000a0eec005400580ce0c3c00283c3006601e404380370026437401683f1001e006a000c067002e00cc03c801d010a021c01b80130776002c0008067010e16942d38079011e00447a88f951f3a) (ReplayFast.packedGroup 0 0x2000c0128ad100ce003404580170002000c0198005010e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32455 : (runProg 6 (evenMask 217) (s32455,get4 s32455 0) p32455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3911 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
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
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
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
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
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
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h14 h16 h60 h63 h64 h78 h80 h88 h103 h106 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s32455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3182 u61 61) u64 64),Z7532,(R u1 Z3 1)⟩,⟨(R Z773 u80 80),Z4292,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1493 93),Z5263,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2264 u42 42),Z6632,(R Z2264 u42 42),(R Z2264 u42 42)⟩⟩,⟨⟨Z146,Z3506,Z7806,Z146⟩,⟨Z1023,Z4800,Z1023,Z1023⟩,⟨(R Z1737 u42 42),Z5554,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2467,(R Z6862 u64 64),Z2467,Z2467⟩⟩,⟨⟨Z328,Z3762,Z328,Z328⟩,⟨Z1254,Z4954,Z1254,Z1254⟩,⟨Z1870,Z6057,Z1870,Z1870⟩,⟨(R u113 Z2613 113),Z7096,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z522,Z4097,Z522,Z522⟩,⟨Z1395,(R (R Z5096 u14 14) u78 78),Z1395,Z1395⟩,⟨Z2074,(R (R Z6336 u16 16) u80 80),Z2074,Z2074⟩,⟨(R u120 (R u88 Z2881 88) 120),(R (R Z7441 u16 16) u80 80),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u120 Z3310 120),(R Z7563 u64 64),(R u65 Z30 65)⟩,⟨Z901,Z4568,Z901,Z901⟩,⟨(R u93 Z1531 93),Z5341,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6712 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z176,Z3575,Z176,Z176⟩,⟨Z1102,Z4836,Z1102,Z1102⟩,⟨(R u103 Z1808 103),Z5661,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2508 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z354,Z3816,Z354,Z354⟩,⟨Z1316,Z4985,Z1316,Z1316⟩,⟨Z1968,Z6132,Z1968,Z1968⟩,⟨(R u49 Z2682 49),Z7208,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z556,(R (R Z4142 u14 14) u78 78),Z556,Z556⟩,⟨Z1419,(R (R Z5122 u14 14) u78 78),Z1419,Z1419⟩,⟨(R u106 Z2174 106),Z6406,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u60 Z2947 60),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3357,Z7710,(R u65 Z63 65)⟩,⟨Z958,Z4749,Z958,Z958⟩,⟨(R u93 Z1582 93),Z5410,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2331 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z193,Z3633,Z193,Z193⟩,⟨Z1146,Z4874,Z1146,Z1146⟩,⟨Z1830,Z5802,Z1830,Z1830⟩,⟨(R u49 Z2526 49),Z6952,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u88 Z398 88),Z3875,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1348,Z5023,Z1348,Z1348⟩,⟨(R u103 Z2021 103),Z6220,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2764 120),Z7313,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z581,(R (R Z4167 u14 14) u78 78),Z581,Z581⟩,⟨Z1440,(R (R Z5155 u14 14) u78 78),Z1440,Z1440⟩,⟨Z2198,Z6510,Z2198,Z2198⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7477 u16 16) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3460,(R Z7753 u64 64),(R u1 Z101 1)⟩,⟨Z998,Z4771,Z998,Z998⟩,⟨(R u88 Z1647 88),Z5476,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u109 Z2409 109),Z6813,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z289,Z3696,Z289,Z289⟩,⟨Z1193,Z4924,Z1193,Z1193⟩,⟨Z1850,Z5996,Z1850,Z1850⟩,⟨Z2574,(R (R Z7073 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z3984,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,⟨Z1375,(R (R Z5073 u14 14) u78 78),Z1375,Z1375⟩,⟨(R Z2056 u56 56),(R (R Z6297 u16 16) u80 80),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 (R u103 Z2816 103) 120),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨(R Z614 u80 80),Z4216,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1469 29),Z5217,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2236,(R Z6568 u64 64),Z2236,Z2236⟩,⟨(R u60 Z3061 60),Z7499,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3206,(R Z7538 u64 64),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4318,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1497 93),Z5279,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2273,(R Z6652 u64 64),Z2273,Z2273⟩⟩,⟨⟨Z158,Z3528,(R Z7811 u64 64),Z158⟩,⟨Z1029,Z4808,Z1029,Z1029⟩,⟨Z1754,Z5587,Z1754,Z1754⟩,⟨Z2475,Z6869,Z2475,Z2475⟩⟩,⟨⟨Z334,Z3767,Z334,Z334⟩,⟨(R u29 Z1266 29),Z4964,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z1905 109),Z6074,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),Z7147,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z536,(R (R Z4123 u14 14) u78 78),Z536,Z536⟩,⟨Z1407,(R (R Z5103 u14 14) u78 78),Z1407,Z1407⟩,⟨(R Z2107 u42 42),(R (R Z6344 u16 16) u80 80),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u120 (R u88 Z2885 88) 120),(R (R Z7445 u16 16) u80 80),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩⟩,⟨⟨⟨Z35,Z3319,(R Z7596 u64 64),Z35⟩,⟨Z907,(R (R Z4733 u14 14) u78 78),Z907,Z907⟩,⟨Z1553,Z5353,Z1553,Z1553⟩,⟨(R u109 Z2316 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z181,Z3593,Z181,Z181⟩,⟨(R Z1118 u24 24),Z4844,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1818,Z5675,Z1818,Z1818⟩,⟨(R u113 Z2512 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3823,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1327,Z4992,Z1327,Z1327⟩,⟨Z1974,Z6160,Z1974,Z1974⟩,⟨Z2734,Z7278,Z2734,Z2734⟩⟩,⟨⟨Z561,(R (R Z4147 u14 14) u78 78),Z561,Z561⟩,⟨(R u60 Z1423 60),(R (R Z5129 u14 14) u78 78),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u106 Z2178 106),Z6424,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u106 Z2978 106),(R (R Z7464 u16 16) u80 80),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3385,Z7730,(R u65 Z67 65)⟩,⟨Z979,(R (R Z4754 u14 14) u78 78),Z979,Z979⟩,⟨(R Z1604 u127 127),Z5429,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2357 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3642,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,(R (R Z4906 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1834,Z5956,Z1834,Z1834⟩,⟨(R u49 Z2530 49),(R Z6970 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3879,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1353,Z5049,Z1353,Z1353⟩,⟨(R u103 Z2026 103),(R (R Z6236 u16 16) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u120 Z2772 120),Z7372,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4171 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1445,(R (R Z5178 u14 14) u78 78),Z1445,Z1445⟩,⟨Z2211,Z6526,Z2211,Z2211⟩,⟨Z3041,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3465,Z7769,(R u65 Z115 65)⟩,⟨Z1005,Z4775,Z1005,Z1005⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5510,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2421 109),Z6839,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z296,Z3719,Z296,Z296⟩,⟨(R u88 Z1232 88),Z4928,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1854,Z6008,Z1854,Z1854⟩,⟨(R u49 Z2579 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u106 Z495 106),Z4016,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1381,(R (R Z5077 u14 14) u78 78),Z1381,Z1381⟩,⟨(R u103 Z2060 103),(R (R Z6308 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u120 Z2867 120),(R (R Z7416 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4232,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1474 29),Z5225,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2240,Z6576,Z2240,Z2240⟩,⟨(R u60 Z3068 60),Z7515,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z3229 63),Z7549,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4370,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1501 29),Z5317,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u106 Z2281 106),Z6668,(R u106 Z2281 106),(R u106 Z2281 106)⟩⟩,⟨⟨Z162,Z3539,Z7834,Z162⟩,⟨(R u88 Z1034 88),Z4817,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1765,Z5612,Z1765,Z1765⟩,⟨(R Z2484 u80 80),(R Z6883 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u103 Z341 103),Z3774,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1286 93),Z4970,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1924,Z6092,Z1924,Z1924⟩,⟨(R u60 Z2642 60),(R (R Z7191 u16 16) u80 80),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z544,(R (R Z4130 u14 14) u78 78),Z544,Z544⟩,⟨Z1411,(R (R Z5109 u14 14) u78 78),Z1411,Z1411⟩,⟨(R u109 Z2121 109),Z6360,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2907 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,Z7616,(R u1 Z39 1)⟩,⟨Z927,Z4737,Z927,Z927⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5363,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2320 109),Z6742,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z185,Z3614,Z185,Z185⟩,⟨(R u88 Z1124 88),Z4854,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1822,Z5712,Z1822,Z1822⟩,⟨(R u113 Z2517 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z380,Z3858,Z380,Z380⟩,⟨Z1336,Z5002,Z1336,Z1336⟩,⟨(R u103 Z2007 103),Z6184,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2751,(R (R Z7301 u16 16) u80 80),Z2751,Z2751⟩⟩,⟨⟨Z565,(R (R Z4151 u14 14) u78 78),Z565,Z565⟩,⟨Z1427,(R (R Z5138 u14 14) u78 78),Z1427,Z1427⟩,⟨(R u106 Z2183 106),Z6436,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2990,(R (R Z7468 u16 16) u80 80),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3413,Z7735,(R u65 Z71 65)⟩,⟨Z985,(R (R Z4758 u14 14) u78 78),Z985,Z985⟩,⟨(R (R Z1629 u16 16) u64 64),Z5448,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2363 109),Z6793,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z247,Z3649,Z247,Z247⟩,⟨(R u88 Z1175 88),(R (R Z4910 u14 14) u78 78),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1838,(R (R Z5970 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u113 Z2551 113),(R Z6991 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3883,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,(R (R Z5060 u14 14) u78 78),Z1357,Z1357⟩,⟨Z2030,Z6260,Z2030,Z2030⟩,⟨(R u120 Z2776 120),(R (R Z7402 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z600,(R (R Z4184 u14 14) u78 78),Z600,Z600⟩,⟨Z1453,Z5197,Z1453,Z1453⟩,⟨Z2217,Z6540,Z2217,Z2217⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3491,(R Z7781 u64 64),(R u65 Z125 65)⟩,⟨(R Z1014 u24 24),Z4787,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5527,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2446,Z6843,Z2446,Z2446⟩⟩,⟨⟨Z302,Z3735,Z302,Z302⟩,⟨(R u120 (R u88 Z1237 88) 120),Z4939,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z1860,Z6024,Z1860,Z1860⟩,⟨(R u49 Z2589 49),Z7082,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u106 Z505 106),(R (R Z4052 u14 14) u78 78),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1385,(R (R Z5083 u14 14) u78 78),Z1385,Z1385⟩,⟨(R u120 (R u103 Z2064 103) 120),(R (R Z6316 u16 16) u80 80),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u120 (R u88 Z2873 88) 120),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R Z745 u16 16),Z4266,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1484 93),Z5233,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2248 60),Z6592,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7519,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7554,(R u65 Z26 65)⟩,⟨Z883,Z4492,Z883,Z883⟩,⟨(R u29 Z1507 29),Z5334,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2297 45),(R Z6688 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z166,Z3564,Z166,Z166⟩,⟨(R u93 Z1077 93),Z4827,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1796 103),Z5653,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2490 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3799,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1307,Z4979,Z1307,Z1307⟩,⟨Z1943,(R (R Z6110 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u120 Z2660 120),(R (R Z7200 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z548,(R (R Z4136 u14 14) u78 78),Z548,Z548⟩,⟨Z1415,(R (R Z5116 u14 14) u78 78),Z1415,Z1415⟩,⟨(R u106 Z2166 106),Z6388,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u113 Z2933 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3335,(R Z7632 u64 64),(R u1 Z43 1)⟩,⟨Z933,Z4741,Z933,Z933⟩,⟨(R u29 Z1567 29),Z5380,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2325 109),Z6770,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z189,Z3618,Z189,Z189⟩,⟨(R u88 Z1134 88),Z4863,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1826,Z5745,Z1826,Z1826⟩,⟨Z2522,Z6946,Z2522,Z2522⟩⟩,⟨⟨(R u88 Z389 88),Z3866,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1344,Z5010,Z1344,Z1344⟩,⟨(R u103 Z2013 103),Z6204,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2755 u56 56),Z7307,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z573,(R (R Z4155 u14 14) u78 78),Z573,Z573⟩,⟨(R u60 Z1431 60),(R (R Z5146 u14 14) u78 78),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u106 Z2187 106),Z6496,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2999,(R (R Z7472 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3427,Z7743,(R u1 Z91 1)⟩,⟨Z991,(R (R Z4766 u14 14) u78 78),Z991,Z991⟩,⟨(R u88 Z1637 88),Z5464,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 Z2386 45),(R Z6805 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z276,Z3665,Z276,Z276⟩,⟨(R u88 Z1181 88),(R (R Z4916 u14 14) u78 78),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1846,Z5980,Z1846,Z1846⟩,⟨(R u113 Z2555 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z473,Z3911,Z473,Z473⟩,⟨Z1368,(R (R Z5064 u14 14) u78 78),Z1368,Z1368⟩,⟨Z2048,Z6284,Z2048,Z2048⟩,⟨Z2787,(R (R Z7406 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z607,Z4202,Z607,Z607⟩,⟨(R Z1463 u124 124),Z5208,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2225,Z6552,Z2225,Z2225⟩,⟨(R u60 Z3054 60),Z7492,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3500,Z7801,(R u65 Z129 65)⟩,⟨Z1018,Z4793,Z1018,Z1018⟩,⟨(R Z1733 u42 42),Z5542,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6850,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z314,Z3758,Z314,Z314⟩,⟨(R u120 (R u88 Z1245 88) 120),Z4947,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1865,(R (R Z6041 u16 16) u80 80),Z1865,Z1865⟩,⟨(R u113 Z2603 113),Z7088,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z516,Z4065,Z516,Z516⟩,⟨Z1391,(R (R Z5090 u14 14) u78 78),Z1391,Z1391⟩,⟨(R u120 Z2070 120),(R (R Z6324 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2877 120),(R (R Z7437 u16 16) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z750,Z4276,Z750,Z750⟩,⟨(R u93 Z1488 93),Z5253,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u60 Z2259 60),Z6608,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7524,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3183 u61 61),Z7533,(R u1 Z4 1)⟩,⟨(R Z774 u80 80),Z4294,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1494 93),Z5266,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u106 Z2269 106),Z6636,(R u106 Z2269 106),(R u106 Z2269 106)⟩⟩,⟨⟨Z147,Z3508,(R Z7807 u64 64),Z147⟩,⟨(R u88 Z1026 88),Z4801,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u106 Z1749 106),Z5557,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2469,Z6863,Z2469,Z2469⟩⟩,⟨⟨(R u103 Z330 103),Z3763,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1255 29),Z4955,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1871,Z6060,Z1871,Z1871⟩,⟨(R u113 Z2614 113),Z7099,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z531,Z4099,Z531,Z531⟩,⟨Z1396,(R (R Z5097 u14 14) u78 78),Z1396,Z1396⟩,⟨(R u120 Z2075 120),(R (R Z6340 u16 16) u80 80),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 (R u88 Z2882 88) 120),(R (R Z7442 u16 16) u80 80),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3313 u124 124) u127 127),Z7582,(R u65 Z31 65)⟩,⟨Z904,Z4597,Z904,Z904⟩,⟨(R u93 Z1533 93),Z5346,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2313 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z177,Z3585,Z177,Z177⟩,⟨Z1114,Z4838,Z1114,Z1114⟩,⟨(R u103 Z1809 103),Z5663,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2509 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z357,Z3818,Z357,Z357⟩,⟨Z1321,Z4986,Z1321,Z1321⟩,⟨Z1969,Z6136,Z1969,Z1969⟩,⟨(R u49 Z2694 49),Z7209,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z557,(R (R Z4143 u14 14) u78 78),Z557,Z557⟩,⟨(R u60 Z1420 60),(R (R Z5125 u14 14) u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u106 Z2175 106),Z6408,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2953,(R (R Z7461 u16 16) u80 80),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3359,Z7716,(R u65 Z64 65)⟩,⟨Z959,(R (R Z4751 u14 14) u78 78),Z959,Z959⟩,⟨(R u93 Z1590 93),Z5418,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2332 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3635,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,Z4896,Z1148,Z1148⟩,⟨Z1831,Z5809,Z1831,Z1831⟩,⟨(R u49 Z2527 49),Z6953,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3876,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1350,Z5027,Z1350,Z1350⟩,⟨(R u103 Z2022 103),Z6224,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2768,Z7314,Z2768,Z2768⟩⟩,⟨⟨Z585,(R (R Z4168 u14 14) u78 78),Z585,Z585⟩,⟨Z1441,(R (R Z5159 u14 14) u78 78),Z1441,Z1441⟩,⟨Z2199,Z6512,Z2199,Z2199⟩,⟨(R u60 Z3009 60),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3462,Z7754,(R u1 Z102 1)⟩,⟨Z999,Z4772,Z999,Z999⟩,⟨(R u88 Z1650 88),Z5479,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6817 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z292,Z3703,Z292,Z292⟩,⟨Z1200,Z4925,Z1200,Z1200⟩,⟨Z1851,Z6000,Z1851,Z1851⟩,⟨Z2575,(R (R Z7074 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R (R Z485 u14 14) u42 42),Z3996,(R (R Z485 u14 14) u42 42),(R (R Z485 u14 14) u42 42)⟩,⟨Z1376,(R (R Z5074 u14 14) u78 78),Z1376,Z1376⟩,⟨(R u103 Z2057 103),(R (R Z6300 u16 16) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z7412 u16 16) u80 80),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R Z616 u80 80),Z4218,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1470 29),Z5220,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2237,Z6569,Z2237,Z2237⟩,⟨(R u60 Z3062 60),(R Z7500 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3207,Z7546,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4326,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1498 93),Z5283,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2275,Z6656,Z2275,Z2275⟩⟩,⟨⟨Z159,Z3531,Z7818,Z159⟩,⟨Z1031,Z4814,Z1031,Z1031⟩,⟨(R u106 Z1755 106),Z5593,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2478,(R Z6873 u64 64),Z2478,Z2478⟩⟩,⟨⟨(R u103 Z335 103),Z3769,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u29 Z1267 29),Z4967,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z1906 109),Z6076,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2626,Z7153,Z2626,Z2626⟩⟩,⟨⟨Z539,(R (R Z4124 u14 14) u78 78),Z539,Z539⟩,⟨Z1408,(R (R Z5104 u14 14) u78 78),Z1408,Z1408⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u120 (R u88 Z2886 88) 120),(R (R Z7446 u16 16) u80 80),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3320,Z7607,(R u1 Z36 1)⟩,⟨Z908,Z4734,Z908,Z908⟩,⟨(R u29 Z1554 29),Z5357,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2317 109),Z6734,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z182,Z3595,Z182,Z182⟩,⟨(R Z1119 u24 24),Z4847,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1819,Z5693,Z1819,Z1819⟩,⟨(R u113 Z2513 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3825,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1329,Z4996,Z1329,Z1329⟩,⟨Z1975,(R Z6168 u64 64),Z1975,Z1975⟩,⟨Z2742,(R (R Z7293 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨Z562,(R (R Z4148 u14 14) u78 78),Z562,Z562⟩,⟨Z1424,(R (R Z5132 u14 14) u78 78),Z1424,Z1424⟩,⟨(R u106 Z2179 106),Z6426,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2979,(R (R Z7465 u16 16) u80 80),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3392,(R Z7732 u64 64),(R u65 Z68 65)⟩,⟨Z980,(R (R Z4755 u14 14) u78 78),Z980,Z980⟩,⟨Z1606,Z5438,Z1606,Z1606⟩,⟨(R u109 Z2358 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3644,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1169 u24 24),(R (R Z4907 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1835,Z5960,Z1835,Z1835⟩,⟨(R u49 Z2531 49),Z6984,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3880,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1354,(R (R Z5057 u14 14) u78 78),Z1354,Z1354⟩,⟨(R u103 Z2027 103),Z6244,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u120 Z2773 120),(R (R Z7398 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z593,(R (R Z4172 u14 14) u78 78),Z593,Z593⟩,⟨Z1447,(R (R Z5181 u14 14) u78 78),Z1447,Z1447⟩,⟨Z2212,Z6528,Z2212,Z2212⟩,⟨Z3045,(R (R Z7484 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3467,Z7771,(R u65 Z116 65)⟩,⟨Z1009,Z4778,Z1009,Z1009⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5516,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6840,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3722,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4931,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1856,Z6012,Z1856,Z1856⟩,⟨(R u49 Z2586 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z499,Z4028,Z499,Z499⟩,⟨Z1382,(R (R Z5078 u14 14) u78 78),Z1382,Z1382⟩,⟨(R u103 Z2061 103),(R (R Z6310 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u120 Z2868 120),(R (R Z7417 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4248,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1475 29),Z5226,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2241,Z6580,Z2241,Z2241⟩,⟨(R u60 Z3072 60),Z7516,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7550,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4386,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1502 29),Z5322,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u106 Z2283 106),(R Z6672 u64 64),(R u106 Z2283 106),(R u106 Z2283 106)⟩⟩,⟨⟨Z163,Z3540,Z163,Z163⟩,⟨Z1039,Z4821,Z1039,Z1039⟩,⟨(R Z1786 u39 39),Z5620,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2485 u80 80),(R (R Z6886 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u103 Z342 103),Z3793,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1287 93),Z4973,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1936,Z6096,Z1936,Z1936⟩,⟨(R u60 Z2643 60),(R (R Z7193 u16 16) u80 80),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z545,(R (R Z4132 u14 14) u78 78),Z545,Z545⟩,⟨Z1412,(R (R Z5110 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u109 Z2122 109),Z6366,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2908 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3327,Z7618,(R u1 Z40 1)⟩,⟨Z930,Z4738,Z930,Z930⟩,⟨(R u29 Z1564 29),Z5368,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2321 109),Z6743,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z186,Z3615,Z186,Z186⟩,⟨(R u88 Z1125 88),Z4857,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1823,Z5720,Z1823,Z1823⟩,⟨(R u113 Z2518 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3859,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1341,Z5003,Z1341,Z1341⟩,⟨(R u103 Z2008 103),Z6192,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2752,(R (R Z7302 u16 16) u80 80),Z2752,Z2752⟩⟩,⟨⟨Z567,(R (R Z4152 u14 14) u78 78),Z567,Z567⟩,⟨(R u60 Z1428 60),(R (R Z5139 u14 14) u78 78),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u106 Z2184 106),Z6440,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u106 Z2991 106),(R (R Z7469 u16 16) u80 80),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩⟩,⟨⟨⟨Z88,Z3417,(R Z7740 u64 64),Z88⟩,⟨Z986,(R (R Z4759 u14 14) u78 78),Z986,Z986⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5449,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2382,Z6795,Z2382,Z2382⟩⟩,⟨⟨Z251,Z3651,Z251,Z251⟩,⟨(R u88 Z1177 88),(R (R Z4911 u14 14) u78 78),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1840,(R (R Z5972 u16 16) u80 80),Z1840,Z1840⟩,⟨(R u113 Z2552 113),(R Z7015 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3884,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1358,(R (R Z5061 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2041,Z6264,Z2041,Z2041⟩,⟨Z2777,(R (R Z7403 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z601,Z4190,Z601,Z601⟩,⟨Z1460,Z5198,Z1460,Z1460⟩,⟨Z2220,Z6542,Z2220,Z2220⟩,⟨(R Z3049 u124 124),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,Z7797,(R u65 Z126 65)⟩,⟨(R Z1015 u24 24),Z4788,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5532,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2456 u64 64),(R Z6847 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z305,Z3737,Z305,Z305⟩,⟨(R u120 (R u88 Z1240 88) 120),Z4941,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1862,(R Z6028 u64 64),Z1862,Z1862⟩,⟨(R u49 Z2590 49),Z7084,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z506 u78 78),Z4056,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1388,(R (R Z5086 u14 14) u78 78),Z1388,Z1388⟩,⟨(R u103 Z2065 103),(R (R Z6318 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u120 Z2874 120),(R (R Z7434 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R Z746 u16 16),Z4268,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1485 93),Z5236,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2249,Z6596,Z2249,Z2249⟩,⟨(R (R u60 Z3078 60) u64 64),Z7520,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z3304 120),Z7555,(R u65 Z27 65)⟩,⟨Z894,Z4520,Z894,Z894⟩,⟨(R u29 Z1509 29),Z5335,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2298 45),Z6692,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z167,Z3566,Z167,Z167⟩,⟨(R u93 Z1082 93),Z4828,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1797 103),Z5654,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2505 49),Z6903,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3800,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1309,Z4980,Z1309,Z1309⟩,⟨Z1957,(R (R Z6112 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u120 Z2666 120),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z550,(R (R Z4137 u14 14) u78 78),Z550,Z550⟩,⟨Z1416,(R (R Z5117 u14 14) u78 78),Z1416,Z1416⟩,⟨(R u106 Z2170 106),Z6392,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2934 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3339,Z7705,(R u1 Z44 1)⟩,⟨Z934,Z4742,Z934,Z934⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5384,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2326 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z190,Z3619,Z190,Z190⟩,⟨(R u88 Z1135 88),Z4866,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1827,Z5756,Z1827,Z1827⟩,⟨(R u49 Z2523 49),Z6948,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u88 Z391 88),Z3868,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1345,Z5012,Z1345,Z1345⟩,⟨(R u103 Z2015 103),Z6208,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2757 u56 56),Z7309,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z574,(R (R Z4156 u14 14) u78 78),Z574,Z574⟩,⟨(R u60 Z1432 60),(R (R Z5148 u14 14) u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u106 Z2188 106),Z6500,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3430,(R Z7747 u64 64),(R u1 Z92 1)⟩,⟨Z992,Z4768,Z992,Z992⟩,⟨(R u88 Z1641 88),Z5468,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6807,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z277,Z3689,Z277,Z277⟩,⟨(R u88 Z1184 88),(R (R Z4919 u14 14) u78 78),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1847,Z5986,Z1847,Z1847⟩,⟨(R u113 Z2556 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z3978 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1369,(R (R Z5067 u14 14) u78 78),Z1369,Z1369⟩,⟨(R (R Z2051 u39 39) u56 56),Z6288,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u63 Z2802 63),(R (R Z7407 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z611,Z4204,Z611,Z611⟩,⟨(R Z1464 u124 124),Z5211,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2229,Z6556,Z2229,Z2229⟩,⟨(R u60 Z3055 60),Z7494,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3501,(R Z7802 u64 64),(R u65 Z130 65)⟩,⟨(R u88 Z1020 88),Z4794,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1734 u42 42),Z5545,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6855 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z317,Z3759,Z317,Z317⟩,⟨(R u120 (R u88 Z1246 88) 120),Z4950,(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨Z1866,(R (R Z6042 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u113 Z2604 113),Z7089,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z517,Z4077,Z517,Z517⟩,⟨Z1392,(R (R Z5091 u14 14) u78 78),Z1392,Z1392⟩,⟨Z2071,(R (R Z6328 u16 16) u80 80),Z2071,Z2071⟩,⟨(R u120 Z2878 120),(R (R Z7438 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z767,Z4278,Z767,Z767⟩,⟨(R u93 Z1489 93),Z5258,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2260,Z6612,Z2260,Z2260⟩,⟨Z3158,Z7525,Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3202,Z7536,(R u1 Z5 1)⟩,⟨Z776,Z4306,Z776,Z776⟩,⟨(R u93 Z1495 93),Z5268,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u106 Z2270 106),Z6644,(R u106 Z2270 106),(R u106 Z2270 106)⟩⟩,⟨⟨Z148,Z3512,Z7808,Z148⟩,⟨(R u88 Z1027 88),Z4803,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u106 Z1752 106),Z5572,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2472,Z6864,Z2472,Z2472⟩⟩,⟨⟨Z331,Z3764,Z331,Z331⟩,⟨(R u29 Z1260 29),Z4960,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z1894 u39 39),Z6064,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2615 113),Z7101,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z533,Z4100,Z533,Z533⟩,⟨Z1405,(R (R Z5100 u14 14) u78 78),Z1405,Z1405⟩,⟨(R u120 Z2076 120),(R (R Z6341 u16 16) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2883 120),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3317,Z7586,(R u65 Z32 65)⟩,⟨Z905,Z4600,Z905,Z905⟩,⟨(R u93 Z1535 93),Z5347,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2314 109),Z6717,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z178,Z3589,Z178,Z178⟩,⟨(R Z1116 u24 24),Z4839,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z1810 103),Z5666,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2510 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z360,Z3820,Z360,Z360⟩,⟨Z1322,Z4989,Z1322,Z1322⟩,⟨Z1971,Z6148,Z1971,Z1971⟩,⟨(R u113 Z2714 113),Z7246,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z559,(R (R Z4145 u14 14) u78 78),Z559,Z559⟩,⟨Z1421,(R (R Z5127 u14 14) u78 78),Z1421,Z1421⟩,⟨(R u106 Z2176 106),Z6412,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u60 Z2959 60),(R (R Z7462 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3382,(R Z7722 u64 64),(R u65 Z65 65)⟩,⟨Z960,(R (R Z4752 u14 14) u78 78),Z960,Z960⟩,⟨(R u93 Z1591 93),Z5419,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2337 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3639,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1160,(R (R Z4904 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1832,Z5855,Z1832,Z1832⟩,⟨(R u49 Z2528 49),Z6957,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z406,Z3877,Z406,Z406⟩,⟨Z1351,Z5042,Z1351,Z1351⟩,⟨(R u103 Z2024 103),Z6228,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2769,Z7318,Z2769,Z2769⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4169 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1442,(R (R Z5160 u14 14) u78 78),Z1442,Z1442⟩,⟨Z2209,Z6516,Z2209,Z2209⟩,⟨(R u63 Z3012 63),(R (R Z7479 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3463,(R Z7758 u64 64),(R u1 Z103 1)⟩,⟨Z1003,Z4773,Z1003,Z1003⟩,⟨(R Z1655 u80 80),Z5494,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 Z2412 109),Z6833,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3706,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 Z1228 88),Z4926,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1852,Z6004,Z1852,Z1852⟩,⟨(R u49 Z2576 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z488,Z4012,Z488,Z488⟩,⟨Z1378,(R (R Z5075 u14 14) u78 78),Z1378,Z1378⟩,⟨(R u103 Z2058 103),(R (R Z6305 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z7414 u16 16) u80 80),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R Z617 u80 80),Z4220,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1471 29),Z5223,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2238,Z6572,Z2238,Z2238⟩,⟨(R u60 Z3066 60),Z7512,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3208,Z7547,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4345,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1499 93),Z5298,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2277,Z6660,Z2277,Z2277⟩⟩,⟨⟨Z160,Z3536,Z7823,Z160⟩,⟨(R u88 Z1032 88),Z4815,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u106 Z1756 106),Z5603,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2482,Z6874,Z2482,Z2482⟩⟩,⟨⟨(R u103 Z336 103),Z3771,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1278,Z4968,Z1278,Z1278⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6080,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2628,Z7158,Z2628,Z2628⟩⟩,⟨⟨Z541,(R (R Z4126 u14 14) u78 78),Z541,Z541⟩,⟨Z1409,(R (R Z5105 u14 14) u78 78),Z1409,Z1409⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u120 Z2887 120),(R (R Z7447 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3321,(R Z7611 u64 64),(R u1 Z37 1)⟩,⟨Z920,Z4735,Z920,Z920⟩,⟨(R u29 Z1555 29),Z5358,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2318 109),Z6735,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z183,Z3596,Z183,Z183⟩,⟨(R Z1121 u24 24),Z4849,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1820,Z5700,Z1820,Z1820⟩,⟨(R u113 Z2514 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3830,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1330,Z4997,Z1330,Z1330⟩,⟨Z1976,(R (R Z6176 u16 16) u80 80),Z1976,Z1976⟩,⟨Z2743,(R (R Z7298 u16 16) u80 80),Z2743,Z2743⟩⟩,⟨⟨Z563,(R (R Z4149 u14 14) u78 78),Z563,Z563⟩,⟨Z1425,(R (R Z5133 u14 14) u78 78),Z1425,Z1425⟩,⟨(R u106 Z2180 106),Z6428,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z2982 106),(R (R Z7466 u16 16) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3395,Z7733,(R u65 Z69 65)⟩,⟨Z983,(R (R Z4756 u14 14) u78 78),Z983,Z983⟩,⟨(R (R Z1627 u16 16) u24 24),Z5441,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z6791 u16 16) u80 80),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3645,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1170 u24 24),(R (R Z4908 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1836,Z5964,Z1836,Z1836⟩,⟨(R u49 Z2532 49),Z6986,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,(R (R Z5058 u14 14) u78 78),Z1355,Z1355⟩,⟨(R u103 Z2028 103),Z6252,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u120 Z2774 120),(R (R Z7400 u16 16) u80 80),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z594,(R (R Z4182 u14 14) u78 78),Z594,Z594⟩,⟨Z1450,(R (R Z5185 u14 14) u78 78),Z1450,Z1450⟩,⟨Z2214,(R Z6532 u64 64),Z2214,Z2214⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,(R Z7775 u64 64),(R u65 Z117 65)⟩,⟨(R Z1010 u24 24),Z4782,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5521,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2435,Z6841,Z2435,Z2435⟩⟩,⟨⟨(R Z299 u78 78),Z3726,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u88 Z1235 88),Z4932,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1857,Z6016,Z1857,Z1857⟩,⟨(R u49 Z2587 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4050 u14 14) u78 78),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1383,(R (R Z5079 u14 14) u78 78),Z1383,Z1383⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z6312 u16 16) u80 80),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u120 (R u88 Z2870 88) 120),(R (R Z7418 u16 16) u80 80),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4254,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1477 29),Z5229,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2242,Z6584,Z2242,Z2242⟩,⟨(R (R u60 Z3074 60) u64 64),Z7517,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7551 u64 64),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4388,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1504 29),Z5328,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2286,Z6676,Z2286,Z2286⟩⟩,⟨⟨Z164,Z3542,Z164,Z164⟩,⟨(R u29 Z1044 29),Z4824,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1788 u39 39),Z5638,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2486 u80 80),Z6888,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z343,Z3794,Z343,Z343⟩,⟨(R u93 Z1292 93),Z4974,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1937,(R Z6100 u64 64),Z1937,Z1937⟩,⟨(R u60 Z2648 60),(R (R Z7195 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z546,(R (R Z4134 u14 14) u78 78),Z546,Z546⟩,⟨Z1413,(R (R Z5113 u14 14) u78 78),Z1413,Z1413⟩,⟨(R u106 Z2164 106),Z6368,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u113 Z2921 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3328,(R Z7622 u64 64),(R u1 Z41 1)⟩,⟨Z931,Z4739,Z931,Z931⟩,⟨(R u29 Z1565 29),Z5373,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2322 109),Z6759,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z187,Z3616,Z187,Z187⟩,⟨(R u88 Z1132 88),Z4859,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1824,Z5723,Z1824,Z1824⟩,⟨(R u113 Z2519 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3860,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1342,Z5006,Z1342,Z1342⟩,⟨(R u103 Z2009 103),Z6196,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2753,(R (R Z7305 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z568,(R (R Z4153 u14 14) u78 78),Z568,Z568⟩,⟨(R u60 Z1429 60),(R (R Z5142 u14 14) u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u106 Z2185 106),Z6444,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u106 Z2992 106),(R (R Z7470 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3422,Z7741,(R u1 Z89 1)⟩,⟨Z988,(R (R Z4762 u14 14) u78 78),Z988,Z988⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5454,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2383 45),Z6800,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z263,Z3654,Z263,Z263⟩,⟨(R u88 Z1179 88),(R (R Z4912 u14 14) u78 78),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1844,Z5976,Z1844,Z1844⟩,⟨(R u113 Z2553 113),Z7017,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z455,Z3885,Z455,Z455⟩,⟨Z1359,(R (R Z5062 u14 14) u78 78),Z1359,Z1359⟩,⟨Z2043,Z6268,Z2043,Z2043⟩,⟨Z2780,(R (R Z7404 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z605,Z4194,Z605,Z605⟩,⟨(R Z1461 u124 124),Z5203,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2223,Z6544,Z2223,Z2223⟩,⟨(R (R Z3050 u124 124) u127 127),Z7490,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,Z7798,(R u65 Z127 65)⟩,⟨(R u88 Z1016 88),Z4789,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5537,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2457 u16 16),Z6848,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z306,Z3741,Z306,Z306⟩,⟨(R u120 (R u88 Z1242 88) 120),Z4942,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1863,Z6032,Z1863,Z1863⟩,⟨(R u49 Z2591 49),Z7085,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z512,Z4058,Z512,Z512⟩,⟨Z1389,(R (R Z5088 u14 14) u78 78),Z1389,Z1389⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R Z6320 u16 16) u80 80),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u120 (R u88 Z2875 88) 120),(R (R Z7435 u16 16) u80 80),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨(R Z747 u16 16),Z4270,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1486 93),Z5242,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2250 60),(R Z6600 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7521 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u120 Z3305 120),(R Z7556 u64 64),(R u65 Z28 65)⟩,⟨Z895,Z4556,Z895,Z895⟩,⟨(R u93 Z1527 93),Z5338,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2301 45),Z6704,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z172,Z3572,Z172,Z172⟩,⟨Z1091,Z4829,Z1091,Z1091⟩,⟨(R u103 Z1798 103),Z5657,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2506 113),Z6907,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z347,Z3810,Z347,Z347⟩,⟨Z1311,Z4981,Z1311,Z1311⟩,⟨Z1962,Z6120,Z1962,Z1962⟩,⟨(R u120 Z2673 120),Z7205,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z551,(R (R Z4138 u14 14) u78 78),Z551,Z551⟩,⟨(R u60 Z1417 60),(R (R Z5118 u14 14) u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2171 106),Z6396,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2942,(R (R Z7458 u16 16) u80 80),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,Z7706,(R u1 Z45 1)⟩,⟨Z936,Z4745,Z936,Z936⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5385,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2328 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z191,Z3620,Z191,Z191⟩,⟨(R u88 Z1137 88),Z4870,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1828,Z5759,Z1828,Z1828⟩,⟨(R u49 Z2524 49),Z6949,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z392,Z3873,Z392,Z392⟩,⟨Z1346,Z5015,Z1346,Z1346⟩,⟨(R u103 Z2016 103),Z6212,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 Z2762 120),Z7310,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z579,(R (R Z4165 u14 14) u78 78),Z579,Z579⟩,⟨(R u60 Z1433 60),(R (R Z5151 u14 14) u78 78),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2189,Z6504,Z2189,Z2189⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7474 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3434,Z7748,(R u1 Z99 1)⟩,⟨Z993,Z4769,Z993,Z993⟩,⟨(R u88 Z1643 88),Z5471,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2395 45),Z6809,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z285,Z3690,Z285,Z285⟩,⟨Z1187,Z4922,Z1187,Z1187⟩,⟨Z1848,Z5988,Z1848,Z1848⟩,⟨(R u113 Z2557 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z482 u14 14) u42 42),(R (R Z3979 u14 14) u78 78),(R (R Z482 u14 14) u42 42),(R (R Z482 u14 14) u42 42)⟩,⟨Z1370,(R (R Z5068 u14 14) u78 78),Z1370,Z1370⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z6294 u16 16) u80 80),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u63 Z2805 63),(R (R Z7408 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z612 u80 80),Z4213,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1465 u124 124),Z5213,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2230,Z6560,Z2230,Z2230⟩,⟨(R u60 Z3056 60),Z7495,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨Z139,Z3503,Z7803,Z139⟩,⟨(R u88 Z1021 88),Z4797,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1735,Z5546,Z1735,Z1735⟩,⟨(R (R Z2461 u16 16) u64 64),Z6856,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R Z322 u39 39),Z3760,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u120 (R u88 Z1247 88) 120),Z4952,(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨Z1867,(R (R Z6044 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u113 Z2605 113),Z7092,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z518,Z4083,Z518,Z518⟩,⟨Z1393,(R (R Z5092 u14 14) u78 78),Z1393,Z1393⟩,⟨(R u120 Z2072 120),(R (R Z6330 u16 16) u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R Z7439 u16 16) u80 80),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R Z771 u80 80),Z4280,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1490 93),Z5259,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2261 60),Z6620,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7529,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3205,Z7537,(R u1 Z11 1)⟩,⟨Z830,Z4314,Z830,Z830⟩,⟨(R u93 Z1496 93),Z5271,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u106 Z2272 106),Z6648,(R u106 Z2272 106),(R u106 Z2272 106)⟩⟩,⟨⟨Z156,Z3527,Z7809,Z156⟩,⟨(R u88 Z1028 88),Z4804,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u106 Z1753 106),Z5579,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2473,(R Z6868 u64 64),Z2473,Z2473⟩⟩,⟨⟨(R u103 Z333 103),Z3765,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1261 29),Z4961,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6068,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2616 113),Z7122,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z534,(R (R Z4122 u14 14) u78 78),Z534,Z534⟩,⟨Z1406,(R (R Z5102 u14 14) u78 78),Z1406,Z1406⟩,⟨Z2083,(R (R Z6342 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u120 (R u88 Z2884 88) 120),(R (R Z7444 u16 16) u80 80),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3318,(R Z7587 u64 64),(R u65 Z34 65)⟩,⟨Z906,Z4687,Z906,Z906⟩,⟨(R Z1552 u78 78),Z5350,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2315 109),Z6723,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z180,Z3591,Z180,Z180⟩,⟨(R Z1117 u24 24),Z4840,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1815,Z5674,Z1815,Z1815⟩,⟨(R u113 Z2511 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z366,Z3821,Z366,Z366⟩,⟨Z1323,Z4991,Z1323,Z1323⟩,⟨Z1972,Z6152,Z1972,Z1972⟩,⟨Z2731,Z7267,Z2731,Z2731⟩⟩,⟨⟨Z560,(R (R Z4146 u14 14) u78 78),Z560,Z560⟩,⟨(R u60 Z1422 60),(R (R Z5128 u14 14) u78 78),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u106 Z2177 106),Z6416,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2964,(R (R Z7463 u16 16) u80 80),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3384,(R Z7726 u64 64),(R u65 Z66 65)⟩,⟨Z962,(R (R Z4753 u14 14) u78 78),Z962,Z962⟩,⟨(R u93 Z1593 93),Z5426,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R (R Z6786 u16 16) u80 80),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3641,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1161,(R (R Z4905 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1833,Z5874,Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R Z6958 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3878,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1352,Z5045,Z1352,Z1352⟩,⟨(R u103 Z2025 103),(R (R Z6233 u16 16) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u120 Z2771 120),Z7323,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4170 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1444,(R (R Z5163 u14 14) u78 78),Z1444,Z1444⟩,⟨Z2210,Z6524,Z2210,Z2210⟩,⟨(R u63 Z3018 63),(R (R Z7481 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3464,(R Z7762 u64 64),(R u1 Z104 1)⟩,⟨Z1004,Z4774,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5501,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6838 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3716,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4927,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1853,Z6006,Z1853,Z1853⟩,⟨(R u49 Z2578 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u106 Z489 106),Z4014,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1380,(R (R Z5076 u14 14) u78 78),Z1380,Z1380⟩,⟨(R u120 (R u103 Z2059 103) 120),(R (R Z6306 u16 16) u80 80),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u103 Z2832 103),(R (R Z7415 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4231,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1473 29),Z5224,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2239,Z6574,Z2239,Z2239⟩,⟨(R u60 Z3067 60),Z7513,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3209,Z7548,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4346,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1500,Z5305,Z1500,Z1500⟩,⟨(R u106 Z2279 106),Z6664,(R u106 Z2279 106),(R u106 Z2279 106)⟩⟩,⟨⟨Z161,Z3538,Z7833,Z161⟩,⟨(R u88 Z1033 88),Z4816,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1761,Z5608,Z1761,Z1761⟩,⟨(R Z2483 u80 80),Z6875,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z340,Z3773,Z340,Z340⟩,⟨(R u93 Z1281 93),Z4969,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6084,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u60 Z2637 60),(R (R Z7188 u16 16) u80 80),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z542,(R (R Z4128 u14 14) u78 78),Z542,Z542⟩,⟨Z1410,(R (R Z5106 u14 14) u78 78),Z1410,Z1410⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6352,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u49 Z2895 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3323,Z7613,(R u1 Z38 1)⟩,⟨Z926,Z4736,Z926,Z926⟩,⟨(R u29 Z1556 29),Z5361,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2319 109),Z6737,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z184,Z3613,Z184,Z184⟩,⟨(R u88 Z1122 88),Z4850,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1821,Z5708,Z1821,Z1821⟩,⟨(R u113 Z2516 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3854,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1335,Z5000,Z1335,Z1335⟩,⟨(R u103 Z2004 103),Z6180,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2744,(R (R Z7299 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z564,(R (R Z4150 u14 14) u78 78),Z564,Z564⟩,⟨(R u60 Z1426 60),(R (R Z5136 u14 14) u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u106 Z2182 106),Z6432,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z2989 106),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3399,Z7734,(R u65 Z70 65)⟩,⟨Z984,(R (R Z4757 u14 14) u78 78),Z984,Z984⟩,⟨(R (R Z1628 u24 24) u64 64),Z5443,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z244,Z3647,Z244,Z244⟩,⟨(R Z1172 u24 24),(R (R Z4909 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1837,Z5968,Z1837,Z1837⟩,⟨(R u113 Z2550 113),Z6990,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3882,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R (R Z5059 u14 14) u78 78),Z1356,Z1356⟩,⟨(R u103 Z2029 103),Z6256,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u120 Z2775 120),(R (R Z7401 u16 16) u80 80),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z599,(R (R Z4183 u14 14) u78 78),Z599,Z599⟩,⟨Z1451,Z5196,Z1451,Z1451⟩,⟨Z2215,Z6536,Z2215,Z2215⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7486 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,Z7776,(R u65 Z118 65)⟩,⟨(R Z1011 u24 24),Z4786,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5526,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2440,Z6842,Z2440,Z2440⟩⟩,⟨⟨Z300,Z3733,Z300,Z300⟩,⟨(R u120 (R u88 Z1236 88) 120),Z4935,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1859,Z6020,Z1859,Z1859⟩,⟨(R u49 Z2588 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4051 u14 14) u78 78),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1384,(R (R Z5082 u14 14) u78 78),Z1384,Z1384⟩,⟨(R u103 Z2063 103),(R (R Z6314 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u120 Z2871 120),(R (R Z7421 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z724,Z4258,Z724,Z724⟩,⟨(R (R u29 Z1483 29) u61 61),Z5230,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2247,Z6588,Z2247,Z2247⟩,⟨(R (R u60 Z3075 60) u64 64),Z7518,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7552,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4491,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1505 29),Z5329,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2293 u124 124),Z6680,(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z165,Z3559,Z165,Z165⟩,⟨(R u93 Z1070 93),Z4826,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1789,Z5645,Z1789,Z1789⟩,⟨(R Z2487 u80 80),Z6893,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R u103 Z344 103),Z3795,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1304,Z4977,Z1304,Z1304⟩,⟨Z1940,Z6104,Z1940,Z1940⟩,⟨(R Z2651 u56 56),(R (R Z7197 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z547,(R (R Z4135 u14 14) u78 78),Z547,Z547⟩,⟨Z1414,(R (R Z5115 u14 14) u78 78),Z1414,Z1414⟩,⟨(R u106 Z2165 106),Z6384,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u113 Z2927 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3333,(R Z7626 u64 64),(R u1 Z42 1)⟩,⟨Z932,Z4740,Z932,Z932⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5377,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2323 109),Z6766,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z188,Z3617,Z188,Z188⟩,⟨(R u88 Z1133 88),Z4862,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1825,Z5738,Z1825,Z1825⟩,⟨(R u113 Z2521 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z386,Z3861,Z386,Z386⟩,⟨Z1343,Z5007,Z1343,Z1343⟩,⟨(R u103 Z2010 103),Z6200,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2754,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2754,Z2754⟩⟩,⟨⟨Z569,(R (R Z4154 u14 14) u78 78),Z569,Z569⟩,⟨Z1430,(R (R Z5143 u14 14) u78 78),Z1430,Z1430⟩,⟨(R u106 Z2186 106),(R Z6448 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z2994 u124 124),(R (R Z7471 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3424,Z7742,(R u1 Z90 1)⟩,⟨Z989,(R (R Z4763 u14 14) u78 78),Z989,Z989⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5459,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6801,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z266,Z3656,Z266,Z266⟩,⟨(R u88 Z1180 88),(R (R Z4915 u14 14) u78 78),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1845,Z5978,Z1845,Z1845⟩,⟨(R u113 Z2554 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z459,Z3886,Z459,Z459⟩,⟨Z1360,(R (R Z5063 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2045,Z6272,Z2045,Z2045⟩,⟨Z2785,(R (R Z7405 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨Z606,Z4200,Z606,Z606⟩,⟨(R Z1462 u124 124),Z5206,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2224,Z6548,Z2224,Z2224⟩,⟨(R Z3051 u127 127),Z7491,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,Z7800,(R u65 Z128 65)⟩,⟨Z1017,Z4790,Z1017,Z1017⟩,⟨Z1712,Z5540,Z1712,Z1712⟩,⟨(R (R Z2458 u16 16) u64 64),Z6849,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z308,Z3756,Z308,Z308⟩,⟨(R u120 (R u88 Z1243 88) 120),Z4946,(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z1864,Z6036,Z1864,Z1864⟩,⟨(R u113 Z2602 113),Z7086,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z513,Z4062,Z513,Z513⟩,⟨Z1390,(R (R Z5089 u14 14) u78 78),Z1390,Z1390⟩,⟨(R u120 Z2068 120),(R (R Z6322 u16 16) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (R Z7436 u16 16) u80 80),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R Z748 u16 16),Z4274,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1487 93),Z5247,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2252 60),Z6604,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7522,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3306,(R Z7560 u64 64),(R u65 Z29 65)⟩,⟨Z900,Z4567,Z900,Z900⟩,⟨(R u93 Z1530 93),Z5340,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2305 45),(R Z6708 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z175,Z3574,Z175,Z175⟩,⟨Z1095,Z4833,Z1095,Z1095⟩,⟨Z1799,Z5658,Z1799,Z1799⟩,⟨(R u113 Z2507 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z353,Z3813,Z353,Z353⟩,⟨Z1315,Z4982,Z1315,Z1315⟩,⟨Z1963,Z6128,Z1963,Z1963⟩,⟨(R Z2678 u124 124),Z7206,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z555,(R (R Z4140 u14 14) u78 78),Z555,Z555⟩,⟨Z1418,(R (R Z5121 u14 14) u78 78),Z1418,Z1418⟩,⟨(R u106 Z2173 106),Z6405,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2946,(R (R Z7459 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3352,Z7709,(R u65 Z62 65)⟩,⟨Z941,Z4746,Z941,Z941⟩,⟨(R u93 Z1580 93),Z5403,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2329,(R (R Z6782 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z192,Z3632,Z192,Z192⟩,⟨Z1140,Z4871,Z1140,Z1140⟩,⟨Z1829,Z5781,Z1829,Z1829⟩,⟨(R u49 Z2525 49),Z6950,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u88 Z395 88),Z3874,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1347,Z5019,Z1347,Z1347⟩,⟨(R u103 Z2020 103),Z6216,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u120 Z2763 120),Z7311,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z580,(R (R Z4166 u14 14) u78 78),Z580,Z580⟩,⟨Z1434,(R (R Z5152 u14 14) u78 78),Z1434,Z1434⟩,⟨Z2197,Z6508,Z2197,Z2197⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7476 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3437,Z7749,(R u1 Z100 1)⟩,⟨Z997,Z4770,Z997,Z997⟩,⟨Z1645,Z5475,Z1645,Z1645⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6812,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z286,Z3691,Z286,Z286⟩,⟨Z1192,Z4923,Z1192,Z1192⟩,⟨Z1849,Z5992,Z1849,Z1849⟩,⟨(R u113 Z2558 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z3980 u14 14) u78 78),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1374,(R (R Z5071 u14 14) u78 78),Z1374,Z1374⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z6296 u16 16) u80 80),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7409 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R Z613 u80 80),Z4215,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1468 29),Z5216,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2235,Z6564,Z2235,Z2235⟩,⟨(R u60 Z3060 60),Z7496,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨Z141,Z3505,Z7805,Z141⟩,⟨(R u88 Z1022 88),Z4799,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1736 u42 42),Z5553,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2466,Z6858,Z2466,Z2466⟩⟩,⟨⟨(R Z323 u39 39),Z3761,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1248 88),Z4953,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z1869,Z6052,Z1869,Z1869⟩,⟨(R u113 Z2612 113),Z7093,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z519,Z4084,Z519,Z519⟩,⟨Z1394,(R (R Z5093 u14 14) u78 78),Z1394,Z1394⟩,⟨(R u120 Z2073 120),(R (R Z6332 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2880 120),(R (R Z7440 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R Z772 u80 80),Z4290,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1492 93),Z5262,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2262 60),Z6624,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7530 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32455 ok32455)
