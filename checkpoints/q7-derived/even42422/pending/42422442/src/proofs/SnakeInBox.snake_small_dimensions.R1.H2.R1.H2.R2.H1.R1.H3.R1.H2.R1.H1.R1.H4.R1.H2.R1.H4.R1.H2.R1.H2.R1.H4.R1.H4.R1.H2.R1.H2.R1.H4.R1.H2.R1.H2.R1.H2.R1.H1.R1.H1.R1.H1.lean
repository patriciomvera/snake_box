import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s27183 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864791188308672547) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 109962840309806) (lf 92919941079177) (lf 92919941079177)) (lf 1513262256791027728) (lf 68727329169461)) (node (node (lf 13490004103) (lf 9297933711458680799248) (lf 13490004103) (lf 13490004103)) (node (lf 8929043885775664726162) (lf 123158724870216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1827037) (lf 16980517057)) (node (node (lf 9731956873) (lf 9150395795362336374814) (lf 9731956873) (lf 9731956873)) (node (lf 8389140541) (lf 108861583835156) (lf 8389140541) (lf 8389140541)) (lf 15638241445) (lf 3408175)) (node (node (lf 1288081174635470862) (lf 8265096200508301541416) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 15503777927) (lf 68727060930661) (lf 3252619))) (node (node (node (lf 1597587) (lf 12886237248) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 9150449850652492824628) (lf 11745452171) (lf 11745452171)) (lf 132505178546321) (lf 9298276040563618382004)) (node (node (lf 1155085) (lf 9150404794865009737744) (lf 1155085) (lf 1155085)) (node (lf 1098981675319574676) (lf 138552827412566) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1826911) (lf 3293443)) (node (node (lf 3556941829) (lf 8855337962174994251806) (lf 3556941829) (lf 3556941829)) (node (lf 4362592303) (lf 134151425392676) (lf 4362592303) (lf 4362592303)) (lf 15638257863) (lf 3408193)) (node (node (lf 1351843) (lf 7895990184446622285868) (lf 1351843) (lf 1351843)) (lf 114912455614661) (lf 139104127590573) (lf 819734300642795536))) (node (node (node (lf 11074183301) (lf 15033172035) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 138550545711156) (lf 130303739076749) (lf 130303739076749)) (lf 134704470319301) (lf 1117028513516142806)) (node (node (lf 17043571204103) (lf 9298239956233342550032) (lf 17043571204103) (lf 17043571204103)) (node (lf 1107989974220161190) (lf 114358336749576) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1843423) (lf 3457297)) (node (node (lf 47832447049751) (lf 9298239963929923944478) (lf 47832447049751) (lf 47832447049751)) (node (lf 565315) (lf 127557308317776) (lf 565315) (lf 565315)) (lf 108807751488355205353373736) (lf 3178833)) (node (node (lf 8412526040113757855906) (lf 8265006130714777223212) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14027366541) (lf 62129856946257) (lf 10940039198))) (node (node (node (lf 10134610055) (lf 7379409277394614468624) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 9298113881832055013440) (lf 131403384938639) (lf 131403384938639)) (lf 135804116164807) (lf 2072701)) (node (node (lf 96217938911367) (lf 7822194193255813709854) (lf 96217938911367) (lf 96217938911367)) (node (lf 1405189058732654632) (lf 130851279847436) (lf 1405189058732654632) (lf 1405189058732654632)) (lf 1925315) (lf 3473695)) (node (node (lf 118209782145159) (lf 7822230227550390878248) (lf 118209782145159) (lf 118209782145159)) (node (lf 15369674949) (lf 127556637229126) (lf 15369674949) (lf 15369674949)) (lf 136904835670185) (lf 3440993)) (node (node (lf 6715398561535624495238) (lf 123156845821996) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 16040730767) (lf 13651122103080490516530) (lf 11543085091)))) (node (node (node (node (lf 1138821) (lf 12215148598) (lf 1138821) (lf 1138821)) (node (lf 92919873962120) (lf 8855446057362144362542) (lf 92919873962120) (lf 92919873962120)) (lf 1843409) (lf 139104664576181)) (node (node (lf 13490004101) (lf 7822203192758487072784) (lf 13490004101) (lf 13490004101)) (node (lf 64324987412501) (lf 138551887888456) (lf 64324987412501) (lf 64324987412501)) (lf 6510321749) (lf 16175079617)) (node (node (lf 936828446616682632) (lf 9297978755151535980574) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 499757) (lf 91269531746326) (lf 499757) (lf 499757)) (lf 16443547845) (lf 3178809)) (node (node (lf 999903581552427150) (lf 9150593959243499175976) (lf 999903581552427150) (lf 999903581552427150)) (lf 57729259987013) (lf 16175177963) (lf 3187075))) (node (node (node (lf 1409392645) (lf 13423370312) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 109963242962996) (lf 1417261) (lf 1417261)) (lf 14430150867) (lf 2023543)) (node (node (lf 3020038157) (lf 8855301925681393827856) (lf 3020038157) (lf 3020038157)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (lf 15101321431) (lf 3449251)) (node (node (lf 12147925139) (lf 8855392005370522796062) (lf 12147925139) (lf 12147925139)) (node (lf 4228243487) (lf 114360350015526) (lf 4228243487) (lf 4228243487)) (lf 16040911015) (lf 3547567)) (node (node (lf 1351717) (lf 7084360466799689891884) (lf 1351717) (lf 1351717)) (lf 128106595147913) (lf 1957999) (lf 1116971880478433296))) (node (node (node (lf 1105927) (lf 16107724912) (lf 1105927) (lf 1105927)) (node (lf 1062952877763674252) (lf 109963377180726) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 121510330671253) (lf 1112522164304265398)) (node (node (lf 9961448974183116652550) (lf 138548129792016) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362526773) (lf 135249057988616) (lf 4362526773) (lf 4362526773)) (lf 942183) (lf 3211543)) (node (node (lf 10671546515) (lf 138549069316126) (lf 10671546515) (lf 10671546515)) (node (lf 1614019) (lf 1933420) (lf 1614019) (lf 1614019)) (lf 136904835915977) (lf 3424597)) (node (node (lf 1368103) (lf 7896107278036934131756) (lf 1368103) (lf 1368103)) (lf 15906611397) (lf 1657386792662171728) (lf 783718705078321192))) (node (node (node (lf 13355901063) (lf 86871082516496) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176664260750) (lf 8855446067257749012544) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 122609976533143) (lf 1711436585126035516)) (node (node (lf 6420178585566483398790) (lf 94568603549726) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1414164371881738282) (lf 90169483231246) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 8929278100447367282850) (lf 3195173)) (node (node (lf 1237129) (lf 9297969753449839362088) (lf 1237129) (lf 1237129)) (node (lf 1630279) (lf 135253889826896) (lf 1630279) (lf 1630279)) (lf 9150634525732254580904) (lf 3539297)) (node (node (lf 8486322024707295297670) (lf 136350985551916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16040845455) (lf 16577880275) (lf 11677319203)))) (node (node (node (node (lf 1138823) (lf 963875879145439267) (lf 1138823) (lf 1138823)) (node (lf 127554691580040) (lf 131953073193006) (lf 127554691580040) (lf 127554691580040)) (lf 16174948553) (lf 136905641205941)) (node (node (lf 7379454313395251101828) (lf 7379508356586416799760) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 64324987297813) (lf 9298167936022699835476) (lf 64324987297813) (lf 64324987297813)) (lf 761941) (lf 138554573062336)) (node (node (lf 12013707411) (lf 7896071241543333707806) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 108861718052886) (lf 12953559213) (lf 12953559213)) (lf 7047274567) (lf 3309881)) (node (node (lf 1581201) (lf 9298275998224501112872) (lf 1581201) (lf 1581201)) (lf 57729259986953) (lf 15906726061) (lf 3416479))) (node (node (node (lf 4630814725) (lf 14227767363) (lf 4630814725) (lf 4630814725)) (node (lf 11068532865973856059428) (lf 9150548929844295155764) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 14430134419) (lf 13798705064517816729654)) (node (node (lf 9731940491) (lf 9298059812248247402512) (lf 9731940491) (lf 9731940491)) (node (lf 7986405399) (lf 138555109113976) (lf 7986405399) (lf 7986405399)) (lf 1826975) (lf 3383707)) (node (node (lf 14295408773) (lf 8855401012569777553438) (lf 14295408773) (lf 14295408773)) (node (lf 12819292335) (lf 108862791794726) (lf 12819292335) (lf 12819292335)) (lf 1908841) (lf 3342661)) (node (node (lf 99517413531813) (lf 98967589650476) (lf 99517413531813) (lf 99517413531813)) (lf 1044949476249747652) (lf 16175194343) (lf 10939924496))) (node (node (node (lf 1543626759) (lf 16644595832) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 123157516910646) (lf 61026049777679) (lf 61026049777679)) (lf 1098999269653364884) (lf 8121147497)) (node (node (lf 87420906365063) (lf 8264898036627138740254) (lf 87420906365063) (lf 87420906365063)) (node (lf 8120705079) (lf 127552476479496) (lf 8120705079) (lf 8120705079)) (lf 1990885) (lf 3391773)) (node (node (lf 12282224791) (lf 9297933724652820332584) (lf 12282224791) (lf 12282224791)) (node (lf 11953940559313576148996) (lf 129757942218856) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 132506789388489) (lf 3424599)) (node (node (lf 100617059377319) (lf 8265096202707324796972) (lf 100617059377319) (lf 100617059377319)) (lf 120960239304844) (lf 16175194349) (lf 1134999476013858856))) (node (node (node (lf 40134926016521) (lf 9150341744470226436112) (lf 40134926016521) (lf 40134926016521)) (node (lf 7717969971) (lf 131954281152576) (lf 7717969971) (lf 7717969971)) (lf 1108007568553951382) (lf 16980549821)) (node (node (lf 44531361898505) (lf 7895990176750040891422) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564851) (lf 1163278) (lf 1564851) (lf 1564851)) (lf 7852630117) (lf 3309863)) (node (node (lf 156136825323532) (lf 7896071247040891846696) (lf 156136825323532) (lf 156136825323532)) (lf 12027736550504384708614) (lf 7315742763) (lf 3309929)) (node (node (lf 57727112241189) (lf 98967723868206) (lf 57727112241189) (lf 57727112241189)) (lf 130856783577230) (lf 2007157) (lf 864790095440904244)))) (node (node (node (node (lf 1204363) (lf 1135012667535654947) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 100067638165556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 15101206729) (lf 139104664330421)) (node (node (lf 9597722763) (lf 98965710602256) (lf 9597722763) (lf 9597722763)) (node (lf 134702859460773) (lf 138552693194836) (lf 134702859460773) (lf 134702859460773)) (lf 16980386013) (lf 3195139)) (node (node (lf 945853788350218387) (lf 9298023791147809767454) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 16980091053) (lf 134150485868566) (lf 16980091053) (lf 16980091053)) (lf 7986798631) (lf 3506491)) (node (node (lf 303139) (lf 6715398563727063498796) (lf 303139) (lf 303139)) (lf 57729796874249) (lf 16980517101) (lf 3539325))) (node (node (node (lf 13221568645) (lf 1117015865977405536) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 123157382692916) (lf 95119232770189) (lf 95119232770189)) (lf 64327135043605) (lf 136905775440055)) (node (node (lf 11610988677) (lf 9298113855443775946768) (lf 11610988677) (lf 11610988677)) (node (lf 105015642742935) (lf 81372987424776) (lf 105015642742935) (lf 105015642742935)) (lf 193520556818524) (lf 3293449)) (node (node (lf 1237015) (lf 9150593953745941037086) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 114362363281476) (lf 1581121) (lf 1581121)) (lf 62129453998121) (lf 3342663)) (node (node (lf 125906229469349) (lf 9297978762848117375020) (lf 125906229469349) (lf 125906229469349)) (lf 1044949476249747592) (lf 16040911023) (lf 810737553727979550))) (node (node (node (lf 9597689991) (lf 6198817656675055681552) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 8265042170506912530496) (lf 131403384971431) (lf 131403384971431)) (lf 65426780905495) (lf 136905775554793)) (node (node (lf 11745239183) (lf 92369580261406) (lf 11745239183) (lf 11745239183)) (node (lf 8120606761) (lf 91268860657676) (lf 8120606761) (lf 8120606761)) (lf 1990887) (lf 3522845)) (node (node (lf 14429905047) (lf 8264925063722461151272) (lf 14429905047) (lf 14429905047)) (node (lf 13490495621) (lf 108864805060676) (lf 13490495621) (lf 13490495621)) (lf 128108474212521) (lf 3539291)) (node (node (lf 127005875314855) (lf 9298122878036193493036) (lf 127005875314855) (lf 127005875314855)) (lf 16040730823) (lf 16175177937) (lf 819749701120606252))) (node (node (node (lf 9740205152083120300038) (lf 6715389541134645952528) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16308936883) (lf 8855392028460266979400) (lf 16308936883) (lf 16308936883)) (lf 778333) (lf 16980582641)) (node (node (lf 1225023080250851336) (lf 95668115193886) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1548349) (lf 90169885884436) (lf 1548349) (lf 1548349)) (lf 6778560549) (lf 3375405)) (node (node (lf 1302559) (lf 8265042157312772997160) (lf 1302559) (lf 1302559)) (lf 127008023060679) (lf 130857723322538) (lf 3285391)) (node (node (lf 2751766537) (lf 7822284274044454305838) (lf 2751766537) (lf 2751766537)) (lf 53331750363153) (lf 68727597867093) (lf 1135006073083625524))))) (node (node (node (node (node (lf 155655) (lf 864791194952532022) (lf 155655) (lf 155655)) (node (lf 128104447402149) (lf 8265096203806836424750) (lf 128104447402149) (lf 128104447402149)) (lf 1513271052884049936) (lf 136905641320661)) (node (node (lf 9731907717) (lf 94567664025616) (lf 9731907717) (lf 9731907717)) (node (lf 1482805) (lf 9298239987019668127816) (lf 1482805) (lf 1482805)) (lf 1810643) (lf 16980385985)) (node (node (lf 9731940489) (lf 9297969747952281223198) (lf 9731940489) (lf 9731940489)) (node (lf 4094074925) (lf 127553281785876) (lf 4094074925) (lf 4094074925)) (lf 16443613413) (lf 3457327)) (node (node (lf 10671546511) (lf 9150539916047970631720) (lf 10671546511) (lf 10671546511)) (lf 8486466154191170060422) (lf 62129722662957) (lf 3342711))) (node (node (node (lf 7158066364012550996100) (lf 12885450816) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 9298023803242437673012) (lf 15772016811) (lf 15772016811)) (lf 1728595) (lf 9150688575524852891828)) (node (node (lf 1140957195) (lf 9297978747454954586128) (lf 1140957195) (lf 1140957195)) (node (lf 1098977826827436180) (lf 9298240000213807661152) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 6510338135) (lf 3326211)) (node (node (lf 5704425477) (lf 9298059819944828796958) (lf 5704425477) (lf 5704425477)) (node (lf 4362592287) (lf 108862657576996) (lf 4362592287) (lf 4362592287)) (lf 15638257831) (lf 3473729)) (node (node (lf 1368227) (lf 8264925065921484406828) (lf 1368227) (lf 1368227)) (lf 128106595147973) (lf 15906676909) (lf 819744752043212816))) (node (node (node (lf 13221666949) (lf 15033983072) (lf 13221666949) (lf 13221666949)) (node (lf 846771849111306380) (lf 8265006136212335362102) (lf 846771849111306380) (lf 846771849111306380)) (lf 117112149942421) (lf 1117028513516142774)) (node (node (lf 25840603766799) (lf 131951059927056) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107989974220161174) (lf 1114120) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1843421) (lf 3522833)) (node (node (lf 10256777044239291965458) (lf 131951999451166) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 581699) (lf 129756331606096) (lf 581699) (lf 581699)) (lf 136905372803303) (lf 3244369)) (node (node (lf 8412490009117514285188) (lf 9150449846254446313516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15906611409) (lf 62129856913489) (lf 10603749406))) (node (node (node (lf 11208351879) (lf 7822131135164449013776) (lf 11208351879) (lf 11208351879)) (node (lf 855780147877691534) (lf 116561118134336) (lf 855780147877691534) (lf 855780147877691534)) (lf 118211661586583) (lf 1711436585663037532)) (node (node (lf 10671480967) (lf 7895981169550786134046) (lf 10671480967) (lf 10671480967)) (node (lf 516157) (lf 135249326424076) (lf 516157) (lf 516157)) (lf 1925283) (lf 3490079)) (node (node (lf 7896026205551422750854) (lf 8264952085320225423400) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 14295801989) (lf 134153707094086) (lf 14295801989) (lf 14295801989)) (lf 9150666052579048063176) (lf 3473761)) (node (node (lf 8486322024707362447522) (lf 9298239971626505338924) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 16040845511) (lf 16577896691) (lf 11544059948)))) (node (node (node (node (lf 1204357) (lf 12214362166) (lf 1204357) (lf 1204357)) (node (lf 127554691580068) (lf 9150593962542034059310) (lf 127554691580068) (lf 127554691580068)) (lf 1974481) (lf 134706483601589)) (node (node (lf 11342585993) (lf 7895990169053459496976) (lf 11342585993) (lf 11342585993)) (node (lf 3557072917) (lf 9150548947436481200212) (lf 3557072917) (lf 3557072917)) (lf 8389402717) (lf 138555110064352)) (node (node (lf 1543675923) (lf 100066161770526) (lf 1543675923) (lf 1543675923)) (node (lf 8389107757) (lf 91269531746326) (lf 8389107757) (lf 8389107757)) (lf 16443547813) (lf 3211577)) (node (node (lf 1302673) (lf 9298167911833444024360) (lf 1302673) (lf 1302673)) (lf 40136939708425) (lf 132507057873069) (lf 3219847))) (node (node (node (lf 2483134469) (lf 1008922877850550356) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964941) (lf 8265096207105371308084) (lf 59926403964941) (lf 59926403964941)) (lf 16309199059) (lf 66528440377399)) (node (node (lf 3020005381) (lf 9150449830861283524624) (lf 3020005381) (lf 3020005381)) (node (lf 3691405335) (lf 138553498501216) (lf 3691405335) (lf 3691405335)) (lf 1843423) (lf 3482023)) (node (node (lf 14295408787) (lf 9150539910550412492830) (lf 14295408787) (lf 14295408787)) (node (lf 12953575607) (lf 1359910) (lf 12953575607) (lf 12953575607)) (lf 16577781959) (lf 3178821)) (node (node (lf 29140078370853) (lf 8264952087519248678956) (lf 29140078370853) (lf 29140078370853)) (lf 114912455598217) (lf 62129856897071) (lf 1116982327450206224))) (node (node (node (lf 1006706695) (lf 1135043456478969976) (lf 1006706695) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 116560447045686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 134704470204565) (lf 2039929)) (node (node (lf 87420906365067) (lf 6346436652957855711262) (lf 87420906365067) (lf 87420906365067)) (node (lf 3691421737) (lf 107761266884616) (lf 3691421737) (lf 3691421737)) (lf 106994141370981130044981282) (lf 3277079)) (node (node (lf 12282159251) (lf 6715389554328785485864) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 1949806) (lf 1630403) (lf 1630403)) (lf 136904835915945) (lf 3490133)) (node (node (lf 30239724216359) (lf 9298059827641410191404) (lf 30239724216359) (lf 30239724216359)) (lf 14832672909) (lf 1657386792662138960) (lf 819747502097350696))) (node (node (node (lf 13356032135) (lf 6641584550441164013584) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664227982) (lf 9150593972437638709312) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 135804116066455) (lf 14020088509751603462204)) (node (node (lf 1187857) (lf 6641611579735509680158) (lf 1187857) (lf 1187857)) (node (lf 1564861) (lf 91268994875406) (lf 1564861) (lf 1564861)) (lf 7315726437) (lf 3326245)) (node (node (lf 1220745) (lf 7084369471799921393704) (lf 1220745) (lf 1220745)) (node (lf 56630687899719) (lf 134155988795496) (lf 56630687899719) (lf 56630687899719)) (lf 9150666052579047833768) (lf 3309923)) (node (node (lf 1384489) (lf 138550008840236) (lf 1384489) (lf 1384489)) (lf 130856783577286) (lf 16577880243) (lf 11678277678)))) (node (node (node (node (lf 1204359) (lf 1008911880586788928) (lf 1204359) (lf 1204359)) (node (lf 127554691563656) (lf 136351119769646) (lf 127554691563656) (lf 127554691563656)) (lf 14027399313) (lf 136905641074869)) (node (node (lf 1138699) (lf 8855247882485865283600) (lf 1138699) (lf 1138699)) (node (lf 99517816152213) (lf 123159530176596) (lf 99517816152213) (lf 99517816152213)) (lf 1024093) (lf 136355549806784)) (node (node (lf 14161191059) (lf 8265006123018195828766) (lf 14161191059) (lf 14161191059)) (node (lf 16980123837) (lf 114359276273686) (lf 16980123837) (lf 16980123837)) (lf 7047274535) (lf 3359035)) (node (node (lf 1843345) (lf 136350717116456) (lf 1843345) (lf 1843345)) (lf 57729796874309) (lf 139104396091621) (lf 3441021))) (node (node (node (lf 9463472261) (lf 14228676692) (lf 9463472261) (lf 9463472261)) (node (lf 11068532857727317475340) (lf 117659824472116) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 16309182611) (lf 136905775538391)) (node (node (lf 11610988683) (lf 109960827043856) (lf 11610988683) (lf 11610988683)) (node (lf 30239992635415) (lf 76974940848136) (lf 30239992635415) (lf 30239992635415)) (lf 1843297) (lf 3178761)) (node (node (lf 14295670933) (lf 9150548917749667250206) (lf 14295670933) (lf 14295670933)) (node (lf 12819292319) (lf 114360350015526) (lf 12819292319) (lf 12819292319)) (lf 66528037642343) (lf 3162439)) (node (node (lf 95119098552453) (lf 7084369473998944649260) (lf 95119098552453) (lf 95119098552453)) (lf 936859236700815496) (lf 132507192058031) (lf 9664225296))) (node (node (node (lf 2617434119) (lf 16912769148) (lf 2617434119) (lf 2617434119)) (node (lf 11142112669538808283150) (lf 9150666024534118629430) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1098995421161226388) (lf 8121131113)) (node (node (lf 96216999387271) (lf 8855193846986918133790) (lf 96216999387271) (lf 96216999387271)) (node (lf 8120623145) (lf 134149546344456) (lf 8120623145) (lf 8120623145)) (lf 1876163) (lf 3440925)) (node (node (lf 14429708439) (lf 94569274638376) (lf 14429708439) (lf 14429708439)) (node (lf 11953940565910645915652) (lf 130857453863016) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 132506789388457) (lf 3359067)) (node (node (lf 96218610196615) (lf 8855392013067104190508) (lf 96218610196615) (lf 96218610196615)) (lf 129756332327052) (lf 16175194345) (lf 11275624488))) (node (node (node (lf 9740061023700435124228) (lf 9297915697060171284496) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 92487031301390908245950482) (lf 9298276011418640646208) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1108003719927611542) (lf 16980484317)) (node (node (lf 44531361882121) (lf 8855220868584682405918) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564843) (lf 127552879132686) (lf 1564843) (lf 1564843)) (lf 7315693605) (lf 3326247)) (node (node (lf 156136825651220) (lf 8265006128515753967656) (lf 156136825651220) (lf 156136825651220)) (lf 14430052551) (lf 16040960235) (lf 3178861)) (node (node (lf 2751782921) (lf 7084369475098456277038) (lf 2751782921) (lf 2751782921)) (lf 130856783495310) (lf 66528306159701) (lf 954862087988478004)))) (node (node (node (node (lf 1335435) (lf 1135012670153392192) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 7822284277342989189172) (lf 11745468587) (lf 11745468587)) (lf 16174948553) (lf 134705544077493)) (node (node (lf 11476770955) (lf 7084369458605781860368) (lf 11476770955) (lf 11476770955)) (node (lf 134702322458773) (lf 123159664394326) (lf 134702322458773) (lf 134702322458773)) (lf 1810645) (lf 3219847)) (node (node (lf 1220629) (lf 105563719991326) (lf 1220629) (lf 1220629)) (node (lf 1135012671898681516) (lf 91270471270436) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 6912794663) (lf 3522875)) (node (node (lf 319523) (lf 7084333445201925619756) (lf 319523) (lf 319523)) (lf 12101532530700077023300) (lf 139104396091565) (lf 3383707))) (node (node (node (lf 10000375941) (lf 1135030264486920288) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 131953475846196) (lf 130303739125925) (lf 130303739125925)) (lf 12544308438262509879364) (lf 136905775308983)) (node (node (lf 774698310208405636) (lf 116557896908816) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 135802505322663) (lf 82472499068936) (lf 135802505322663) (lf 135802505322663)) (lf 1585320401457348688) (lf 3178765)) (node (node (lf 30238650327059) (lf 9298167906335885885470) (lf 30238650327059) (lf 30238650327059)) (node (lf 175926223028284) (lf 1605700) (lf 175926223028284) (lf 175926223028284)) (lf 108807751488355205487820872) (lf 3457353)) (node (node (lf 99517413499013) (lf 100067101294636) (lf 99517413499013) (lf 99517413499013)) (lf 1044949476249731208) (lf 1080995317913796782) (lf 819744752982736926))) (node (node (node (lf 10134560903) (lf 6420178585559972954128) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971407) (lf 109964048269376) (lf 131403384971407) (lf 131403384971407)) (lf 12618104422856248672326) (lf 16712130793)) (node (node (lf 96217938911371) (lf 6641602572536254922782) (lf 96217938911371) (lf 96217938911371)) (node (lf 8120705065) (lf 114358605185036) (lf 8120705065) (lf 8120705065)) (lf 1892547) (lf 3359007)) (node (node (lf 118209782145171) (lf 9150368779262130241576) (lf 118209782145171) (lf 118209782145171)) (node (lf 125908377215173) (lf 114362363281476) (lf 125908377215173) (lf 125908377215173)) (lf 136905372803273) (lf 3318163)) (node (node (lf 100617059360903) (lf 117659287601196) (lf 100617059360903) (lf 100617059360903)) (lf 14027382927) (lf 16175145169) (lf 864785690750451747))) (node (node (node (lf 9740205152083120300036) (lf 7084324422609508073488) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12282388627) (lf 116561655005256) (lf 12282388627) (lf 12282388627)) (lf 761939) (lf 16980582625)) (node (node (lf 1225023080250834952) (lf 7084360459103108497438) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 4362575925) (lf 91269397528596) (lf 4362575925) (lf 4362575925)) (lf 15906709733) (lf 3391789)) (node (node (lf 1288063580368977934) (lf 8855337967672552390696) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 118210990497927) (lf 1941613) (lf 3457393)) (node (node (lf 7046766629) (lf 8265006131814288850990) (lf 7046766629) (lf 7046766629)) (lf 62127843385361) (lf 68727597867061) (lf 12080930868))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008906383028650038) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 116559910174766) (lf 128104447402121) (lf 128104447402121)) (lf 1513271053890756624) (lf 136905641320629)) (node (node (lf 92918464454789) (lf 6641611572038928285712) (lf 92918464454789) (lf 92918464454789)) (node (lf 3557187621) (lf 131954818023496) (lf 3557187621) (lf 3557187621)) (lf 1827027) (lf 16712081633)) (node (node (lf 114908697043081) (lf 98966650126366) (lf 114908697043081) (lf 114908697043081)) (node (lf 499765) (lf 134150351650836) (lf 499765) (lf 499765)) (lf 15906676933) (lf 3162419)) (node (node (lf 12819095695) (lf 9298113868637915480104) (lf 12819095695) (lf 12819095695)) (lf 1646665) (lf 68727060930605) (lf 3424633))) (node (node (node (lf 872488965) (lf 13087801408) (lf 872488965) (lf 872488965)) (node (lf 15771984011) (lf 105565196386356) (lf 15771984011) (lf 15771984011)) (lf 5839167571) (lf 9298262528114529304756)) (node (node (lf 3020005387) (lf 100065222246416) (lf 3020005387) (lf 3020005387)) (node (lf 9002857884217955877012) (lf 131956428636256) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6510338079) (lf 3350935)) (node (node (lf 5704687637) (lf 109961766567966) (lf 5704687637) (lf 5704687637)) (node (lf 4228309039) (lf 114360215797796) (lf 4228309039) (lf 4228309039)) (lf 16577847527) (lf 3506497)) (node (node (lf 1400995) (lf 9150368781461153497132) (lf 1400995) (lf 1400995)) (lf 110514274869385) (lf 16980484269) (lf 1008913528579162128))) (node (node (node (lf 13221798021) (lf 16107462768) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674276) (lf 9298023804341949300790) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 134704470319253) (lf 1117028513516011702)) (node (node (lf 25840603750411) (lf 9298275985030361579536) (lf 25840603750411) (lf 25840603750411)) (node (lf 1107986125593821334) (lf 127552476479496) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1843409) (lf 3178773)) (node (node (lf 10256777044238822162438) (lf 9298275992726942973982) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 614467) (lf 130855843250256) (lf 614467) (lf 614467)) (lf 132506789404873) (lf 3260753)) (node (node (lf 8412526037914533249156) (lf 9298023798844391161900) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14832771213) (lf 62129722695761) (lf 13087522846))) (node (node (node (lf 13355835527) (lf 9150296708473952649232) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260774) (lf 9298122889031309770816) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 135804116164759) (lf 1711436585663037500)) (node (node (lf 11745222791) (lf 9150359766565317345310) (lf 11745222791) (lf 11745222791)) (node (lf 499755) (lf 81373390077966) (lf 499755) (lf 499755)) (lf 1990851) (lf 3522847)) (node (node (lf 1237141) (lf 8855247895680004816936) (lf 1237141) (lf 1237141)) (node (lf 15369543813) (lf 127557308317776) (lf 15369543813) (lf 15369543813)) (lf 9150666052579048063144) (lf 3490145)) (node (node (lf 8486285992611741450374) (lf 131952938975276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14966907023) (lf 16443662547) (lf 11543273516)))) (node (node (node (node (lf 1335429) (lf 13087719478) (lf 1335429) (lf 1335429)) (node (lf 1044928033423917192) (lf 9298167915131978907694) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1712273) (lf 139104933028053)) (node (node (lf 13490069641) (lf 9150368766067990708240) (lf 13490069641) (lf 13490069641)) (node (lf 7852171301) (lf 117661971955796) (lf 7852171301) (lf 7852171301)) (lf 794717) (lf 138555110064320)) (node (node (lf 3422724115) (lf 7379562407478526738462) (lf 3422724115) (lf 3422724115)) (node (lf 1024061) (lf 1228822) (lf 1024061) (lf 1024061)) (lf 15369543845) (lf 3227961)) (node (node (lf 1581215) (lf 123156577386536) (lf 1581215) (lf 1581215)) (lf 57729796874311) (lf 16980484331) (lf 3375485))) (node (node (node (lf 2483200005) (lf 1117009266760155220) (lf 2483200005) (lf 2483200005)) (node (lf 59926403915789) (lf 9150539922645040398388) (lf 59926403915789) (lf 59926403915789)) (lf 14295916691) (lf 66528440148023)) (node (node (lf 9887652990688889487364) (lf 9298023783451228373008) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3691307031) (lf 136355548954736) (lf 3691307031) (lf 3691307031)) (lf 1827031) (lf 3514795)) (node (node (lf 117110136283283) (lf 9298113863140357341214) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953575599) (lf 127554489745446) (lf 12953575599) (lf 12953575599)) (lf 16577781927) (lf 3195205)) (node (node (lf 88255274378863047984037892) (lf 8855247897879028072492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 128106595131529) (lf 16175194347) (lf 1134986279256350736))) (node (node (node (lf 2617319431) (lf 16644333688) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763625100) (lf 117659958689846) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1098999269653364932) (lf 66528440393833)) (node (node (lf 96216999387275) (lf 6641584558137745408030) (lf 96216999387275) (lf 96216999387275)) (node (lf 8120623157) (lf 108860778528776) (lf 8120623157) (lf 8120623157)) (lf 1892581) (lf 3326231)) (node (node (lf 14429642899) (lf 7379472340983537303592) (lf 14429642899) (lf 14429642899)) (node (lf 1728707) (lf 1998964) (lf 1728707) (lf 1728707)) (lf 128108608430249) (lf 3539285)) (node (node (lf 88859811084653856798556166) (lf 109962706092076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 15906414733) (lf 1657386792527921232) (lf 864783498371137576))) (node (node (node (lf 7305658333200028598407) (lf 7379454313390888255504) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 9298167925027583557696) (lf 1466419) (lf 1466419)) (lf 1108007568553951430) (lf 16980549869)) (node (node (lf 9346855575561) (lf 7379481342685233922078) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548467) (lf 91268994875406) (lf 1548467) (lf 1548467)) (lf 7047258181) (lf 3162407)) (node (node (lf 10067542152) (lf 8264961092519480180776) (lf 10067542152) (lf 10067542152)) (node (lf 12027736542807803314182) (lf 135255500439656) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 9150666052578913616040) (lf 3342691)) (node (node (lf 2751782949) (lf 8264952088618760306734) (lf 2751782949) (lf 2751782949)) (lf 122059750949006) (lf 16309182643) (lf 11677491246)))) (node (node (node (node (lf 1335431) (lf 1008913531800387648) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 138550143057966) (lf 1400875) (lf 1400875)) (lf 16175079633) (lf 139104664461525)) (node (node (lf 1006739467) (lf 9150395787665754980368) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573477) (lf 131955623329876) (lf 134702322573477) (lf 134702322573477)) (lf 15101305045) (lf 1135043461647171776)) (node (node (lf 14161207443) (lf 8855301933377975222302) (lf 14161207443) (lf 14161207443)) (node (lf 12685058221) (lf 127553416003606) (lf 12685058221) (lf 12685058221)) (lf 7449927751) (lf 3391803)) (node (node (lf 1843393) (lf 138549740404776) (lf 1843393) (lf 1843393)) (lf 44535120437257) (lf 16175177957) (lf 3473789))) (node (node (node (lf 10000343173) (lf 14362001475) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865973856059404) (lf 9150593965840568942644) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 8929188018558074372242) (lf 136905775538359)) (node (node (lf 9731940485) (lf 8855391997673941401616) (lf 9731940485) (lf 9731940485)) (node (lf 100617327796375) (lf 76974940848136) (lf 100617327796375) (lf 100617327796375)) (lf 1585320401457348688) (lf 3211529)) (node (node (lf 117110136283269) (lf 9298122870339612098590) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819226783) (lf 127554489745446) (lf 12819226783) (lf 12819226783)) (lf 66528037642313) (lf 3260743)) (node (node (lf 125905692598437) (lf 8264961094718503436332) (lf 125905692598437) (lf 125905692598437)) (lf 8560226109437932765320) (lf 16175194287) (lf 13087408144))) (node (node (node (lf 4764917767) (lf 16912449603) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 131953610063926) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1098999269653250196) (lf 1693419988264583272)) (node (node (lf 9731956871) (lf 9150341752166807830558) (lf 9731956871) (lf 9731956871)) (node (lf 4362510377) (lf 135249057988616) (lf 4362510377) (lf 4362510377)) (lf 1876131) (lf 3473693)) (node (node (lf 12282159239) (lf 6641611585233067819048) (lf 12282159239) (lf 12282159239)) (node (lf 14295834821) (lf 135255500439656) (lf 14295834821) (lf 14295834821)) (lf 136904835899593) (lf 3391835)) (node (node (lf 127005338443943) (lf 116559775957036) (lf 127005338443943) (lf 127005338443943)) (lf 129757137731724) (lf 16175194321) (lf 13087604776))) (node (node (node (lf 9740205138888510980100) (lf 92368640737296) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282405043) (lf 136352327729216) (lf 12282405043) (lf 12282405043)) (lf 1108007568553853078) (lf 16980484285)) (node (node (lf 1224988445433233416) (lf 9150368773764572102686) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1466539) (lf 135249460641806) (lf 1466539) (lf 1466539)) (lf 7852564549) (lf 3309867)) (node (node (lf 156136825651212) (lf 8855301938875533361192) (lf 156136825651212) (lf 156136825651212)) (lf 15503794375) (lf 15906726059) (lf 3309933)) (node (node (lf 7046766631) (lf 8264961095818015064110) (lf 7046766631) (lf 7046766631)) (lf 1712209) (lf 68727329415253) (lf 1008913530995081268)))) (node (node (node (node (lf 1597579) (lf 1135014321366990912) (lf 1597579) (lf 1597579)) (node (lf 11611234443) (lf 7896071253637961613364) (lf 11611234443) (lf 11611234443)) (lf 14027399313) (lf 9298276040563618513108)) (node (node (lf 11476787339) (lf 7822239221555506102288) (lf 11476787339) (lf 11476787339)) (node (lf 846776247694688404) (lf 131955757547606) (lf 846776247694688404) (lf 846776247694688404)) (lf 16980353237) (lf 3227907)) (node (node (lf 3556941843) (lf 7822320294045380313118) (lf 3556941843) (lf 3556941843)) (node (lf 1564735) (lf 1343524) (lf 1564735) (lf 1564735)) (lf 16040927463) (lf 3350935)) (node (node (lf 352291) (lf 7379481350381815316524) (lf 352291) (lf 352291)) (lf 12101424440460528091144) (lf 16175177901) (lf 756694357259911184))) (node (node (node (lf 11074117765) (lf 15033172003) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 9298276004821570879540) (lf 103915460010125) (lf 103915460010125)) (lf 12544308438262509879316) (lf 135805995245751)) (node (node (lf 1171471) (lf 117657408552976) (lf 1171471) (lf 1171471)) (node (lf 135801968320663) (lf 90169080578056) (lf 135801968320663) (lf 135801968320663)) (lf 193520556818512) (lf 3244303)) (node (node (lf 47830836371475) (lf 123155906297886) (lf 47830836371475) (lf 47830836371475)) (node (lf 1581247) (lf 1622086) (lf 1581247) (lf 1581247)) (lf 108807456308923179341512744) (lf 3162443)) (node (node (lf 125906229502117) (lf 7379562415175108132908) (lf 125906229502117) (lf 125906229502117)) (lf 1486246156182241290) (lf 1974385) (lf 1008913529518686238))) (node (node (node (lf 11208302727) (lf 6641539514444890226704) (lf 11208302727) (lf 11208302727)) (node (lf 105015105872015) (lf 7896161332227578953792) (lf 105015105872015) (lf 105015105872015)) (lf 12617996332616565440534) (lf 16712114409)) (node (node (lf 10671480971) (lf 6715389548831227346974) (lf 10671480971) (lf 10671480971)) (node (lf 1405158271735988264) (lf 1146892) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 1892515) (lf 3408159)) (node (node (lf 100615985488007) (lf 9297942731852075089960) (lf 100615985488007) (lf 100615985488007)) (node (lf 117111478853765) (lf 127556503011396) (lf 117111478853765) (lf 117111478853765)) (lf 136905372803241) (lf 3375457)) (node (node (lf 127005875364007) (lf 9150593961442522431532) (lf 127005875364007) (lf 127005875364007)) (lf 16040845521) (lf 1085498367919587536) (lf 1116987276527599660))) (node (node (node (lf 9731907719) (lf 7822194185559232315408) (lf 9731907719) (lf 9731907719)) (node (lf 16308953267) (lf 9298122893429356281928) (lf 16308953267) (lf 16308953267)) (lf 778323) (lf 16980582593)) (node (node (lf 79724190736521) (lf 7379508364282998194206) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362575917) (lf 1212436) (lf 4362575917) (lf 4362575917)) (lf 16443580645) (lf 3457325)) (node (node (lf 1288081172555022350) (lf 9298059825442386935848) (lf 1288081172555022350) (lf 1288081172555022350)) (lf 15503909063) (lf 68727060930667) (lf 3482023)) (node (node (lf 57727112224777) (lf 9150449847353957941294) (lf 57727112224777) (lf 57727112224777)) (lf 62128917192721) (lf 66528305913909) (lf 12080144436))))) (node (node (node (node (node (lf 1106053) (lf 1135007172595253302) (lf 1106053) (lf 1106053)) (node (lf 128104447385737) (lf 117659421818926) (lf 128104447385737) (lf 128104447385737)) (lf 1712329) (lf 139104664576213)) (node (node (lf 11342520453) (lf 6715398548333900709904) (lf 11342520453) (lf 11342520453)) (node (lf 29140480991253) (lf 136352864600136) (lf 29140480991253) (lf 29140480991253)) (lf 14899970258) (lf 16712081601)) (node (node (lf 14026940553) (lf 9150404802561591132190) (lf 14026940553) (lf 14026940553)) (node (lf 8389107765) (lf 90170020102166) (lf 8389107765) (lf 8389107765)) (lf 15906676901) (lf 3277107)) (node (node (lf 14966841503) (lf 8265105207707556298792) (lf 14966841503) (lf 14966841503)) (lf 44535120453701) (lf 13429734148749317144620) (lf 3449251))) (node (node (node (lf 4630585349) (lf 13422362691) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 8855337974269622157364) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 7718215763) (lf 9298276040562678857908)) (node (node (lf 1140957189) (lf 7822284257551779889168) (lf 1140957189) (lf 1140957189)) (node (lf 1098981675319459988) (lf 9298276029010826690656) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 6376054815) (lf 3416479)) (node (node (lf 10182981059645083369476) (lf 7896161313535881281566) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228309023) (lf 127554355527716) (lf 4228309023) (lf 4228309023)) (lf 16040911047) (lf 3522881)) (node (node (lf 1466531) (lf 95669054717996) (lf 1466531) (lf 1466531)) (lf 114912455614601) (lf 9298240007368016167084) (lf 1080971122617221136))) (node (node (node (lf 7231862348606289805445) (lf 16107044931) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062944631225090188) (lf 105565330604086) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 134705007206597) (lf 1117028512710705334)) (node (node (lf 25840603750407) (lf 136349106503696) (lf 25840603750407) (lf 25840603750407)) (node (lf 1107989974220062870) (lf 130851011411976) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 843877) (lf 3277077)) (node (node (lf 10256777044239291965446) (lf 136350046027806) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 680003) (lf 1900648) (lf 680003) (lf 680003)) (lf 132506789404841) (lf 3391829)) (node (node (lf 8412526040113556504708) (lf 105564659515436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15906513037) (lf 1657386792662171752) (lf 774711505823563816))) (node (node (node (lf 11208417415) (lf 9297870661063897497616) (lf 11208417415) (lf 11208417415)) (node (lf 1071952929991475342) (lf 117660629778496) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 135804653068487) (lf 1711436585662906428)) (node (node (lf 11745353871) (lf 9297933719155262193694) (lf 11745353871) (lf 11745353871)) (node (lf 516139) (lf 82472901722126) (lf 516139) (lf 516139)) (lf 1990819) (lf 3178789)) (node (node (lf 10134659209) (lf 9150395800859894513704) (lf 10134659209) (lf 10134659209)) (node (lf 8412670170696942895236) (lf 134154378182736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8855486620552901755048) (lf 3514795)) (node (node (lf 8486322021408760414342) (lf 9298276000423524368428) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 16040648847) (lf 16443662515) (lf 13087637548)))) (node (node (node (node (lf 1597573) (lf 900827140743299136) (lf 1597573) (lf 1597573)) (node (lf 1044928033423917192) (lf 123156980039726) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 15101206729) (lf 139104933028021)) (node (node (lf 13490266249) (lf 95667175669776) (lf 13490266249) (lf 13490266249)) (node (lf 7852171285) (lf 9150593983432754987092) (lf 7852171285) (lf 7852171285)) (lf 8389369941) (lf 138555109933248)) (node (node (lf 10134659219) (lf 7822284265248361283614) (lf 10134659219) (lf 10134659219)) (node (lf 12953559221) (lf 135249997512726) (lf 12953559221) (lf 12953559221)) (lf 9003074085041038983332) (lf 3277113)) (node (node (lf 1843359) (lf 131952670539816) (lf 1843359) (lf 1843359)) (lf 44535120453641) (lf 139104127639725) (lf 3391869))) (node (node (node (lf 4630683653) (lf 1135023665269669972) (lf 4630683653) (lf 4630683653)) (node (lf 11068316684945203691532) (lf 116560312827956) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 16309215443) (lf 13798705064518622036022)) (node (node (lf 95117487743115) (lf 105562780467216) (lf 95117487743115) (lf 95117487743115)) (node (lf 7986405415) (lf 138554572243056) (lf 7986405415) (lf 7986405415)) (lf 14967038111) (lf 3547567)) (node (node (lf 12147925125) (lf 116558836432926) (lf 12147925125) (lf 12147925125)) (node (lf 12953575583) (lf 135251071254566) (lf 12953575583) (lf 12953575583)) (lf 15503777959) (lf 3260741)) (node (node (lf 88255274414891845003001860) (lf 9297969755648862617644) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 128107132035209) (lf 132507192090799) (lf 9663963152))) (node (node (node (lf 4764803079) (lf 16643981379) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 9150593966940080570422) (lf 1433647) (lf 1433647)) (lf 990909030104334484) (lf 8121147509)) (node (node (lf 9731956875) (lf 7084306415907579953182) (lf 9731956875) (lf 9731956875)) (node (lf 4362526761) (lf 114358336749576) (lf 4362526761) (lf 4362526761)) (lf 1925349) (lf 3375389)) (node (node (lf 10671546503) (lf 8264916056523206393896) (lf 10671546503) (lf 10671546503)) (node (lf 1613893) (lf 2015350) (lf 1613893) (lf 1613893)) (lf 136905372803301) (lf 3359063)) (node (node (lf 88859811120682653817520134) (lf 7896161321232462676012) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 129757137731780) (lf 132507192107241) (lf 1116985077504344104))) (node (node (node (lf 1122313) (lf 7822176171160722800656) (lf 1122313) (lf 1122313)) (node (lf 3691421747) (lf 123158187999296) (lf 3691421747) (lf 3691421747)) (lf 999917328870719638) (lf 16980549853)) (node (node (lf 44531361898509) (lf 7822203200455068467230) (lf 44531361898509) (lf 44531361898509)) (node (lf 1548459) (lf 114358739402766) (lf 1548459) (lf 1548459)) (lf 7047258149) (lf 3260711)) (node (node (lf 156134677839884) (lf 100066832859176) (lf 156134677839884) (lf 156134677839884)) (node (lf 98531217821732469624815622) (lf 135256305746036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7315742795) (lf 3260777)) (node (node (lf 22542605918217) (lf 9297969756748374245422) (lf 22542605918217) (lf 22542605918217)) (lf 130855843971214) (lf 1108019665060905138) (lf 13087653934)))) (node (node (node (node (lf 1597575) (lf 1116998271643877440) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 8264961099116549947444) (lf 3154485291) (lf 3154485291)) (lf 16174948497) (lf 139104664461493)) (node (node (lf 2885787659) (lf 9297969740255699828752) (lf 2885787659) (lf 2885787659)) (node (lf 103915996881045) (lf 136353669906516) (lf 103915996881045) (lf 103915996881045)) (lf 1843421) (lf 3162371)) (node (node (lf 14161436819) (lf 9150449838557864919070) (lf 14161436819) (lf 14161436819)) (node (lf 16980091061) (lf 129752439291926) (lf 16980091061) (lf 16980091061)) (lf 7449927719) (lf 3473723)) (node (node (lf 123158188507280) (lf 6641611587432091074604) (lf 123158188507280) (lf 123158188507280)) (lf 57729259970569) (lf 132507057823917) (lf 3506557))) (node (node (node (lf 11074084997) (lf 14362894422) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865973856010252) (lf 9298167918430513791028) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 1744981) (lf 136905775440087)) (node (node (lf 11611021453) (lf 9150539902853831098384) (lf 11611021453) (lf 11611021453)) (node (lf 135801968418983) (lf 78074452492296) (lf 135801968418983) (lf 135801968418983)) (lf 1585320401457348688) (lf 3227913)) (node (node (lf 954862087049461892) (lf 117658348077086) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 864796144030826654) (lf 129753513033766) (lf 864796144030826654) (lf 864796144030826654)) (lf 66528037642281) (lf 3293511)) (node (node (lf 99517145063557) (lf 8855256905078282829868) (lf 99517145063557) (lf 99517145063557)) (lf 1044945627757707400) (lf 16040943791) (lf 756694358199435294))) (node (node (node (lf 4765048839) (lf 16913031292) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 138550679928886) (lf 96218744414351) (lf 96218744414351)) (lf 1761367) (lf 16712130805)) (node (node (lf 10671497359) (lf 9297915704756752678942) (lf 10671497359) (lf 10671497359)) (node (lf 8120705077) (lf 78074720927756) (lf 8120705077) (lf 8120705077)) (lf 1925351) (lf 3490077)) (node (node (lf 14429642887) (lf 7379481348182792060968) (lf 14429642887) (lf 14429642887)) (node (lf 15369576645) (lf 130857722298476) (lf 15369576645) (lf 15369576645)) (lf 136904835899561) (lf 3473755)) (node (node (lf 100616656707719) (lf 9150548925446248644652) (lf 100616656707719) (lf 100616656707719)) (lf 129757137633420) (lf 16175177961) (lf 810742494416699427))) (node (node (node (lf 9740205152082650513412) (lf 6641602564839673528336) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12148170899) (lf 138551351017536) (lf 12148170899) (lf 12148170899)) (lf 9076798001593970114710) (lf 1139544861982818492)) (node (node (lf 1225023080250851340) (lf 9297942726354516951070) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 104466222563498) (lf 127552879132686) (lf 104466222563498) (lf 104466222563498)) (lf 7852564517) (lf 3326251)) (node (node (lf 1279072875734794252) (lf 105564391079976) (lf 1279072875734794252) (lf 1279072875734794252)) (lf 13490512007) (lf 16040943787) (lf 3342701)) (node (node (lf 57727112241161) (lf 100067235512366) (lf 57727112241161) (lf 57727112241161)) (lf 62128917192777) (lf 68727329415221) (lf 1116991674574110772)))) (node (node (node (node (lf 1335443) (lf 12885426211) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 8265006135112823734324) (lf 15772000427) (lf 15772000427)) (lf 16174948497) (lf 9298276040563618513076)) (node (node (lf 93468018966667) (lf 8855256889685120040976) (lf 93468018966667) (lf 93468018966667)) (node (lf 1098981675319574692) (lf 136353804124246) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 2072797) (lf 3260675)) (node (node (lf 5704425491) (lf 7896107270340352737310) (lf 5704425491) (lf 5704425491)) (node (lf 4362592311) (lf 127554355527716) (lf 4362592311) (lf 4362592311)) (lf 16577798375) (lf 3375425)) (node (node (lf 417827) (lf 7822203208151649861676) (lf 417827) (lf 417827)) (lf 12101532530700077006856) (lf 16980484325) (lf 774698303698001936))) (node (node (node (lf 13221601413) (lf 15033720928) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884133) (lf 136351522422836) (lf 130304812884133) (lf 130304812884133)) (lf 102762974726246480931749908) (lf 135805189939383)) (node (node (lf 17043571204107) (lf 123154966773776) (lf 17043571204107) (lf 17043571204107)) (node (lf 855784546461073558) (lf 91268592222216) (lf 855784546461073558) (lf 855784546461073558)) (lf 193520556802128) (lf 3408145)) (node (node (lf 47830836371463) (lf 9150666011339979096094) (lf 47830836371463) (lf 47830836371463)) (node (lf 1581245) (lf 1704016) (lf 1581245) (lf 1581245)) (lf 108807751488355205487591464) (lf 3293515)) (node (node (lf 6641602578041397330052) (lf 7896071249239915102252) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15906513093) (lf 62129856946281) (lf 10603487262))) (node (node (node (lf 13355786375) (lf 7084261372214724771856) (lf 13355786375) (lf 13355786375)) (node (lf 131404458746023) (lf 9150539929242110165056) (lf 131404458746023) (lf 131404458746023)) (lf 12618104422856248672278) (lf 136905708437736)) (node (node (lf 11745222795) (lf 7084324430306089467934) (lf 11745222795) (lf 11745222795)) (node (lf 1405189058061565992) (lf 127552744914956) (lf 1405189058061565992) (lf 1405189058061565992)) (lf 1990891) (lf 3440927)) (node (node (lf 118209782210711) (lf 95668786282536) (lf 118209782210711) (lf 118209782210711)) (node (lf 125907571875973) (lf 114362497499206) (lf 125907571875973) (lf 125907571875973)) (lf 132506789159081) (lf 3408225)) (node (node (lf 127005338427527) (lf 9298167914032467279916) (lf 127005338427527) (lf 127005338427527)) (lf 14966988943) (lf 7852679219) (lf 1135001672419213347))) (node (node (node (lf 11342520455) (lf 9150359758868735950864) (lf 11342520455) (lf 11342520455)) (node (lf 16308920467) (lf 117661166649416) (lf 16308920467) (lf 16308920467)) (lf 1558297154291384394) (lf 16980517089)) (node (node (lf 9731956877) (lf 7822230222052832739358) (lf 9731956877) (lf 9731956877)) (node (lf 532541) (lf 134150351650836) (lf 532541) (lf 532541)) (lf 15638241477) (lf 3359023)) (node (node (lf 1288081174635470870) (lf 109962437656616) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 14430036103) (lf 62129722712109) (lf 3506547)) (node (node (lf 7046766601) (lf 105564793733166) (lf 7046766601) (lf 7046766601)) (lf 1513271053890756680) (lf 68727329300533) (lf 13087703092))))))
set_option maxRecDepth 524288 in
private def p27183 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c002478f8cda140c3c74c5789be169a61fc05718ad0b1e1a582c683d3068c0f444f3834230fa015c4f3005530ae02b8c2a89df07ec2774c0b8a46302a601c0631805089e0d2822683cb068c0f241e38346078a0e3c1a1038d07160d081c4838306840e041c38342070a0f0c1a303c10e0e1a583828503069c1404435869a10d20dfc1a1037d2e3e1868b8e857b019c15e446b8a5611aa5e9c06b17a52ebe24f8bae99130bd417982c0990f0524011424d8d2618343484247848e0bbc1264c858a12111c23a4c838b6a1772640c4ad07e12e5e1988b968daf1b5c17487670e311bce38e86f297cb149432047838ae60faa377c1f50ddd1b363c186cc857b068c15e8be498ff12c41f54c7d887631ee3af87478f221d1a63cc709090e045421a4c778962065a63ac113090d112662886408887112422141cf8336073a639c31705ed30d603381a3057a30d262cc50318b1318606f802288cf119c63046cb87ca121a235c34b00d211ac1c1405380a61b2a638c49b08a11bb619582c280f307cc15786ed00f11c4e3cd871305d1316e2908c5a98df178c3204c6d851e10e40934bcf83462f3a22ac63b0589114e229848308a931ae31d847286cf0d241b34c6985ea098a633c03b026d01e60cd807898cb042c0a24c5398a61cda631c3cb090d316e27f8c5a98c311842434c5f895a121a62ec2b705760bda617c3a30acd1e0e38e878283cf068c0f345198a420e8c03dc4ff0ad101e628c8c2e800301e4000807a98b70e8c2b14c598bc619b430e46318da21b72317c22305ed132631884c90c5d315e0cd851b039d3156021816c8ddf0ab4329828f0dda1bba629c75b0de11dee292877b18a3137c2dd478f8b4e137c30e447586960e943c7447388e6121423a4c4f885211c2626c5e30a1213a2625cc4b02892e361a48b8c98970a9c39a46b98eb61ae2163c52b00be0e0a162c2c505e20b1a277c19909dd312630e82790c411bbe0cd86ee8d7b1e0435e46ef8a26014c0e746cb8336042c15681cf028a1bbc153c7790d9504d60db813505470a9c17682a2988f12b41b9846c979f01ac5e74c4582a612bc2384c439886288c18589a898870c0417d82fd135d31060d0803d037d2b8619184a51821189e56f8adb0b862b82310c62709a2188237ec77d0df929862fd85fd14c130fe28681c68887110c2434c3d813202ea0f4c333066a07a261dc331057d30e62668b45899e16ea0d6c505177d00ae0cc802b045a06b2323c09901d1191632284d90c8d2d0e5a18b450b7e2d0261bc1a3186b14b40f44c0f865a303a38dc2e90e521c6a619c42b0bdd30366068b469863069410e8022985f0abc0e74c2d802a13a2615c51b06db0d0c1b64c298ca62dba613c27505ed30960d1852909d1308e25583ec8e67016460e46b38e661e243594c1f8436098a3c3c43b0f261d263c387488f1f00e41b3478589d217a424347318a3a1592331c4930cc61a9e3c786a70dd71d7c25c46638926198a354c6a90f090d461a083508d4b1bac60f86a50e6130860cc81ac983f0d04276839306a11c262f2848689df0a2c277802d035d1bb616f86ed0f121c2260ec21b013a03a260dc153095e0622608cc110971306624d835507a12fe61908bf8982f185430384e8982b0c0424584a3182712ec608c33b0eca1d9c3924c0f843609a23a8c49d0c1a19da36fc45f0d371d4436f4699800a1a6c34c4c0d8ca22d3a605c5010406159a604c2c308e209d42148136888f11042238486980f12cc0cb4c058d6205f2601c09d04ae03a2025c04b009e2cf2600c27d05ed2ffe24d83d497fb184c32f4bfb84ea0b025fcc30106752fde374870a8097012c0798b3e8e1f1de43874bef86922fba5fac349034201140114bf38852121a5f8c29505320bda5f7c40706cd2fb624d84868f170c3c0cb46e98f161ba2088c11105ed2f1e07581968097012c1ed8af08db72f1c36d4beb8a4e14bc1324be9892e10241e84be78366008a5edcbdb0db51ac636d86b10eba12ea5f2c52d03cd2f8e0d181e897c31e3c3538bdf8ebe12f25eec0e704d12f6e3cd875c97b304ac098802297af126c2274bd5979212ea5e9c1a30a5e07a2397c72f0d8f1de43634bd18bc61872396c78b0e592f3e29781e6979b1d743a7c79b0e9d2f2e368875e8df71e4437d4bc9970e1d7a5e3c79b0f191d463548750978b127c1eb4bc386222ec25e0c5fb060e199a5dfc5730b4d2ef610d82649777147c2b14bb98436168c0da82448adb1334321456b8ad613342b64bb78d5a1e5a5dac0a10af62ec23bdc5250c851aae355877a97330c245cc4bad860a2eb25d9c1a5034e0bda5d8c21b04912ebe18c85a50ced2eb624985fb0ccd2eae35586c101ed2ea639086d18f221b425d3c1b1062a090a5d2c34d090d2e8e212843c9743109422f4b9f817206ec1254b9d823617c42284b9b8b0a08d25ccc4930b0a19a25cbc275172b086c18a82f69727124c0b94b91970e1c825c7c4930ccd2e36284836697171e243764727814203da357c6af0e4d1c0e3be87028dff1e6c37f4b89885211425c3c7910f1d2e16191833b170706045c0c71f16ff1e6c36d46e38ece1b8a5bec31504892dee1908b7985fe0cec0548b778e4a05d4356c6ad0dad2dd6054817501ee2dce36887910d7d2dc624682ff02e512fe252832302fd12f625f84790979) (q (ReplayFast.packedGroup 6 0x912677c26504d202646774ce9862a33a414f4ddb862a06c46748cf49bb30c046734dd7892605d26eac40907a9374e0ba8dd18db21e643344dcf80c630da6e2cdc507e1373602184431a1d372e24684ba9b931ac40c04dc788160f526e2c64700ca0faa6e1c60509d1370601e8241038d36fe1e48486874f0e9c6d74dbd8a5a079a5f9c789095a13fc23a849b17e536ee27f83a300d60d9c3ac8db9893632d266ac05d0a5a3352148c605054106be14881ae98430d541dd44f982d211c2018c03109f23082616c017185936de2e785ba89db02e42d3435189da0d426dac5730ba216ea6d9cbd50cd136c620383ec9b3b00f428382410385112e2258d9c9b5f04146d6c033012136ae249830d0cd10db6035836c9b531bf43914da78672065a3b2c765024d369627d85669b470d2c1f54da182b218ec1614d9f82b205b235ac3e104c501ce35a807280970f9c0844025804a012a6cec29b026d366e2b98c249b330d241a583b69b2f0d3c1eb4d95894a0b926c9c52303c93646297806b19a9363e0e882109b1b04cc0b64d8b8aba05b402082129b1316242ca84e89b0f0d341a5846e9b0b12bc31d815f08e1360e0d281a304c5360620d8d7f86b20eea6bec355079d35ee11082689af30d241e74d778c12185c2744d758946299a6b9c4d9099a188a6b8c59907ad35be2468d5e9adb12346af8d6b979612e26b4c48d1acf357c6b2cbcb09751b0e361876897b715141bc83b085cb060411bcbdb097108ce11b82e50465358e25683f29ac3102c1f84d5f861202a40ba4d5d894a246a6adc32f0d2535660e882669aaf03541bf83ee9aab075c1624d5386fe008a691c08b1a453546624829c9a9f0bf46944d0385de0bac0e98d029a9b14c432f4d4b8a16071a6a4c1d7041109ae256837f07e5099e13582f304cd351e2568d45829a11c26a1c0d90b6a09a26a0c599079d34fe0e882c49a7b2e1c6724d3b835208c269cc52d03c534de2458bc09a6b10c408c4d3386fe0fb2698c06303c134be5e783ee850b0a143894cf1823633c2628c4d918a134b60898d2b8bd210d20e0c507038134a610b82349a4f074c0114d25882e16d406c83f09a4715741094d21819e027a68fc1db1875162e2cb858b09d134762f88b8e9a371e646724079857e0b040ac80789a330c1c30086669a2f06c413b829c9a2b06c414e4d138a46158a688c2750541343e28283669a1b2e443344d0b82661142684c52903c5341e21681189a0b07bc5964d0381a6098a3a6c6d90e9934061218cff8a0e071267ec5370b9933ee18684930af619a267cc1b119ea33de336824499eb06c414f4cf3885211ba678c5f1054133be031802299db0dfc0ab847299d71c243114ce985ea0912673c48f0bf2199a672c5f9171d338e0e8826299c314040e04cdf8d821b8266ec501199300dc0e1478987521e22617c4ff185d1456664828d0a29327e27e8cdc839b146c0e64c738c46187413a8c7280ef018c64f404b809601da380c70104a9337628e85d30cba15925f8c009013a2fc40e24c9b80c6326a66dc03d0385333e2868cce99b3080c0e24cd78bce0a0266ac50d008a32ba2bbc577044d334e089843499a3137c26786228097012c0004ccf808a0d9a3c8c0430f2132c61018cb0999b03fc61e4cc9851a3322665c4fd0cba158a664c4f7035d331e09982a097ef14842b346b384ea0b0a28acbf705bd0db629781e480eb1454027802501e60db43598074998b1a5c661c6bb0159330628581c4997f09d419882c2997b12042384cbb862a2ec265cc133171132de0a68118996b10a462f4cb3851613bc5fb82e08d7b147435e4cb18a461404657c1e703ca07145cb81c2995b14340e24cab8a1a070a0dfc037037d32a6256846c994f00e41d68090994b16742ee4ca387a2328624083ea993f098464ec52917c5326e130876a993312e438a875e992f09d414e4c958a5a0792649c27d1865324611184e8991f12141f841e983d232362588188991715dc04d822698f313f428f86590ac931663688b7098a717a45f24c4d892a113a615c5e30cae2f925cdc497079d2dd609681188a7f12c41998188819314fc064477d855a1df235ec5d30ac51a76102805d0121150628f865918dd14fe35e869c898f1504263853e8f3714141ea479188962e323c4c05f0eb11bc635086f08f0313ec2e785668eff149c1c1477d9856314c61f4779890a0fb23b6cb1f03ea2c6a3b5c52903c91d9e24083ec8ecb1b1c002475b8a5e0e0a3acc52107051d5e24684b88eab2e9463c444986122dd203cc5250891013602680788ea70c2c5cd474b869231320d7c199035d0d4e1a0835286df0d0c1b741cd833607321b8c34306e11ca632b8c588dcb1ca437246d98e521b62361c7290d851d0e3b387648e3b1d9c3a5469f8e3a1a7a351c71d0d451c1e3ad87068d431d6c35047378eb61cda39dc77d0e751b063be86c08e2b1e4438a46f78f221bda38bc79b0e2d1bd63bc86f48e7f1e043a143bd8f120ef2139c78904e51a5e3c486968bc31dfc2f044cb8eda132a39ec76b099511fe3ac847e8e331d5c23f47178ea611fa38ac75508fd0ef639e83bc8e0f1cfc1de42e98e320ba2382c71705d11bde38a82e884e71c1413946f58e0e09ca10cc6f504311a7e37b8218800b1a7c002469d8d3a001234bc69700091a8635080048d47) (ReplayFast.packedGroup 6 0x12c42da8eae9ceb333c72fc48307ad025e04b80eb1d4e397c13a81d11bbe065a72fce5f0602294473a8e1a9d6b06a41514e75863e39d2753ce5f012e0c047538e1b0da21c8419d83231ce624f2759c3231ce93ac6390833a9d5f039c6b04ead834e391a755cdd50142167465d4ea382a637aa72fc09701d60c0473b8a51063e0cec12587209c0702846e9424b970e1b442498dd50cd202842bd8cba812f025c1258e031cbe2822701cbf90e421b441258e1a9a9b2e1c3688315092633c46ea866905ea0284751424b941e2fe43908b870da20c541808e03092633c46ea866905ea02842bd824b1d4d025e04b8a0f1a9a2fe204bca0f1c06025a74cc21f05ed399618a81bd0c220a7a701c3211cc90ace5bf86ff05661c4a4fac4ad1ac1025e4fa809706020cec6a6c7210da2386a643c0c312791a7e3148d4c8ccb053c643409793ea16f418086650676124c18a82290e423a643688b871baa2e3c334809709e21a7a332c30117f21c843688e0317f21c845c383010cca3a9a752c4b11d493aa602c80909d4f2944167898c8ccb0c540d886649d4b398c1f84ea38af60922125c1b104953a8618a82f7053a06ec6184e9f837a18441514e9d87ea0faa5d5cbab0dc13a6e70a89a29cc7038c7314665853a0a8c3328ddc930f2e040bf48d191a23a1c4c3477781422ffa34fc5710d3e1ddc2c34e998e421c7c6788e9784da1c4a74ac32903013a4e5c3866898c303946304e9184ee2e52747c29d1d1b17c4745c11b09260c34742817281c30f9c1f083b081b7038406d4e89837604bc1514e8781860ca47134e85976e2e3a73cc6fd0da919962bd8664949f293c73c8988949f0b6c1678a4e9d07106c6524e81862a165c0de824a9ccb09d41808e649cff33c436e4e7d80ce079273dc61d054139e6168896c9cef39cc0cb4e7597520cea739c1511bd539c65c0833a9cdf0a8c65584529cdb15e42744e6b827205b2734c153032d399e18a82f50526090a732c33b0e420c546784e6381ba008a730c6110cbd397e70889a29cbb396c17a8cf09cb738a41244e5984ea33c272bc21505ed395617a82ef1921394e17a82ef053d036e06d80229ca3135426982f505de0884150829f008204a40114e4f84f217ba726c29f054201040e14e4b863e0cea724c6691c47388c3cc4e4784ee008a722c315172a2ecc13c84e88567094c159817a9ba30c2c2498dd11c29390e2f882a49c830bdc10a82349c7f02843688dd49c7b099471c826899232ecc64882f69c7700f461e49f5864227d271cc06303cd19962f8866493eb0c7c4fa4e3784f20bda71ac14102f5381670282a49c670ddc1d94e3185ee2ecc10f84e89c5f01740f04227813a089a6bec49b1af938b6215844c9c57101c1e94e2981423752713c4a70301389619181809c1f101c60c4ddb880e0f523caca6f155628e41808ddb0f2a2aa47078b8719ce126c5494e238d5e0cea710c33305ed382e10f85789bb72aac53787951552376c7058e0f8e423882705c57b14de0c047074ddb94de2aa41808ddb1c1638861808bf906760b6c1688a0f0646263452881d1127a387613a8dde9c171c845c38ce71526381e20d8d7c9bf705046f8c4a702fd376e5548ddb0be217e469d8a929bb72a945378301092638445c789e10f2e1e6418a86ad0d5e05d45fc80a11762283a69dc3550266114a3cacaab14de0c04348855b1bb615ec70384930cd21e543cc86fd0d5e37c44c68bf90676283c173831f14a209d40e88cf5041634ec4f04df18ab6210c41f82cf14a237c432f4ddb94de0c046fd8e1d1bb627847058a51063e0cec39086d11c29387e0dc82129c3b29bc4c68e0b059e294270dc9e11c2b124c6af4e0b9bf6156c32f8301108620fc13a86350926382c4f080a91abe2dec36a86d1141e1bf4390833b05ce08bc0d4829f1c2a0bbc6ff85af0af137ee1808dfb0f321abc19d831d06460c7c49e8a510cae09d470cc1510585385e65581c3006e0eea70ac3570a1d384e1aa84529c232e642498bb71abd383e5c38e0d892619a2705c31504ea33c43908b971c132fe45074e078602184c6fd8a930f2e1e6435686af17f20cec507831f14a22e5c6f689e09c0b0bd41254e0382362e4a6fdc5f10c2637ec3334e01835208ca6ffc6350c7213a26fec5ad0b6213a26fdc48f152537e60d882129bdf0c540de8cd5843609122d9c37308e516be2d785b309d12e861008cd489ef128c5d041af89ee06ba6a3c4311a8d352603f8d489ae3127c6b84cf5862a33d203ac38f00e909ce0cf82728deb067c37a4219833a086234fc19d0d3d1c1e1a28706877b0d141de4dd7895637ba6eac30d1bad36d624b8dd4874f017c1d34d198a4a36d20e6c057039933662478d18985f14846174c298a023362328c651185137ae2588dea9b83141c6e04cab808a32aa66ec20719b91d6e035875a89e701142794df78f321abc5fc4cf1861a124c3688b8702e633c45c74df5862e04cc30c82a09be7074461d4df18c6a18e46c44def88120fc26f6c4911abd37ae19a80e703111e6e3cd83d09bd309dc6774de783aa16cc5de4de589461d5a29fc15f0a7d1b7e36f817e99bf060466f80f88ecb025401487649bc7127c5d785a5178a0f541238509008a2fbc30c81c499c70cc46714de189021214685c6131a15377e0a88333057d377617a82ed0362))) (q (q (ReplayFast.packedGroup 6 0x33e2717c16b041107c655e81f1157d01e64c68079172e00d433e8e1d95520b4c5284e038a5216ea03cc18d00f1234674c85ba8f7b148c2b24079927a26347018e1d006a0c5433e833d14a209d4507883f10862aa406180791c5e39fc0f28e4300c60a7c78a88d080f309d418a8ad700f205940b4815502960a743de82a09cff14b42918c0c9c870c5474c8d769c3b1a0401a4e03931a380c7964e198a3e3c843214e039dd200d26dec47300ba36f26e9c30d172500d6783803514dd34761ba83ee97e310bc31986051c9d135e2c58e6c85cf19743454035867a3c645558e030069092e15184fb02d6084a01ac035172e0b9c01a84d7031a086c555868b0b6a303c71e80bd0a5a2aa449e8a51064e092c75586dd0db205ec0c08799027205042508ce51536313c54944d7806a2e5c26b4aef908613a226bc03505ce086c26b82690a52079c10d8bf1002e16dc72244d785ce00d4343821b1c72135c71c84db03463a4463044d789ae133418a8f1085cf00d45de82e715dd2fc618a81bd0b460912577c5b50d150b9e10d8263177a210c41f8e9118c216dc2dc81bb025e0b9a125c30d04952b5e13a82be92270c347214795983a0bda335c30d0926374a0f1c7990cd500d678380eb006a1e540f1891303b2065c18a82751d3233d40d88f07102620545778151042639fc1614913806a03ac0cb8f07006a1e540f181b115de2b5a0f1c0eb1c5e078c0cb8f0d04ea07942968e1883c727ec4b981e303c234c4291806711a2030c64689128f2b3c1c01a879517e2290a643c16904112fc60758e1d032d1e563ca81b104122bbe0d88aab062a05ac5f8829c8f2b00d407581971e0e00d43ca89fa94b3398c646479595563c1c4b981cb061a0b4c5358325050634743ca8b0905560ac43898b2f042a2bba3cac169157e01c43ca8a5895df3c1c4b98813102a0c5432d8657165a3a240ff8f1d157d00d65558e0300692b5e10985231e1a2f8a01ac035031a321a55bcab715ae03cc5774e6589020fca643ca0f1c5e3c6c13a8f1f0586263429681e500c6005c1b681a31cca321c79185650bb63cbe2e983ee9e470c547974e6584ea0c5474c8e649e3f09d418a806702ca052c0f2829d09b606ec61882f69e37078c6988523141e2634643cc8711a138be717805d04ea3c7a786c0631e353a8655b8ab301de2b02579c61d053d234655b81ff15e500d646881b1041200d41054e7f8bc613f42744e0383620c541868bf119ea0a742f8811b171e2edc5c94bf189260c3417a8ddd174e15ec7014035806a06c418a807f011e05ac14e82a3034e0bd413b8ddd0cba13f45d385d70ac6136c78648d1941e3c8c555818d04ea0afc0b482c1062a05540b2815902960a741508c2b11a21ef60de80eb17e239fc5758ea101861ef273fc1f3156e09445634bf197e203a2468ce7f11a13476249830d062a1b3c3c68b931baa3474334811b01420a842bd82f504913ce660e864704913c8e7918a0e9e6f0dcc6d84f359a3211ca799c3731e613c8e4c68f2316553c1614e82f5048500d60d88315006a00cc7824f31895a0faa797c1bd09fa0a7a732c2751cc93cb61698aa89a370c345c986d91a353cae02c8091001203a2794cdb902c53c9e21a84869e4b37545b980f49e47072c5284f2189a21592149c29305ed3c7e0f2852d02d20b0a78ec169191a398c13b82f69e37019c6464e659cca37fa6a6c30d1a993c667838a6e9e2f00cc1214f15837a1592750c31505ee3a840978c309e27018460e4f118376091427682429e1f017464a4f0d8166008a785cadd158603b457845bf96962d1c2df8b4882e31b440b84f098426082c02e8c36993b017464e4f078672025a6f7c57b0b992f7610d8bdc8b2f165c6f74bdd866a2f720afc63b02be0b0a782cba705ea0a7277fcd091dfd3c0e3bc846e9a7334e45e981e11e03019c2394eff97a634c41f74e4397262e3c08d8e429dfb126c5c44efb8e422fe277cc3010ccd3bde09c817e97bb16d45ee4ef5840205b2779c6d102e53bc60b28dea9ddf16941224eed88220eea761c4ad0eb5392e3098e6e9c03184c6e1c13305450b9e74f8dc30545025e76180971dda278417e83170c1e02a470087211c96294413a82a1053e3b2c0d486d50dfa08bc173833a9c97183c4f08e010e420bf47254e0181520bf418b86d10df6127c7658e009ddb3b0c77480969dd7156c1dc4ee98c1e2eba773c61103720a8a772c59d048d3b8e302865e9a9f353c17e86fb1d613b861ba83b29dbf19dc6bb8edd844615e276dc37307d53b6606182b29daf1b747434ed5894e2e12769c03f0175234646889589da319bc5d28d769d9f06dc14e4ecd836e0a8a765c11b026605cc0b7849101522742764c5a51bb9380633b82a30af63802763c51907a5025e04b8aaa9d873b0c13a809715520bfc7638b97155637d44f08a931bda1b44390833b06460b6c49e898d03a2377a763c09704ea3b1c5558df5141e2784549849116f53b1e04b82ff04ea03ac18a8aab1bea283c549832109220cec39086d102e6046c5d7829d0c12185c0d8819702a2377c19982f7058614b410f8c2d03c93b16097829c9d872aa4760c2d114a13afe24881748eef37542ce840b0eed3af61d183ee9d77058c0b64eb99c222a9275bcea3032d3abe0b48d8e86f7055c1bd84729bd30bc417a8de89d4f) (ReplayFast.packedGroup 6 0x1e6451c8bad15511b8e36c879917822aa2174c63b02b211541b684728467063476f8a1f065600d41748233146e28344ef893b060a3d2410b80c306521be437e86ff04da1c12119c753134608cc2c28a0885d32aac50f83111dbe2b7c507830d1dde1a2c7ba8b931baa3b140508f7305130c3424986dd0dc62e1c3348b8f0af60a24124821505d13dd677786cf0db22dfc3cc8cd91ee724f47b8c0c31d0e06040bd8a9b094204e4549863b189d3dbe28082469edb15ec1e94f678db62f027a4c1ab1e913d960ac8f19895a313a76fc68715be0b645544a1f943e2632762c305092204940b949ed861a124c3688b8713d937ee1938dfa9d7f27845548ea18bf63a1272bc5f91d092ed618684930d9e1e344f6cdd5176a19a2119c035046627b270ec045195908ce4d181ab04650a3e3688b8717260a3c5c746d784de085c1858e15064a1b5a50fca51006a0b2c51c4a17943e285c16a8a42943f0b2c1678a1e95bf00d451c41e38142124c18681e31ba92ace124824501723302534c34d069211324c4c03d00760a72118c2fd046100d601a8f1884ab0c5c78f86768497010c14e40978542010414f4035812e09541968317156600d40758adf0cda3b345d9824b131227844218ebf14d2395a4c4c32d13123a847208c3d1c6e366c131424b8372092a56fc09704aa00d4075849f15be069c17a8e1d06922f14720c01d001e02ea70ec3170cee185c3048d1b04ca075476f4adf812e0c5c24f86770c2e3dac12a803501d62b6456f849f1bb60d9c5e24adf9d420bda56cc1b71d892ace12a832d012e0c5c01a80eb1ece2b7c13a8df51ed238744f08ebf15260c246f686d50dfa2acc2bd8e40956700d475f898d1eca025c18b849f0cee185c56c8ab29c3b09d466d812f02ca02ec61d82c30442317256fcf671c3a263256cc1f303fe2b643de8ade9ed70c5c30c849d0ced3da60b58f609ecf19f404b4f658d02025a7b1c49b07ad3d86536803705393d7e2da8d609ebb0de41dc4f1b8a0213f41514f0399ba0a8a75cceb913c13b2e65583d29d2f12b47814d2f9a5e099a728c35517ad360e110809e9a4f06940d18264930331844c04a6985ea09dc5344a6d853a3d2c0e14a6998c2098c04f8d269073141c2d34097907200d40758097138229b412a81971c223a9c5344839955620e413a8f1b04aa0cb418780351e420a840b28d1f1be630ec1618e4d1ca2317268dc5b70b7213a24c4cecf13112b8e7678c3c907320e478d8eb915552626196830f187a3a8413448399556095478d89890b6a0c3c12a832d0d0e3a142f88ecd03d600d40758839017a30f42f880a909263744224857b1cae0fd413c85dd0a8e190c571864f155126261878255065a3c6c79085b51c2a374436a857b0d8202a412a898905ea09941348e3d017a148c07b83f50bb9262612a80351d96393410a84cd1c7926061338d7b03b6008a41dc3271d2d20e6187832d1b0609a41338d7b05ea0a8408d812f025204cc41c883b1a4e262a41cc98103a6008c41c8d1b105526064c085f913113b3e01d803d05453a8617a8221017600ec7674adb84d2098c29481e68aef02742bb4ab79d422adc07680f115b53d6e3688d5e9eb310c42434f5785fa0cea37fcb7f0dfe05ec129813903920afa7aac7090c39057e199815e9ea7102c1f64cdb9e96336c14e4f4b853a142c1504eab88160fc42d68eaa9c4309d47104f1f853e141c7264f1d8416084c02e8be29027127c2cc867684ab204c18b8255141e3c6c18480a9042e3d2c78e826d04ea3c7c3894e579cae3c727a8c57b1cf3127c33b42359cf208d2783c1c905813b360978ecc90273c1c4094f4f8af63d362058bfe9e970c2436786f902de3d167a2822e9e3b0c2414f82a10352046c78e4f4981523d1e10b822e9e3b3c740b74f4582363ad276cc3d51c370f3c682c03f1879204e12a80351c3629b44fd89c10616385405482170d9e1b5437e822f03520a8c09781291db20a7c1758813102a03ac6824ed984da09d438983251485386e1878a0f031a095401a8eef1e360c2410b8ecb04ea386a765c0a9061200d414f82a103523c747654e1b9556386c49e8ed90d9d095612a8f189e87191c0038c3c9e83126c1e74f3f8c2218146fe4f3d8962358279dc37d07d509560c682549e3f0c9452842559e3e3c6c50786191dde1a0449e80c3042e0c240548aa5152612446f684490d9e1b5437f86fd04aa170411a4ed99db22942376c2750dd9117e31684250282117a796c52d0c853c9636281269e4317c4742475393c2085c0548e150daa1bf43a98aa49e3f17c478d8aab1d0b3a1470a4f1d9cf208ba78dc03513c13c560b2829c9e2307ec59641e38db2078a786c0a91e493bbe194893c9dd710447754ebf81522782755c40b07e216c42748d891d3714241e74233941a268c74d80a90daa1bf41194e7f8c5a377621286df894e1b7a682cddd032d07f617f8ebe83e307c458f8d05158907c60f881f703fa2c6a721c5450bb937760b28a5899f3016402e826295df12c45d2429582aa347a03cc2f5052a091201acf19006a0c5403c81b115de086c7774aef862a00d403c81b11c86377413a8cf5053a33e43048617034a087c0b28ad703b22bba6eec03500f216940d883151bba0914674829d043e182430b816b0412084c2918c2d17c5390e18a82f105e6)) (q (ReplayFast.packedGroup 6 0x2b0c1c88b3c9f5312945c24971865236524b5cb2b055a2c3228bc51700a5233e1908bf91eae239a172c96b12e2233c253832705c93e9e252832305c93e9615085e31cf73d2c73d4fa385fa0c04440445b8946116a7d0c013000e04da7cfc0b7081a2ffa7cec3f1090e10ac68d4ba997523d5a7c4c32312793836033846e968b10341e847318e6214745a24233861a1b445c38dd51c1a02841194bbf89f62efa4e8cf8913a228da7c4c5fb1f113e6e6018c5c9f2f16ac7cb84e8942f07446448ce292e7141c0e3496d80ce2f8a4b1ca1712da258c16489729f33006400980e88f0b2e943c24f97985a00740744f9585020bda7c9c20b0412023c2b14aff851a0a2c57f4f91836e021c1044f8f8bd60a027c6c5030c4924ee0a5893a9f17184c66341438286263401a8a3905aa29ba66fc37d08e531060618cde8383070462084f31ec53e262fc8a2a828707ac0a14f878e3e3d5a7c2c04104853e0e78e86249f030dfc0364f7f85f60cea7bac3010cd13dc621784869e3b18cc217846c9e0f14ac3c24ed9842e0c0c37b4703899a141c78e46e1977e15cc76c42538dba1b8437b870304da3c1c129421583660852777c31905ed396e1f083d49aa704542434c4f8a12188a5dac1b504152e4e2ae82109523142463945ab8036005407445338b5614cc2e549d18bfa2a42119c57b048d085605c82428287050c10a80eb032e00d451c8a6f1ce6256210ac143046608544c642898bda10c41404215842a0a2433e89d085130854188883f10861b8c10d8ce3175e127c5dc8288842b0c44555818d127a2ed45bf821514a237ec54d803514723bec37ccdb91525085618880351556086c37182150d161be42e88e5a842b0c4401a8a391df62a4c10d8ce30dc620fc421821493f70c642d28ab3175d270613e82c08eef12041f846e383a20cc45de46b5886617ba301c27f05ed0a261f487091a3508565dc849b01ca037c68d8bd90c0610ac2284143931a27ec0758197046627ec0a18319006a28e433e85a5175e17c41448ec51526181c6dc883f1086270419582150296055435a8249048e06cc6184289941e24f40618eef006a28e436786d316fe1d247438181153611e423e8db91526049421e421585120b1416181d705ea0852144c5410c82076415f821105ea01fc10ac6b50491051e17f833a828708cc0a18aab092600d451c868b1df61b8c3bb8a92828727ec0758da713f608cc5378aab141e24f406183111dde00d451c8305028629440a38ec51baa2e4c54980a10236126c1448e87030205ec54d84a102722e2432b8c4e828f00d451c826f01860c1436786d916fe1c4c3cc8e87030205ec10a8a9b094204e42498311060a20fc4218efb171e19a454985f10af610a424d8b89049211bc09581310166354a0a1c3111dde0c1477d8f751ee237545c980a10511000e0a3800302853df61b983b893f727ec0c680351ab3356451c4f7b8c1a2eba7bcc6d11d893bee7628bb719b127ee0c68233006a3bec5078a3914de27ec17f83190b4a1d44549833b17523b127bbc24d175d3dce0a88c8c9df7063401a8aab141e28e477d8a6e9e9f06cc04382129e9306840d1820a9e1b0a3c3904efb851e3bea76fc1b30172091a76cc4cd0b751c0613d82c2846708cc4f041cd86860732119c03514721c044ac823314dd3afe047816c9d7330f40c18a0c9ab329bc16b8aa89867129c54d4701846603ac0cb8e730e0108ce4c682330e0200d451c80a90cfa03ac4e08add03a230cc6718d59187930ce0e882f5044237cc05d816918653abe2f18642941336e46b9470193c228240758701032d26d63ad87668e0308cc34080351472283c10b80a914123bbc4da86bf0dba24f455280c31d0e1c0407b8a9b0b520fd41fd8f33150138262af8c20941328244f04d59810e30ce01e820895bf127c2cc8dc69487127c2cc8ed88e03085c4da8700943f1c847ab49b5815226d2506c033007605b2504c0351472063450780a90606085c4fd89b50e420cec53749fb864229ba4efc51f058926d618486d10df61bdc0b78287850e08ba378cb811bf508ce1198aaa839b015c37881cc8ac3158410846d7936a338a119c9e104661b5c0758da693a32b7c4e0ca51059a2aa24dac2f51be51b5e36b8a6e934716d46ac46d79d721a1c70a84930dc62b7a2bbceaf1be508ce555818d04663ae401a8a391d7e00d451c85770dae26d416489c08daf256475386d692b30b2452846d794861b5c4fd428f861a0a3a2bbc55d0aee0c3424986d1170e38546ea8ec50cd227444a7c0a11e9d24ee13d8df28aef1c842bb893b13c115de7048a6e84b7096c2bb493b83a2385436a86fd01520c2c1058211035201bc1178f0d042a0a1605e8ce2846703ac1428233032d0a1650f898b0926253c6af86d50dfa1b3c054803512c60c140c689731ce625641908217050a08ba119c23313191d4e15a8262846708cc55547058a02071237fc60318651ad605c80b300462f6413d814b1a0d08ce76f8eb904660cfc76f8a1f0d160cac10d8035061a20fc4218a390d6a1e5c3568b931baa3b1408d80a115262ec412185910b4607141b1803708a605b430182f7056a13a42dc8bbc8d6b28e4421883f061a124c10d8669171e33642bd85f115262ec4122849b017202cc0e2836108a604ac5ec8cef03b61ad41e746f98db2) (ReplayFast.packedGroup 6 0x1dc55f8fee9d8f38dc7cb429b831a080e02385d50966080a023c40b1d8e011c14d8a43062a12cc34790050436165c19682650b3a32947a082450a460d547914d3180c634c214dc40b05353f7e34381969f770bac7264ec78d0e3b1c603457784ea3be4074809d05ed0a6e763804709663f7c8028197061e0cf409980e50bba05b424d85950b1215dc14d82771e510a6e150829d0c163eec242829b05ee300c1084fbb9b460fac7dd852f06fa0844803cfff02c515de13a8577053a336c65583d0a00b12cc0238ec7032e0c3c19e81331f3205b47d980e9013a0bdc794c2751e513f7e02385d70936371c7ef8f40a00732842275001861a27127ffc00b04ee04b45364ec79fa6011a5bac42d16e938e61cb8b5a9487166c7b5420394861a3a0e1c48d0891011e0e186870966065c0e180470962102c6d18ca50cba175c67481a11c71070e02381c31ffe102c2ce8ca50d020c5419e82031f863b1c10d8bbd048a148c791c1b10ad13b1e2058ca50b3a002479c8fc500ca3282101c40b194a0c5425880e701ba038c0c18da307d63b1c0d885530412080c5e94ec7994a14842ce83151d8e15a44c48ead1e453ffe0238315038612cc347859b0816127c4098fed07aa185c01f83669ffb02845964ae395c62d741c58b609ff706941224ff795c62b2c7dfc38915992b8e1c8839716b1011e20580468f3b2b0c0fc8b1c808f011c33c868703862b8c2eb857b180e12c46d183eb096638e40d0820f0f392b8e2ee8ff50a9e19741518ae3025e3efa7facccf1c760f4a7e0cccf07a531261a5852f0eb62fc4274494d999e0f42331c5430a9e19742eb8e4d034e0bd47364047838612cc3318ff70d1e0c3c0c68ff708160cf47fa894d036e2b6476680470a1231224a6cfcf08163f042ee82111a1e300c6518e370696253265bc431196d3fe61908f5692fb333c15146638966070c7fb868f08160c3c7fa8ff90af6175c0c6833d0cc525362978d888cc73fec3318b3f07f225f46e8894c9ff72afc60182f704ea2f3c03a4ff988160f547638ca09fef102c5214d319a6232543594fab82b22b5a3becb0d157e2cac7d5877d1679080e13a8ad70586080c5e8829e9feb262461e4ff3958207cc5944ff189fa140414f4fc58bae0f3c113c4ff06cd070e0e1855f1bf2089a771c18117032e047ab4e399f8e3f226edc2ff1821357e6b689c68e3b10ec38e8724844f070c2af84110772070c2af8227042606e47e784110bba0f941ba834b07760f242c48d891e0e3b8a113c1c30abe104411383b88a8b357c47442278386157c20885dd06960dd42a2830f1f9e08442c48d890ce638dc12b82268ce70cac1968bd28a8b12cc20881c30abe17741f2837306961a3c18b86730cda3c9c7e782a11f8e065a0e1c1c31dd6151263bc0451f8915162088ddb194a31dc6ed84110386175c2a2848d062a328419e818d07aa0fac05084a11fe238e45de8f391f6605c608d84b902e21d7a7f8c315172e3be479c4fef92be25c446c4c778822070c2598c7707d501e618a80789fcb018c79c4ddb8822070c1dc8fe5187a10440e18ca10bae376a7f4c27702c53f960e18411077212cc0e1800d001e104465085d70a8a15447f28edd09d23f8c13c868f061e3fa4021804505393fa620881c307653f9663f80089fc700340078fe1862e35dc33b42a580163f820e1c41109660a9434386790ab60eec2ee85050af63f9c74181c30f3b0d2c0cb80e71f920db47e381f10f3a1f446e887c6854b0dcc1ba83e5069610441528fe3061e1a045798fe90bae0eec1e48f271fc93fa6032834b0822177428c833d031a0f4c04c8c3d0c8e3ab45ca4fe3882212cc3478fef0b32177270bcb1d165607bc56142a586ea0d2c208812f054a0c3c3408e170bba3fa414e80450775385e2eb8fe2854b04bc1b983e5082212cc34783171fde17742cd85930ce619b47938e1705493fbe259868f0822175c28c8fed893e0f3a793c2771e4d3fae2418e4e9fd3003413c8d889fcf156c6c04fe59d0636243848f1e9fc726247634f2784f23c9a7f0c045192e058a7efc3631879083e0d081a3041d3f3e0d08fce980b1294602451796962cac586851715f91ede3db8fa70f993f7605a802296eb09dc5ba4fdb8a0e332265bc277196d3f6617f888b86460cea443c8871bf6222a14dccab089e0a6c22640098012001c0744fd7862a0a827eac2a305420c540e14e31862a38c27e9c1331f913f463a3843a9d8f3b1c2ee4b7796ee0cea7e7c1a304113f365af8b6507222b3a023c12f008d21be0a0823690b3017c01b80908cc72164438886f0cc621ca11bc4a5046e05fa44dc9b31ada226a7e5c4a309713f260c1816c9f8f04bc0948e628c3b142430e4fc5862a00fc0218e049f8706f427e8ce89f83175c2a98fbf86ce0f4a7dec7c70f3a1f245bd87cc965b0bfc0ba4abf9f7a2cb40ff8abe9f7b07cc0fa8ac49f7713a46938f969f7304a40978c609f6f09dc09481189f6b054c2374f0382d63c0a03acb3d16962cfc56e807515853be6030806315ad198e25285f90cc53b3e2458ef89c8f2ecc72382f6931326247678c490a0613f42ee4af38342069c5794fb380c201640b64e238602388c77c49f393e636527d8c1b1041127ce7d38329064e27ca579c4e709aa2bca7d7cb4915ba08b458e4fad894a0c8c6e44fab968e)))) (q (q (ReplayFast.packedGroup 6 0xb9444380b485cb150c00f854f0ab6175c20b84ad17e2368c33182ef0af236e4274800d06ce07de07f83d2816b156c3ac886d19421d147e240758eee323c08483cf1a1602d41b3404d803e105c30586870bba07dc06780d501b2035c05e828301fe26d455f848d05ca0ba44c48075069601347f387b7004501361c1863900990b9600f80d90af6182c33c8687082e0b942568bf11b460fac1be8d890f8e1f443e687c9061637dc33442e5803e036406b80bd0af619e4343844f05c926d61b6807483ef007c20b85dd07de04244b883cd077607da4c4c129029605b2172c4b913e60b943af88d706023a4a4b8c10919020f341dd875a910f09d47dd8bfa90db002c0978eba8e8b37841f5460b8966182c347801f0e8a105c2cc8fed093e371c05a85dd09fe03fc75e836690b704a465b4113822605b23a2c4b30c163ef434741ef958207bc594460b8322007a227c4a5094624da201c0c312e10d762528868854b221c42d425181863a52101c4a51ad905762088f2f0771007e205801e821f1d7c25d4047895a11ba00fc251054a043c0238203067a0d742e88403089e1d9c1f683cf095a007c0998791199e33a200fc5d1079e0f5401f8d790b5a16c40b6815d003e3a6c1b3444f854a16d46fc804706da1d12201c2a5062a0d742e88eb90b5a16c42da8251040637e419e8047077236641dd837707c60db455f8d8106ae13a413c82f7186210cc24383cb1a390d761288ca5054909461528315021e011c25985d30bae0fbc3bb834b0a42065c343835d1f8609442b48ad91f6236ec1e7435d808e174c63b42a588160a921adc48507e50a9608784b31fbe0a942598047021e100c2e88f6b0b5a16c42da85d3026605b4347830f067a0d6c00f8cb702ae05645f1821109360f547948cda803f0b743b3877908a2113c30d860b18560d246168c2509d22fec00f816286b704cc0b683b91b320eec1b9837706b60d74436820f042237f43058f3e90db3ffc536827502c5100e099816d07de1ddc647806908a2113c30986190d1e0c3c19e83550806320423580690eb608445fd900688070fbc6408758854b043c2598fdf05490b760348382854b0a942d885b50baa17444c4810f008e12cc0cb8339061e1a0419e8af305ba100c25683ed06960dfc4da8c8b1c6e21b24dac3d3199e084c0f28abf1a39100e2e885d50b6216d402384031c82322c71b801110db37f470f81e50e8b2afc43640118022001c05d440387aa26d46b042dd95e616d42ea80470b7a0e141dc8d9907760d5c6fe8e3719160a0c7f18f0b1dd608445e982a905ba100c59f42dd8e8a1c3c16e42a588160a9279fc16d0542019c13a8fe89dd73f8c68e4d61957e084468ecf0b10e90a9668e8989021e011c25983ef1ac2065c18782a5079a32043ad821103ed0a963bb83d11902343c0038043054a05b26b0c9890bb934764c4810f008e12cc2088d1d1b320eec0cb830f0d021a1c57985dd079a35846c484a104f2123478584b90ebe33c44644e6d86463d5a4c4c10f008e12cc2ed85d30bae1ddc7368197061e1a043438dc713123f12736c5d3008e176c63bc3ef0eee175c1d183ce84a3069c128477d99020e0a128c2f504f239b2101c10f180d07a6112857882bb0c5475c8ce9054206f43be410f8406174c02385b50b6207a46fc815d157e094408785d510d9043e18a85d11d7216b42ea85d309623bac1dd83771b323cfc63b865f19d206f46fe8f0704f20a841e5824905e630c40878c8c84a3080c25981e90ba216c42d684b1031a0c5475c868f093e09427f1cb4703fe2b0a287c611037a143a26bc4e9043e135a7e9cae31f7f2b2c7df8ad09f9313341c14fbd8b323daa0f4c04703d2174425885d907e13dce18481729d8f12346ed4577862e19da0f4c40b03d23b1c2ae8fcf0422387c14d84b1008e320c2bb83ec9e470bfc62cc33b18b21c8214dc411077236642ee8c831e7e16b4612829b17a53b1e2058ec69da30ccc7b94ec783d21a1c0238ec70bba320c2d8815d157e123443a897712be2dec4a94ec78962174c1f8486d967e2d1c5618af1073203c4436495785e20bac14f415d9a120794199815d19191df613c8dfc8aef2f4c29f875a83d3102c02384b30efa3f3c2bb85d30b6a16c42d682111c3e0634258868f1da209442418767069601ac61281e9186a393a128c31704a11df60c6877c809b2b0c5958c0d009a2d3a3bec5770b5a16c42e984b109661a3c24f84b30d1e0c5c5d286770c2e18247688c25157e1f4a2bbc4b1008e0fc212dc3170b5a16c424f88131fda3a6c7f1836684a33b4433b4203808e3cf20fbc26716962b0c59d8b4715e22cac1cb825103ee255a023c0470ba2174c2da820304b637e464d831507ce063479c80610ef9096e12d80470ba6080c6fc8c9b157e174418a8eb90966065c06e80e30faa3cfc7e38e890aed096e25980470ba216c42d683e904060c5475c825b0d1d3ae60d08ffa84b73b4440942038406011c2d685b10b6a17542e884b304b61a1c7e9819684b73dac12d84b30d1e0c3c19e818d1e820d8476345779d5a0a8214dc6350cbd080e25982030d0e065c1018687008e0f9c2da85d50ba6174424683b91fea084c64d8eb91f922afc1e9812f02523ef41a48e628407011c12d85ad0b6216d42e980bd04060c3c19e829b091a38dc7cb85771c3e) (q (ReplayFast.packedGroup 6 0x138426d834b069216ec6d688151b321f144248829104a0ec41918531028e1c7c3918b7f0d5606042e380bd0af61d9c1e74dad869612c407383ec9b33007433e885697572eac0c04d798766136c269834b069235e41d84d8b8602304263bc48d05fe31da6a0c48b06022b8268ac0bd07ea3eb2407c00f101d321e64382be98830ca46204abb86960d3455d496b893e25aa654cec50e9b1d3421e4c3f84ea2ef260fc59b19a92ff61878d10977b183c5c5c31705412b5622c8b18957712bc7da4ab984ea0cac15f4a69817a05f240ec75f170e336240ac4a50f89078e5d28815001e078c24f881c92d70d246a041c5840e07123f7c18f01d11b9e17f8b848a2f007442b4419801e20a21eec7c501861fba083cd9916790416254846e80630cb460f402b865a2ef2007c3491b5a29a455c8419020e08146d681eb1656003c3738b8b187e05a44b5400f86922ae420c81071676081c58e800f169207ac018802b04522b740828e40820f2aec5a3400f878e102c1e1834d090e003c1ee8b4a801f106408383c3069a2aec24384ab095a12c45a3838509b6134c2b1800f002f19f40cb400f9572106400783850d3a081c00b85a91b5a07ac27084d30042169c56a8d8b048632240b1816b1b32145a56ac311032d2aee6d6834915752ae61a58b3d06922ae45a38abb87122cea55cc34914d20e1426984db0ace003c00b8419083e0242534cb3f070e2cea3ffc7ff024a1f2220cc4191b5a0e2c68a4419883229a42ed834b06923efa534c38509b60d2c1a48a691fee332c5684a69957229a44194ab995a62ff421c8ab9070a134c26d834906963fdc56885631952196c1a58acd15aa11640b28aba995320dc1a4834b1fee2b4426984db070a158c1a5834d095a196c2364bb786960d34654441986960d2420c8acb159a0e1c567441986960d245db834b06922d6c1c58b5e803b2e9468a8419003a0e1c6d6c34b1679007600e8b3e9a2b0d2459d4bfd86922b2a5dbc395071e2d623d3cbb71ba51e9613a83151a29007600e8dad10651bde0ce819f0ded007620683f50f4a12f43af8b871b5615ec3688dd501420d2420583d7090236ec00e8bfd0fce385468e87a6803b138426d834b002e00740c680e90b760fca624c329189136ee205882b8cc21a423d2cefb081a1e9220cc82903c636b420c882b1df61fd43d24419883220a26d6c349069a2f5c7468a688feb0d2c1a487f483c7078c25e882906921d7c3688b871baa36ac050857b1c5529a624d8a689b471b445ef44b58bf212d26c3c40710511fd62098dac883310643fa41e383c620a26bcc08f0ac91fd624b8d7883c70fd41a4834b1b0e0ecc0468d79092e1e9477d81e310551e963d280350fe92e9626084c31749361e1fa83491b0e36cc6d1875e9b0f0fd41a4834b076612846dd81691b0d36ee25188369b67124c25c4dad811a0eca6d1c6d1170e37546d580a11ed92ede5db8daa9af30d246bc83d10af619ae050866a83c70d241a6849b089a3d041e885f10af6078a1a9c43906a536665a784591619362e1c284fb1b03147c32d85629ac318644b84d1d8616161424586688ca7194c4b345158ca61452686c63708d934261ba83b892df07d44b741cd8a3a0fca0cdc19b039933be296864099b71a2c0ca868c998f0d2c783444b808a112a65bc05d006e08040484ca58a3a14a41064c8b8a3a174c2b3475385ea1d4a624c3fd0186312263bc323094a304a635c30b0b0a16b2624c4a509163722615c4a50b592ff618889ec96531c943a1875695c7010c01c816c95b31b446e94a6d895233ca4f9c0111b5926d624d844c932b12545c44989862a06c470244b5892612d45e48b8e92e309d4663494d84f2346c6f44887860216146868f5690db183c2bb47cf8b1a15e23e6c59f0c2a19da3e4c30502e51f1e0318d928efb1df41f7445f894e117a03ac2ff00e91ede1938e34835f00b40d7474581be360a35ac27f0d69198e2db8edc8c73349c67745ad891636ca14dc0871b15096e190831f13ed083e5718fcd03ef2b2c1c98ad081ff0a7c3c8829c81af0c2c333404d861205d200fc01f082e01342e980ff019e03542e880d70422084c03b898917ea07da0aec15918d5035e00f804d0ba603fc06b80bd0b6a326c55f848d1fdd03fe02685ad0ba6174400f8417096604240c880ff041e084470f8213036e057414d8c490ece1de46858367079d05762e982130b6a37e46458e1f0422083c2d685b10ba21a3c0ae81d71312096c5fa8fec84b70c5c00e8fe109d235dc62e8fea82bb17447b585b517a6057412d4171816e042207fc04d003e105c08480ff0cf202840c585d3091a05c455f82e509721d7c3688dd5132905c607f801f009a105c24681090b6a02840c585b11a1239f4174816d089e05c2305c1331c9503fe02685d3003e105c2e885b50b6216b425981910d1e03fc55f8f6b062e3fb4409825b06920ee41b98d77185630343e742e5894a236207fc1a303ca0db400b87671fc102d617582c280eb0c24800404d8c16007c20b8075009a15741078b931a4617740db80b501aa033c07f863913120b9231cc02317ea0d2c65142e581b22f4c6e783b919422ff407f894c816b25c41f74075882e02dc652859d07a6091c2ad8f9f199d0136305801f082e01342eb855b0a86153c32d865d00ea035c06c80d503ca) (ReplayFast.packedGroup 6 0x19643d58c8705d60a7442682d70ff51eae3e087a305a21eaa3e0c7c10fba0b443ec47c18fee02a456e465981d220822c2cf490cb63f3c0d18169058a1ec440440e99b5a03a43e082eb034e068414f829d02ca183c2f8858503461ec432c8f490eda3a2c3e847c18b0a03a46d6832b05d6137427381a70342190c78a81a30f632c3c584458581d236b419582eb034e068419787cb053a05ac7e7432f865e068458e432f83da068c59541cb861616141fb85ac81d336b419787c11b5a0cb4195832f034600540d0801b0ff61f8c40487eb03961f4c7e7857101d21ec40618ae915d60ab4573828b02ce2b920e5c1a30342072c0d58b1a9097069c0d0882f853a20b60998af28ff3069c0d08e8f053d1fde006801b020602ea3f9c7f310961fe42fe882e8fe720b43f985f90fed20b62fd8601105936b619f8bb29b13169418c8eb88ae3022c7e742198ae208623dcc1950cf6214c3dc818f0f822084191830719730cec5cbc721172b1b445c3894c9713063c3e047b98cf61fe40ca818f0fe21ee417f849306462e246ea80a11b6a15ec68d4b899d661ee25bec3230f812af62ae8f4888ab056422a48438c1a2e2231cc65b0ac90ed617582be8483021c0d98208841f186465c41ff83a22fea0decb97065a2e541878bb3043607fc5be81bd007a003a0ffcb97065a086c1878e3703fe3a4412082a30a0602cc05c83cd078e16445aa8639108633e455e88290a3a32941da876d041e25fa5cbcb97065a2e5410d830f174e090c0dd8d89176e037c56d4d9b8b4a1a2a6cccbcf00553626187821b04860cb465d85071c6e2ecc5778c0f00c600aa0ffc21b061e0cb40ff8e6705ed07fe196821b061e07fc1498b7c957b0194035826283ff168c6c441f983f207ec0ff8abc9b130cb45ca830f176600ec0074d8784d2349c06d4a178c76285a6bcc4ad1e6d1f3e1918e7104a1088e11187ce9aef10341ea4bd187f212f2361c4fd17a103e636180f89ae3128c6124d67894a094211ac0a9046a35ba68dc3011c9131ee24f87cd09622fb421583f107da31ec61e84410ced31ee1f883ed187a3d0225bc373008d10f621284b718f610f2010c21b04c62ec4010824295b3046c56c4d15827232b65bf84be973b1b445c38dd3173a199a3a6c74d02e532a62488125195108ee11d823f05ed2cbe28f85eb09d12c3e15882ad165d2c2658782af161132560448081004532463bc8c4698c332ac7ed83d2989f0a8c6558f628f0314743c04c3d8ae6149c2744b738e12111c31240f581ea2dcc0ba4c318602222a612c48909711d966e987651ba9305e367878d129b37546d580a10af636d222ec42509461172007c00f12992f9e0078e3089af003c26b4bd9801e3f825dbc00f1d592e960078fc696ef003c7dc4b55801e391a57ac00f1f39199600786649303003c4c04aef801e346a55dc00f1d5529660078ea4923b003c6fe4857801e2962428c00f18c121260078e6281b7003c06d4843801e391241bc00f192120ce0078e548c73003c31c4829801e366a2c5c00f0b1516be00785ae902b003c6ff480f801e2f62406c00f1b111ffe0078d768feb003c61847e7801e30923eac00f182d13a600784e88047003c01147c580be0e941c18db908e9071601b81c48f6b00ec66641e1992a0b0c0f04513806630f2029c51300a5145e27d85168ecf2a245148efb14f5169e49188fd1df6247228bc5d70b4d012e02585dc89ef147c32044db899a1902269c32308330bfc2468b7687bb0ff4609434d801e0924122809917cd0d2e17a82ef05390d260228cab197632b2167c00f01623f720f1c3cd189e19da010c00f0a0e366a00ec5e31381003e20c801d0f8a2e9442182cf106612240f18ba510860084007834b095a3ccc68a83f2859f008400e87c506462e9442188150691007600e8857059e1274577434980420bfc246800f06960d241a68c591826046c1fa9002859f063c55d81e39086123441b801d10ae0b3c1ee875f0ed21b4435781e2859f210c1678bcb1bc90b3e01082ff02ea134c26d41e3891a00843ff8b71062e183c08d82a1054609d4406831f059e1f540d88f570fcd00860f187f50042203a0f1c021174a065c0f18aee89cb18a427b44e18916362a26dc0210d25134e05083491ae2145a1eec48d001e0d2c25c84bd09423a7215ec3fd097900860c887b51b3221443258829001e008431482bd07ba1b8c5db876687bb136c6b384d30c96159460642bd831a136c27084e509a63e5c1ee8af08043192c0c6802109b6138427284d31f2e003c1a583f3095a190457a40219af2192c6b3882906222e94007832d04360af4371868b05ee00842728ec905010af63258d6710920af426d834b09ca0d3402386409093136c269864b0aca1f54424853716a935e60c68d7909b6138427284d3001e20a40158f970c960d2c6b186409af3136c270818d09ca134c007882900563e5c57ac3dd15e9359e3408516963f17e406b41f9963e07e45624ca39eb61d7a414cba5108620a41fa8191031a1ed424687e70f8a12946b3476d8eda07b4788496b97aa2f02133c0d904cd20a60c8800f06920d2c7208ca28ecf1d9c42841ef83de2c923ffc7ff1065003e00785170baa25aa412c32106751d9e406862d106d003e3b3800f1b0d1d9e3b3800f06960d246bc88288ecf2e94421800f0b52))) (q (q (ReplayFast.packedGroup 6 0x2d8238cc05f1f9211d21a1c3470686116c5e68d70873b0e745bb45b3831a1f0a1cec5b3104e202c24b87270cfe0e7465a8831129a2c8442a439d8e4e19fc38c8855073a20d261ec79b06cd1c9e3938846873b124c1ce4727929a14d438c8fd907f61c8c36086ab0b9a172c2bd85a91b6a1c9c6eb471983261eca38ac619175d1b9601f8b8c873b0c041a0834706860d1419184a70dca1c6438b87150e761b3c36e839d1baa03b40c0494d831e213c4a68fd90f8525363908b870da219ec4a688548e3b17c438e4c238bfa32a25d9c27502bd16ce2d9880b831e1f0a335cd7d0af619ac60c435f86e6011c7988e97085e10c42e980e10f460d7c2d745b3976616cc34188228b670c8c5d98499081e12ac61e8c7b106a0dcc17f8fd910162e1438f87210ef211e45bf86d1102a05ec61181390b6531ee25386e6987b064c3d980c30fda02f45d984990956103c1a383451fb21c7c6bc8db11bae20d41ba85b7094e30b441884910e2d30b61aa8d7d065e167c716880497672ecc42a4c23965a028472d879b0341202e1b98c4708de05a40ac83b91016196c168884e97b317e471146e5868e0d1423f86e50db20604077817497672ddc5d2cb971fb12e2e046816c96ef06544114b2186820d1c3c3c5f9091e1e1c6ec46df8c5a0c9c0a086de95ff0c3c6134af5836a154c10946b384ea3d2c2b886b295df148c0d1418981b60622564cb750e952af65498aab1df628e255dc27517152a9e1a283470e2929662048c22946b384c2298c710efe0d842158c2c8b5b0c342d649d18b1a068a48ec55b1dd9215e032875890a3126433b484d92ae2b5a424c9d1146a2a3c3008aa6905b00e41d684ff1b720d9a40dc4a5125d205e2ce8bc2855f10241f641c5975e1a420b3c5231656147c5a781670cba206c0f681f3055e205c5618b1d038a337413a8fd682cf206c28f8523109220b40f982af102e0b140b38ac2905b212440d851f0a4607cc4168ac89093148c595482d82ce0b143d88816903715242a5897e902f15245244815895610241f5480f87fa35a2406c48307a900360068c7a900f003464a4805801a30f21a6c00d06990b3e00682ce801f003400744d7801a135a401c00d17b11e1600687848fff00345d247fb801a2dda3f8c00d15e91f560068cc68ccb003433247d3801a2bba3ddc00d15751ee60068a588f47003448e474b801a215a30fc00d10a116be006884881b7003406d458b801a162a2c2c00d0b5d15c6006881489d3003440744e7801a203226ec00d0ffd1356006874a865f00343ea41a3801a13a2011c00d0045068600685730a4a0fa43c2400d865e1ee427387d30b0a003418c868f0f721f4c2c2800d0632139c0d0400d801a2eca0d0cabd0d2100363e985851d720c742bd87b909ce1f4c26e84d50346068410582090ae2175c0b48f930cb60b143d888050f46003430f47b9867a36b230fc8031922201a273c7d30b0a36243dc87d30b0a2af4273884d062a20b2273c1950f76206c3e987b9157a13540d184e70342187c3fd87f1164208240b58afe8f731f4c26e84d5034606847c987d30b0a068c0d087b91c5e21323f8c8170bf61fc26a7c4931a3531ae1fe8c6a9a4f2dfc6b34c918916346a643c1b519a9307e21484ad06fa34325fdc53900e20e7a5e3c211006e082a5dfc2b9056a0bda5c4c10b00a21a5a064c051012a03225c1c27b1a692df60358cb0965f36e43ad4b298c6a09f41614b1b88562fb211ec23d04723172587c75f1bc92c261238e1d07a52bce1918dda95d718ec7b2498186622602574c49b1c0d1f4619387d086a700bc1a9475385e21d4a0d3c1a7165d173e2e78bbe908712744214ae786562fea56cc3171ac11f3624f87cc90670bcc41941c58a0207124cac5911c150ace19282b29303349c4c0497b8642353a26bc91d09ad1c0e27d870290a713ec7e1483f881a3202410c27d0bdd20261fc83fd12f51f762568f5e8ceb09ec0a58c3a89c702dc77241a58efe0fb20c3c2ff0646129463b833b01de2e0a0c2c2ff024a316205dc319183d00366c4800c803703ec36087630979005617d83dc801b03ac006801b01760052074c01f00690056074882110a61f7400a831f1011005600a8bb305f20cec39287430cea069424f83d507ea12f200acadf10a60cd40c3818501d6161427184dd0b76003400a83f1080e024478541a5834a20fa429c0e9034a2f1a3f5c48d16f516ae1b98c90834b1a0c410818f0cfe03ac27184dd034a16ec2d58dd6834b19ec3f584dd0346139c0d38331034a056432082c0834b068c0d38c3a81d306940d08313048603a2393c0bd0e4d21360d381a1062a0a72425c2ff0fe70c8c25287e396520cea3eec1a3034e377a3e5c0a117d11eee3f187bb0fba214c3e5832317111f2e24984d509ce187c17f833b1c461c843f986d10f951eee42981a30fba1f8c42582eb1f56063c3dd81a10ff3124c17f833b0ff2388a422c49116f120be2128ca88ff317c43908ad905451f763ee87e38f72214c0c78b7d0d0a124c42288870ff20c543f147dd8fd6139c26e8641109a068c0d381a105ae0b043ee87fa8fef02846da47eb90120b4442647dd85d620ba3eccbc91f951f460a08e7e8f770c8c18f87ba8f97374c08d89948f8335e421a47ab8916388a32cc6d11add16160d181a703423f3c2c2816b0ae2) (ReplayFast.packedGroup 6 0x143a3fec4290936342a3f5c6010bf22402341c14d00450d7e208835e8bcf063405d45278cb202ec3418a9b0a4e196405d88bd0d02063454e844f07fa35a44ed45278cb202ec34188bd0a4e063454d81bd0d020c4c227848d0b4a2ec405087fd091a1d7c3688175060a28ca293c0bb0cb21a0c45e818d1536123454d844f126e149c3ae84b88ae30d2c67b82a281db03b4576452796fe359c503444983a22702157c58d0ae102ee45e80bb14ce112432c884312f61fac5c484ab126e276c17f8b791fb2179c23c8721170a1b4405e816f055e375c08d85270b6e0cbc51a497b8152276a421c409095612645d785a51b6a0f3c05084470fd72e2417f833b0e422a3436881fc8bcf02a417f8843140e3d5c4bd87210af61b447b5816f050e28ca2cbc1dd106d004e00983828893063c05dc0bb1535106638487ba8177065c05d8a67089222f47538a070fd6276a05dc4490cb2299c20c80bb032d10664218599093e371c050841881772ebc05d850b063216645d8803d0436165c19a8cc11dde379c2f38585139f26540d1444988922a6a143c6fb05f60c8410b82871db1112654e8659117a0ff44e789d713b60ff4246818708922de449b80bd1da230c24ebc9d7093e1694349886d1466061c16489371ce629324ebc319108616945d786930ea2183c51982fb06761c843688ec51519273e32c88bd1aea12346b484bb137e1d7c18c86d10b4a2ebc34987510c1e29747628a1c939302f47684927828a247e15380048b4317a408a84348b1f16842c781a291e30ff424686b08dd70c140ba4659954219640ca86ea91c7134462b484f8a12354239ec57b1cbd1bae32c8a670602063c5c48cb88cb31bac19c86588dd72a6c0cb8a670dd622f43488bdd0e7a39cc61846eb8dd62a6a3bbc35907a51bae32c86eb032e22f43bb88430e791dde421877706020cec39086d11baa0284648857b1e9a2a3477d8a328eef0c0419d87210da237540508c910af61eac3bb8f4d17dd1dde648857b06020cec3908c5902361eac2f883150da237540508e9f1d1233c413b82791b8e1e8c2d7840b0eed1cf62458b7913b51bae32c88bd109e1c943a182bd1539196632c8a6715361bac45e873d11c60fd41fc8687031a113c2da88bd11e23a146e885f10af6177454f8f03003d23c618689d713921f9433589ce91c722f4245818d11e11cf637581bd0e7a0fd410d83110b3a205c12280b90b6a320c614802a8e7b0c440c6844f091620c425d46eb953622f4471818d0dd6247a383c7070e79247e24588f1889e12ec3af86d11c2a276a471c48b0622063422789ed0ebe1ff625d86eb87fa2a7232cc7fd14ce1a1c0c68a9b117a1bac32c88f10406268232cc48b061a113c47183f507f228c43f2891f1ace1b7432c89da923f249c335891e946324cc69389d68dd7281c188844f0b3a22f43758a31091624dc5198f671acd28c64998a311ace3bec36e8a8b0da236b62058e2917fd1bae2ce848b0dd6361e3688e5c953f2a7c4ed8ea11465349e3188d6691c712ec6b4875d1a4e238a662c3f91ad11ace18a827502a20ccc7688e990ffe1aca3fec8bd14ce06343fe4cbb84a218c63188d6e98ff0c2c3f246b1894a1ac46b347fd95361ff449b4c4986ae0f3a618c31f14992e26191893686830d045c440c9868203223b2c3410ec900161a080048d470d04351469786821a5a39ec3410e79132e1a084ca8d430d04350469986821a625f7ca9f0bf22a325cbc323064223c2590cdb51a1e2fa24a6cdb5129a2fa2308c6050c221e8a2cbc3350b3a0c5410d8597197638dc05c85851d22361a4a6c0091a1d2156647842d0c3d213e5fc8a0690870c845034835851e1d7a269c6211699061e0c384d2906327b43af47fd8ffa2a82411c27d04751ff65038c4915391fb624f8baf0b4a121c2f28e5f07aa111c2848bef001610d23f2cce7179230923e1c32118251ece2cd84b1175e127c56f840b1fda1c24284844701721e8c26b836706ea31fa38ec721186116ce5cb8bf8868f1b441a3439d8eba36ca1a3c341061a124c6e98175021600a4662434586c60f421a1c0a11c1d0d061a287c30b660e742468341068e208c42782ff106a20c41a18b2110aa062c75187b30fda2dec19087e506761c745d74345873a12341a383450ffa36b464c47fd8b66208c17f87c3073a1ff44188ea30fda0c8462c811b1086215421485b310460e743d588478be231c23fec94d108e1f0c25885b310460bfc1ce848d086e3a8c0a9818b0fda1ecc1908b79067631643f2872102360494205859d0da21ff40ba8bf101423a7c0b68dc707a6135c24184751a1925362d9882305fe1f0c1ce894d1d46062c3f687b306420cec3928743057920d66dc894c8f8720d43e145b3906a16ca4a6cdad129a0e726ddc4070cd52a9e0458108929b1234553875f0ead20d61ce848d12990d0e1ce8343106936b61ce84a31069362631b8633034535c6050857b1aed1ee63d187b89083028456f439d873a21026b0c373080e3cc2663c087127601fc0114c19883a306265ac4071af924761aa891c99530dfc0234c958dba37ea5e6c37509cd2dde78e83b106ae1e8a4a6c347068a129464c40cb81a2032c01143439062128c1a08347091230941a1875f0c9e3f423ecc48b0fb22f02405c80b17d9209e2f88bae901710b42d74727875a)) (q (ReplayFast.packedGroup 6 0x15246fb85ba82cf063400141579bce311a038cd79003b000c188801d00e2086c0de832d02ce055c119850f03de0f842568e3d05123432119c21b0c7605646a3816d0c3e00ec7c241ef80060074038868706220cb40b381570a1e08cc25685ef1e3a07bc1308f3083df00ac0f78abf0a021f4a287c3e71b3108ce0018687003a01c4188832d02ce055c404867d091a063417284bb0ebe0cb40de821b062212b4119802b1c7a2f3c2668637183e148c5da423381be12b405e821b07ce16e42db8f1d034637a4119816d19e604446334233891a04e42c58c05007a08cc46b4167843633e404880371e2d055e607832d037a086c0b383d902ba36e456d8fa102ae05b20b3c031065a2adc0b3863b02ba05646a38ec302da00ec604416780620cb410d8adb179e143a038c01d00061a1c301818d05d23cac69c84ad146617bc52e83db1b722afc32d8df708da2c246d2816700e22b0a53ccb7f0eba1d5a52ec2e91a722afc0f780210a022fdc7984a33901223aa4ebc5010acd180e00e80030d0e12b4301865b0042351c1f9826b0a4227042b38da501723dba301c0030d0e00740c682e90c060fd425688eb1a720c4455f876d00de00dc42c809107e6055c50e85bb0142006a475c48d11b21ac44af460380061a1c00e860300423202301c0030d0e00741748d39167e20241038abe8a1f055c74b4207895a36e464083ed1872314402f8475100a315c04840219872322a00ec0030622007410d832d00422ee410380b90166162c30f8431095a180c23887d3132a3622103c31117722f0c52e8591036636246a3861e80430cb410d8311181e00c429481d3004202e405989c10b160444301816d151632dc66a402184362974010809f0366180c011401d80060c4400e850f00b206347cc87331e72191c6f48ba70486164410382011b12115432f8cd7067a0bda287c01d010e01fc4e08003031a19f4343885b1b72143c2f7c3fd07f22a12287c48d0a1e129435884bb0ebe28147bc89f08a17091c1218a8b05ea25ea00ec0030cfa1a1c00e80bd031a00242568db90a16197432d85570a9637dc1b38e0518aa04e42f783fd07f228cc53c45ef891a3014287c50f11ee23bc77d88ea8a1f123428789051df62522285c18d00123e641888df9042204dc601816d067a275c17b401d80061a1c188801d0cb6142c05c80b30b1611cc6a3837f1381142e2a585570cb619742dd89951a8e068c135842f0bde09f44e0896d048100761888df9042608447a781b5003a02cc11c858b02da0cf408889c103ae01ac6e68472803b084c0da82111bf219f43438311067a36e400e84ad17a6142c1f986370b7538160d88e53174d37fe14484869bfb2f4c61b847293af056461a89d69bef191c030837f08e537a6124850704852e266008a8a8b7731442dd8a8b171136163e9802a85130a2417b450b8cbe142c5da401d895a18ec32f8bb50c4a0dfc00e8d851651379e21782891d32068a6e6cd891f1e3a626c2c15b0fea2efa5dacf830cbd25b65e9865b0a4625b4239450f903612ec3ae8b7f1ace24ba0e2c5531769000e00184b31d6d000e0e280030966143c52181330d1e3a7c5f88d848a1f000c0e2801f10b612cc287868f0b36102c56f8baf1fda02e405988071719143e00f850f00723732158c2b10ca9083e24e820e973f0c545cf4a359eb2187a0b0c16102b627023f3c2f3043e28d43f38c889bc312b426b8ddf8f460df44b74dcd8b3a1ff41af850f199e2e34674450f97e20c54256850f143a16c41be8d0d02a6055c1f5835b0bb23ce26e4c52b0a3e0ee26c2cc1f09ad354618f890a9a4f11f46124d0b8a4211ca67bc49f10053306390882497c32f846724cbd921e3b1447d4cb98172270262cc36318af02e41e94c4594c63b145124bb194823b1454c4b77947e3b1454b443995fa10e459d4b099cea091a541c5010ac525be20583ea8007301c00181c50f661326259868e800736e42598003032d0d7e20584ad06e6156c5bb8d608007071433c86cd00060712071ca8314c5000e0a9835f0cf21d9c1fc80e30816000a071c40b0b3a12b41f6804701c603742188b090045000e2648b6502a62c4c50e8bdd06fe000c2418a9f1b0a18cc61b84d716662ed45d8896e9507289477d8a768d9b2a0c45d44c982a6287432d854f188a10bc26b400382a62c4c0bc864b08ae000c2338b6880070ac426486cd00052c2605c8edf161130c677d88c497df12cc3494a8391323bec4644365817216945d7849f178a0d946754a3395063bec51341c589662fbc34981c508e6287425681c508e210bc5458a9f1a8e0dfc61889c10c3e0f6c519864707a9071632b81c498ab2a7c23883d7085e2a2a618c0b9095a1a442d28baf178a321462a4bef896639a24e0c9c10166008a5d8c2ad16652e2610f824895db176c55f4a61894a372252fc4111db5288e3f5892a9443157c0478f7c9437286c5108a730c02297a50dca61144617e450d4aa185f62b8254fc48319792a3645788c9118e376445d4a8b8b4616440d149c19382008a52ec21b048529361e88dcd07a928d613a863f17cd03e607c84bc946716bc21886cb008d28c62a48555034528761be863708e5062619a8188940f10bc23849d799ae197a4e0c7f5013d25ee21785ee90870d6c023468382b232fa2c5c1570d05143e2c584d70a9e) (ReplayFast.packedGroup 6 0x58418883c300c62f4c6e7896d042637e40d985ef08da120425788208787000c33e801d041206c40e6cdb90d9905866bc8003096605840e685db06220cac0ec83c50c7636e41e143c5878a02e40d982131996142a0e6c16117a6073464e8d62839b058425981cd12da148c6658bb8839b05841098df9036a000c19e831117a612b41f9852917c6379c7064161839a176c1048211036a06cc6c0816105890736259800306220cf43fa81cd036200dc256801d1b7201fc4e08f59093e1b320e6c4ad041607341888ccb175e1a2c32d850b017201fc3f347f5895a08443fa81cd86fa07323fac211041206d46c081b1036612b46f3847108da01a43f3cd4713811cce57880f11585014e0fa80528e0b265423946a1823215922eac55303450d962b9851d1b6d030660e8647048502fe1958c0080cb030405f86a0803b000c1888065043606f400e88170b3a02e41228365005630a42058c8286cb01942da801d8966000c00e8065006206f410d83110d16127c4fd8215095a28d2018cc0f006206f410d84ad0b6a36e43458365093e27ec7ac81d3138116be0ee8b088b1f16746cd456d8bfa24b215bc47310860adc29688d086f33e9437640e99a321fd461c8c730ced0196032840701d104661bc851f08e5019600180e900ca0dcc2568311023201640c6816907d63cd479c43a78ba612b452f406581d20dcc0328d610ba60ee2032c0e900ca0074259868b06e635845d78c9f077108f62178dbe82330dcc54240e98006019411e8201003a12b41d383f501d21a042b58de3093e026405c8f590b5e008c0318abf11d503a611e83a707ea000c0328201003a0c44259868b01d217640c68f390232018c57643a780ca0e9c2d28de3175e127c1e780b91b722e321d3c3a707f212cc0018065047a080400e868b01d212b4188818d001225fc2b681f9157e33fc7f2456d8bae174c3828dc5048d0e9e259800300ca08f4100801d0d1603a4256818d02323fcc1b68c9b07d509ae268856c847b019411e81690b1e09ac2ec85d510860e9c42c824684d7019411e858f1b7200740b48003067a12cc3458baf1bc636bc1d3826b08e6314461c877b0c461f9c63946b5874e2164782458f80ca08f40b4801d1d2e0db402f8859012200cc123859d0ad61db44048b3e82330b942468118847b019400e80030966163c34080e9047a0fd42ea86b515da0db46b146b5891a06341728119823212ec3af8b870d6a34dc4ae86b111ad1ad64aa86b1119908f62c78065156e2cfc1fc897f0d6a12b455f81f906da34e43bc8159047a11da35ac5d313e9163e001833d095a019400e84b30d16378c5d7849f017236e47ac858f138234e41358c511872188c3f38afe8b1f02e405989c10b163e02100c18d1e5504664ad86b111a90196001801d062212cc19e811900ca01640c681691f321ccc79c8647174e090c100828918020b1431f8c030b1e1a2a144c2890d692c2631f82c480cb36e40324af58abe28ce2088f7c8c072a2c30140658232000c19e801d062212cc0c684ad0f2a167479c806500e2174c4b747959f3200243ca8d6106e628cc0ac89df02da3be409b4a33895a3e640048a3300ee1dec7898fb117051e5657a81590f2a277a57aca8300c629747d88d7317712a0e7cc8bb50c8e307426c8ba71f2928ce0b68473026e373c7d849df9b363ce24cac42f0c8520862568c1d1bfd1e56031807113be2972361c34b174d1ad6256847119523e3c3ca405b80b6017c67941199b7204620e2c00703662ed410985230411046608c81c50bb7056404386b4878b058436141c582320714001833d003a12cc0ac83c30b3a176c2ea8af51dbe08444ca86c303b220821e1c4ad02b205b4345849f0b4a3d6476f89c1026e06c46a4411994660714001833d0622021c03f816902d6270421884ad008e121c1be83c3078a0462519cd79038a102c00e827f095a0fcc519877b0a523c045da48218c7a068a381c42f10411b0e16282c304f6075c4e0427f97a62c220e2c003067a007418887030d02167476f8c090166162c0e2827f0d6b01fc541427f8966000c2ce8edf181202cc2c58681003a2bd40b680e91bc2188409b863d0d6907162ce8edf0166162c361807f02d627046fe8d35038a09fc6f046c39dbe02cc2c5816d17ee3e840d88df91f6233a45e986c308e5302655b824707a6023c6674c03838a0afc13e84d697ef02e44e08dfd041208e40884b83851211b20adc15b17052ee65d7868a8233091c12481b1036a0bd43fa8de702312ed65f18a5c9613297429082108e07000c19e801d062212cc2568a8506fa0dfc1f88b090e0605640438a8382d62e0c4e047038ef61c0c01989c108623512381c77b15061c0c3e2816918a92c2655b80b913823d6424f868a950b12b41f648218c7a2082541c247049206c40d981b50fea379c6a24a5d84222a0c1044a338422082428086bc8c071fd41a6420d841a32945f145ef88621fd41444561811e15820f9cac303e62caa287cb4703ea2caa21cc43916990f861be851d1e61059e2038a8b1af901c603180590421007600e816700e108ce10d83111a022f0a0b3c4ad06e635842038f1d0b6e1f4c5188357076101c600e8003062201c40b384ad06e63c7411980591e722a2c0b48a1c84670074038816706e6000c34383111ac2101c1dc81ef8cb6))))) (q (q (q (ReplayFast.packedGroup 6 0x355c167429f813e008a0b7c18b0df205bc2cc868114de127c4368aa91d821be418b816f0b323dac54984910d0229bc24f886d155209d414f8a9b10b6056456f80a1059e2cb468f86d1141e1c847fc429f9f1224f417e8425053e06a416d898d10a6283c10b8ff90e421bec15942678b6a099a37cc16f0cf21be23a6c0cd1af50ed617683b4825709ec0958d068df306446ac46f19eb20b3a36bc2751fe215943de851f15cd0a7e2488275192e0a7c08d85f10e9905be0c88a6f02de278223ec86d0d250ace1188d71045d05be0b7818b12790abe75a823082df05bc1918339093e0bfc15782b31eae1c84368847d094211e420680d9107e05d41f685b70b720284401879b0d262fc4402447d86460acc7ab871f16fe06040bf87210da20abc0b7824f05fe03ac41e820f152612440b98175087f042c09180c885670abc0b7849f0566128451c840d01b23d641f6837f05aa0b3c553898c85670abc0b7832314720b2452882b3017a3b8a159ca3905661be2157c16f0646127c61982af1eae1c7c5bf818102fe02f409c8a9b1bf629441988275197e1b5c56b825503ba183c63742b386463b1416a86cf131a2dfc77b86d6855f0c8c77180bd02de1fd41918f570e3e2dfc0bf813914721b5c16a898c850f3d64143416f82de0c8c24f82ff081a12b47ac8287017a033c06a8023059e0f541e8857b069e0d8c02182af008a28e418b8f570e3e283c10b82b3192e2942157c2af08f211f45078a93042e3b1409286d50da61bf43a48231051a10fa157c32303021b743688ec50df10a1e256840d107e0fb4015837f10b105be54d86f114a20bfc191849f02de0c5c56c827511aa183c61f886d053e046c2bd81a91eae1c8436886fb02e608c42488217140505be17f8a9b094e0c8c51c88d511d63d5c507840d0c1a0c8c24f871f0e422dfc0bf813902de02841ea879b055e16341628c9315de197a0b7c6d1050e05ba157c49f07aa1e6c15748eb86462a4c5d48ec491ab0ce434948d1823e249a466cb8102fd216616783d48f6f167c67b469b842e3fe46d4823088bf117c34d87b690af022c2ae8d8e90a709d419881d103fe37cc7d586290272377454d484381162e4a411c0d500450f1609483c49043302c4ab46a18d4215aa039c07d0045013e1cd804f0d3201ca404c129025e008a3fac95914711f9e24988868d8706c436147c7843a3482378c6f11cd91e562128c22833f03a4093419d833a067c38941bb8376008a3bdc6f500091d4e42b83f08e630c345ce407980f22aca393c10b0ec91c662a781b91e111b1e11080228d6b09d45c386d1122514a611085288c0726ec7fc89f68bdf0bd417782a08bb702ac06445bb994612f20dbc1b7042515860e88d3f058204e453487528a530cc4613450b81b2142a28ac0d91345142e20b8d2e8a1312ec1fa850181b216d469744f585de350a25bcbcb1b9512be6e085dc88ef1374727444987f62fea21ec02f18d908d62518234805731440154293852e0a4a1f9c33108910f1618a8d1687870e94393435386562bfa1a6c3231aa10ade001852685130e9438c41ff866207fa13fc4f506a509162848b72846b122421e4207861208d2100c1fb0a2907be0fd8cb2839b0c642cd8676838b16c41be8f3083670c8419188f483070c8419188f882bf0c8444741578f463202074c6c7000900c62568db919d500ae61c880480430c14621401d80ea05d2001c003004212cc00e831104361674122881701721a1c2da840b006200ac2ee80e5196100760018021037a086c18884b3095a0074345858f0062127c4fd80e51eb20d3200ec01d000600840de867d039900866dc802081832e1c0af40218042000c343801d0d0206341ae8077918e232445d8067861a1f92031c65116d500866dc8003067a1234031831100420db469c815900ce12dc15b8c9b00ed019e00e80630006008469c887502b20cf469c836d0622019c10082b68043000c19e84b3003a1234031831100421a2c43a80c106e6055c55f808102d2022425b8473090610bc218807701d21dea0abc373095a018c3988077096e11b40ac8e1880ef0dcc001818d003a0d6c79980bd07ea01da060c01d00c6008443a856b0a1d0086001818d00c6007418880211af2358443a80c1157e02040b48647143a16ea060cd6103de35e203bc86900ee0ca44474021803a000c0c6867d095a1234031831110ea1b340c183f510d20084060820102d61ad41f940c18182055c05e813918090086010850e830712b40c18abf10a6008479d8566830708041034161960607d457d415f99f6361a033cd391fc61f1c6c98067056d055e55f8e17143a275a060c4ad157e008470b85010ace0df41f9407794c221a2031c003096605840318077065603040478311031a36e43ca407780c60584001815f011e0cf41888d6100ee1dec1048211036a06c42a6815682bf158403b8d6080c705840018311096606cc060818d00c601644ef4063831a030418883c300c6277a060c3110656057c22a806303b23ce406088231515057e31d818302be0b1459482f504f6018c0ec82150c0506ce0b081b300b2000c188833d02d206347cc8c1d0c8e2e9c14441b382c2000c18884b3067a06cc13f81c50786018c6e78bb50a462a0c6fc84af030617bc23b43c38412297434581b114122eba0d9c003067a) (q (ReplayFast.packedGroup 6 0x2226252888900ce267a444c4a506161f944448d6907f225ca11ac15311f208d44fe8d41046108d60a988f9046a08c418084a506460e745bf84bf03021f9424584b90ebe1b4437b8694846b054c118823511f2129424584b90ebe1b445c3830d02ea33944fc894f1b551c76368871c8e4f1a54368875f1b651a56028872702e508d6118866109661a52118c15312fe23e450a86810322284c4ef84a5091a12e43ae875f0ec62dfc36887470d5608c415b8dfb13ae28444fb888f084a0ff413a823512be14dc67e85cb0af616a44cc82e302ea05cc050811b17fa127c4d74999861e05fc0c08139017a1bb455c852d06da31bc73286768463129411842a5894a0a946b689a11bf626624efc191094a000c118419f8052067a4ebc9f715b228124bfc15312fe23e2468c309009a02940b9802911a126be2f88d97087526b60a98c06934b1294763499582b218fe31f82c50a5e11ca4bfc4a513fe0c8c7634973940a36ec500496f8ebe0c3c72c48ed87ee23b24adc88f134e28446358a1484632654447415382a608c40c689fe92af35bc4d247ff831a28923dcc4a31ada26b239ec5ed0501054e0c6815304622892359cd6d135d082e1058bc712e518b624583fd0b5a12ec2bd875f1c7e397a0e1c3fd0385081e6ea8dab01421cf20b3cb1b02cd054e0c58231040e06340a943338c5a22920a9c4b30d2622bc0a982b7091a3f2c3af831501821acc53b415394ea271c6b786d10ebe12347e580bb0f72054c19947b9897a0fd41fc8a2114b50cce52382d312ed054e0a983331da234c47d54207831a08c43dc88af14e20ff42468207138e000c6ba84bb0ebe35347748a76840f38441038a770af60c5c3078e788f7308c43ff867914ee0adc18a8de50ebe1b446788dd505ea09e413b80a1081616747408b9f0f711ffe45789c70612085c6b780a90daa1bf411781a9115e35bc368875f1bca02ec33c8a771d0a17c415189570ffe306a420c40b083a25ba3bbcb870da20c346ea8dd30cd2028408d857b189d1d2e3168a568d6b0ff46d18d6e8d6712c43d9897e8463062c11844e3816e16747e084e28ae30c5c3a5447d9a9a1d7a096cb75025a0454638441d8b622c6c3d184e706c23d02068c41d0cd5032e20e80d101960b3c3bb42af893e169423e425b8df60aba11cc2fd1e8d087610e809e846315c44f88571111e15c4118825b047212c442083fd12fe284212dc5710d66096c15b83151bca1d7c16d82d1142a257c4fb81b10d69096e24689a7142a2de4742831d04b60b6c2f885f902a2257c7668ac914091ace1188a130ae315c444c895b0ae212345bd89b08ae3275c359823104731ecc259800309620c5c24f85a5175e1fb47b586091ab6121c793843505ee04a411c857093af08c435984b112fe272619c8bee932f2dec4f2497f893e0c5c56f8813003e144c20c495d862e0ce4259874b8c32204c34946b384621acc4648301091a0ce4190833b0f561c8439285f1170e1d0c7e580bb0e962a32359c95b0d65249e2518ec68d670c8417f833b0e4a1d0c11886b30916249c7e58658924f0c8435987ab0be2122c17f833b0e421b443a5888517b238544ea4885952e37b44f4474b82663bf2359c32105fe0cec39082bd8da22562118c2bd04621acc77488988d6708c415e86b31dd227c2359c2b709460c844d18ee90cf228ea118c2bd0d66223c44c860f062e0c8417f8f230676046c39082a30df606a444182171ea208c2359c74b057a1acc1fe8841891a269c5bc81c31392096a359c3210d6612345bc89b08d67183c18b83210672268c79184a3023602ec15182a110b6054c17886b28e971d2c15e867911851d2e15e874b0cf228423a5c2bd0e96123417f8b7b104a26b439086d110822cb2103c217040d1d2e190833905fe3c8c412811b0e4a1d0c3a58de501751d2e5de827705e2183c15181530d6705b401b874a857b249c15e86b3056e128c4ae8897110a25b6245830112d925764bf89f08d67249c15e86b310ee225c4428d1d17223fe2359c927057a1acc4f78e11132d1ace19086b30916221c4d846b38672310c41287210da235bc4d742bd857a0adc359895c92ff128c4bf49a3891a268a4aec4a304b612344ae88c913470bfc1ee497f87fa1f0e17f848d0f850af615e8a15134e384444742bd85fe0c8419d87210e4a1b443a189590916221c15e888292b327ac6b788c8924f249c4f8897f0d660adc12d8a150602122c4ac497f911e28544bf8659094626566b689a692ff122c5d9825b16f2269a4b6c3211821249e493895b92b60ada4aec4a31b15256e251895586423b1a493c9271132249c4aa88c292b3128c608495591920c84648857b091a3e8c19d87250e861c84368833908162cb43fc80a11e9a0f4c6678de506be02ea493c9270672310c41287210da235bc4d84927924e0bfc41287210da22abc70a89e4924f0bfc41287250e86249c6f28658924f0bfc41287210da20c843fe848d16f62cb44f580a119221fe4205835f0af63f0211ac1b1062a0a7467a811b0be208d2489c421077523ae21083b891ab238c21a470182961c02436c3230fcd2166786833a90a733ec6d6431b86360bda0fbc1f7159d07860f082be907f127430381cc82df1be40b7480383b232223fac34119851be605b85a5093e35da0b7c16f13c10ace20f8adf0f46) (ReplayFast.packedGroup 6 0x12d425286c71ada27aa3bbcdb90cb11b5e0ef80d68d8f129424586c6896b046423d8133001e07cc25a830f1ec209d436b88d7128a0b4c48446d788f604cc2c18f211cdd160e00788e8896b12342c184a5096a1294363c4b90ebe190e5c38617971e17c43bb458391be35746b642bd857a1d7a2bfc275087a3d8225acd6d138911ee23d84a51ada019e252806688f7003c4a4811903e6003c23d830f096a15a613a8f68896b1fe447288cb09030b4c46e447b921e237c72b891684ab160c2bf8ce511c907ce19c814883bf17c473741d5864e050436f847b046d0466259800f03e615a43c5843d02ca213c25a86c703aa2afc2b581190aca134430b84fb0c862a7c2bb41d5979e07540ef84730d6a3cb4757848104f20952363c4b3001e07cc0cb832d0f1610f40b2812f0252213c25a86450a4e1fec3638fe3020e0ddc2b541f3896a213c7f18f1b0f7a07ca2cbc32d04ea344436b8f4b0c12165c55f484f8ad212cc007872f8d02065a2b4c4b3003e1a2a25ac01f001e0d7a0f3ccab109e0a8a0eacbcf03aa079a21ec275052a14a4404435f85ca263c43a880f12a50cd645084b5113905467f88568829312cc007819681cf22ac1af88ac801f003c0c684b31d4e1a4204bc27f0e5e10f2007c317001e09d40a882951c4230ec11081dd10122212007c9af0c1e025c7668deb1de219945de8ee7001e1d1204bc9af0c1e0c5c19a80e71bd605240a78096935f3a9c4d749d3891237942128c7c8bb3176433b49af831a2fba285c5b50a1526b64e38b1f14c5139609c84e48a8b151443448b187fa0fdc45849a58ab226ca4d0c34d1ead18be11080cd0162027a23bcbcf1b7907562968472810b08440e980850422008c5db8b5503aa18bc419843308ed1ede06c8d78899f133426787b6933f101c1dc497d9de61d7a468cd8300451cce1c78b60836f1ccc59f4085810a06da467c2f505de3fc4726409795b61b1c17a80968d8f1b1c56d48b5962611645af4559861212340b9454d8a9a15640d148a78da212343824885866a18bc26e82a090f7077463747059baa013444046b58e0a11ba358c885118d1a8e26884cd0c910d1624d80d5019e0b3c1a280228b0724a468e88e08aff347418586b08183030403b81910a4d019e4f5806713d109c62af83b880ef03040c8827112b61ad40608db90d0e1a04246807680cf019c4ea4077894a100c03b42718182064413844cb8d2a05fa138c95b0d6a09c424684cb118614ce2528a7904a1132e21388c90f5e0d1a138c0c10d6a256c33e820f091a000c25282710afe109c45d427184e2100c4614271884e000c19484a51b2a12e411b80bd018a031c3af87630e86231c3d788831af21b443558309116601340b988d107ee14d4055811f04e214cc2e686a3099515fe45a8cbb13a5132e2bf858309951ad606081530d6a064443d4073810601ca43dc6870cfa000c4a4894310d2384447446b583221ad23ddc2cf1a411ad635a87bb000636e418688e90ff2214e38c88648ff33a146b6881b0bf2251a3ddc68112911ad6001894310d21ad447447279282219c35a88e68e33218c1ae87e48d6324fc3f289288bc30c34393435f90f631fc453425b8da22e1c42940c184b6256c4cc8a6712b6096c4cc80c10d62256c12d848d08160d7c6dc85e110b6102c2568bf10652365420180bd13ea0fb430887a3003e174c1bf865f115e18ec38c8c37059e31843b689768d63096c4ad899904b603046dc85f3094a1ac46128a628d631d7c5c38a7714ea339453145f3881612b418b8599093e2b7c7f68813003e3d6401f86090f760164159c0990045096e060895b02a6096c15989110cf224d45fc87250e86113c3ab42b382a6256c060825b0ffa03040a9895b04b6246c205835f0bc219e415988ce8bc3138c15b42b38be61c843688b8712922dc45968dab1d9e046c050857b0be225f41e9425b84b624441908287889e3b1a12dcdb904b617cc143832112aa206c4a38bd912910a1e12d89191b720c3448b890f1aba1f9212dc91b091a216c18b88130c12185c15980030bc103061438a9d050e02ec5f7895b02a624dc1948a6704b61ac418a82ff18ee3c8c19d83f702361c7c3908b7f097e04e40b6808d018229f2358c48d094a0bfc19d8c131e461c7c39083f507ee046c5bf86d1097e05d409c80a102da022c0468c610ff229f212dc329062e183c7748e790af60bfc791833b0236276c390821704b518ae685865e8be7122c244892c8bc321a45bd88e8850f2fbc25989ad0d22216c206860f093e0a1c06a80cf10120b3c01182a3008a0f42213c3fd0d6109c62f984270c5609c42f04347891a0ca425282371b2a12e402880c50ebe2e1c1a34727894a08dc3938d94868f2e641a3499986522692143c4ad093e0a1a4bfc53507ee17324b9c4ad081a34ca4b7c49b0e61256e4f882318462054c4bf868712e6256c47c8a110322129424582b7111e0ff425d875d12de2dfc6fd89f692b71a1c4b988f903221984252895a92e719f450a494f894635b2152c48d064612943ae82a50ebd10fe2ad88ea854b2dfc3688f23097e060421f8b2c846b0fdc5ea4231942608d40c88231046a0a9415b848b1f961d7c18780c091130d3c22442a582a608c411a88f9061e22241868133094a122c25c875d0ebe2dfc5c38cf10cce09d42f88efd0549))) (q (q (ReplayFast.packedGroup 6 0x26b453a40f994e2347453b40c984ea37ca033c067001e0324474406780ce03e433c80f90192019c252848d09721d7c368875d16fe1a0418b8219138e12fc5b881f30272046c1af89ba8433129424684b90ebe1b443ae8b7f0d02115c4e38fa7097e2dc459681f300a2042c0148095043103e62528067001e123425c87690d5e03e4155822305fe0cd2111c06701f2032433e89c681f312942468af301f108660a286c90fc21a620f9c2d113d103e6252848d09721d743a780c903e608644ea89c713b6064407c801a843327a44e381910a4e07544dd41f380ce032410c831704ea0cc421e81f31ec2254c2cb89c6843327a44f289bb094a123425c87610d521d8c355875d16fe0c5c1938181046e271c05e819111060ff46bc89cd0a6a0ac42f88def1cf1032610c800f019212340338287001e0c2418b8599099e204c3048585044613742f9844f097211ec3af8275052a10f42948c9703ba1b4433a804d17ea02841e9841f0a8911ee25c87690d5e0cd2143c68112350866033847b0432003c155834d050e2fc43078317099e39e42c681a31b12197c28e854b0a46233c78f82f104c911ee4e482198192003c4a1800f091a246c0c8854510d21b441fe8bde81930864064435f84ea0cc46888cbf10f60afa064c0670192123434084a51ada12e4457875f0da201340508599083e127c1ea42ab862e10f461f40c9843203242528d6d1176064453140c980ce032424684a51ada12e43af86d11ee6046c5de8c3f04f20aac0c884a509721d745bf860f062e291c2678e79064e37ec2c6823714ce068c6c481390c550aae33e88ae819312946b680c9118e064453a40c989660324152c1910d250326252848d09721d743a78d6d0036032445e87d101f22292064c4a51ada093c06488a5023f0cc40f940c9891a129425c875f0da23dcc08f804d015635b41938d95046e1ebc064421986121fca033c2190b06212c10c82a500ce086444142a58322271a12ac323061a129425c8fa7046e1d7c36886f7054a1a5210cc219091a003c12a82ab06be11ec26484e50a6e36ca272c309001e1d7c3b486d1170e1abc0268f73171e19a4050811b0be215ec19a84e50545132649784c90ebe309429bc4a11a4913265c38dd9128d11ee1af81910432003c48d435f85560954184821900ce003c25981970d0e214a12ac21900ce003c15588690322095448d835f0e421d7c6f28937029226821afcb871a3a250a12ac00f00ce0864155886904aa113c4a189470f6e24941fb8be11035095624684b917920952155c219001e252210cc219091a129425c875f170e1b44184804d1ee6028408d835f01ae19a42f8857b15c211ec0c884c905460aac52384e5883e215c76544b5894a12e43af875d046e365437b871300a21dea155c309094a12e43af86d1170e19a4026822b0eba0c9c11b82ab0e2511ee184835f0432019c00784b31fbe129446387e51175086610c835f891a019c464819106122b8453b4219891a019c18584a509721d7c3688b870cd22b847b9811b009a08ac06b85f11a3a1d7410c819114e10866454830f17fa33c441d889e8247156c046837311d5019e23d8123094a123425c875f01d6061c03386590432271c187826d9cb227aa10cc4a5096a12e2033c12308f612340758067001e093c0a4835f061e27ac25284b90ebe2e1c3688dab061a375467880a7014609b44dd84a509721d7c3ae8327046e365437b87130276019410c447b8406048a1afc0eb180d048e0758122866b0d3419d41498c761a0a091c067001e052434387270b0638444a14067824612946b6806683e707447d5406780ce048a0f3c4a509721d7c18687e50dee1782091c00f0246046624688e111ca04643cb86ad0a89048e3fc89488233339447340f984ea07fc2728df2803704640f3801b02663dac30c8fdb0545006e00d811903ce0c5c2bf800f049e123443484a509721d7c36880f9116e1ea443f88a10ab20134193811f02460cd207cc3170afe22941698874803711ec2528d6d08f612943ab875f0da21ac423d84a50ad2079c18b86810eae1d8c35581f3023215fc007801b05a60d7a00dc06f129626dc1fe853719fa03e400d85cb0af602f405085a91ac6133c23a8bc48ad311ec25281871abd11ee0f9885b0232079c007848d180e1a042c185bb07f20ff423d892083e707cc2528d6d03e604640f383170afe149c6f284b58eba2dfc240cdfb137507ce0f3811900de003c0f984810d02253c49880a907fa006a240c94f017507ce00788cb11ca0b6c46f81f3090111ee256808906e6187c6d841f3861e15a408c41e788f607cc08c800f050612340f38437026612d425284b90ebe1b4430b830f1ec209d436387ad1102228c3828559064e029405582371b2a04ec1a08f248d8f0a0c099830f1ec209d424684a509721d7c5c384370dae123443c879f064e178230bc48d094a12e43af8b870c2e22b225ac48d10ce190c3af8de50eed079e23d848d03e60464007824f096a0c3c36384a509721d7c3b486d10e0a079c3d6888111721564055811f02363d8413a88a3064e0cd611b80c91b29079e252848d0da21c140508b87061a33c46e98dab04da09d408d857b03ce1c64115871b07a60c9c1fa83348e3321f4672887e8d8f003c23d886710ca0c3438c44b581ce129442f447b88f6) (ReplayFast.packedGroup 6 0x8c41948237027a1d746ca80c7018a006c00b8067086e035c7fc80e780ea09dc7b9804d1032067a06bc329050601d413b817302ea1f7c0cf40858db63a1a00dc48d03220a0c00780c104620ca411b8139061e019c00b843708ae006c4b886ed157214b4637401b865208dc0a0840311461e842f04017891a0a0c033801715b2003c1188329086e030425184571b2a12e411b80c50eba1d7c3b4814116fe1b44357801b1ff2269402680ab0555006e033801b15b2021200bc1910506019c3408ad9001e08c400b80c081a709a44dd40cd9ff236a411c40678506003c0608153019a37943b486af00ce08c40698ff901ae246a069c283001e03042518153046206444aa88de819b0334141800f0462034c033848d018237943af8769170e1abc7fc819103e5035e0c8806681a70a0c06980cd091a003c0608de50ebe1b447b9811b157617c403382310322013405087690d5e3fe453180d7069e274a06bc49f1689034e0668283001e08c41948067091a03046f282370ed205043578ff90322291a066c28300ce003c0608231094606441948ec7138d0216141800f018208c419484a308ae064476381b880cf0a0c00780c10946054c0338085019a0c246b6886510c61f9443340cd8506003c0a98118810b019c2468283001e030425182310652021413a80cd01a6379411b875f0ed204e436886af1ee63fe408d80e7061e0de2069c6311d0d03362468de508061d7c43e887f1a7a2202042c329091a14cc6f282370ebe05045c388a3113a33944504067891a0a0c00780c102a6021400dc283001e08c400d8533133222ba00dc681091a0a0c00780c102a60214141800f02a612cc0cb806700360a0c00782310652123406084571f9608dc3af81390da22ae43768f730a5a046c6378aba80cf0a0c0078231091a100c441401b891a0a0c00780c102a608c40428017891a128c194801704d2123443740178652100c11b814110f1003e033811f0c16184c00787fd002e075406680d30259005e00784b31b4e003c259811f1fbe12cc0078067023e005c305801b01ae086200bc60b02662b641078017177a07540698fe8823f019c09a801b001e12340e981df019a047c09d89451266190c587413b80ce04d40ef811f019a074c246813b0036003c11186430ebe079a111c2db11ad077e09d801b001e0d7c0ef890712660c7c49341e79f9624da0efc2d11215074e09d895d00cd04ee00d800f026a064448d413586be0a1c32c848d0036003c042cfcb0ebe1b442a2401b80ce006c042860b01a607540668613001e1ff4096c12d02c5034e09986130bde034c0e98d0304c60bc47c54085810a04d400d806706463d5c0f3871f1a2a2dd2042c13b026a019c00d808515b203340ef4085827604d4033808503be006c0c88067096615c2042c13b026a123400d822301d6019c1278283010a095415889d8827704d400d806710b6047c09d81e7891a0c8c2528f570e3e1c843928b7f0da21d0c0c08b2d097602f405083f50212020c03e862f0045047e08f82848277088c00d828300ce04d42528429041e04ec25f813903aa123421b832d0a1107560458d8c8277123436e896f027504d6033801b026a123411184a503aa12e400d827506621d7c27a8cf083ab064456c8a76826b04d400d8223032212940338133091a079c14f81d5097206e4184848d0ebe1b445c381750cce19a411685f108a632ac58e429f893a0c5c30c85d90a01079e24681350036088c25280670852079c193850883cf083c0c88a76826b019c00d8191019a079c11184a5091a04d404281d509720c243af86d1170e05d433480a10af6107c5ff41d594ca29cc0ea8a44810b033404583171ed637d42e885d70b261914178874d010904d624680670036064404580cd094a04cc214820f02da04e414f813502fe25bc36e432792de1d7a14fc48d148a0c9c11b41e78506270c4d981b9064e123410781e71389077e24682ff064612941418133086e0cb473785f1073a199c0ef829f0f190e767e589d8865b123417f875d0ebe2dfc36884bf065a279c16d8950865b0c8c252827707390aae0c0817f00a2042c09386c50d2e20040a08810853f09dc65641df82661b643cc81df1d9d0a1642d813304ea0a540ac86830b5e39bc0b6863d0c36040c041810110660a7a13bcb7f0302067434a4223803612cc15240cd84ea074449d82951f22008c066822119c506e64e189b303aa26fa09dc9e705a226e209ac327148d006e259800f00ce006c305819701af38040dc81330c2617bc09a830f065a3e2c13c82770445006e00784b31b4e1234155835f0cb23f2c09d801b055612943ae875f16fe1b445c3847b0cb237ec142889b055612041558067061e256406b85f112e235bc452447b8ebe1b4409d82ab08f61206245895888f7019c214875f170e1b44155813312b2211c06b413b894a123409d84b886bf36e4033413b80360aac252875d16fe04ec32c8481050b09d419881d112760a5415f8f91004604e4110828502f904ee155801b0506019c08f89eb086e26ec3af86d10eba2dfc252832702fe06043f0805102761d92158c9e703aa26e2155c00f0966005c143c0670c3204cc00d81351bea370c2f782f104f209dc0dc822284d3295440788a484471f4c30f82688433237c48c885f122a357463541f394ee)) (q (ReplayFast.packedGroup 6 0x33847f1401b801e19642518de50ebe2e1c6b6801a83cf19f401041df85ca21ac407896483ab064401041d3894a25f425c41b9811a156c48941b389461294488419f8ec61cec3ae874f08b61a7c1cd4185903a379204ac41d10aa3712010c00d180e123404a8021017a03640c2819e834b298c0638a74833f003404a891a831323ec4878efb123106166ca815f865227fa09ac95b1d8a27e2096c40d019e03541a284e906aa10b45eb4095801a12cc0cb82ff004202f47d480948257052c09540958042036404a40f986760b5c0d94095801a003c482809502bd008600684b30042065a068c0c7186101463538d36804300340288d5d004204d46dc89c7091a12e43af86d1009a028456f8a77023e299a028c84b001a014409a80959b72113c4aa88f880a3008409a862f083e3d7c13385b50fba12141f780950eb5008601080d100a203ac09680f914e104b6252848d09721d7c368800f0fb626a44cd86eb0f920ca40148d95046e049e06287f481f3034409a84a5091a12e43af86d10ab2046c02680a118321d8c3558b870936008402880f9081a35dc2bd812701d3323c0158778804304d402880d114e2123425284b90ebe2e1c368800f093603a4010801d014235dc2bd866914ed03a624684a50972271c206849b0ec61aac3af86d1091a1564026811b0142383c6bb879b0af603a4093c12714ea25fc52d41278c1a31c2074c4850fe10346006891b00a304d4068848d00a10256728837709d1014621b84a509721da4357875f0da20c8c11b8fa71cda2a84028800f0fae2dc459680290216049c04a80e881a304d409683f5030a126c0068925011a0d540688cb51dc20ecc4a4858d185a0cbc64789b4830b003409683f7128504b624684bd0ebe1b4424d800d001e10340968b71165a02841e884f305162c92098c131154d04d609a848d001e00340c284a509721d7c3688c44830b243c65e86d11aba1d7c612413590960034096813502bf060c7918125125d053e1908184826b0034246892f1d8a031c368875f05920b546f284b9126e0b944858a17128d04c6691855d095d04b60078904823331d409b40ab9cbe2f5a033c49b08a2114c216836303110036006818b00ce36e42f3400d801a019c0558131026a0fd41fc8119031a0c140a7812d0b322ba44e6414f8cd626f4753825b19822672096c12d139504d60c681348277128c4f5896b13d104d6098800f026a26c44e382d713d104d624684a3015612ec3af8b870da21d740988067093600342de800f0cf2008400e80a313d636ac333873109e2108c38b856f0b0e0ef43b94131929e02aa096c4b1163610741f58bcd15d1047e12d8b0e82333a9c0a940ab831a062c00688af09462554753888e801b128c08c818d001a047c246818b01a639cc0a980ab1422265c53840ab891a0ff440784bb0156271a08fc4a3031622944578e7302be3b1a006c18d08ae019c259800d0d210466251818b031a047c08c82c91abd047e0c584a3001e22643dc880f1361046616488ae801b12c458d860d17da03d4405811f191a0bac17987cd0ea2003408c858d078e114c0d1809f02d613a41c0835b105201b208fc4b10c1a03d4405814f02ca1994709845302320bbc04f83c1034a0fc208cc751077e003207ac13106c6114a073c08d1239031e76286d10ebe349c61140ab85f61d7c3b486d10d5e209416b895680cf019c055818d14c502ae2468067018e02ac4ea8b7b1409031e03380ab091a27545bc831f1ce6292a055c067031622ea033c18b00ce122400780750daa1b4436086fd0ebe37943ff83050156031c2f3818d0a7e27fc45789c7017a085c05481c301ee03d41178a7107f201bc0d58a5b15ea25da063c00f00ea1ffc18286cf031a27fc4e38a47042e09bc192871281573a8c00780750da21d7c6f285e680cf062c033833902a63b14368875f1bca02ec39082c91df6049417f86030a7e02f40558825134e28540e182d7142219e450940ab82be3c8a033c18b0672019c0078de50ebe1b4403acec5113237b44d840679d4602ea00dc89711262e6443b4017901e21a2007c48d00ce006c00b8283001e03040a98231094612e43b486af0231019e0c88283001e030425184b90ebe1b4400b81530a89006e00d8017891a019c00b8283001e08c4060811f025a0aa425184b90ed21abc7fc875f170e1b443ae8329046e04f46ca80c7018a085c03a801d01ce02ac53b8b8f0bea12d2096c283001e03041188067023e0ca42518237097205043b486af1ff2291a08fc017001e047c187828304620304251840309721d7c0c88e591191047e141800f04620ca40608403046e05040c888a480cf019c08f8283001e08c419480c10946376c4e3411f802e0a0c00780c11bca0c3c136875e80cf0a0c00780c100ce08c206bc883084e2792033c32910de26ea00bc48d0506003c0608231002e019c06b8329094608dc25c81410ebe1da436886af1ff23dcc08d8c3f148d035e141800f0182128c25c875f0da208c419482370282019c00b89bb187e046c5b889c680cf19f400b401b8506019a00bc48d01ae0a0c00b800f0182128c0a9823109721da4357801b02333fe448d40d78506005c033c00f02a623a200dc283001e054c00b80c1094612e43af86d10322151200bc48d0506003c06084a309721da4357875f0da2) (ReplayFast.packedGroup 6 0x12c21f4111801602dc37c818b091a383c7cf8db901ae15ec08884a3126a2e5c68d4111891a04447ba87970f321d0c35784bb17f223b4479411191ee248c4a083f70f8503e6251804f02223bec40d401f8016007c08b808d082603640b8401f832203e400f8a7481f3002c08b841301f2023424680b7021202f47d340f98322007c0c588f5122e0c8407c8927009d03e600f8117031623d448b832105fe123409d80f91e461c8409286d112562cb40508c18803f064400f8bee8223062c482401f832212cc3478117011a04c400f8a2510960442098c1170842002c16b81a50b36127441f81cd0c2a135c3d18e4282230644098814d031604420a6c18b05ae246a09dc18b120104c637c800a823b128c4b5411783222fbc06b800a8223241408884a3009d044648d894903061382076c3310a02348c0d8813081af16747cf80c081a7008441140d18816107203cc2f500f1031e258880a8183107c27140af8646057a03bc45700ed01d606a897280a3129461940178452005a027c2830181013608b873c807b02cc10e4027850608c2010c0af0f8d00362478bd88017002c00b8db913b6002c006848d002e003c7e5875f0da226c44e683430dd50036006800b002e36e44ed400d8042002c00b8de50ebe00f41fb8017009a00342468026801b37943af800b0042005c01e800b00420c4c24d86811bca1d8c355873b0ebe1b443ae8b7f094601340ea848d001a005c00783f711d237ec0278535110626c406b811101a61f24375811d0256048405080a30b9a15ec5e286770cc60d3c1b1832f08920e6c1cf861f03ba066c076404f802e27a2026c1d50042002c00b867d1b7219646f2875f009a013c12d89e4809f1a1c4f1404d801e005c005800d091a008433e81d51b7219646f2875f009a2e1c368849b0b7a0fdc4f5830d0cce1cc42f88423085610b410380f5069e0d84088861f033e1f4c1b4835a809b236c14788e6807b2794340825b13d5009e007813b1361005e0058017091a009c2528e0f014235ac0264027802e12940ea80271ada22ca013c01703aa003c013803d094a3314246889900a2031a01ec027002e07540108687094a072c66288c2804f005c2528cc503aa23240138017094a3314184848d03aa002c007803d00ea23043d68897118a22c429a84bb03a6126c3af876302420474453873b0d56028405280d103d6013a068c017094a33140ea803d00ea2314007889705b221ca03ac01703aa129466288c3002e123425281d5018e12e43af86d1009a029405087630d561cec007800b00ea034418481d3023a04840f5849d198a0fdc29a87af009f013c1a78def07ad013e027839e81a31294662889880eb005c2528cc503aa003c44c801703aa12946628075018f129466288c680eb0b6443a403d802e129466280210cfa005c24684a503aa230445882bd0975005e007800d03aa241403a8017091a00f44a4401780421a0400b403d978200f43cb4075801a251c0108687002d00f6006848d0d5a1d0c01e84b8802f00344a1800d03aa01d400b80d106b901d600681d5124a250c1fb84bd0ebe1b4400b803d88f21512005c00b13aa002c01e80c71df627aa01ec02700420644005803d094a220c244800f13ca01d41fe8d648223035c4d340c7801e26c201ec00d11d2002e063800b0042003c01e814d0d0235bc36c8799145e2a5c5d68a98818f002c0ea8021001a003c0d786cd018e1a1c08840c78d0e031a0d7c0210d020536005803d001a031c088c4a5101e2a52063c9291036203a01ec00b03aa22ea005c00b007a04440a680c719b21e5c3568d6e818f00f40058111029a031c558414d801a003c0a6830b035e12943f28a3e835f1fac742414d801e240c25286b28017002c34380208223003c0ea86cd007b0084340800b801612940ea8d6d0079002e0ea803d001a250c005800d101e0346250844f03860dcc05e8db0807b003c006886911320c0c0ef400b801a003c01e800b01a2080c2d340d1801612240a6400b807a002c0ea800d001e0c2406884a503be22543f2889681a3034442e403d8016075401081110d02003c00681af091200f418185bb018e077c1fe893e835f12244308891061206ba0efc489035f04940e94111891204440a6c3f90b7504460ea800d001e12241ae84b90ebe1b447628898807b289c44888fd094a203a005c0210d0e002a013c6810041002e0ea800d00160c0c0f38489024a3bec0e98726803737947bc875e8017079c00681d50036077c0f580210672192c00782e10e161ba4259833f067a009c005816b15fa2c740f78b4705ce06bc5a6400b8966084c104855705ce196c005803d06ce00fc7d7403d8872059454f84731d8611c408c803b1cbd002e32d857b11c6145c2ba82f7001600f40b68111026d00f60a681590501002e005828102b205740e8816d153e3b0c004803b149a3c2c1fa889706ba16b2013c00f03be13cc013816b010e352c21c40278042003c0ea81e7001a006c0ef833d067e12cc01385570a960b9c32d8c0b038e1154005803d03da0024785889883db07b44bd82f504ca098c1f483e71e3907b61408836804f077c0f580210c960ce4170800f09e61c2c3968b3b15862d1c013839706a1077e007800d03aa077c0f9879d163a27cc0f681fb15ba2cac5a3822d0a4636945a441f3837e)))) (q (q (q (ReplayFast.packedGroup 6 0x12cc1578a56807b23241ee8aae8037000c0078015037a12cc1578a76802f0c54710400b8006007c0078015037a301a001c01f0036000c0058681002e02fc520401b800600540058017113228940c38bdd1209000e05584a30036005400583110006122c00b8899147627b41fe810e803702ac2518017002a226401e8a3a800702ac251804f002a002c10d8003091a006c00b8899147629041fe867d09761d745bf818d120a37ec50c8baf13f6181c057404f8016006c00b80771481006e00b8015113228ec00d8a411c2226c415b84a3017e00f651281871346241418f8e731431006e2468017145e005400580ab00063794212875f0da21d1c5d785a50be210ec1a7801b144a19f40518a3f14321b7c0c6890480372cb40508bc4802f007c00d80ad002e02ac6f2875d16fe002c01e80bf14ae37ec027403d891a02ac6f2875f0da21f2408d8b870016005425980c7171e17c463880f5090a10b40cb803d00cd031e53b82c914ad02fe00a82b7062220c46f24017802e0054198800b0156086c188848d1bca1d7c36886eb014237a405f813b03ba3612057c3310ac22f94371401b815a02ac00d8de5106a2a62056c135091a128c25c875f0da2005400583190436169437580a10491028e189800b043619f45d785a51ae62acc6438c6f07e6188a027c18d1291005e00a84b31ced005600b80a3002a12c4027800a802f02ac00b801502a6006c50240ab803e04d2051c0171422005c00a848d0962054c005801f056e000c44784a307fa12ec3af86d10dd602843f6814d142901de2598f76809f102c2ce80d118b2031c79e4017802a054c00b801f00160adc41a8de4802f00540a9800b003e005c17d8321056e128c3f14017802a005c0c6800b002a12cc53b8baf0f66093200bc01502a6005c00f800b056e29dc4138110802f063400ac01f009e002c15b8017002a21a4051892f00ee02ac343891a8157060c3d58c151e4617c41fc811b1c26249203bc01700160adc24589470fb201dc7e540a380160adc00b8de5030a01de3af8d4d1209013e00582b70946005c00a8949091a1a0448d81831bb5005e027801500160adc051801712b6285403b87d90d0e284a00bc0a3009e005c00a8d6716fe1d745e886dd0016096c544859d1969028e0278017002a002c15b811f1191013e00a804f0d02223c03bc18713fd013e0058017002a0adc3408679148602b4457889905ae231a013c1551aa9005e00b80f90a66005c25286cd1192003c18a804f14f237946fd875f1cb2229200bc01509661cba00ac017128604d42518077004e0ff400b8015120a003c0998715129212342d684bb0af61d7c3b186d1170e1cec6ea8b8f014217c44c48d3b1ec623644448924802b005c3df84a300ee009c1fe848d09761d7c3688b870f921bac08d80a3002a252408e8b8f1b56251c2f885ff0bee15f42298e1318e20d3c4928423033e0dac3838c98802b005c03b848d004e0ff425184bb0ebe1b4437580a10f92046c005801512360c4422b85a5175e3dec4a380ab06aa249416685350492091c5a3890b067a0bd42a08c0b058101de09a8027002e01dc0078de50ebe02bc6a68948815f24bc6f287630d821d7c3a3875d0e9e122400783fd093e16945d785f11746274c08d834f079e2f1420380a1124a03ec1c5806f1cd6117203bc027002e128c1fe892f0262241200ac1830029009e4348017802e009c0278077015b359c5bf875d1bc901de4618017004e23c403b8437004e0ca414187af015a232424585e0815b1c540074077804e0ca41418077009e1ebc45d8489046e04e40a088a5015a003c2598ee9175e0abc3048ab919de1bb2056c3471191005e0568017094a284405782b7101e269a057c0ad002e28440908a05015e28544ad8a1107fa0474509848b094a12ec3ae83070ebe2e1c33385f70be21b44615857d0b02126c3f48dd51ba61cc4051811b084618b47098717069e28040cf836b0e0d02be24680ad002e28440908a0507fa129425d875d16fe37ec4fb80af0ec21aa43af86d10cfa284c189895b001616945d78cb50be21bac50082d9014214d44af86550c52092410f8803065d04864ad83fd094a04c2056c533002f223c44c8135091a005c3d78329060a3f2c6ca823703a61d7c062812106821b4435d80ad02e902be4ad84a5015e00544ff40db862a14a421e8275192e0a540dd403d81b600f4332414d89160ff441a84ba823b122c08e413b84360c445c48bc2826b0adc0054131896e3b12093c5230589045e0508816822320bc53140ed89e6102c1e78dc107a1030619988c6816b03643ee404b85da02d200fc1910016007c076800b0096044406084a5091a005c075811709720c34252875d0ebe2dfc36881351ba637541948029033a05fc0938180822f1be453b404b80160444060801f01d63dec0258a7713fe207c1a38a708223212c060404b816e16747a6804a81f3256c5028efb14290306005801f018203b607684b30df21a42076c0d90436105c6a185b501d90306005818b0df2030407c891900160624027847d1bc903e6005818b0df2030448c830d016e12347078f9f1b72243406b857b0366245411a86688183002c37c818b022203e4060895511ed03e6251804f01f223dc496814f120503064b6895b1df623ba025c40d016e03042ce808d0ab6) (ReplayFast.packedGroup 6 0x21645980611402043c0e9892505fe3f643e7872108f21b4437d8b2d0fee15ec4598061140216944e682fd015234a2038c33b0e3e067424982d70e421b445bf814b1da901860308db914f601c445980c30646211404240c3821e063c4924085939a02140878061124a036c51480ff06323f642d28721098a1b447628a7b18b2030a07fca2900c21d9c16b8a8705922bac52440db810a2494087806110b6036c52480ff151219ec1688a8681ff2e9408740798812035c1ea80791bad034e5d785a506320f541e780b9088e069a061c497079e36e40d34085831e043a038c193021d0186087818f00da296c53f810f124a129c0c982ff1166125c3e78b851fb2280405e87210da212ac2048b9507da375c54485b70b721dfc003807114f601845904071865e2ebc008879b0fe101b60ca810e80c312447fe404d809a0c6a01bcccf01fd005e00b81a500c208dc1658076802f01840f5823700da086c00b89fb023d005e11b806d0cc2072c0958037017202cc01180e5002d00de11b8661039601b403b80710656086c03081eb062208cc09d8243006e03d41b181dd17d60b9c06940718d0e02ac5d687970d5a045a036c18d015a031c11b807700c207ac0c8811d05b202ac33e82e9023e149c1478ed680c3057c11b80770472031c0c680ad032204740308231015619f40e5811f051e36e436e805104a1018611b821500ee0c1411c80c7031a02b40c8811d067a0c440ec80610256030c08f849300da02140aa81d700e20afc162851f04fa196c6dc8640810b3ce42bd8db90cd20214293406d80da2702061c061031a02b411c80c706520644061811d0d0216946dc8121196a014408783fb18822eac03780a10fda2ffc1ef8f0a80c30c4411b81d9042a08e40c680ad0322030c03b81cb033619f45d78125015633443ca806103122b942568f59026d085624f849b0395076676f821504823d3c2c785a50b46164417a81d90cb6072c37f81a280db055403f81d7058a0afc108806d0bd6196c28f84670c8108e610d823919c624ec0e882410c3d08e60c88231047219f40554239831a08dc05683110396069408f89ed0dba37ec6dc8188846f064406a4117822e375211ac191023908c60d2811d001e0b3403b422f893e101c033401f845e007c50d8323152e3b1436887211efd007e00f822f832a073200fc1cd045e063c00f422f947a28b42478a1b06020734191833b1a361c842bd86d10fee05d2111c41b011e382210fc0030239030e08e80c3018d06ee0e98196836b3f340da81bb1599081e1098d13041100d601a82071321087626884da84332d442e08b52841f126400142078cc200d44c1860112cd005624b801481a70edc06942038a8e17520fbc4c51e6107ce2ca8ddf09cd067e762819e83df062c06a41e78b3e27420e9c1d3031a063c0a141d38316063c08e41bb871a2b420dac3990e6506ce667824b034f343c5c68e7882a7064c461414b894e132a097c3131cf104b665a87c0805710242558a5900560fc206bc409092e386c6da407980221dfc52c406380c6007a030c5a506560c4479c806103ae35240388079057e06d40d340798b4a2ebc38082c3058a0bd403c81d103ae085479c89c081ab003c08e40d39fa6084455f8152816f1db40af4021804206440574021816e103418a80d30d86079c06b802107a6074c2d183bb1dc22a2c0d985648043008405b812f081a035c09681e70322035406c80d3062a062c001835906ae2edc0118b8b029606ec73d8337062a3a645f38a311a1106ee01080b7025e035406b835900460c5420680d303222e2c0a581310d8606cc0dd40d78322035c0f6c0030d21079e01080b7020204be206810902d201cc42d8fb716ea120c3bc82891689034e010812f025201cc069810883bf023403e807310b61dfa0d9c2790521000600086b70e7e06ca0edc71d1ba507560ac845502923bd417441d3816e167420f83d282df0eb401c83668007000c0b741438006050a0e6c0031091072e0018abc8387000c4b141bd80063e220ddc003149d06ce0018400835f000c41e41a5800629420cfc003151d066e0018a928313000c54d4187800624e20c2c00314d5060600189aa82ff000c5154177800628da0b8c00313b9057e001898c82a7000c4bc414f800610120a6c00307fd04d60018a0a8263000c537412180062a9208fc0031555047600188be8223000c4f0410f80062a0207cc6b50b623cc2076c65f0d19039e7a2817681a3010c59040c78006283a05fcb2f199d02be0018a6f0147064c05180030b7a05bc34840ad800624f2051c0030326028c0b78abc8147000c0c9816f014602bc55180ad000605bc51b82d5131502be001819302de1a440c5800303263e24180825b1d6102b6691849b01ce035c07640a38146064c055c0031551028e0c982d700ef000c51c406786aa35f4336844c80c7018c47f85f91205018e2fd856c809f018c2f8864f0ca22db201ec1f7007a2d941ca8b5c807b0e6471c4035806a26142fd8960806b17e42fe8968803f288c4a2401b891e221a00bc33103b631a414a40158956121a007c0030069002e25387ce80070054001800f00162f7400b84b30006003c00a81bd1055005e05584a3003e123400d82ff002e0c7c01e8003001e00540de84b3055d005e001800f002a086c0058017037a)) (q (ReplayFast.packedGroup 6 0xbfc0c488591131062617f811d031e21a40c48883062a3964390888a831304740c7886910da1a14461418585a222920c0c7d31e6505fe59d8b47048e06941ed8b3e82af05fc6f68180829f003c0e684d28093012407386bc827f11146694085810a0442097c49707a904361e586f081b3177406c812081cf039c262810c82572c741468b4c821b13ec27f8b9b01cf13ec27e85530aae1a2c0978692818f2d6c567818516bd03161248b3c815b196c06d40a9898a00f2052c987066901460df8cdd01ce3322024c5d30ad5007624b801c80532cec59f81a91585007606a8159003a18ec54f401d82560644347400584a607bc08f800501aa124c0de828305fe0aa40d78111015a06247c3805116fe38946f8813f027a00740638ff9042e031471181db0e421c4c2f880a90bbe083a00ec4170a2a0072002c0d5001e047c0f781bd05060bfc01487e71f0e04840028a1e8053094c0884005882e067424982a90da22e1c6e98dd5171e19a408d8029014a08b411585f102b62c743898703021a177c13986f50e561d04002827f029e012459c8bf50a1a033c0ab4253804206ea0a6c14d0479093608d87a48497036c000803c83a30744671861f0cb62f1a0b7c16f168d08a626280da803b124c17e82290646222c68d87210af61b4400e80a1045a0f4c1a48b1c84932b0c0c28b3a848f2d1c59d817b1679090e223861c848322d45b4423f80b2036a079c61f002a03cc40a423d879a08ee2eb803c847300cc7544237815601dc2fd811e83af075c5b142339e86253210cc70303cd0856001868e841f00a43bd41f382de2d920ecc52509a9075e56a8b6e80c3230c030816f10e1072e1c2853a838f0e1429e41b5870a0dba030c53900c106ce1cb806083570fec03041a9872a01820d2c39300c106361c8806083170e3c0304187871a01820c2c38b00c105ee1c4806082eb0e1c0304171873201820b7c53500c101160228b6082c70c5c0d94155895a07ca051c3390145054e24e8154829b03f4289411788ca1682089c4ff02dd03760958576819b010c221836681970cc42b040bf810238ca04ec633140d011658a845916d9009628f86388003011405f83a10002143429787c5004a04240358b7d059e0f3404e80dd07c6318a012c001004a04746eb80cb0226380c297850d0226068c012811d0956011424b80cb000201ac5be81a90d1217443428dc7002a10643ea80a10866013c4e0888d1156033443f4113804a0474255850d092e02fc000852f0f8a137c2b9848701ba04b2065c001004a011405f83a10a1a032c29787c500d60f340848d83023a008c2558dbf086620146eb40cb8a1a011429787c50226071c08b84970956032c0b681190a5e1f140b684ab0885032e286804516fa02fc6c8802503a2032c08981c7022e125c0c7806b0299045e012811682271434022852f0f8a364405f802516fa00040e880cb04be09641d0806b052605b40a9818b02120dcc1e5811282a701ac08e8497031e05361b9811387c6354c0b140f388661f4a065c3a10bba03640a98120813b03640c6400180021434022802504c2027412b85790a5e032c0d140d99686069410c40cb8c3e036421980150239027600080450a1a14bc3e283c90d96037430f4001817e0dcc286804516fa364405f8025013a000429787c500d61b2c06580cf0226008a065c0450a1a2df46c880bf004a053400086cb00d6032c00c8d2b086a179432f804f118d032e3f7811c80030e841c281eb0a5e1f1424b83c907ce000204ec025008a02fc1d083851b2207ac286852f0f8a2df404e811507ce05d400a83c9000317740908b430002072a04ec04517a603cc15a8c350272009405f83a100d62df40d48023013202745df82f9035613cc1a982990cbe013c06583d50af6348443f888d0d3622aa09ac46308d236fa065c0bd092e0f2408e8171026a061406582170642061c129817a8357026411d83d5092e033c08e414d86aa02fa079c25d05722f4a012c0f309e6003c00a850d0a5e1f1401280dd822a044a012c50d008a14bc3e280bf074206ac55b806b0046037428680450a5e1f1405f83a103562adc0358023013a203407984f3001e125c255828306aa3644075838503d62df40da844b052e0a4c12e8bd305523e6c1f3804f05be1c34388873f0d720534313802503972b0456285c3158d05360a68b3e836b0a0c0b684631a5610d40b18755009e137c1548abb05be20e4386870f0b7a1cfc3b7814d098e2d02079c045017e143429787c5074206ac55b8b7d036a02740798483090a20342ce8591151608fc2d287d50bca17b417b867301d906d629787c507422adc0358023036a03ce1d08ab707ce3a0c1f280151b7e04840d28b430c4e03cc56241ab81d60114297806b0a1a06ac04c8023079638ec36581b588660f9c4e741ab817e0e84286852f0f8a06da0d2cb430b8617145ab418d8bba375c0904175822a1b2a0aac6071c5900f601e83bb00c1052e030856b0079052607487d3191d04ee00180d48257083c24c80d4824b0524174411780420472087cf7109cd03fe11e84e681cf1a8c73040db877206d403040c39fa60182054c6fb0da2039a042c15f035601da036c493061a17e467384250f261e5c3a486ad087605d41a787ca80c301840368a5a80c3043c0c980611402043c04285b31511) (ReplayFast.packedGroup 6 0xd607f816902d6035405880390a0a020c05485d702020f3468784750b3a023c2398c61021e1ca429682a30eda00d45a6410181d63c6429587c481ff02c411d80ff0bae036c08084291b7d0406687813515c503fe2eb8f7c81fb0844000821281f72cf459f8175167501860308b5b16b2061c5ae406180c22d7c0bd8b6480c305d40d28b608007018400140f3825e000a075ca6d000503a6119800281cf03cc001406d80da000a03cc0790005035e06b8002805700ac00140d99642000a06ac67f0005034640a8002819f296400140c5982e000a061cb9b000502de6eb8002816b36d400140b18952000a057c495000502ae0c9800281531a1400140a3832a000a04fc4150005027633d8002811b1314001408b8982000a042c4990005020e24b800280fb2cec0d98ac280ef110400ac015000501d60018409092e167c6244073972a000a037c1691eb9018e001805111160c8c3908b79172a27aa028c8e91c222522021c40f0005005e5f48002801f08a400140058ad6039c2b14003802e003c00182350009005e0018234800b04c419c8003043e005c08e800501450086256810e802f000c10f868f001e000c08e8417002e00845c98d230aba092a010c0170006047420b850b1dfe008470b815e8043000c08e84170042005c65581b90051005e001811d011601f40468083002e0084057860b0086184402882a31ca604a43dd88088087000c08e850b082e3bfc02184cd0a86332405b404387061df465080fd187a0f4200bc003023a003c00b89f50202000c08e80b50042105c0e2807517c6210c09184ad005232ac031854f1b720d9c021865d0546070a031c003023a105c07f80d8802f003c001811d016a008420b81c500ea2f8c4218123095a005c1f3806300520434084406387ce000c08e806f037e018a037c85b03be0b3c04f8c6102d60d2a00bc417095a3d4c78e80cf02aa174c06d808301fa162c406846e801f000c10f86908007000c0a1868700de005c007811f046e3a14088406f80061a040a14017802e050a001c073015601cc3458143067e005c0378283024203ac11880030f9a01dc042816f024e158c0b48521040e13cc0624085880e32d41aa822f1c1e19b40a981490f6a384a03bc143002e01bc14181c100c7021458e400380e61a2c0a1801700de0a0c07580030a4e1e540cd400382b2000c2038d6106e611cc31f80631cf23fb466881d880e7050c33e80170242047c708811080df003c03b406188620412025c3a7006d01062a885d70ba607a43c240378006102400ec159003a28340018159003a2b8c5f4401d82b20074676837f0c763cc474b8049047d0076001807300de056403082750082027422a863b1b42012c00e803702d602a432e8820813b000c0ca8159024e1a3404e831702d60072020c06102b2010400180730862008c217806f0d0a07bc04e816b035e00745c6804b08c2091a04ec275000601bc0ac80db0152118402580368083000c030899504ea01cc218802300de065402084ad02b20244092816d013a02c401e804902a207dc230804a816303443c88ccf013221346eb8f5f0ed50276346816302950186001806f0082056404e867b0cfe049c05880910296069c687831901ae2d1c0db80608163000c039809d00de10c401180b101322c82058c0030cfe19ec03784ad02b23a5c1f884611a7e0b1402580e91c063344428409d80e6120c03784ad0232000c217804102b202740ae84550c761a140b680910d3a34fc32f8c850c4a30e40bf8c80813b01cc2188023085e01bc02081d302b202740248127044e32044c081ef1e5600a204ec06f0c4201cc21880230006074c590809914b21184269804f003d01ce00184c318bd01be7b28159000612542338a6c8083064c001c1590082000c0dd807d011601bc0b581030202056c0398745013e0bcc0f0406f83760bd413d807301623482001c1910656000c02084ad02b203540378aeb02ba115431d8b29143a2a7c27c86870242027432f82451f1a0f3c1ec85be813b20b434e82050066369472f406f823a000c6dc814e8007000c0e98197093e36e4001811d0276010403781590cfa005c1898681039a049c09081ab048e0df403183d7014203ec35f84670da230340cf815680c71e3c10c404180c601040e984ad02b202740b684430051027604e81910429027608e8197067e00a457181a7029d018e020815915d618ec6a3816d00c6035409b8ae30051018e0ac863b02ba0dfc50e845515d60104256819100061a4469281e50aba0a6c32f8b8d007901060e984ad02b2018c575863b1a8e027454f80410322105c0f6404182da046c0cb80d50cfa04dc571804100760f5c2bd8f8d02561e9c0bb406382b2075425680c303b636e40b680630f22035400b862108161e3c33783d700760462061c15903aa12b40238cf3086205b406a840b026e049c57180c283b71c0c1be8063067e102c34581e71cf1075620b82a4824f15ac07381d5024e158a031c1d303b5007e00f806283df01242eb81e90405076e3478003032d07562b580e71775073601c81a6837b079c06e41af832605ac68882a305d632dc7d5401d84ea06bc01b899502b2367c6888c970326075465b82c51f4a19fc665801d08ce091a0d7c01d09520564099842908a233cc6cf8c851899063e19188cc8313))) (q (q (ReplayFast.packedGroup 6 0x28c53a400b81aa00cc19180290082004c20885bd05fe002c558866b00b9002e0148033001a00a4020800b1daa02f402f400d86460034038403383a600cc46c82db128d00ce0098411011e157c01980fd0079017e045805e80bb0bfc19d871f16fe37c409e8ed5094e01742128071152d017e7af8a1480bb0bfc19d8721170e1b44357871f0926388c70a8dd51b56067423f84f1014e01942b787750b0d00a601480558146012e05580ba808302ac06a80410152004c2af8411011e00f41a780a30446017c4634041814622bc43a80a905b6231a019c0130822023c1384013813e02a405180410066015404580290eb602ac05d801301062b7c6e3879b0af616242ce85d70422082c3ea8289190a013c0258b4f018201746e889e880ab004c0418dc70ba20342025c27502660a840b483b4808300cc02580ab00de012c02080da809702ac00980290eb6146402d8adf157e02ac02d804b0a32264c0278791011605b416e84d90485012e235821d00aa05b2020c04100f500ce0098016803f179400a40138026024c05580290026012c030852703a601dc01980a9171a0d9c66784d1099a19040b4816b03ae0a8c02780d5003d012e03b8033002602ac04382270095021e03b80a9005202540b58086812b01dc0b48013015600a408385268127022c4204087810e13da03bc0290026036c054804900fd004e0148013010602ac008877f00f2053405b401383a602ac014859d0172030c0458013012a2fb2014c0b100ee00a404180031b72024c04c803f0166089c7ac800f06fe008a04cc09f00c6020c6e34093805201dc04f8db90006020c03180371b8e333c058809f0156341401f8c630022089c00784631ebe0fc46fe820d03e206dc43a4091800600f2014c09f00ee000c0144077874e000c519405f917622bc46484250f0d00e6051805f015200e202fc05f00061d6414482c700ee197a01cc0ab0072000c0e980bb0126033c04e80bd12862abc0488a708127074c05581ab019e027405e8869119222bc048c3231c4e2dfc062403982d2000c05580bb048200e429280d0807302ac05d80390481021e21585e318e100e604180ab0072022c06780d1013a3aa40e984870bd219240438a8b0359021e02c808307aa01e40598cc70c8d01fe045875301a101763a58ab080af020c04683ce802702d400a803f06ce134426680130869015604580cc80a72d1c0d28b3a809b2d1c561818d1679012e01681d3008f00cc04180cf079e016432384fb01cd00b6063802d159605d456640418a3a0342016c0c7031606a45ac4003815605ac0b4804b0082016c0758473008e000c2178053009a01fc1d5880700c601545918b3107862c0423b8f0f057600b4154815d044208045488b6280ab32ac05980f2809b0104055804b00b600e402b845702d605a402080ab0096016c075811300a6017457d83ab00c62cdc5858b35166613ac02a85110b8a01340da87370ee2072c16981c680bb05a4055804b0082016c023842f08e603ac0898003007205ac22b8ba100ba11dc78782bb0122008c154815d0442024c54882a301322c545818b2700aa042c043409981322be458281fb051a194a04cc511009a2c1c58c802d0401013602a804c810f31940cc802d123d01fe02080ab0096016c037c03900af3aa406740538156012c020816902d6015c029405b8072017c1d2809080a700e4058845700a6024402d805f02262e345888b0116c21bbc5b14053874a0f0c58880531601015e020816908ae0da402b851b01d6044c0378b1503ea01fc1d581b500c62c4c39b8b170ee213ac2e281c680ff2c540c3808d162501be020816906d203ac089851b00ae05ac22b8371055a072439a8739054e1bcc0a281cf02160582026c10b189606d2025c04b00830234020404b811a01fc043816900c6012c0238003101a008c04c80ce8097023c04180b117e6012c01b816b03a6028c6dc8c5f190a333c23082a30cbe013c34681cd05f229d419a87210da22dda025c08f006e01fc043816b03a6028c05880d50152027c6dc806300820d9c6678b8d04d60a8c27c8431101a008c04d80b3009a044c64183368083018c061401d80823c6c00e80b1009601bc0e980ab00c602c4236842f01fe16ac06e8df7016903760c080fe8097147c02586b480df174c798404b816211940804041803a02c40b284730a3e1ad200ec85b00c602c400e8159132a011c2398483008205ac1d984ff0f0a012c350868d01ba19c42258d49041220241128c5c808326540ac885b01623c6c6cf8ebf100e01042b240638162018c01084291b7e26d2010c1030b3e1694041802103a602ac07c842f03ce05241be80d103421f4c1b2847300de03a2081c0350042336a080c083090d03fe1f0800481f3020c62f40638a0600d405880830cda36e47aa403583a6027407c8949013a03e40518a7705fe0084557803503a63f646dc872115321b442488bb10202018a07cc0f9006a028c2bd80ff1ba236ac4e387970d5a028c6dc8c4502032fc45458a1d06fa05a4068851d01b503fe1918d4e81f300d404e802103a6028c2bd89431236124c0288d1b063a0d340c1815908aa2ca40ee8a8a806b02740e980a3015615ec464830d1b561e6435788af111621a2010c083004203fc0b48cdf006a2f6c01b80ff02d202c431b852b01f1) (ReplayFast.packedGroup 6 0x34014806d0c0a02ba014c635069a00a400088d88053129c17f86e70676020403d872102821b440fe8a4a801b01dc1ab80af014a00a4006401f811a00bc1dd83b901fa007a006c00d0cbd00ce04584868053022c019400b801600a2028c00b01fd001602880048177022c06940ab8016052203cc0ab00f102e60d58004816302ac06b402b801600aa057c08b023102b60db80048153002c47140a781162c6a004c0ab001100460558010814b022c793409f81563e6204dc0ab1e8502666f68004812f002c276409580163142044c00b18b5021e045875480f703bc002407380162a52035c0f70009019e078800480c3002c51d404180161a3201fc021007e0274030800b00e61c84020406180162aba02cc00b128500fe0058aac8043028c0108023801629c2010c0a314ea027448d8a77000a384402c8003000202346dc8021016a015c01f8a75138e25dc07180b3078a008c676837f0159016605580051c2202ec2538001018a2dfc1288dfb148e29d44e3897713fe24ec10d81d101950136017804c804b02cc54580450045006e0178024800b002c00280590672006c346803700ce167c0304067811602ac04680831b72034c03c4061802a002c055805906721a342d2888305fa19b4002808d085610b40a4806106c6187c0444061802e1ed42294037801602347078075196a0d5403280670cda054c22987b50291006e0028db90156027402c8339117a074c0358869119200dc0398c95114900160e9800b015622ec03080590672230c03580871106006c464809d118e3d5c0c28721000a056436880011d8a01ec43a408780c2021c04e8baf0b4a022c0018083011a015c05a8f59007e1b940598d7906e6016c011801d1f423eca043c0ab00c2016446486cd062a0004046807310ea1c840d8806317f233544474061811602ac45d8059067222f40e9806b10d20254000887501060bfc2488061062a3c9c0d88cf5010e17c408d81730da61d245d14095815622f425387af00b2220c17e8f57031e3b54390813d02821b44452800503fa093c2ed40938116023404183f10e121f4a03dc0c91131016605580a3115d00de05581891191001602c8037000a027405588c6800b002c05588c30c9605bc00285210092034201bc059006e00bc055800b010601e404686e100f6009202cc0ab0086220c17e81d30112006604580ab0016010c05a801500ae035c6e2805918a200640964089801602ac0e980630a4e00ac05e8ed510d1021e0458f27053902060bc80a480db028c036407f81ce033a033c0af00cd01f604281e2803b028c00e407b811a01fa03bc043184101c602180be80df02341ea406d801603b2018c085006101ae055806b064622ba035c0ab10d101962d28cb480c302ac45d88990d9a1e5404e88c680bf331c0b6405d811a2d9202dc0431ef901660558ed280a710c421780d1011a022c1f6808301b600b428e84ff00a6068c3c183d4808f02ac0238016803f007c5a04053807e0aca022c433002900e62828804804b014c5a34001800207ac012800b185e016c7f14001800207ac036876d03d601b402b8025000214842eb8da50752385a012c0d1019e023404181eb004a0f543cd80170072036c3c0835901ce0d9201cc0ab011a020c0f5802507aa018c29380170f3603440678059194e05a40d080390089009604681d3015603440678025005a08e402380e0804b02340e980ab019e00fc01280db1d5201641ab80e70c8d009605580cf1a0a00fc0e9800b01a2022c27f851d004a159c0b3801501ce31447cc8df7086900060f5805d0002017c61780a90a31017e0f5800100be01745e7836d066201ac046808300ae0f4427d8015047a00943de80630e02027432e8061130203d405c88d480c3173c1f38cb880bf019402e400183d6000401781f880b702ac02d400180ba0004036405d819e326c068402d876600b200fc02f003e0234029cac302e22cfa00fc531005e00e4029835906ae007c0218c210106022c1b98f27002a003432f87550c0a04fc0b6400d8cae00347ea401f805e014c1ab83590a62010c610809d00ba197c00f862480bb020c045811902da045c00a40538a6201f4021803c807300bc298800e805f02ac051806100de0fd401c808f005e017c02d8169000602ec0838b470a1e07ec5d08b1c807301bc1fa806100a600e400580ab00062d1c0c38b3d058e1d6c0b48c0d0f620b1402e402f83a600bc05580a30016016c00180bb00ee01c44ba40778156016c041806100de05a405180ab000602ec0838b470b8a170c0458b49169614142b985250f0901c617f88d31daa02f4067402f805e2c74036c0571b3a005a017c16b00de018457e8b47167600bc35284ee80c30184037807100d901be0468b3e80c30ebc59f806f00c101c605583f50146002c038406f81560fd4051800b00de01c61d6811309fe2fcc01c8db9177602ec0b4810680df02ac051806f000602ea037c06d0752023c59d800b02d22c34083810b18f2025c5a6406d87ea03ec032c0030f1101860b58afc80bf00f41d88081011207ac5a3850f03f614bc58e8caf0a0e015a02ec8a10356294a020cfd9128500ce3128129086a0402014c5210009004e6e48c6e801b34b400a400b8152003400580130146035453b40138026028c20880290cd601b4531400d8016)) (q (ReplayFast.packedGroup 5 0x246a001c007028e003400082db05c60d340c188d905ae24140ff80c9000a24bc08b80030db21e646ec8949010a00ca002c001000a0162003c00d00021c84368805905fe0b4416b82db1216241446c8003125e00160998ad90f4a0012001c001092202640b9824d11d1000600980010036000c06880490099000e00d80a30006012c00380bd011a002c00e8c7b0045001e0418079019e02dc3bf80070022005c06c80a70071000e00d800d011a020c6dc80510082000c0318091001e005405a80b106fa119c21786e5037a006405c800900c22b4c2fe8072803300345b4805d0c9a2d9a004c06702e22bda000c013014600bc00d800d004200640bc8043000200ac04f809b0012005400b8e0f00c6007c695809501a20224606400180420064336858d0086009c01b80ad0086018c02a84a7000202f407280df004a1534022861f06b23b3400b803b0052017c09c817d0dba2dfc368871f1fb23112014c1791d75009e010801900ea010c01380d1016e0dd40f380451afe187a013c7d3008a010c4cf803d06ee0f9c1ac83cd11a10066006801b02f2008403a80b100ae033c05b8d79003200540448c530126013a010c01b01460102009c0a30025007600680b903e5004e041808d002602ec00d80408027006c020801b0106169403780b300ca01d45d78001011a008405e801300060dcc02d801d0061004e00d8055094e00940478c7b00260034531845f0f2a291c512802710121e92012c6e712ed008600d80830b4a01bc02b835900ca01d45d78319019e02dc6bc809306ee0a2404a89c100fa021c094816c8037192c006c1d3004a0084041800d003600b444587210da200a465a806f014207f454b4029804a008401f802d11161c8c3558339011a15ec031802900963b5405e806700f602dc2d485c70a6200bc01e83cd156900b617f80208037008417f803f01720094010888b0e461b04041802900de028403580bd011a0034067800b003500a644587230d56023419c857b00c6172402585a91daa02f405b4025801a251a00fc075002a023405581e706ea10d403f809e801b008401f808d001a196c32e8b3f067202e42aa801f005205a40b28e13004a0d641d180d1002a01fc08a8095086900962aa8549013a0ecc034801700ae005408a843509be02a404b80248053012c05c8549013a00a4016878902da005c02b8071007600942e78ccd016d00b6023802c805302e41d18106803f0dec01a800300ae0e8c0298014801b023400d809d001a05a402d8077002a045408b84350bca01b2006c083011a0274010802f0776007c00683b901fa0eea006c16d15c60ce402d804b00ee) (ReplayFast.packedGroup 0 0x74c00180a30002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27183 : (runProg 6 (evenMask 217) (s27183,get4 s27183 0) p27183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h44 h63 h64 h76 h80 h88 h92 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6465 u24 24) u44 44) u88 88) u108 108)
  have u77 := (R (R (R (R Z6466 u24 24) u44 44) u88 88) u108 108)
  have u61 := (R (R (R (R Z6467 u24 24) u44 44) u88 88) u108 108)
  have u125 := (R (R (R (R Z6468 u24 24) u44 44) u88 88) u108 108)
  have u28 := (R (R (R (R (R Z7636 u24 24) u44 44) u88 88) u92 92) u108 108)
  have u128 := (R (R (R (R (R Z7672 u24 24) u44 44) u64 64) u88 88) u108 108)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s27183 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4469,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,(R (R Z5550 u63 63) u127 127),Z1018,Z1018⟩,(R (R Z2052 u38 38) u39 39),Z2965⟩,⟨⟨(R u76 Z176 76),Z4811,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1304,(R (R Z5782 u63 63) u127 127),Z1304,Z1304⟩,(R u109 Z2313 109),(R u128 Z3305 128)⟩,⟨⟨(R u80 Z384 80),Z5244,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1504 29),(R (R Z7258 u44 44) u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2552 113),Z3538⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5398,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R u103 Z1810 103),Z2745,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4550 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),Z5605,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2075,Z2995⟩,⟨⟨Z247,Z4846,Z247,Z247⟩,⟨(R Z1356 u92 92),(R (R Z5862 u63 63) u127 127),(R Z1356 u92 92),(R Z1356 u92 92)⟩,Z2382,Z3325⟩,⟨⟨(R u14 Z476 14),Z5273,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1555 29),(R (R Z7509 u24 24) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2604 113),Z3615⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5425,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1845,Z2778,Z4001⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4707 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,(R (R Z5652 u63 63) u127 127),Z1140,Z1140⟩,Z2170,(R Z3046 u127 127)⟩,⟨⟨Z305,Z4899,Z305,Z305⟩,⟨(R Z1408 u92 92),(R (R Z6821 u24 24) u88 88),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u128 (R u80 Z2471 80) 128),Z3395⟩,⟨⟨Z531,Z5308,Z531,Z531⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7661 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2654,Z3689⟩,⟨⟨Z931,Z5459,Z931,Z931⟩,(R u102 Z1963 102),Z2843,(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4774,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,Z5736,Z1193,Z1193⟩,Z2229,Z3158⟩,⟨⟨Z343,Z5215,Z343,Z343⟩,⟨(R u28 (R Z1439 u12 12) 28),(R (R Z6978 u24 24) u88 88),(R u28 (R Z1439 u12 12) 28),(R u28 (R Z1439 u12 12) 28)⟩,(R u113 Z2516 113),Z3464⟩,⟨⟨Z558,Z5345,Z558,Z558⟩,⟨(R u102 Z1755 102),(R (R Z7776 u44 44) u108 108),(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2674,Z3760⟩,⟨⟨Z983,(R (R Z5502 u63 63) u127 127),Z983,Z983⟩,(R u103 Z2013 103),(R Z2916 u61 61),(R (R Z4365 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4510 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5577,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u103 (R u102 Z2058 102) 103),Z2979⟩,⟨⟨(R u76 Z182 76),Z4819,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1317,(R (R Z5788 u63 63) u127 127),Z1317,Z1317⟩,(R u45 Z2330 45),(R u128 Z3310 128)⟩,⟨⟨(R Z402 u88 88),Z5256,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z7320 u24 24) u88 88),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u113 Z2556 113),Z3581⟩,⟨⟨(R Z776 u77 77),Z5409,(R Z776 u77 77),(R Z776 u77 77)⟩,Z1821,(R u102 Z2763 102),Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4588 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R (R Z5616 u63 63) u127 127),Z1095,Z1095⟩,(R u109 Z2110 109),Z2999⟩,⟨⟨(R u14 Z261 14),Z4855,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1360,(R (R Z5867 u63 63) u127 127),Z1360,Z1360⟩,(R u109 Z2409 109),Z3333⟩,⟨⟨(R u76 Z488 76),Z5294,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1567 29),(R (R Z7570 u24 24) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2614 113),Z3620⟩,⟨⟨Z883,Z5432,Z883,Z883⟩,Z1854,Z2787,Z4037⟩⟩,⟨⟨⟨Z88,(R (R Z4720 u63 63) u127 127),Z88,Z88⟩,⟨(R Z1145 u88 88),(R (R Z5671 u63 63) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2180,(R Z3051 u127 127)⟩,⟨⟨(R Z323 u39 39),(R (R Z4903 u63 63) u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u28 Z1414 28),(R (R Z6827 u24 24) u88 88),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u49 Z2496 49),Z3424⟩,⟨⟨(R u76 Z539 76),(R (R Z5312 u63 63) u127 127),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R (R Z7668 u24 24) u44 44) u88 88) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2662,Z3710⟩,⟨⟨Z936,Z5467,Z936,Z936⟩,(R u102 Z1967 102),(R (R Z2864 u24 24) u64 64),Z4258⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4783 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1198 u88 88),Z5743,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2233,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z347,(R (R Z5221 u63 63) u127 127),Z347,Z347⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7083 u24 24) u88 88),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2521 113),Z3489⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5350,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1765,(R (R Z7801 u44 44) u108 108),Z1765,Z1765⟩,Z2678,Z3764⟩,⟨⟨Z988,(R (R Z5507 u63 63) u127 127),Z988,Z988⟩,(R u103 Z2023 103),(R u113 Z2933 113),(R (R Z4417 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4529,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5583 u63 63) u127 127),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u103 Z2062 103),Z2987⟩,⟨⟨Z190,Z4828,Z190,Z190⟩,⟨Z1327,Z5845,Z1327,Z1327⟩,(R u45 (R u14 Z2336 14) 45),(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨(R u65 Z440 65),Z5262,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1528 93),(R (R Z7363 u44 44) u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u49 Z2578 49),Z3586⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z5415,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,Z1828,(R u102 Z2770 102),Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4671 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1117 u24 24),Z5640,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u109 Z2122 109),(R Z3024 u63 63)⟩,⟨⟨(R u102 Z277 102),Z4866,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u28 Z1370 28),(R (R Z5872 u63 63) u127 127),(R u28 Z1370 28),(R u28 Z1370 28)⟩,(R u109 (R u103 Z2423 103) 109),Z3341⟩,⟨⟨(R u76 Z500 76),Z5299,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1590 93),(R (R Z7598 u44 44) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2628,Z3641⟩,⟨⟨Z920,(R (R Z5442 u63 63) u127 127),Z920,Z920⟩,(R Z1865 u108 108),(R u103 Z2819 103),(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4728 u63 63) u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,(R (R Z5701 u63 63) u127 127),Z1167,Z1167⟩,(R Z2185 u108 108),(R u28 Z3061 28)⟩,⟨⟨Z331,Z5203,Z331,Z331⟩,⟨(R u28 Z1420 28),(R (R Z6863 u44 44) u108 108),(R u28 Z1420 28),(R u28 Z1420 28)⟩,(R u113 Z2508 113),Z3452⟩,⟨⟨(R u76 Z544 76),Z5325,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R Z1735 u38 38),(R (R Z7673 u24 24) u88 88),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2666,Z3719⟩,⟨⟨Z967,Z5489,Z967,Z967⟩,(R u102 (R Z1972 u101 101) 102),(R u128 Z2868 128),Z4306⟩⟩,⟨⟨⟨Z160,Z4796,Z160,Z160⟩,⟨(R u29 Z1267 29),(R (R Z5749 u63 63) u127 127),(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R Z2238 u108 108),(R u128 Z3197 128)⟩,⟨⟨Z360,Z5229,Z360,Z360⟩,⟨(R u93 Z1489 93),(R (R (R (R Z7111 u24 24) u44 44) u88 88) u108 108),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2527 49),Z3505⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5367,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,(R Z1791 u39 39),(R u49 Z2688 49),Z3799⟩,⟨⟨Z993,(R (R Z5520 u63 63) u127 127),Z993,Z993⟩,(R u103 (R Z2027 u101 101) 103),Z2946,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4545,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1065,(R (R Z5597 u63 63) u127 127),Z1065,Z1065⟩,(R u102 Z2067 102),Z2991⟩,⟨⟨(R u65 Z221 65),(R (R Z4837 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1351,(R (R Z5852 u63 63) u127 127),Z1351,Z1351⟩,(R u109 Z2358 109),Z3319⟩,⟨⟨(R Z455 u77 77),Z5266,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1535 93),(R (R Z7380 u44 44) u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2590 49),Z3595⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5419,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1837,(R u102 Z2774 102),Z3879⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4700,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,(R (R Z5646 u63 63) u127 127),Z1127,Z1127⟩,Z2156,Z3034⟩,⟨⟨(R u102 Z292 102),Z4887,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1403,(R (R Z6757 u44 44) u108 108),Z1403,Z1403⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3357⟩,⟨⟨Z512,Z5304,Z512,Z512⟩,⟨Z1606,(R (R Z7644 u24 24) u88 88),Z1606,Z1606⟩,Z2647,Z3651⟩,⟨⟨Z924,Z5452,Z924,Z924⟩,(R Z1869 u108 108),(R u103 Z2832 103),Z4202⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4768,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1187,Z5712,Z1187,Z1187⟩,Z2209,Z3080⟩,⟨⟨(R u103 Z336 103),(R (R Z5207 u63 63) u127 127),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u28 Z1428 28),(R (R Z6959 u24 24) u88 88),(R u28 Z1428 28),(R u28 Z1428 28)⟩,(R u113 Z2512 113),Z3458⟩,⟨⟨(R u76 Z548 76),Z5335,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u102 Z1751 102),(R (R Z7734 u44 44) u108 108),(R u102 Z1751 102),(R u102 Z1751 102)⟩,Z2670,Z3741⟩,⟨⟨Z971,Z5497,Z971,Z971⟩,(R u103 Z2009 103),(R u128 Z2880 128),Z4322⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4801,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1287 93),Z5770,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2297 45),(R u128 Z3301 128)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5234 u63 63) u127 127),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1500,(R (R Z7208 u44 44) u108 108),Z1500,Z1500⟩,(R u49 Z2532 49),Z3527⟩,⟨⟨Z724,Z5377,Z724,Z724⟩,Z1799,(R (R Z2731 u101 101) u125 125),Z3823⟩,⟨⟨(R u28 Z1003 28),Z5535,(R u28 Z1003 28),(R u28 Z1003 28)⟩,Z2048,Z2958,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4470,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1019,Z5567,Z1019,Z1019⟩,(R (R Z2053 u38 38) u39 39),Z2975⟩,⟨⟨(R u76 Z178 76),(R (R Z4812 u63 63) u127 127),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1307,Z5784,Z1307,Z1307⟩,(R u109 Z2314 109),(R u128 Z3306 128)⟩,⟨⟨(R u80 Z390 80),Z5245,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1505 29),(R (R Z7272 u44 44) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2553 113),Z3540⟩,⟨⟨(R u80 Z755 80),Z5400,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1815,Z2747,Z3857⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4551 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),Z5606,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2083,Z2996⟩,⟨⟨(R u14 Z249 14),Z4847,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1357 u92 92),Z5864,(R Z1357 u92 92),(R Z1357 u92 92)⟩,(R u45 Z2383 45),Z3327⟩,⟨⟨(R u14 Z477 14),Z5275,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1556 29),(R (R Z7532 u44 44) u108 108),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2605 113),Z3617⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5426,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1847,(R u102 Z2779 102),Z4002⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4708 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1142 u88 88),Z5658,(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2171,(R Z3047 u127 127)⟩,⟨⟨Z308,(R (R Z4900 u63 63) u127 127),Z308,Z308⟩,⟨(R Z1409 u92 92),(R (R (R (R Z6822 u24 24) u44 44) u88 88) u108 108),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u128 (R u80 Z2477 80) 128),Z3399⟩,⟨⟨(R Z535 u12 12),(R (R Z5309 u63 63) u127 127),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7662 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2659,Z3691⟩,⟨⟨Z932,Z5461,Z932,Z932⟩,(R u102 Z1964 102),Z2846,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4777,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1195 u88 88),(R (R Z5737 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2230,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u103 Z344 103),Z5216,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1468 29),(R (R Z6980 u24 24) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2517 113),Z3465⟩,⟨⟨Z564,Z5347,Z564,Z564⟩,⟨(R u102 Z1756 102),(R (R Z7779 u44 44) u108 108),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2675,Z3761⟩,⟨⟨Z984,Z5504,Z984,Z984⟩,(R u103 Z2020 103),(R u113 Z2921 113),(R (R Z4366 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4511 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5578,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u103 (R u102 Z2059 102) 103),Z2982⟩,⟨⟨(R u76 Z184 76),Z4820,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u28 Z1321 28),Z5840,(R u28 Z1321 28),(R u28 Z1321 28)⟩,(R u45 Z2332 45),(R u128 (R Z3311 u127 127) 128)⟩,⟨⟨(R u1 Z408 1),(R (R Z5257 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1509 29),(R (R Z7325 u44 44) u108 108),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2557 113),Z3582⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z5410,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,Z1822,Z2764,Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4656,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,Z5633,Z1105,Z1105⟩,(R u109 Z2115 109),Z3003⟩,⟨⟨(R u14 Z264 14),Z4856,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u28 Z1363 28),(R (R Z5868 u63 63) u127 127),(R u28 Z1363 28),(R u28 Z1363 28)⟩,(R u109 (R u103 Z2410 103) 109),Z3335⟩,⟨⟨(R u76 Z489 76),Z5295,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1580 93),(R (R (R (R Z7571 u24 24) u44 44) u88 88) u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2615 113),Z3632⟩,⟨⟨Z894,Z5438,Z894,Z894⟩,Z1857,Z2794,Z4038⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4722,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1146,(R (R Z5692 u63 63) u127 127),Z1146,Z1146⟩,Z2182,Z3052⟩,⟨⟨Z328,Z5193,Z328,Z328⟩,⟨(R u28 Z1415 28),(R (R Z6841 u44 44) u108 108),(R u28 Z1415 28),(R u28 Z1415 28)⟩,(R u49 Z2505 49),Z3427⟩,⟨⟨(R u76 Z541 76),Z5315,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z7669 u24 24) u44 44) u88 88) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2663,Z3713⟩,⟨⟨Z941,Z5471,Z941,Z941⟩,(R u102 Z1968 102),(R (R Z2865 u24 24) u64 64),Z4266⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4786,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1199 u88 88),Z5744,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2235,(R Z3183 u61 61)⟩,⟨⟨Z353,Z5222,Z353,Z353⟩,⟨(R u93 Z1484 93),(R (R Z7095 u24 24) u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2523 49),Z3496⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5352,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1773,(R (R Z7820 u44 44) u108 108),Z1773,Z1773⟩,Z2679,Z3773⟩,⟨⟨Z989,(R (R Z5508 u63 63) u127 127),Z989,Z989⟩,(R u103 (R Z2024 u101 101) 103),(R u113 Z2934 113),(R (R Z4418 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4534,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5585 u63 63) u127 127),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u103 Z2063 103),Z2988⟩,⟨⟨Z194,Z4834,Z194,Z194⟩,⟨Z1341,(R (R Z5846 u63 63) u127 127),Z1341,Z1341⟩,(R u45 (R u14 Z2339 14) 45),(R u128 (R Z3315 u127 127) 128)⟩,⟨⟨(R u65 Z441 65),Z5263,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1530 93),(R (R Z7370 u44 44) u108 108),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2579 49),Z3589⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R Z5416 u63 63) u127 127),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,Z1830,Z2771,Z3876⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4672 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1118 u24 24),(R (R Z5642 u63 63) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u109 Z2128 109),Z3028⟩,⟨⟨(R u102 Z283 102),(R (R Z4867 u63 63) u127 127),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1374,(R (R Z6719 u24 24) u88 88),Z1374,Z1374⟩,Z2435,Z3351⟩,⟨⟨(R u76 Z501 76),Z5300,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1591 93),(R (R Z7605 u44 44) u108 108),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2633,Z3642⟩,⟨⟨Z921,Z5443,Z921,Z921⟩,(R Z1866 u108 108),Z2820,(R (R Z4047 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4730 u63 63) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1169 u24 24),Z5702,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z2186 u108 108),(R u28 Z3067 28)⟩,⟨⟨Z332,Z5204,Z332,Z332⟩,⟨(R u28 Z1422 28),(R (R Z6866 u44 44) u108 108),(R u28 Z1422 28),(R u28 Z1422 28)⟩,(R u113 Z2509 113),Z3454⟩,⟨⟨(R u76 Z545 76),(R (R Z5326 u63 63) u127 127),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R Z1737 u38 38),(R (R Z7674 u24 24) u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2667,Z3733⟩,⟨⟨Z968,Z5490,Z968,Z968⟩,(R u102 (R Z1973 u101 101) 102),(R u128 Z2871 128),(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4797,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1278,Z5750,Z1278,Z1278⟩,(R Z2239 u108 108),(R u128 Z3198 128)⟩,⟨⟨Z366,Z5231,Z366,Z366⟩,⟨(R u93 Z1490 93),(R (R Z7112 u24 24) u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2529 49),Z3506⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5368,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,(R u103 Z1796 103),(R u113 Z2708 113),Z3810⟩,⟨⟨(R u28 Z997 28),Z5521,(R u28 Z997 28),(R u28 Z997 28)⟩,(R u103 (R Z2029 u101 101) 103),Z2949,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4546,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),Z5601,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u102 Z2068 102),Z2992⟩,⟨⟨(R u65 Z226 65),Z4838,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1353,(R (R Z5856 u63 63) u127 127),Z1353,Z1353⟩,(R u109 (R u102 Z2360 102) 109),Z3320⟩,⟨⟨Z459,(R (R Z5267 u63 63) u127 127),Z459,Z459⟩,⟨(R Z1552 u78 78),(R (R Z7489 u24 24) u88 88),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u49 Z2591 49),Z3596⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5420,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z1839 u44 44),Z2775,Z3881⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4704,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,(R (R Z5649 u63 63) u127 127),Z1128,Z1128⟩,(R Z2157 u44 44),Z3035⟩,⟨⟨(R Z294 u78 78),(R (R Z4888 u63 63) u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1404,(R (R Z6772 u44 44) u108 108),Z1404,Z1404⟩,(R (R Z2459 u16 16) u64 64),Z3372⟩,⟨⟨Z524,Z5305,Z524,Z524⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R (R Z7645 u24 24) u44 44) u88 88) u108 108),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2649,Z3656⟩,⟨⟨Z926,(R (R Z5453 u63 63) u127 127),Z926,Z926⟩,(R Z1870 u108 108),(R Z2835 u127 127),Z4206⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4770,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1190,(R (R Z5716 u63 63) u127 127),Z1190,Z1190⟩,(R Z2210 u44 44),(R u128 Z3083 128)⟩,⟨⟨Z340,Z5209,Z340,Z340⟩,⟨(R u28 Z1431 28),(R (R Z6974 u24 24) u88 88),(R u28 Z1431 28),(R u28 Z1431 28)⟩,(R u113 Z2513 113),Z3460⟩,⟨⟨Z554,Z5337,Z554,Z554⟩,⟨Z1752,(R (R Z7741 u44 44) u108 108),Z1752,Z1752⟩,Z2671,Z3756⟩,⟨⟨Z979,(R (R Z5498 u63 63) u127 127),Z979,Z979⟩,(R u103 Z2010 103),(R u128 Z2883 128),Z4325⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4802,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1292 93),(R (R Z5773 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2298 45),(R u128 Z3302 128)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5236,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1501 29),(R (R Z7220 u44 44) u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2549 113),Z3528⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5378,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,Z1800,Z2734,Z3829⟩,⟨⟨(R u28 Z1004 28),Z5537,(R u28 Z1004 28),(R u28 Z1004 28)⟩,Z2049,Z2959,(R (R Z4466 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4494,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,(R (R Z5571 u63 63) u127 127),Z1025,Z1025⟩,(R (R Z2054 u38 38) u39 39),Z2976⟩,⟨⟨Z179,Z4813,Z179,Z179⟩,⟨(R u28 Z1309 28),(R (R Z5785 u63 63) u127 127),(R u28 Z1309 28),(R u28 Z1309 28)⟩,(R u109 Z2318 109),(R u128 Z3307 128)⟩,⟨⟨Z392,(R (R Z5246 u63 63) u127 127),Z392,Z392⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z7275 u44 44) u108 108),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u113 Z2554 113),Z3553⟩,⟨⟨(R u80 Z758 80),Z5401,(R u80 Z758 80),(R u80 Z758 80)⟩,Z1818,Z2749,Z3860⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4552 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1088 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u45 Z2084 45),Z2997⟩,⟨⟨(R u14 Z255 14),(R (R Z4848 u63 63) u127 127),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1358,(R (R Z5865 u63 63) u127 127),Z1358,Z1358⟩,(R u45 Z2386 45),Z3328⟩,⟨⟨(R u14 Z478 14),(R (R Z5276 u63 63) u127 127),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1564 29),(R (R Z7539 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2612 113),Z3618⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5428,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1848,(R u102 Z2780 102),Z4032⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4718 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1143 u88 88),Z5661,(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2172,(R Z3048 u127 127)⟩,⟨⟨Z314,Z4901,Z314,Z314⟩,⟨(R Z1410 u92 92),(R (R Z6823 u24 24) u88 88),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u128 (R u80 Z2481 80) 128),Z3412⟩,⟨⟨(R Z536 u12 12),Z5310,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7663 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2660,Z3692⟩,⟨⟨Z933,Z5462,Z933,Z933⟩,(R u102 Z1965 102),Z2852,(R (R Z4252 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4781,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1196 u88 88),Z5741,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2231,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u103 Z345 103),Z5219,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1470 29),(R (R Z7041 u24 24) u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2518 113),Z3467⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5348,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u102 Z1757 102),(R (R Z7797 u44 44) u108 108),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2676,Z3762⟩,⟨⟨Z985,(R (R Z5505 u63 63) u127 127),Z985,Z985⟩,(R u103 Z2021 103),(R u113 Z2927 113),(R (R Z4367 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4512 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1038 u88 88),Z5579,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u103 (R u102 Z2060 102) 103),Z2984⟩,⟨⟨(R u76 Z185 76),Z4823,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u28 Z1322 28),(R (R Z5842 u63 63) u127 127),(R u28 Z1322 28),(R u28 Z1322 28)⟩,(R u45 (R u14 Z2333 14) 45),(R u128 (R Z3312 u127 127) 128)⟩,⟨⟨(R u1 Z414 1),Z5258,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R (R (R Z7336 u24 24) u44 44) u88 88) u108 108),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u113 Z2558 113),Z3583⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5411 u63 63) u127 127),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,Z1824,(R u102 Z2768 102),Z3873⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4662,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,Z5635,Z1114,Z1114⟩,(R u109 Z2116 109),Z3009⟩,⟨⟨(R Z270 u38 38),Z4857,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u28 Z1368 28),(R (R Z5870 u63 63) u127 127),(R u28 Z1368 28),(R u28 Z1368 28)⟩,(R u109 (R u103 Z2419 103) 109),Z3337⟩,⟨⟨Z495,Z5296,Z495,Z495⟩,⟨(R u93 Z1581 93),(R (R Z7572 u24 24) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2616 113),Z3633⟩,⟨⟨Z906,Z5439,Z906,Z906⟩,Z1860,(R u103 Z2816 103),Z4041⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4726 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1147 u88 88),(R (R Z5697 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R Z2183 u108 108),Z3054⟩,⟨⟨Z329,Z5195,Z329,Z329⟩,⟨(R u28 Z1417 28),(R (R Z6849 u44 44) u108 108),(R u28 Z1417 28),(R u28 Z1417 28)⟩,(R u113 Z2506 113),Z3430⟩,⟨⟨(R u76 Z542 76),Z5317,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z7670 u24 24) u44 44) u88 88) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2664,Z3715⟩,⟨⟨Z959,(R (R Z5472 u63 63) u127 127),Z959,Z959⟩,(R u102 Z1969 102),(R (R Z2866 u24 24) u64 64),Z4270⟩⟩,⟨⟨⟨Z139,Z4789,Z139,Z139⟩,⟨Z1254,Z5745,Z1254,Z1254⟩,(R Z2236 u108 108),(R u128 Z3195 128)⟩,⟨⟨Z354,Z5225,Z354,Z354⟩,⟨(R u93 Z1485 93),(R (R Z7100 u44 44) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2525 49),Z3498⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5358,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R Z1788 u39 39),(R (R Z7821 u44 44) u108 108),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2680,Z3774⟩,⟨⟨(R u28 Z991 28),Z5516,(R u28 Z991 28),(R u28 Z991 28)⟩,(R u103 (R Z2025 u101 101) 103),(R u113 Z2939 113),(R (R Z4419 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4536,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,(R (R Z5586 u63 63) u127 127),Z1042,Z1042⟩,(R u103 Z2064 103),Z2989⟩,⟨⟨(R u1 Z195 1),Z4835,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1342,(R (R Z5849 u63 63) u127 127),Z1342,Z1342⟩,(R u109 Z2356 109),(R u128 Z3316 128)⟩,⟨⟨(R u65 Z447 65),Z5264,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1531 93),(R (R Z7377 u44 44) u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2587 49),Z3591⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z5417 u63 63) u127 127),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,Z1831,(R u102 Z2772 102),Z3877⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4691 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1119 u24 24),Z5644,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2133,Z3029⟩,⟨⟨(R u102 Z286 102),Z4885,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1400,(R (R Z6724 u44 44) u108 108),Z1400,Z1400⟩,(R (R Z2456 u44 44) u64 64),Z3352⟩,⟨⟨Z505,Z5301,Z505,Z505⟩,⟨(R u93 Z1593 93),(R (R Z7612 u44 44) u108 108),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2645,Z3647⟩,⟨⟨Z922,Z5449,Z922,Z922⟩,Z1867,(R u103 Z2823 103),(R (R Z4048 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4731 u63 63) u127 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1172 u24 24),(R (R Z5704 u63 63) u127 127),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R Z2188 u108 108),(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R u103 Z333 103),Z5205,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u28 Z1424 28),(R (R Z6867 u44 44) u108 108),(R u28 Z1424 28),(R u28 Z1424 28)⟩,(R u113 Z2510 113),Z3455⟩,⟨⟨(R u76 Z546 76),Z5327,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u102 Z1749 102),(R (R Z7676 u24 24) u88 88),(R u102 Z1749 102),(R u102 Z1749 102)⟩,Z2668,Z3735⟩,⟨⟨Z969,(R (R Z5493 u63 63) u127 127),Z969,Z969⟩,(R u102 (R Z1974 u101 101) 102),(R u128 Z2874 128),(R (R Z4312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4798 u63 63) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1281 93),(R (R Z5751 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2240 u108 108),(R u128 Z3199 128)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5232,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1493 93),(R (R Z7116 u24 24) u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2530 49),Z3524⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5369,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,(R u103 Z1797 103),(R u113 Z2714 113),Z3816⟩,⟨⟨(R u28 Z998 28),Z5527,(R u28 Z998 28),(R u28 Z998 28)⟩,Z2030,Z2952,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4548,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1076 93),Z5602,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u102 Z2069 102),Z2993⟩,⟨⟨(R u65 Z232 65),Z4842,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1354 u92 92),(R (R Z5859 u63 63) u127 127),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u109 Z2361 109),Z3321⟩,⟨⟨(R u14 Z465 14),Z5270,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1553,(R (R (R (R Z7505 u24 24) u44 44) u88 88) u108 108),Z1553,Z1553⟩,(R u113 Z2602 113),Z3613⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5421,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R Z1840 u44 44),(R u102 Z2776 102),Z3986⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4705 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,Z5650,Z1138,Z1138⟩,(R Z2159 u44 44),Z3041⟩,⟨⟨Z300,(R (R Z4893 u63 63) u127 127),Z300,Z300⟩,⟨Z1406,(R (R Z6794 u24 24) u88 88),Z1406,Z1406⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3385⟩,⟨⟨Z525,(R (R Z5306 u63 63) u127 127),Z525,Z525⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R (R (R Z7653 u24 24) u44 44) u88 88) u108 108),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,Z2651,Z3661⟩,⟨⟨Z927,Z5454,Z927,Z927⟩,(R (R Z1894 u38 38) u39 39),Z2840,Z4236⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4771,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1191,Z5732,Z1191,Z1191⟩,(R Z2211 u44 44),(R u128 Z3089 128)⟩,⟨⟨(R u103 Z341 103),Z5210,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u28 (R Z1434 u12 12) 28),(R (R (R (R Z6975 u24 24) u44 44) u88 88) u108 108),(R u28 (R Z1434 u12 12) 28),(R u28 (R Z1434 u12 12) 28)⟩,(R u113 Z2514 113),Z3462⟩,⟨⟨Z555,Z5338,Z555,Z555⟩,⟨Z1753,(R (R Z7748 u44 44) u108 108),Z1753,Z1753⟩,Z2672,Z3758⟩,⟨⟨Z980,Z5500,Z980,Z980⟩,(R u103 Z2011 103),(R Z2889 u88 88),Z4358⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4806,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u93 Z1293 93),Z5777,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2302 45),(R u128 Z3303 128)⟩,⟨⟨Z380,Z5237,Z380,Z380⟩,⟨(R u29 Z1502 29),(R (R (R (R Z7231 u24 24) u44 44) u88 88) u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2550 113),Z3531⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5380,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,(R u103 Z1808 103),Z2736,Z3830⟩,⟨⟨Z1005,Z5539,Z1005,Z1005⟩,Z2050,Z2962,(R (R Z4467 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4506,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1031,(R (R Z5576 u63 63) u127 127),Z1031,Z1031⟩,(R u103 (R u102 Z2057 102) 103),Z2978⟩,⟨⟨(R u76 Z181 76),Z4814,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1315,(R (R Z5787 u63 63) u127 127),Z1315,Z1315⟩,(R (R u109 (R (R Z2328 u77 77) u101 101) 109) u125 125),(R u128 Z3308 128)⟩,⟨⟨(R u80 Z397 80),Z5255,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u29 Z1507 29),(R (R Z7313 u44 44) u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2555 113),Z3559⟩,⟨⟨(R u80 Z760 80),Z5403,(R u80 Z760 80),(R u80 Z760 80)⟩,Z1819,(R Z2757 u38 38),Z3861⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4587 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1091,Z5613,Z1091,Z1091⟩,(R u45 Z2089 45),Z2998⟩,⟨⟨(R u14 Z258 14),Z4852,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1359 u92 92),Z5866,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u45 Z2395 45),Z3331⟩,⟨⟨(R Z483 u12 12),Z5292,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1565 29),(R (R Z7546 u44 44) u108 108),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2613 113),Z3619⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5430 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1851,Z2782,Z4036⟩⟩,⟨⟨⟨Z87,(R (R Z4719 u63 63) u127 127),Z87,Z87⟩,⟨(R Z1144 u88 88),(R (R Z5662 u63 63) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2179,(R Z3050 u127 127)⟩,⟨⟨Z317,(R (R Z4902 u63 63) u127 127),Z317,Z317⟩,⟨(R Z1411 u92 92),(R (R Z6825 u24 24) u88 88),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u49 Z2490 49),Z3417⟩,⟨⟨(R Z537 u12 12),(R (R Z5311 u63 63) u127 127),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R (R Z7667 u24 24) u44 44) u88 88) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2661,Z3708⟩,⟨⟨Z934,(R (R Z5463 u63 63) u127 127),Z934,Z934⟩,(R u102 Z1966 102),(R (R Z2862 u24 24) u64 64),Z4254⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4782,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1197 u88 88),(R (R Z5742 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2232,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u103 Z346 103),Z5220,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1474 29),(R (R Z7056 u24 24) u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2519 113),Z3488⟩,⟨⟨(R u76 Z593 76),Z5349,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1762,(R (R Z7800 u44 44) u108 108),Z1762,Z1762⟩,Z2677,Z3763⟩,⟨⟨Z986,Z5506,Z986,Z986⟩,(R u103 Z2022 103),(R u113 Z2928 113),(R (R Z4368 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4516,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1039 u92 92),(R (R Z5580 u63 63) u127 127),(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u103 Z2061 103),Z2985⟩,⟨⟨(R u76 Z187 76),(R (R Z4825 u63 63) u127 127),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u28 Z1323 28),Z5844,(R u28 Z1323 28),(R u28 Z1323 28)⟩,(R u45 Z2335 45),(R u128 (R Z3313 u127 127) 128)⟩,⟨⟨(R u65 Z434 65),Z5261,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1527 93),(R (R Z7341 u24 24) u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2574,Z3585⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z5414 u63 63) u127 127),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,Z1825,Z2769,Z3874⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4666,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1116 u24 24),(R (R Z5637 u63 63) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u109 Z2121 109),(R Z3022 u63 63)⟩,⟨⟨Z276,(R (R Z4858 u63 63) u127 127),Z276,Z276⟩,⟨(R u28 Z1369 28),(R (R Z5871 u63 63) u127 127),(R u28 Z1369 28),(R u28 Z1369 28)⟩,(R u109 Z2421 109),Z3339⟩,⟨⟨(R u76 Z499 76),(R (R Z5297 u63 63) u127 127),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1582 93),(R (R Z7576 u24 24) u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2617 113),Z3637⟩,⟨⟨Z907,Z5441,Z907,Z907⟩,Z1863,Z2817,(R (R Z4045 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4727 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z5699,Z1148,Z1148⟩,(R Z2184 u108 108),(R u28 Z3056 28)⟩,⟨⟨(R u103 Z330 103),Z5197,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u28 Z1418 28),(R (R Z6856 u44 44) u108 108),(R u28 Z1418 28),(R u28 Z1418 28)⟩,(R u113 Z2507 113),Z3451⟩,⟨⟨(R u76 Z543 76),Z5322,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1712,(R (R (R (R Z7671 u24 24) u44 44) u88 88) u108 108),Z1712,Z1712⟩,Z2665,Z3716⟩,⟨⟨Z960,Z5488,Z960,Z960⟩,(R u102 (R Z1971 u101 101) 102),Z2867,Z4302⟩⟩,⟨⟨⟨Z141,Z4792,Z141,Z141⟩,⟨(R u29 Z1255 29),(R (R Z5746 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R Z2237 u108 108),(R u128 Z3196 128)⟩,⟨⟨Z357,Z5228,Z357,Z357⟩,⟨(R u93 Z1486 93),(R (R Z7110 u24 24) u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2526 49),Z3503⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z5362 u63 63) u127 127),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1789,(R (R Z7830 u44 44) u108 108),Z1789,Z1789⟩,(R u49 Z2687 49),Z3797⟩,⟨⟨Z992,Z5519,Z992,Z992⟩,(R u103 (R Z2026 u101 101) 103),(R Z2942 u125 125),(R (R Z4420 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4542,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),Z5593,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u103 Z2066 103),Z2990⟩,⟨⟨(R u1 Z200 1),Z4836,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1350,(R (R Z5851 u63 63) u127 127),Z1350,Z1350⟩,(R u109 (R u102 Z2357 102) 109),Z3317⟩,⟨⟨(R u65 Z452 65),Z5265,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1533 93),(R (R Z7378 u44 44) u108 108),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2588 49),Z3594⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z5418,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,Z1834,Z2773,Z3878⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4692 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1121 u24 24),Z5645,(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2136,Z3033⟩,⟨⟨(R u102 Z289 102),Z4886,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1401,(R (R Z6736 u24 24) u88 88),Z1401,Z1401⟩,(R (R Z2457 u16 16) u44 44),Z3353⟩,⟨⟨(R Z510 u78 78),(R (R Z5302 u63 63) u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1604 u127 127),(R (R Z7613 u44 44) u108 108),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2646,Z3649⟩,⟨⟨Z923,Z5450,Z923,Z923⟩,(R Z1868 u108 108),(R u103 Z2829 103),Z4190⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4732 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,(R (R Z5707 u63 63) u127 127),Z1186,Z1186⟩,Z2189,(R u128 Z3079 128)⟩,⟨⟨(R u103 Z335 103),Z5206,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u28 Z1426 28),(R (R Z6889 u24 24) u88 88),(R u28 Z1426 28),(R u28 Z1426 28)⟩,(R u113 Z2511 113),Z3456⟩,⟨⟨(R u76 Z547 76),Z5330,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u102 Z1750 102),(R (R Z7678 u24 24) u88 88),(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2669,Z3738⟩,⟨⟨Z970,Z5496,Z970,Z970⟩,(R u102 (R Z1975 u101 101) 102),(R u128 Z2877 128),Z4317⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4800,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1286 93),(R (R Z5752 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2241,(R Z3209 u125 125)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5233,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7152 u44 44) u108 108),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u49 Z2531 49),Z3525⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z5372 u63 63) u127 127),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,(R u103 Z1798 103),(R u113 Z2720 113),Z3817⟩,⟨⟨Z999,(R (R Z5531 u63 63) u127 127),Z999,Z999⟩,Z2047,Z2953,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4549 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1077 93),Z5603,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u102 Z2072 102),Z2994⟩,⟨⟨(R (R Z244 u77 77) u101 101),Z4845,(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨(R Z1355 u92 92),(R (R Z5861 u63 63) u127 127),(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u109 (R u102 Z2363 102) 109),Z3323⟩,⟨⟨(R u14 Z466 14),Z5271,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1554 29),(R (R Z7506 u24 24) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2603 113),Z3614⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5424,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z1844 u44 44),(R u102 Z2777 102),Z3989⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4706 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1139,(R (R Z5651 u63 63) u127 127),Z1139,Z1139⟩,Z2161,Z3045⟩,⟨⟨Z302,(R (R Z4897 u63 63) u127 127),Z302,Z302⟩,⟨(R Z1407 u92 92),(R (R Z6806 u24 24) u88 88),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3393⟩,⟨⟨Z530,Z5307,Z530,Z530⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R (R (R Z7660 u24 24) u44 44) u88 88) u108 108),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,Z2653,Z3668⟩,⟨⟨Z930,Z5458,Z930,Z930⟩,(R u102 Z1962 102),Z2841,(R (R Z4249 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4773,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1192,Z5735,Z1192,Z1192⟩,(R Z2212 u44 44),(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R u103 Z342 103),Z5211,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u28 (R Z1437 u12 12) 28),(R (R Z6976 u24 24) u88 88),(R u28 (R Z1437 u12 12) 28),(R u28 (R Z1437 u12 12) 28)⟩,(R u113 Z2515 113),Z3463⟩,⟨⟨Z557,(R (R Z5339 u63 63) u127 127),Z557,Z557⟩,⟨Z1754,(R (R Z7769 u44 44) u108 108),Z1754,Z1754⟩,Z2673,Z3759⟩,⟨⟨Z981,Z5501,Z981,Z981⟩,(R u103 Z2012 103),(R u49 Z2902 49),Z4361⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4810,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u93 Z1299 93),(R (R Z5778 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R u128 Z3304 128)⟩,⟨⟨(R u80 Z381 80),Z5240,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z7235 u24 24) u88 88),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u113 Z2551 113),Z3536⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5381 u63 63) u127 127),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,(R u103 Z1809 103),Z2738,Z3840⟩,⟨⟨(R u28 Z1009 28),(R (R Z5541 u63 63) u127 127),(R u28 Z1009 28),(R u28 Z1009 28)⟩,(R (R Z2051 u38 38) u39 39),Z2964,(R (R Z4468 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27183 ok27183)
