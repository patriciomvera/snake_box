import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s16565 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 7822230220953321111580) (lf 548871) (lf 548871)) (node (lf 64325255864341) (lf 127555697705016) (lf 64325255864341) (lf 64325255864341)) (lf 1843421) (lf 878307490117713936)) (node (node (lf 86321394720907) (lf 7896125292435443646508) (lf 86321394720907) (lf 86321394720907)) (lf 1548349) (lf 13282128667113555558440) (lf 1008898681950724136)) (node (node (lf 819738705199775878) (lf 7822338327135587500096) (lf 819738705199775878) (lf 819738705199775878)) (lf 40136939708425) (lf 16376365244) (lf 1008923977362178134)) (node (node (lf 57727112224777) (lf 91268860657676) (lf 57727112224777) (lf 57727112224777)) (lf 123159329734800) (lf 3473723) (lf 8264898033328603856920))) (node (node (node (lf 7158066364012550996100) (lf 7896125283639350624284) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 93694038668630720082395158) (lf 130857453863016) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15101321425) (lf 878300893584719896)) (node (node (lf 385039) (lf 7896026214343152943150) (lf 385039) (lf 385039)) (lf 1548445) (lf 1957999) (lf 1008913530592428078)) (node (node (lf 10268876937) (lf 6051198663690790535176) (lf 10268876937) (lf 10268876937)) (lf 14027399305) (lf 3293449) (lf 6420223621556246741008)) (node (node (lf 11068532865973856059404) (lf 8707908115977032499214) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 14295802005) (lf 3539277) (lf 8264925054926368129048))) (node (node (node (lf 2617319431) (lf 8264961092519480180776) (lf 2617319431) (lf 2617319431)) (node (lf 35737953558569) (lf 127554355527716) (lf 35737953558569) (lf 35737953558569)) (lf 1925283) (lf 774708756574732316)) (node (node (lf 14026940557) (lf 7527091336166825705524) (lf 14026940557) (lf 14026940557)) (lf 1441187619047702584) (lf 16443662517) (lf 954870335600754742)) (node (node (lf 319523) (lf 114358336749576) (lf 319523) (lf 319523)) (lf 130305886871693) (lf 3359007) (lf 7084360451406527102992)) (node (node (lf 16040452263) (lf 7231952420594004721684) (lf 16040452263) (lf 16040452263)) (lf 15101255893) (lf 3440987) (lf 7822320290746845429784))) (node (node (node (lf 79791760605869319544422404) (lf 7527082324569524437036) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12416622745) (lf 9076689904751377694788) (lf 12416622745) (lf 12416622745)) (lf 16443547813) (lf 918820090991370268)) (node (node (lf 117110136316053) (lf 7379562420672666271798) (lf 117110136316053) (lf 117110136316053)) (lf 8412670172896167502018) (lf 16577781943) (lf 1008913531800387648)) (node (node (lf 30239724216359) (lf 8707745983091911983112) (lf 30239724216359) (lf 30239724216359)) (lf 663629) (lf 3440941) (lf 8265060158517142978576)) (node (node (lf 105564794618000) (lf 114359276273686) (lf 105564794618000) (lf 105564794618000)) (lf 190221686292554) (lf 3449251) (lf 7084324429206577840156)))) (node (node (node (node (lf 1204357) (lf 7896026204447548293148) (lf 1204357) (lf 1204357)) (node (lf 93091568025198314593222676) (lf 127556503011396) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 1810637) (lf 954842291477438480)) (node (node (lf 112711552868493) (lf 8265105209906579554348) (lf 112711552868493) (lf 112711552868493)) (lf 4094074925) (lf 15906726059) (lf 918828892922937388)) (node (node (lf 963870385950048390) (lf 8265096213702441074752) (lf 963870385950048390) (lf 963870385950048390)) (lf 57729796874309) (lf 16510730462) (lf 7895891089861657165840)) (node (node (lf 128104447385737) (lf 130851279847436) (lf 128104447385737) (lf 128104447385737)) (lf 16309199059) (lf 3440961) (lf 7084324427007554584600))) (node (node (node (lf 4630585349) (lf 8265105201110486532124) (lf 4630585349) (lf 4630585349)) (node (lf 105015777091751) (lf 1933420) (lf 105015777091751) (lf 105015777091751)) (lf 942147) (lf 878307490654584856)) (node (node (lf 95667176464518) (lf 7822284274044454305838) (lf 95667176464518) (lf 95667176464518)) (lf 532543) (lf 131407344877742) (lf 878307492533633076)) (node (node (lf 1279072875734867988) (lf 8559955857719852957704) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 15772262603) (lf 3490065) (lf 6420241635954756255760)) (node (node (lf 12684992677) (lf 82473304375316) (lf 12684992677) (lf 12684992677)) (lf 47834326425623) (lf 3375445) (lf 7527082313574408159256))) (node (node (node (lf 10134560903) (lf 7896125290236420390952) (lf 10134560903) (lf 10134560903)) (node (lf 35737953542169) (lf 7305793449980110340134) (lf 35737953542169) (lf 35737953542169)) (lf 1876069) (lf 810737553593761820)) (node (node (lf 1543675923) (lf 7527136372163099492404) (lf 1543675923) (lf 1543675923)) (lf 175926223011896) (lf 2007221) (lf 1008913531129298998)) (node (node (lf 1466531) (lf 1114120) (lf 1466531) (lf 1466531)) (lf 130305886822541) (lf 3490079) (lf 7084369458605781860368)) (node (node (lf 11745468585) (lf 8707908119275567382548) (lf 11745468585) (lf 11745468585)) (lf 15101255833) (lf 3375457) (lf 7896161310237346398232))) (node (node (node (lf 6198790635083801870468) (lf 7379517379178834346028) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7084382990303170461848) (lf 8707908145663846449220) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 7986798631) (lf 963859940924637212)) (node (node (lf 7822230220957885309074) (lf 8265006136212335362102) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 8412670172895966150788) (lf 2023669) (lf 1008916280780783688)) (node (node (lf 100616656707719) (lf 108860778528776) (lf 100616656707719) (lf 100616656707719)) (lf 5436416017) (lf 3408175) (lf 6346382606463792283672)) (node (node (lf 3691421747) (lf 107763145932836) (lf 3691421747) (lf 3691421747)) (lf 1827027) (lf 3383707) (lf 8264916049926136627228)))) (node (node (node (node (lf 1204359) (lf 7822284264148849655836) (lf 1204359) (lf 1204359)) (node (lf 9002857885867424759972) (lf 114362497499206) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1843423) (lf 1008885487811190800)) (node (node (lf 7526974222789667537028) (lf 7527082325669036064814) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 12953559213) (lf 7315497005) (lf 1008913530458210348)) (node (node (lf 31337759301641) (lf 7896161336625625464904) (lf 31337759301641) (lf 31337759301641)) (lf 12101424440460528091144) (lf 135255903944894) (lf 6420169578360718196752)) (node (node (lf 15772016811) (lf 101164599672846) (lf 15772016811) (lf 15772016811)) (lf 1744981) (lf 3547567) (lf 8264916047727113371672))) (node (node (node (lf 11074117765) (lf 7379481348182792060968) (lf 11074117765) (lf 11074117765)) (node (lf 9076653869361651925142) (lf 6789149506826970382372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1876163) (lf 954846689523949592)) (node (node (lf 44531361898509) (lf 7822320302841473335342) (lf 44531361898509) (lf 44531361898509)) (lf 12953575607) (lf 202317388120144) (lf 954862082686738484)) (node (node (lf 120958896808084) (lf 7674521149379438624776) (lf 120958896808084) (lf 120958896808084)) (lf 51132458639373) (lf 3424537) (lf 7527046280379342618640)) (node (node (lf 8707709974640019669132) (lf 107762072190996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1540295949585891350) (lf 3539285) (lf 7527091320773662916632))) (node (node (node (lf 13356032135) (lf 6715398563727063498796) (lf 13356032135) (lf 13356032135)) (node (lf 106115288719513) (lf 7305793459875714990136) (lf 106115288719513) (lf 106115288719513)) (lf 6778560549) (lf 819740898585133084)) (node (node (lf 1220629) (lf 7527172400960118521908) (lf 1220629) (lf 1220629)) (lf 614467) (lf 16443416757) (lf 918839882200670272)) (node (node (lf 88255274378863047984037892) (lf 8707601867903835865096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8707854109071898083468) (lf 3309861) (lf 7379562399781945344016)) (node (node (lf 11745435793) (lf 1228822) (lf 11745435793) (lf 11745435793)) (lf 15101239449) (lf 3490145) (lf 6641584557038233780252))) (node (node (node (lf 1006739467) (lf 7379562415175108132908) (lf 1006739467) (lf 1006739467)) (node (lf 417835) (lf 114362497499206) (lf 417835) (lf 417835)) (lf 15638257831) (lf 1008892084880957468)) (node (node (lf 1237015) (lf 7896125297933001785398) (lf 1237015) (lf 1237015)) (lf 1035945575462789314) (lf 2007273) (lf 1008918479804039244)) (node (node (lf 31338833174565) (lf 8707908112678497615880) (lf 31338833174565) (lf 31338833174565)) (lf 6510223437) (lf 3375413) (lf 7379400274593406222360)) (node (node (lf 12282388627) (lf 1343524) (lf 12282388627) (lf 12282388627)) (lf 6510321749) (lf 774708755769425936) (lf 7379481341585722294300)))) (node (node (node (node (lf 1335435) (lf 7822320292945868685340) (lf 1335435) (lf 1335435)) (node (lf 9002857885867424645268) (lf 129756331606096) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 193520556802128) (lf 878287699444989976)) (node (node (lf 1171471) (lf 7084369475098456277038) (lf 1171471) (lf 1171471)) (lf 12685058205) (lf 15906676909) (lf 918829992434565166)) (node (node (lf 10268893333) (lf 5460866824533992112136) (lf 10268893333) (lf 10268893333)) (lf 13490512009) (lf 3482023) (lf 7526974222785304559632)) (node (node (lf 59926403915789) (lf 130851414065166) (lf 59926403915789) (lf 59926403915789)) (lf 12544200348022960848916) (lf 3457353) (lf 7379481339386699038744))) (node (node (node (lf 13221798021) (lf 7822230227550390878248) (lf 13221798021) (lf 13221798021)) (node (lf 1515577) (lf 8560118002699601379364) (lf 1515577) (lf 1515577)) (lf 1892547) (lf 1008889885857701912)) (node (node (lf 1225023080250834952) (lf 8265096203806836424750) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 1564855) (lf 1108019665060905138) (lf 1008913530995081268)) (node (node (lf 19193643030) (lf 91268592222216) (lf 19193643030) (lf 19193643030)) (lf 100344827939109294114947084) (lf 3440925) (lf 6715398548333900709904)) (node (node (lf 11142328850567594852366) (lf 129752305074196) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 14967038103) (lf 3473751) (lf 7527136356769936703512))) (node (node (node (lf 40134926016521) (lf 7895990184446622285868) (lf 40134926016521) (lf 40134926016521)) (node (lf 106115288703129) (lf 127555697705016) (lf 106115288703129) (lf 106115288703129)) (lf 16443613413) (lf 878307490923020316)) (node (node (lf 46732801187861) (lf 8265060178308352278580) (lf 46732801187861) (lf 46732801187861)) (lf 1663171) (lf 16577880247) (lf 963875879145463872)) (node (node (lf 8412526040113757855906) (lf 8560117987306438590472) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1504262754050588686) (lf 3309863) (lf 7527172381168909221904)) (node (node (lf 12953428113) (lf 107762206408726) (lf 12953428113) (lf 12953428113)) (lf 15101141145) (lf 3285391) (lf 8264898035527627112476))) (node (node (node (lf 24740957921293) (lf 8265006130714777223212) (lf 24740957921293) (lf 24740957921293)) (node (lf 1548459) (lf 8781713156148537688168) (lf 1548459) (lf 1548459)) (lf 16577781959) (lf 878307491728326696)) (node (node (lf 5838921751) (lf 7527172407557188288576) (lf 5838921751) (lf 5838921751)) (lf 1035945575395639430) (lf 16443613405) (lf 1008922871206674499)) (node (node (lf 57728185999399) (lf 6051171644292049518604) (lf 57728185999399) (lf 57728185999399)) (lf 123709085556881) (lf 3506485) (lf 6641584554839210524696)) (node (node (lf 29140480991253) (lf 130853024677926) (lf 29140480991253) (lf 29140480991253)) (lf 6241820701) (lf 819734301515366416) (lf 8264925057125391384604))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7896017197248293535772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93089501971846011145191444) (lf 1507384) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15101304989) (lf 900809545336029200)) (node (node (lf 86321394720901) (lf 8265060173910305767468) (lf 86321394720901) (lf 86321394720901)) (lf 4362575925) (lf 15638241449) (lf 1008913530189774888)) (node (node (lf 963853893275631750) (lf 7896125303430559924288) (lf 963853893275631750) (lf 963853893275631750)) (lf 57729796874311) (lf 15839494332) (lf 5756068777307456864272)) (node (node (lf 57728185999369) (lf 101164465455116) (lf 57728185999369) (lf 57728185999369)) (lf 123159329702032) (lf 3350935) (lf 6420241640352802766872))) (node (node (node (lf 872488965) (lf 8265060165114212745244) (lf 872488965) (lf 872488965)) (node (lf 93696104730989123407855638) (lf 1900648) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15101305041) (lf 819738699561877528)) (node (node (lf 783705509597364358) (lf 8264961095818015064110) (lf 783705509597364358) (lf 783705509597364358)) (lf 1564735) (lf 909359) (lf 878301994975412276)) (node (node (lf 1286173) (lf 6789068426640514777096) (lf 1286173) (lf 1286173)) (lf 8560226109437932765320) (lf 3326217) (lf 7527028265980833103888)) (node (node (lf 11068532865973856010252) (lf 82473304375316) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 134704470204565) (lf 3359055) (lf 6715425574329711493144))) (node (node (node (lf 4764803079) (lf 7527136365566029725736) (lf 4764803079) (lf 4764803079)) (node (lf 35737953558553) (lf 8560118003799113007142) (lf 35737953558553) (lf 35737953558553)) (lf 1990851) (lf 774704902311346204)) (node (node (lf 14026940553) (lf 7896026217641687826484) (lf 14026940553) (lf 14026940553)) (lf 1441187619047702584) (lf 16443662549) (lf 963877534855512118)) (node (node (lf 1351843) (lf 127552476479496) (lf 1351843) (lf 1351843)) (lf 130306155323589) (lf 3408159) (lf 7379508356586416799760)) (node (node (lf 16040452239) (lf 7674737328758622568468) (lf 16040452239) (lf 16040452239)) (lf 1761493) (lf 3473755) (lf 7822338305145354944536))) (node (node (node (lf 84122371432583) (lf 7822230229749414133804) (lf 84122371432583) (lf 84122371432583)) (node (lf 12953526441) (lf 108864805060676) (lf 12953526441) (lf 12953526441)) (lf 15369543845) (lf 954852741669879836)) (node (node (lf 117110136348821) (lf 7527136373262611120182) (lf 117110136348821) (lf 117110136348821)) (lf 7822338331541218279556) (lf 16577880279) (lf 954873083104755784)) (node (node (lf 88859811120682653817520134) (lf 107761266884616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 5436448785) (lf 3457325) (lf 7896161305839299887120)) (node (node (lf 105564794585232) (lf 8707908120375079010326) (lf 105564794585232) (lf 105564794585232)) (lf 1827037) (lf 3187075) (lf 7379472334386467536924)))) (node (node (node (node (lf 1335429) (lf 8264961085922410414108) (lf 1335429) (lf 1335429)) (node (lf 134702322573461) (lf 129755526299716) (lf 134702322573461) (lf 134702322573461)) (lf 14832738461) (lf 963859940119330832)) (node (node (lf 112710479093893) (lf 6715425586424339398702) (lf 112710479093893) (lf 112710479093893)) (lf 4094074909) (lf 16040943819) (lf 963864884029186092)) (node (node (lf 1253401) (lf 8265105220901695832128) (lf 1253401) (lf 1253401)) (lf 44535120437257) (lf 16510730430) (lf 8264825971336519286800)) (node (node (lf 8560118005452542083208) (lf 1146892) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 16309215443) (lf 3473729) (lf 7379472332187444281368))) (node (node (node (lf 4630814725) (lf 7527046293573482151976) (lf 4630814725) (lf 4630814725)) (node (lf 135802505339063) (lf 1949806) (lf 135802505339063) (lf 135802505339063)) (lf 1892581) (lf 900809545872900120)) (node (node (lf 95667109314694) (lf 7896071250339426730030) (lf 95667109314694) (lf 95667109314694)) (lf 4228309039) (lf 7449976937) (lf 900818892459933748)) (node (node (lf 1279072875734867980) (lf 9002677715489687502856) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 1053954476615417994) (lf 3522833) (lf 6641602564839673528336)) (node (node (lf 11611185293) (lf 90169885884436) (lf 11611185293) (lf 11611185293)) (lf 65426780905495) (lf 3391829) (lf 7896017195049270280216))) (node (node (node (lf 13355786375) (lf 8265060171711282511912) (lf 13355786375) (lf 13355786375)) (node (lf 31339638497305) (lf 8707800042780114944038) (lf 31339638497305) (lf 31339638497305)) (lf 7047258181) (lf 810733699330375708)) (node (node (lf 10134659219) (lf 7822284277342989189172) (lf 10134659219) (lf 10134659219)) (lf 106115624304824) (lf 16443547861) (lf 900825483422752832)) (node (node (lf 29140078370853) (lf 6125057697579801018376) (lf 29140078370853) (lf 29140078370853)) (lf 8117504253868195217548) (lf 3522847) (lf 7379517363785671557136)) (node (node (lf 12953444525) (lf 101165136543766) (lf 12953444525) (lf 12953444525)) (lf 1761481) (lf 3408225) (lf 8265096191712208519192))) (node (node (node (lf 7379382255801213173892) (lf 7527091331768779194412) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 516157) (lf 129755526299716) (lf 516157) (lf 516157)) (lf 6912794663) (lf 963856087936163868)) (node (node (lf 7822230218758660702340) (lf 7527172402059630149686) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1630279) (lf 16577896633) (lf 954875276826345539)) (node (node (lf 8486322024707362447522) (lf 8560226073697495678984) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 794705) (lf 3457327) (lf 6420169582758764707864)) (node (node (lf 12282405043) (lf 114360215797796) (lf 12282405043) (lf 12282405043)) (lf 1827019) (lf 684626312694005776) (lf 6641611578635998052380)))) (node (node (node (node (lf 1335431) (lf 7896071240443822080028) (lf 1335431) (lf 1335431)) (node (lf 9002857885867424759956) (lf 127556637229126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1827031) (lf 1008913528579162128)) (node (node (lf 7527046280383705464964) (lf 7822230230848925761582) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12953559197) (lf 15906726093) (lf 819750800632234030)) (node (node (lf 31337759285257) (lf 7896161338824648720460) (lf 31337759285257) (lf 31337759285257)) (lf 12101532530700077023240) (lf 3195139) (lf 6715317483540607893520)) (node (node (lf 8633859947400709554314) (lf 107761669537806) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 46734814781461) (lf 3195205) (lf 6641611576436974796824))) (node (node (node (lf 13221601413) (lf 8264925063722461151272) (lf 13221601413) (lf 13221601413)) (node (lf 9076626847213796245654) (lf 8560036937906308562980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1876131) (lf 963859940656201752)) (node (node (lf 44531361898505) (lf 7822338317239982850094) (lf 44531361898505) (lf 44531361898505)) (lf 12953575599) (lf 16577896691) (lf 954870335466537012)) (node (node (lf 120958896808076) (lf 8559964864919107715080) (lf 120958896808076) (lf 120958896808076)) (lf 59928551661581) (lf 3522841) (lf 7895981161854204739600)) (node (node (lf 1433647) (lf 108861583835156) (lf 1433647) (lf 1433647)) (lf 14430134471) (lf 3359063) (lf 7896026202248525037592))) (node (node (node (lf 40134925950981) (lf 7084333445201925619756) (lf 40134925950981) (lf 40134925950981)) (node (lf 12953526455) (lf 8560181064089500958776) (lf 12953526455) (lf 12953526455)) (lf 15906709733) (lf 878301993364799516)) (node (node (lf 29139004497941) (lf 7822320306140008218676) (lf 29139004497941) (lf 29139004497941)) (lf 680003) (lf 2023543) (lf 918841539252813888)) (node (node (lf 88255274414891845003001860) (lf 6789149491433807593480) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 5033746447) (lf 3162407) (lf 7527136352371890192400)) (node (node (lf 12953444497) (lf 101165136543766) (lf 12953444497) (lf 12953444497)) (lf 14295834777) (lf 3514795) (lf 7084306414808068325404))) (node (node (node (lf 11476770955) (lf 7527136367765052981292) (lf 11476770955) (lf 11476770955)) (node (lf 1414164371881738282) (lf 8707908146763358076998) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 16577847527) (lf 1008913529384468508)) (node (node (lf 3691192343) (lf 8265060179407863906358) (lf 3691192343) (lf 3691192343)) (lf 963880284776317062) (lf 2007225) (lf 963886879429279828)) (node (node (lf 22542605918217) (lf 129751499767816) (lf 22542605918217) (lf 22542605918217)) (lf 53331750395921) (lf 3391797) (lf 7526974227183351070744)) (node (node (lf 16308953267) (lf 101166210285606) (lf 16308953267) (lf 16308953267)) (lf 6510321741) (lf 783705504496336912) (lf 7527055294175667142684)))) (node (node (node (node (lf 1597579) (lf 7896107269240841109532) (lf 1597579) (lf 1597579)) (node (lf 65424767508519) (lf 130855843250256) (lf 65424767508519) (lf 65424767508519)) (lf 23623114844) (lf 878294296514854936)) (node (node (lf 3154255887) (lf 7379517380278345973806) (lf 3154255887) (lf 3154255887)) (lf 1548469) (lf 130307497500845) (lf 963865988708352046)) (node (node (lf 101715094462601) (lf 76974940848136) (lf 101715094462601) (lf 101715094462601)) (lf 14027399365) (lf 3514795) (lf 7822122127965194256400)) (node (node (lf 11068316684945203691532) (lf 135249460641806) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 12544308438262509879316) (lf 3391821) (lf 7527055291976643887128))) (node (node (node (lf 1105927) (lf 8264952085320225423400) (lf 1105927) (lf 1105927)) (node (lf 35737953558581) (lf 101166076067876) (lf 35737953558581) (lf 35737953558581)) (lf 1892515) (lf 1008913529116033048)) (node (node (lf 9731956873) (lf 8265105211006091182126) (lf 9731956873) (lf 9731956873)) (lf 1564847) (lf 2007157) (lf 864791188510081078)) (node (node (lf 19193643022) (lf 101164197019656) (lf 19193643022) (lf 19193643022)) (lf 114912724082885) (lf 3473693) (lf 7084333429808762830864)) (node (node (lf 11142328850567594819598) (lf 1212436) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 16577650887) (lf 3539287) (lf 7822284261949826400280))) (node (node (node (lf 40134926082057) (lf 8264925065921484406828) (lf 40134926082057) (lf 40134926082057)) (node (lf 12953526453) (lf 7674737355146901635140) (lf 12953526453) (lf 12953526453)) (lf 15906676933) (lf 900809546141335580)) (node (node (lf 86321931657363) (lf 7896161325630509187124) (lf 86321931657363) (lf 86321931657363)) (lf 1728707) (lf 2023655) (lf 963877535526600768)) (node (node (lf 8412490009117514285188) (lf 8707691939896383438856) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1504262754050555918) (lf 3326247) (lf 8265042144118633463824)) (node (node (lf 12953395345) (lf 108861718052886) (lf 12953395345) (lf 12953395345)) (lf 1843353) (lf 3457393) (lf 6420241642551826022428))) (node (node (node (lf 42333143965709) (lf 7527172396562072010796) (lf 42333143965709) (lf 42333143965709)) (lf 1564851) (lf 15503777959) (lf 954870334661230632)) (node (node (lf 84023517546404981246148614) (lf 7822320312737077985344) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1646665) (lf 16443613373) (lf 1008922877850550356)) (node (node (lf 57727112241161) (lf 81373255860236) (lf 57727112241161) (lf 57727112241161)) (lf 123709085524113) (lf 3424567) (lf 6715371531134182948888)) (node (node (lf 64324987412517) (lf 1359910) (lf 64324987412517) (lf 64324987412517)) (lf 6241755165) (lf 878301992559493136) (lf 7084360458003596869660))))) (node (node (node (node (node (lf 1106053) (lf 8264952078723155656732) (lf 1106053) (lf 1106053)) (node (lf 93091568025198314593337380) (lf 108864805060676) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1810645) (lf 900799095143686160)) (node (node (lf 95118293082253) (lf 7896161321232462676012) (lf 95118293082253) (lf 95118293082253)) (lf 4362575917) (lf 1049465172316979368) (lf 819749701120606252)) (node (node (lf 963870386017198226) (lf 8265060184905422045248) (lf 963870386017198226) (lf 963870386017198226)) (lf 44535120453641) (lf 134156258083004) (lf 6420151563962208682000)) (node (node (lf 15637749927) (lf 114358605185036) (lf 15637749927) (lf 15637749927)) (lf 5839167571) (lf 3375425) (lf 6641602569237720039448))) (node (node (node (lf 1409359877) (lf 7896161312436369653788) (lf 1409359877) (lf 1409359877)) (node (lf 101717107957927) (lf 130857722298476) (lf 101717107957927) (lf 101717107957927)) (lf 123709958095056) (lf 878301993096364056)) (node (node (lf 79174434898054) (lf 7379562416274619760686) (lf 79174434898054) (lf 79174434898054)) (lf 4362592311) (lf 16040943791) (lf 864790095440904244)) (node (node (lf 1279055281468375052) (lf 7231790284410349322248) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 1663051) (lf 3408145) (lf 7895963147455695224848)) (node (node (lf 11611234469) (lf 6789077440436839301140) (lf 11611234469) (lf 11611234469)) (lf 9003002017000365523092) (lf 3457359) (lf 7084360455804573614104))) (node (node (node (lf 2617434119) (lf 7896071247040891846696) (lf 2617434119) (lf 2617434119)) (node (lf 31339772715033) (lf 8707691956389057855526) (lf 31339772715033) (lf 31339772715033)) (lf 1990819) (lf 783715955829489692)) (node (node (lf 936828446616682632) (lf 8264961099116549947444) (lf 936828446616682632) (lf 936828446616682632)) (lf 175926223028284) (lf 2007269) (lf 1008906383028650038)) (node (node (lf 1368227) (lf 129751499767816) (lf 1368227) (lf 1368227)) (lf 130306155323533) (lf 3440927) (lf 7896017190651223769104)) (node (node (lf 131403384971431) (lf 8560181044298291658772) (lf 131403384971431) (lf 131403384971431)) (lf 14430150809) (lf 3490139) (lf 7896125281440327368728))) (node (node (node (lf 92919001391241) (lf 8264952087519248678956) (lf 92919001391241) (lf 92919001391241)) (node (lf 12953526425) (lf 8560226106682844512324) (lf 12953526425) (lf 12953526425)) (lf 1892455) (lf 954848888547205148)) (node (node (lf 6641530511650192507012) (lf 7822284278442500816950) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8412634141899923931268) (lf 16577781975) (lf 954873085252239432)) (node (node (lf 88859811120685952352403462) (lf 7674737322161552801800) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6510223433) (lf 3506477) (lf 8265096187314162008080)) (node (node (lf 105564660367504) (lf 91270471270436) (lf 105564660367504) (lf 105564660367504)) (lf 1810643) (lf 3219847) (lf 7822194192156302082076)))) (node (node (node (node (lf 1597573) (lf 7379562406379015110684) (lf 1597573) (lf 1597573)) (node (lf 101716973625493) (lf 130855037943876) (lf 101716973625493) (lf 101716973625493)) (lf 1810589) (lf 963877532305375248)) (node (node (lf 112711552966797) (lf 7084360467899201519662) (lf 112711552966797) (lf 112711552966797)) (lf 4094009373) (lf 1071986469458493610) (lf 1008900885470511148)) (node (node (lf 13745439023113) (lf 7822338331533634011208) (lf 13745439023113) (lf 13745439023113)) (lf 57729259970569) (lf 16510599358) (lf 6198808649475800924176)) (node (node (lf 3154485291) (lf 8707908114877520871436) (lf 3154485291) (lf 3154485291)) (lf 14430134419) (lf 3506497) (lf 7527046284777389129752))) (node (node (node (lf 13221568645) (lf 8264916056523206393896) (lf 13221568645) (lf 13221568645)) (node (lf 101717107859607) (lf 1998964) (lf 101717107859607) (lf 101717107859607)) (lf 1925349) (lf 918817891968114712)) (node (node (lf 1187857) (lf 8265006131814288850990) (lf 1187857) (lf 1187857)) (lf 516151) (lf 202317522370640) (lf 900827139937992756)) (node (node (lf 10478164998020038557708) (lf 81372987424776) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 1679437) (lf 3277079) (lf 7084324422609508073488)) (node (node (lf 15906218149) (lf 91269397528596) (lf 15906218149) (lf 15906218149)) (lf 1540295949585891398) (lf 3424597) (lf 7084369463003828371480))) (node (node (node (lf 13355835527) (lf 7896161319033439420456) (lf 13355835527) (lf 13355835527)) (node (lf 35737953443865) (lf 8707908129171172032550) (lf 35737953443865) (lf 35737953443865)) (lf 7047258149) (lf 878300893853155356)) (node (node (lf 12013707411) (lf 7896071253637961613364) (lf 12013707411) (lf 12013707411)) (lf 565315) (lf 16443547829) (lf 900827140743299136)) (node (node (lf 29140078338053) (lf 6789140484234552836104) (lf 29140078338053) (lf 29140078338053)) (lf 8707800064226900869260) (lf 3178789) (lf 7896026197850478526480)) (node (node (lf 11745468561) (lf 127553416003606) (lf 11745468561) (lf 11745468561)) (lf 1761433) (lf 3440993) (lf 8265105198911463276568))) (node (node (node (lf 7379454317793767399558) (lf 7896026213243641315372) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 499755) (lf 8560226107782356140102) (lf 499755) (lf 499755)) (lf 16040927463) (lf 963877533110681628)) (node (node (lf 7822230220957683957892) (lf 7896107283534492270646) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 5839069255) (lf 2023657) (lf 963882476215304259)) (node (node (lf 8486285992611741450374) (lf 8707800026287440527368) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6510223377) (lf 3506479) (lf 6715317487938654404632)) (node (node (lf 12148170899) (lf 127554355527716) (lf 12148170899) (lf 12148170899)) (lf 122060556353738) (lf 734172510832263184) (lf 6715398554930970476572)))) (node (node (node (node (lf 1597575) (lf 8265006121918684200988) (lf 1597575) (lf 1597575)) (node (lf 9002839869819446395028) (lf 1622086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1843297) (lf 734172511369134104)) (node (node (lf 7527046286980976582794) (lf 7896017207143898185774) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 1581245) (lf 15906726061) (lf 878301994572759086)) (node (node (lf 1261038683667218452) (lf 8265096220299510841420) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 13490512069) (lf 3219847) (lf 7084252365015470014480)) (node (node (lf 1417261) (lf 114358739402766) (lf 1417261) (lf 1417261)) (lf 64327135043605) (lf 3293509) (lf 6715398552731947221016))) (node (node (node (lf 11074183301) (lf 7084360464600666636328) (lf 11074183301) (lf 11074183301)) (node (lf 9076653869361651826838) (lf 8707610890496253411364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1925351) (lf 963877532842246168)) (node (node (lf 1225023080250851340) (lf 7896125293534955274286) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 1581247) (lf 16443662515) (lf 963877534721294388)) (node (node (lf 990895282651824268) (lf 82472499068936) (lf 990895282651824268) (lf 990895282651824268)) (lf 100344827939109294114947140) (lf 3375389) (lf 8264916043329066860560)) (node (node (lf 61026049777679) (lf 114359142055956) (lf 61026049777679) (lf 61026049777679)) (lf 14430134423) (lf 3408215) (lf 8264961083723387158552))) (node (node (node (lf 22541666230281) (lf 7527055302971760164908) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416639145) (lf 114361557975096) (lf 12416639145) (lf 12416639145)) (lf 15638241477) (lf 864780749122306076)) (node (node (lf 46731190542357) (lf 7822338320538517733428) (lf 46731190542357) (lf 46731190542357)) (lf 1614019) (lf 1684411689229664342) (lf 954868679756505152)) (node (node (lf 99517413531813) (lf 8560036922513145774088) (lf 99517413531813) (lf 99517413531813)) (lf 1504262754050588742) (lf 3211559) (lf 7896071233846752313360)) (node (node (lf 12953428137) (lf 7674728322658879438870) (lf 12953428137) (lf 12953428137)) (lf 1745049) (lf 3539297) (lf 7822176177757792567324))) (node (node (node (lf 13624254603) (lf 7822284272944942678060) (lf 13624254603) (lf 13624254603)) (node (lf 1564861) (lf 129755660517446) (lf 1564861) (lf 1564861)) (lf 16040911047) (lf 878300894658461736)) (node (node (lf 5838675991) (lf 7896161326730020814902) (lf 5838675991) (lf 5838675991)) (lf 1035937878814244998) (lf 1908921) (lf 963886874261880899)) (node (node (lf 57727112241189) (lf 130851011411976) (lf 57727112241189) (lf 57727112241189)) (lf 5436448785) (lf 3424565) (lf 7895909108658213191704)) (node (node (lf 8929043885775664726162) (lf 107763280150566) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 6510321693) (lf 810737552788455440) (lf 7822203199355556839452)))) (node (node (node (node (lf 1335443) (lf 8265042150715703230492) (lf 1335443) (lf 1335443)) (node (lf 65424767508503) (lf 1704016) (lf 65424767508503) (lf 65424767508503)) (lf 193520556802128) (lf 783715955561054232)) (node (node (lf 139279) (lf 7527091332868290822190) (lf 139279) (lf 139279)) (lf 12684992669) (lf 15906480301) (lf 1008901984982138926)) (node (node (lf 10268893321) (lf 78074452492296) (lf 10268893321) (lf 10268893321)) (lf 13490495625) (lf 3547567) (lf 7895909104260166680592)) (node (node (lf 11068532865973856059428) (lf 1163278) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 14295916741) (lf 3457357) (lf 7822203197156533583896))) (node (node (node (lf 1006706695) (lf 7084369471799921393704) (lf 1006706695) (lf 1006706695)) (node (lf 31339772813353) (lf 8560181053094384680996) (lf 31339772813353) (lf 31339772813353)) (lf 1990891) (lf 756694358065217564)) (node (node (lf 14026940559) (lf 7084369478396991160372) (lf 14026940559) (lf 14026940559)) (lf 1581121) (lf 2007283) (lf 878307492667850806)) (node (node (lf 157234323701774) (lf 107761266884616) (lf 157234323701774) (lf 157234323701774)) (lf 130306155323595) (lf 3490077) (lf 7895990169053459496976)) (node (node (lf 11745452175) (lf 8781388850795878055956) (lf 11745452175) (lf 11745452175)) (lf 14430036119) (lf 3359067) (lf 7896071238244798824472))) (node (node (node (lf 79790579942186610048679940) (lf 7084360466799689891884) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716973658265) (lf 8560181070686570725444) (lf 101716973658265) (lf 101716973658265)) (lf 15906676901) (lf 900827138327379996)) (node (node (lf 99516339658901) (lf 8265096207105371308084) (lf 99516339658901) (lf 99516339658901)) (lf 97926681079912863791333380) (lf 2023639) (lf 1008911880586788928)) (node (node (lf 8412526037914533249156) (lf 101164197019656) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1712209) (lf 3375405) (lf 7822338300747308433424)) (node (node (lf 105564794618024) (lf 8560226081394077073430) (lf 105564794618024) (lf 105564794618024)) (lf 1646745) (lf 3482023) (lf 6641602571436743295004))) (node (node (node (lf 42334217707533) (lf 7822320301741961707564) (lf 42334217707533) (lf 42334217707533)) (lf 1466539) (lf 1908841) (lf 963877533915988008)) (node (node (lf 100615582834835) (lf 7896107289032050409536) (lf 100615582834835) (lf 100615582834835)) (lf 44535120453701) (lf 16376496348) (lf 1008923975214694486)) (node (node (lf 31338833158153) (lf 81373255860236) (lf 31338833158153) (lf 31338833158153)) (lf 123159329734856) (lf 3473719) (lf 7084306412609045069848)) (node (node (lf 31339638464533) (lf 107764488110136) (lf 31339638464533) (lf 31339638464533)) (lf 15101305045) (lf 864780748316999696) (lf 7379508363183486566428))))) (node (node (node (node (node (lf 1138821) (lf 7084369465202851627036) (lf 1138821) (lf 1138821)) (node (lf 93091568025198314593337364) (lf 114362363281476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14832803997) (lf 900827137522073616)) (node (node (lf 112710479126669) (lf 8265096202707324796972) (lf 112710479126669) (lf 112710479126669)) (lf 4362575901) (lf 16040960235) (lf 864785697394393132)) (node (node (lf 963870386017198214) (lf 7896161332227578953792) (lf 963870386017198214) (lf 963870386017198214)) (lf 57729259986953) (lf 16577847487) (lf 6641512492847125954576)) (node (node (lf 128104447402121) (lf 127552744914956) (lf 128104447402121) (lf 128104447402121)) (lf 14430150867) (lf 3408193) (lf 6715389545532692463640))) (node (node (node (lf 2483101701) (lf 8265096193911231774748) (lf 2483101701) (lf 2483101701)) (node (lf 135802102669491) (lf 135255768875116) (lf 135802102669491) (lf 135802102669491)) (lf 843843) (lf 864774695835664408)) (node (node (lf 95667176464522) (lf 7527136368864564609070) (lf 95667176464522) (lf 95667176464522)) (lf 4362592303) (lf 16040911023) (lf 864790088998453300)) (node (node (lf 1279072873654419468) (lf 7305577260705321746440) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 630859) (lf 3457297) (lf 8264898028930557345808)) (node (node (lf 130303739125901) (lf 7305586274501646270484) (lf 130303739125901) (lf 130303739125901)) (lf 1761367) (lf 3539279) (lf 7379508360984463310872))) (node (node (node (lf 4765048839) (lf 8265006128515753967656) (lf 4765048839) (lf 4765048839)) (node (lf 35737953542185) (lf 101166210285606) (lf 35737953542185) (lf 35737953542185)) (lf 8929278100447367282850) (lf 783712101566103580)) (node (node (lf 1204243) (lf 7379562419573154644020) (lf 1204243) (lf 1204243)) (lf 175926223028280) (lf 2007253) (lf 1008906378532118582)) (node (node (lf 1400995) (lf 130851011411976) (lf 1400995) (lf 1400995)) (lf 121509793800333) (lf 3473695) (lf 8264952072126085890064)) (node (node (lf 8781505959233624260750) (lf 8707800032884510294036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1843415) (lf 3318163) (lf 8265060162915189489688))) (node (node (node (lf 110511187435657) (lf 7084369473998944649260) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416524441) (lf 114362363281476) (lf 12416524441) (lf 12416524441)) (lf 7047274567) (lf 954870333855924252)) (node (node (lf 7822122132367603810436) (lf 7896071254737473241142) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8412670170696942895236) (lf 16577650871) (lf 963880282359513160)) (node (node (lf 100617059377319) (lf 8707754990291166740488) (lf 100617059377319) (lf 100617059377319)) (lf 663625) (lf 3359023) (lf 8265105194513416765456)) (node (node (lf 1466419) (lf 101166076067876) (lf 1466419) (lf 1466419)) (lf 1810635) (lf 3416479) (lf 7895981168451274506268)))) (node (node (node (node (lf 1138823) (lf 7527136358968959959068) (lf 1138823) (lf 1138823)) (node (lf 134702591025301) (lf 1605700) (lf 134702591025301) (lf 134702591025301)) (lf 15101321431) (lf 1008895936393117712)) (node (node (lf 6346382602072256233604) (lf 7379508373079091216430) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 12953559221) (lf 1941613) (lf 1008900880973979692)) (node (node (lf 31337759301653) (lf 7896125307828606435400) (lf 31337759301653) (lf 31337759301653)) (lf 57729796874249) (lf 15973728446) (lf 6346382602065745772560)) (node (node (lf 11745468587) (lf 82472901722126) (lf 11745468587) (lf 11745468587)) (lf 8929188018558074372242) (lf 3522881) (lf 7895981166252251250712))) (node (node (node (lf 10000375941) (lf 6641611585233067819048) (lf 10000375941) (lf 10000375941)) (node (lf 9076653869361651925158) (lf 2015350) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1990885) (lf 954852741401444376)) (node (node (lf 9346855575561) (lf 7527172397661583638574) (lf 9346855575561) (lf 9346855575561)) (lf 516143) (lf 202317522337872) (lf 954862087988478004)) (node (node (lf 120956816359564) (lf 7231799291609604079624) (lf 120956816359564) (lf 120956816359564)) (lf 42336231399437) (lf 3408153) (lf 7379472327789397770256)) (node (node (lf 15906218125) (lf 101165002326036) (lf 15906218125) (lf 15906218125)) (lf 1540278906820018198) (lf 3473749) (lf 7379517368183718068248))) (node (node (node (lf 13355901063) (lf 6641611587432091074604) (lf 13355901063) (lf 13355901063)) (node (lf 12416639157) (lf 127554489745446) (lf 12416639157) (lf 12416639157)) (lf 7852564517) (lf 819744752848519196)) (node (node (lf 12013723795) (lf 8265006135112823734324) (lf 12013723795) (lf 12013723795)) (lf 581699) (lf 16443547861) (lf 918839888039215168)) (node (node (lf 55528894341157) (lf 8560027915313891016712) (lf 55528894341157) (lf 55528894341157)) (lf 8707854109071898132620) (lf 3195173) (lf 8264961079325340647440)) (node (node (lf 12953444521) (lf 129752439291926) (lf 12953444521) (lf 12953444521)) (lf 1843413) (lf 3473761) (lf 6420223628153316507676))) (node (node (node (lf 7379454317793767399556) (lf 8264961094718503436332) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 516139) (lf 8707800060372300988486) (lf 516139) (lf 516139)) (lf 15638257863) (lf 1008895937198424092)) (node (node (lf 7822230220957885309060) (lf 8265042165009354391606) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 98531217821732469624815622) (lf 2023609) (lf 1008918473160097859)) (node (node (lf 1384489) (lf 114358336749576) (lf 1384489) (lf 1384489)) (lf 663569) (lf 3522863) (lf 7084252369413516525592)) (node (node (lf 16308936883) (lf 130852890460196) (lf 16308936883) (lf 16308936883)) (lf 1810525) (lf 702640711203520528) (lf 7084333436405832597532)))) (node (node (node (node (lf 1204363) (lf 7527172387765978988572) (lf 1204363) (lf 1204363)) (node (lf 9002857884217955877012) (lf 127557308317776) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 193520556802128) (lf 702645109250031640)) (node (node (lf 7527046286980976582788) (lf 8264952088618760306734) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 12685058221) (lf 15906676941) (lf 864786796906020910)) (node (node (lf 1261038683667202056) (lf 8265105227498765598796) (lf 1261038683667202056) (lf 1261038683667202056)) (lf 14027399367) (lf 3449251) (lf 7379400270195359711248)) (node (node (lf 24741897609229) (lf 127552879132686) (lf 24741897609229) (lf 24741897609229)) (lf 12544308438262509879364) (lf 3342663) (lf 7084333434206809341976))) (node (node (node (lf 13221666949) (lf 7379508369780556333096) (lf 13221666949) (lf 13221666949)) (node (lf 9076653868811560468630) (lf 91270471270436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1990887) (lf 1008895936929988632)) (node (node (lf 1225023080250851336) (lf 8265060175009817395246) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 12819292335) (lf 16577880243) (lf 1008905279020490804)) (node (node (lf 19193315342) (lf 90169080578056) (lf 19193315342) (lf 19193315342)) (lf 100344237589254090412032012) (lf 3391773) (lf 6641611572038928285712)) (node (node (lf 11142328850567594852390) (lf 127553281785876) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 14967038151) (lf 3424599) (lf 7379562404179991855128))) (node (node (node (lf 40133852274697) (lf 7822203208151649861676) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416639129) (lf 8707908139066776682552) (lf 12416639129) (lf 12416639129)) (lf 15638241445) (lf 864776894858919964)) (node (node (lf 46732801155093) (lf 7896125296833490157620) (lf 46732801155093) (lf 46732801155093)) (lf 1630403) (lf 2023667) (lf 954870336271843392)) (node (node (lf 125906229469349) (lf 8707610875103090622472) (lf 125906229469349) (lf 125906229469349)) (lf 1504246260973486094) (lf 3260711) (lf 8265006115321614434320)) (node (node (lf 11611218065) (lf 8560172038198548529174) (lf 11611218065) (lf 11611218065)) (lf 1843401) (lf 3309929) (lf 7895963154052764991516))) (node (node (node (lf 1155085) (lf 7896071249239915102252) (lf 1155085) (lf 1155085)) (node (lf 1548467) (lf 8707908152260916215888) (lf 1548467) (lf 1548467)) (lf 16040911015) (lf 864783498371137576)) (node (node (lf 47832447000599) (lf 8265105215404137693238) (lf 47832447000599) (lf 47832447000599)) (lf 8486466154191170060422) (lf 135256306679992) (lf 963886881576763476)) (node (node (lf 31338833174537) (lf 78074720927756) (lf 31338833174537) (lf 31338833174537)) (lf 6510223377) (lf 3473717) (lf 8264843990133075312664)) (node (node (lf 1482805) (lf 127554489745446) (lf 1482805) (lf 1482805)) (lf 6241820749) (lf 819744752043212816) (lf 7895990175650529263644)))) (node (node (node (node (lf 1597587) (lf 7822338307344378200092) (lf 1597587) (lf 1597587)) (node (lf 65424633159703) (lf 129757942218856) (lf 65424633159703) (lf 65424633159703)) (lf 23623114832) (lf 810737553325326360)) (node (node (lf 3154255887) (lf 7822239238048180518958) (lf 3154255887) (lf 3154255887)) (lf 1548461) (lf 1067481769849749676) (lf 1008901980485607470)) (node (node (lf 12416393367) (lf 81372987424776) (lf 12416393367) (lf 12416393367)) (lf 15638077641) (lf 3211529) (lf 8264843985735028801552)) (node (node (lf 11068532857727317475340) (lf 114358739402766) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 16443416773) (lf 3490125) (lf 7895990173451506008088))) (node (node (node (lf 1543577607) (lf 7896026211044618059816) (lf 1543577607) (lf 1543577607)) (node (lf 31339772813337) (lf 8707908128071660404772) (lf 31339772813337) (lf 31339772813337)) (lf 1925315) (lf 878294296783290396)) (node (node (lf 9731940489) (lf 7379517383576880857140) (lf 9731940489) (lf 9731940489)) (lf 1441187619047702584) (lf 16443662549) (lf 954863182198366262)) (node (node (lf 303139) (lf 108860778528776) (lf 303139) (lf 303139)) (lf 112713566560397) (lf 3522845) (lf 8264925050528321617936)) (node (node (lf 16040452267) (lf 90169885884436) (lf 16040452267) (lf 16040452267)) (lf 9076798001593970114710) (lf 3391835) (lf 8265006119719660945432))) (node (node (node (lf 79791760605864921497911300) (lf 7379508371979579588652) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12416622761) (lf 8707755023276515573828) (lf 12416622761) (lf 12416622761)) (lf 16443547845) (lf 918823944650850332)) (node (node (lf 117108525703317) (lf 8265105214304626065460) (lf 117108525703317) (lf 117108525703317)) (lf 97926681115943859833552900) (lf 2023607) (lf 1008911876090257472)) (node (node (lf 8412526040113556504708) (lf 7674728314962298044424) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6510223437) (lf 3391789) (lf 7896125277042280857616)) (node (node (lf 95669055717520) (lf 8707800033984021921814) (lf 95669055717520) (lf 95669055717520)) (lf 761931) (lf 3342711) (lf 6715389547731715719196))) (node (node (node (lf 42334217805837) (lf 7822338316140471222316) (lf 42334217805837) (lf 42334217805837)) (lf 104466222563498) (lf 7047028777) (lf 1008898686447255592)) (node (node (lf 100615582834823) (lf 8265042170506912530496) (lf 100615582834823) (lf 100615582834823)) (lf 57729259987013) (lf 16376496316) (lf 1008923970718318659)) (node (node (lf 57728185999397) (lf 90169349013516) (lf 57728185999397) (lf 57728185999397)) (lf 114912656949392) (lf 3391803) (lf 7895963151853741735960)) (node (node (lf 64325255864357) (lf 114361557975096) (lf 64325255864357) (lf 64325255864357)) (lf 15101305037) (lf 864770297789153296) (lf 7527082315773431414812))))))
set_option maxRecDepth 524288 in
private def p16565 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x158259ac55f0ae62cd219cc32706712cd60d08271040d2cce22c8aee96630de416c4b2f85222c7a593c401053e104415c85030a1a143c24a8b268583091c1604b2d8a320d621a7c3eb069d0d2e1a5845b05cd2cae14f84010a012ca62bd854482d711dc0b54b23853a2c8a593c47301dd2c9629f85b09647100c5814b21856a104416584eb0a192c7e553840d035e140a58ec371082d2c6e0aa8210963302145534b17864e0d6258ac0a102792c4e558835884e707a40b082730ad606da588c2b104a60b2a23cc47905e12c3e069812881c7038c0984b0d89921402585c4c70a012c2606c812c8adf15bc2d34b078b3a14ea582c46102b10b6616c83ec96070214099452f8a5214ba027c04f05e50946158825105952c0606681f48ad315a40dc4aff88221432579c5190b851c1605087048bc310dc579448988c6122228ac4b503e9123601982e2862b0c542f0448980720b9a1dbc3b707660fb21dcc2350771113e1d08514845700dc115420d841a05721f3c1ff089e04fa1a8c32909190d362d683e0823702241a6406988c6056a024c049023601a21a6c34d07ce0d420d3c4bd088d01ce0d3848900e52bf620d85810b952bee0c8844687470e8c174407380e6064a570c46d15d92a0e0d781de8bd314a453f45e78b7a14d22f1c0f501e623b22f0c3a105cd1776149813084570e8c115404b80960bca2e9c45309090206024811d0205008604080208ba3012408e806a8b8b0fd420d4061860e01820a9c28d1505025e1af8096827f04fc0a942df859a0b7a2c8c23b0bc505960a081648a9716442a5453f8b2214fa299c5910a6514ae2c8852a8b7f174c2df45c18ba617422cfc5d30b3d16762ee859c8b3317742cc45278bba149a2bac5e10ae916062f385808aff179c2bf459b8bce166a2dec5e90b790f862e083e08b87170c1f045bd8b7a0f822dfc5c507c116062df83e084e71604139457f8afe09ca240c47505e1011e0238480957b1044570451585aa1452195c2d51579064e0a3819282db05140b6416b828a05aa16cc2d90655057e0a1815e82bb050c0ae4159828605620adc14302b50b8e16a82e285d30b5417442f785ae0bda0fac14903e90e3e16d838e85cb0b5417242e185aa0b82569c2b915a52ae616a8ab8954310245504af981ca005c0474a9588ea0bd22c1c2b71529156e2c1855a844b089413f4aeb88f22baa57bc5cb0b57179c2d545c78a6e0afa0b1c14102c5165e2e584168a5b11b4242452380860434064821f075614b4240452188221092177c2cf0a4614842c185c70b2e156417780f709012bd62298aee95e710f425442e785aa0b9a216c42d09510d1e06480fa867f0d1c19f83ec95e3135c2234aef890e127a576c4870951175e29485428aa7064413f4469828211a410f816289030504235816288f7070c05343b98bae12021dac3b9076a0fb2028c05108f50e7e22f839f063908ae16a855280c308ac02185d700c208d62e38520846708cc13d82348bb3001408142f185ae0bc2296c0fb0aae08662ec852c842b086413b821495d70eec1784ae987c6041e15c850c820b041c008810495cf137c55d4a0195ce2ba44f6817d14012ba60c0818313cd2b9e4a1893b02fe24da572c2a915992b8e125823d048e1eb2570c2750a1d158e2ee85628457119c24042278456089c13f4adf80fa208a065c0cb01d52b76551827f096e07d22bdc5e10af50e261c484b895b7004c2234ad9838212a22f2c14508ee111a2a7c05f0a9e179428f45ad8bc216b218ec2d5063a00b41734ad7854e0b0256ac5cb08350b7616682dc82a304fc0a8433789a2140204bc32707e60cda04ac095000e025a566cacd08352b4e20984e70a192b4615680f30271133e15780a10275130e26784c3088d2b3e20e8acd858a2b2e2e885d30b192b261f88416958f10142638504958b0ad42874ac38a2e1512259c4090a0503be2808503096603a622c844680df03a400480ee80db01bc002806c8a2b00dc1714513802e00440524003800614542894ac189ae14341f484b88a6317842984abf8576144255ec45505c12aee15c850a9573118c01c82e4956f17942a74ab584761de2557c46f05e90bce16b82f285eb0b5c17a447b85ae11ea28ec54b083a14742ea4541955e1502559c357156314642a3447b88f60bd22d1c41d0b462abe2f485c881bf101c06f42f985ae0be2556c5e90b45164e2f285928b6717a42d945a58a52172a28cc5190b4916de2e5855f8bce157a28bc5170b6d2aae2058595852604ca2a8c5950b8e1542542c40b15092aa62ba85e10a712a9e20682a102652a960a589e68bb714642ed4aa3828e052413f4aa1853e127428245e3854a178a54fc5190a4e02d229bc5870a53179c29b451b8a3614a254ec2071537161c2b9c5e70ae52a6616c82db07d92a5e1c2839a87630e141d84a9583d62a4e0c7829704fd037614c80dd0261178e0f482228aa7117c173454d8a9a178c2a94a91814202a62518998814f029c00780a88b1f14742c7456f8a3a15ba2b5c5dd0ad5159e2f48566951f0aa41628a8d82762a2e2c28a898bd215022a4c5d30a912a1e13b822e950b023414e81328a7b146c29e4a8380f204ac540c0b5059314dc2f38524858f0dac20e40df81be04c2135c2c904d60b1a53fc3f5050e04a253ec2a9027129ee12182a5058d) (ReplayFast.packedGroup 6 0x211c3df858317dd2ee62648aa117e62db40308815052e02b45dc84fe97132fcc5c44bfb87f20a1c5fcc0d502512fde1e6890a97e7096c5f94bf5801a007c07340af815e260a5f9c297059609ec14b84c9037206b41084bf180f6049a5f7c24511d102de1568bb1016e151a5eec9fb0436280a4b2c2ff12c92f565ea817d02ee27925eac93902e224da5e4cbc902f205dc4a14bc993ee060c49c4b89815a078a420c1eb09be08ba3dac0f304451e063c0824d048621023c0c7b504821e02549c7770486202a288c4e70a21285e05680a7142302744ce4a01850e0a143f449418b8e0492378c80b050e2f522f3cbc90a7501860308bdc83df0a94162406185361324130810b015a0aec0dc850107c610245b1850d094a0e040f78b8915ea127c22e83dd02421144500836f13d6284450b8061128107be264829b0a0210241f18b630576143426e84a5094e0fbc1f281b916de0cdc1308499152607bc37d87010de20a1c1c28523064e179a55fc4a7157d2fb6264829b17d7137c574850097bb2db45ee4be9891e06825eec0ad17ba07825c4c2150426117413d8b89093d2f76264829b0a020fbc1f183e50372098424c849517d203445ee81ef8ce619bc56d850909ee07bc236844697bb0a1c0948bdd0a692fa60dc84c9099b06b410a4157899a055c10a4b9186de2e425f3c375122d2e465d8809d153d28d65c88a3493ff0e041b789fe97cb0e044ff4be380f62a025f0c36f016925de04e897697bf0a1c2914bdd95122f121a7c3e3069d2f6e04d87f8953f2a7c2a34bd981360abc09d4bd78ac614ea5eac80b0a4623ca5e9c67315b52f462c287cd9512133a216c42b085909f607c87cc84f309f413c8210979f1ed407a88f683df07bc25c415b8422084c01a815a8d1b1a343488446898307bc2608ac095270aec5494bcd858a2f2e2c28a8917612a4e14b8a93154607bc2234549899e0abc2a44bc98b3a2eca57dcaa315f609fa5e3cad10eed2f061538bc0978b0aa45d84bc3813a26525e0c2a511452e9e41385231229085e5d38216977f133c4194bbd97262b421a2c03305d104ce2058a1d068a04ca5ddc381143902de29380b697730dbc482838100f606bc4c24bb787020dbc50e4bb5894e111a05bc36f013a02da5d9c36306712a3e04e8a8e9763027409d42998b1e0b12071c29901c52ebe07c8138975b09341354ba784fa06c25c2c2a90589138626c84e1088d2dee14c8130960f0a34583408b88be022a5abc29516ad112e1af8b7a804b00942254b1f853e2c7a587c28b161d2c6e14b8b1a88e30a345c241b9853606e20c2c18508e12c0e14a8b4e95d70a7458140e3880e038a18ac0370629114616b8aea81bf0a4c06f420b841611421d1c45f074501a601c806896df10345b7438b8542141424b849307da0e2c2234b1d87e62c725c2c3fb17092bc61fd82c30a6e2e124cdc13316fa024a083c411020d15ae14282be81170b84205808a8a470fec578450781e629f21dac4df04610d6e1b5841e864b090413541bb81ea04e20dcc4c909fd047e15a8ba711fe100415a8ba711fe1044212835d0576229426785470a3215ac29385430a52029c3a8809b057223841518275016a02dc251807703c60d644cc835b037606e4099816f064a0f7c283826d101a266c094821b0a4626444c7811f076a04125d5ca8902752ea62058132974f0ad415d88a50ea2026c20a80a706da0e0c4ca4ba5893a12ca578c07b02552b6e26d8af08bcb11642f24061804e11340304451819a14521d1c03707450546228802b02a1154600a8ada82a30b742a88150974711d42544ba1815603125cfc4e7046d2e76279850088ef11dc0e08aec9737132410b454f88a200ac2a7815080bf05cc02f4b9987b20f241784b97800a02aa5cac4cf17272a2c1614b918ac6162a397c32f0b79174e190806c88e311c42e9406780ce121238bc7590e2e01fc3974b8f897a14025c6c4bd09712e2e1618acb058d179624385e49713121c28747e3886a127a233c72f0fc601ec43d444b807e043402e4347807e04341a343b985520b0a021c04308ce112c1dc805e970f03d409b4337880a0a6c19b4b8580fe04aa583c35f07e601fc0958b0716f52e0e2bd85889703122c1f64b7f87ea2c3a5becaa7005e2d725bdc3f306712de62d2841a96ef0db45bac3f514ca169420e4b73813a0db409d852b8a82107a115c52b0ba9022e22f822b05ce022c09a4a6d8276068e2a0841a833f068c136819e94cb0a3403c812a92d729944b5830114d92dc620384c716df0a8428048fd878e23f259dc40d16752d762068b5c946b0a1459e495192a228fc0bd8a3496db103406e4b6b85762da626e84130a192d9e0b3823296cb10445b1c2bb0a1d2d860438aa696bf10042904b5d854204c25adc2a1154e0d142594b598566077a5abc26505952c8614a8401164214025aac26516852d4e14a850284b30a3c12c82ca836f06340b081b696a3063405081b8969f0ad41654b4d855e06342518327014215be0dc856f06b12d2e25b8b008a9315240dc4b4984b60b2a5a3c28903d208f40a58203166e068a0acc45d02b115b626f850c8a9315242b64b4582960674138820496870a4c1654b418ace06e2230c46108ba1412555c08715552cfe1f9849106e20ce259ec18d03412cee150850296730a8406f4b378aea)) (q (ReplayFast.packedGroup 6 0x2f544f989e702e6020449d44ff805e079403084df096b2ff450141e5816e072c50b40e98932131427f40b783ca25e4017816f056a03a443780b716ae27fa074c0ad005e05bc0ef897900c20a5415a8aa30a36142c28681bf094e12941f1827f16a6140456f84b501d1146e14a82b500c200bc0b78b0512f22e9c0a58aa30a3625fc4a980790966124c24b8bd28a370a5415a8aa3015a2ee404a84b30926146a5d3c061100a2e9c462497984a602b4017816f03be018414a8b05056a137c55d8ae9094e070425281c316a614041178aa308b212d43468bb50ce62ee435c8079029602744bc41e5815a07940b7802e896f12dc0fa422383d20ab41114c0d8ad615fa584c28b07f22c223e5c0d30f952d660a589f085972d641654b05960a056427f4c0b80ee2a9a0fcc1e903f1301e14a856a980b0a0c1034bb7950a2eda5fcc8970476228a3dac0d7152d15ee2a2857b03d208fc3da4bf3963e07825f4c573040d2e9611f8206908f001c00b80ea8aff2d745be80ea83f7157c2bf81fb03390a4613182ca805f0a4401788470fb20a1c5474b3d853e2e92017cb3d039200ba5c7c29f171d2ec65d88bdb84762e4a5e6ca8b175d2cf6017829f1679132e11d84ca83f30a2c0fc8bfe967b02b459e809d014e2e1e1b78b8387022652051c0190026028a59ecba5005d20ee24a849909c10a4601781cb005e0a440308ba503aa1f6441d884b05160fec03d812b170614d2554caa9161d2c2e0688202840b07a41024af98706287256fc443003e07d2540c2af179928d614382c4904f14a45ff47cb81ae209a337c0d71375160e12485c7161d15ae2028b0a86c70c9c1b1835883f303645f9416783e208c2017c1f9005e20b403081cf10f221943f4828b178a150c54485290b0a2ffc44388790552018443282bf04920f543c840b581ea0452017c0b5005e1f6403c8c03108d00be05a81f9005e2054030880502ce202c11d8adf0ad5059e154866f0ce6059c15b8b9104aa137c573822f094e254c13b81a68a4b0954117451b84022b6a017c02f016a01e46018bf88403102428d402f80f202d4030802f1806233a0a9c09d170d00be056807900c20954292898b140600bc10081fd145a27c42628152805f262c4dd802f011e005c1ea80ec8a4b01e403080ad1316280c57c89bb01b2034c10087cb098e28b20a9c03102bd02d60fc80b5039e1f6205ac079051a302c137809d06de054c05a83ef0a4a2d4c2af8be883f307e442d809b146a1fa4056858303c128d603088650fd20a2c51a88830a460dd45404583852a018443284090a02133c2a1852917fe131c443451b892e144626284fc83f307e42c14279857214420d3c409096614042498497034d07e65ed8079051a0a5403081f9112e026c13c8c050aba2cf20fcc1f900f20a3414a8c0b04de301c0d085650a360972605c079172107e604e82af094607e2604c277046115a626384fc83f306342b4807903f1301e2478491096622da602c48f092212cc46c41f9851a14a42af857f024a07e40cd4c0385522e42600ca8b16512f6e3fc8bdb0ba5179e2f38538977f0f544844af9805e2be22b5c2a50ad52e0e5448bbe8b230f5441344cb9706164225fc4cb097e2ed25c1cb83057d2ffe14583f901b204a25d7c2a505852ca61568bae844703e41118b2902712ff65fe88c5048e23a25fec23d0482233a5f9caa9040d024600c800b0121261605681e482ab0a6c0aa82ca80c32fcc5538061015a24e42048a3507020dbc4c24bf9974e23a25f9c1ed015a0184549809485670acc5f24bef81aa247a5f2c29b16912f86142819c976b12945da4bcb850a06825e3c00501cd056e0ad84fe9773006c006808e97670a6c26884050a092eae5e582be95bf2b7c2c24ba780f22a7a3dfca8b15a11e063c088e90f7e09144234b1b812604d254fc09d06de2a7c5634adf95122b1e1568bb09527102449cc29b161924de4a1893902ea24da51ac9530fd201ec441415582aa2dba4ffc79100aa20b24aaca351295254e03c8ade92970a1416246f18a8a179e29881148adb0ae42b645d3831a0b22108c0d116b9056e108845d02b5160e05681e08593128c2a44279855e2eaa12ec09d17c1083e4a9894b02fe2552030c06103db13245b741af8b560e6a0aac20f16b901860d7825f02aa1324550882306ea01845f98815015a06bc58d81eb15262f920aac155039206ba0aac1af04be055414384c9154201840d78b1b03d62f0416285850b0e2a242948ba70de105560f6848f09922a845f981af02aa24141fd807b0bce2fc4068825f042907b62648061035e0a5c282840504be055414b8b1b042a09e40f681b1005e039a030cbf300c220540d7825d02aa13245508215120a03441fd807b17e214ec2ce81b9091e2eca0d7cbf3015a27fc11c8ac7059212740d781e30b0609842e9826b0b0a161c54485290de22f1c5d3c2870a462b443e345d3815a211c3df8815120a01541ba807b1236174c4c24ac7852e2d741078bfc859327fc11c8bf3052e0984264824f158e2a8428283ef174e211c3df88151212241402a80d506ea01ec5f882c9017114be297811697130fe45fc49ff97e62e245dc8bef015a132455089fe974f2b1c28283ef04d616142c38a890a521bc45e38287174e04a429180d50f8d2ff62068aa7035e14125f7c5830f02) (ReplayFast.packedGroup 6 0xe9420c85c9151210fc21c8b29001a12a45738210801b0f541d284190b922a242d985cb0a522ca41ee843908620b5c00f800d0816137c12b817d0cba199c176838509a20ebc32680ed01e22d9c242863f02ba11fc0fe89c482fb095c20c85cf0b32172c29485c90b662a2405283dd07aa05f437282ed062607ac0e980f114fa1b5a189c6b3130a074435986e5087210c416b800d090a057433d847f03fb294c0fe8a3c82fb095c26f83dd087210c416b800d070a2ffc26886ad05da0ebc0788b67090a19d40ae847f147a294c0be831289a3095c05283dd03d6074c0788a7d075e0bb4366440b87aa194c3608bff15261a8a1d2c3f507e2199a19cc30712bd02961ee841507060f3400a801b014a0ce4306836b17850ce600d8015014a0f7420a838307ba0dac16b899f14e202741768606852302741f8829085ab090c4e5427397120354297425b81ea12da12cc4a106a90846267869480bf035c02f41ef855e28c2073c48316320e92072cbff164a0e6a070c18d01421522043c361067100ae015867304b210fc2188b19154e021c1d2402b81c200ac4dd40e181ca1b84143812300560844264829b01ce038437d83f9025214a42c38beb03de1b22073c1230422007c006833701cd084600f800d05a903962188439087e0a5412d86a104221ae414581230056007c006802f0952184c25181db03b21a0c0ae8691029606344de827301ca094436442d581da0f54072425b83a6096601786128423084434181db03ee1f8a108c211056a0962108cc070246007c006863b01ce096c147802b135e091458886c8805700ac31d80d104221ae40698af084230b54108867285ab00ac06882d515310ed6205808702690e9624f8b3a8427132414d821283d707ac15c83b485ab0b5416d84d1080a0e92015c3dd0dd20f3438082d705aa00ac1768a0480570f7401586e8961b0c044a14af196ba19ca0c5c4ed031500ae16b8a1500560bfc5114a998df6035431d4a038c3203d4336493b929205cc4fd454d86ee10721b1c363155a14d21f3cbd51275062600a801b014a28420c3c41307d9011e156834880570b5c50a8a9905f610e42188301129213b427884f5145e28b42428a0302de06240c389f113f62f7401580470a9a0f9a54cc2d5141d25961868964845308a450e48398a7216b41cc47e38c26018435c42298842108c54c4225845208923eac42b0fc51f4606b80d30fa91de641c87d101aa1de2575c345074604d256fc0a10d392b762008a6c841b00d41064a85877a013a536c2950a010ede21183b693cb24dc0c0817b13c9179e06a85e71711290e1548ace8ba702842e949f3813a0db423d49e78536100458645c58b4a17120d5c2b50a19017e0798ad1047e1bc2013c02700bd01a60d580689277279c4f98173127528e60088bc6946703cc15684b694632c3c2eb81ba93ff12b42ed85ce8e370fd44ff871505520dac38d829f0e1e252c50bc27d0b191c6e1f7850107ea0fc4263871a93ff0fd41f88c070e35264615d850a88df11bc178435189260d424c7c0a116250b2605082c8930b0a2c094497987f62fc2074c29f01d1079615681e492b30a2c5bf4953804e27aa1c5c40d071509ce1558272929f0a2459a494d85122d12433c28d02552106238886688a7026c22944bf855206ea1a4c4bf08390d161a48344807300e4171481f883e2b2c1354017802e0024049475d881a141239cc28d15e115ee1f983f1120115a61f983f1116515461f983f10eb914de22a82e6842f0fd41f983f1103d00e601c82168a37147409b41a3834604da289c73916521cf227fc5ab072d132e22d82e0868b116c1a244bf8a8204e225bc1a30271083e25b84cb097e05d40c0820e899712dc0c18179041d12fe4a6817b146112de25b84bf02e205f410744bf948605cc4ac44b7947228cc0bb894e842f0a5c0198037042d12d621b838e8907021c5d4447b8552115e20e85410275114e1578a6c85230aa4536427d8b82107a117c40715d507c65ff85d71651079607c813c83c711c429b894a837b10142b44157855e06ea08ccb6f16662cea067c459093d00be0ab802e816f0a0c547402f805e033c4c2402f805e0a4c15a8b49015a00bc14982b503c606f408c826516d2041405b809d131d06f6053847b037a144c56e850a83c7094c08c41c3966e080a0dfc45308b213da0abc02f015a2eda05bc0b7179d04c6156857a823300bc1498b4e819f046415d80cf005e0184098850b037e0aec1508b6f098a12f4551827f15be2ed2098c0ad02ae033c08c82bb16d20724269802f00c2135c26d8131054210345b784c51546069c57d84b70416005c0048b1a82631a4437086c90e021ae415480f90512132a08cc157015a078401780ad014e02740f140cf89be09540e18b6715ce00bc5698ae9057207044208525019e052413b81f303ca046409841e5894e12940818131002a00142a880eb090612fc27b41c3815a2b9c23d8157005e078404e81c283c702b40e1ca85170d055e0178293056a0a4205bc0f304f902be12f81568103035446e402f83ca02b4017816f03c60aec040850b03862842040c4ef015a00bc0b781e503c60aec03080b709fe142c0e081c3094a129c25a8b6900c208bc119814903e607c4040816f0a3606ac0578bc908ae111c006815c815f2644057893a8a37))) (q (q (ReplayFast.packedGroup 6 0x2c431580910c922a3a051c147028618ca048c0770c1e0ddc05181470286024432f829f07e62c740d8847b0b9e175424781c90132176c2c784ad0c7a128419282b70c9d192609382830c920a1432084c9154118ae60181268163049c30783f5050e02c45bc812a8163049c30782870552084416280b11519049e30785c7028e050c32a837716ea1a1c14f812700ee01ec31581b0824f171c30783770caa2dd4343829f07ea10742e585290292050c0958127051603445cd86a48147183c2e380a30d2e1954322c3f508a5028e3078645015a028c04d899c8c8b18bc322460f815a002c307466384761ce232dc2b50cd9171e15a82951545148e1458522871f03cc34940918b8e024216cc38f05b10dd61ba8be317bd002e4f3800a856f05140a382b68c6712740d8462f86ee0842315c49d0d9d18a654886448c3f18f433f860d86d60842301c28707f604a22f3c3710421171e03c807b0d11149627784e9042911ae1218bbc87cf163c01542f7828a052415c852485df0a1c2e38bfa84e70aa41418bbc825f103409741ff870a03920a8c3e70286051427a8054804f110421d802682070f5c1bf40278a1a009c284405593ca24dc4fb817313d9009e15d84a8801710ec009801d088a0f6c1e783c707ae0e3c17b810300aa009c0ff86330c3e002c00e80eb080215fc30a80d905da05441b389c283ff0f6c1e783c707ae040c02a80270866002c1738445003a0e3c07584010afe07fc06a80d70c9107fe009843b05ee07fa0a8c441003205420ffc441003226c44d982fd136a05462108b30804f02b4005801d01d6050c355862b0dce035c1c2857f004e196c14580e5135607fc139406b81ea18a2013c6e7070a18ac355801308760bdc005801d01d615fc32d828b01ae05140a180e5135626b44d981ff004e01040b9846b05de179a02ac3cf0866002c1eb82e7003a0f6c0758013028601ac2bf808f0c5e18ac30686030cb626c44bd891f135601ec03c805502a118be1ed801d079e15fc1eb800b002601ac081843b078e0bdc21982e701d6050c317861f0c2a0364331462f828618bc06b86638cc626cc18089b08cc7249c492892105fe24a427a84f1124607fc495462f8bea192402b8bee82070f3c1e383db07ae1b8c37986af0c5e004c21d82f70016007407580f5020615fc33180d305da269a048c64100fa197a047c00b0032023c59e80908b070a2c2c1466d85422a8a15bc2b7038d088e11d82228ccf138455d41f9847607e232ec361162d19665c9813886c70d8c29143518f9a14d20c8c19106a1194e56585fa81df03bc28644e389ca138c223464d952e18640dd439b870a106457b839a8c7f10440d5463b8826142231ac40d16762dbc30380ce8c530aa4312c6f10271188620884010a1a03bc287461b931e133a072c3f901b2039230cc5ad0a89183e017860e8c2714041f1850d15461522306c6ab01a6196a0adc29b0992056a303c29f171e03a42818495088d03be2398503090e03ba083c4df020d013602682f28c03121c23a84468bf70fc420d45e9870a0eba2f2c3ff06f21092282c033068a0ba422f8504801b003441d41a7801a069a2ecc00d1769162e0068afa89c300342704549801a2b6a2a0c00d0bc90e2e006838a8a5f003459344c3801a130a077c00d01dd111e00684468a57104c26e850889a308ec5d744cd806e1332013c041004d13361d080ea890b0924218419f81aa049a041c14b033d008600680830041110e08689ae887f1f443bc400980121762160c283058110e61bb881e876b0fc456642db850e0fd456642d78bd2172a161c28304920b0a12fc4110a1108a6247844a83fb03cc0234193851a2e220c4c93b13e105f615a850a802b015448c400d802a0034080c35d16bd00ae154894a801b0034114802a803f27fc20f401b89222c1a00ac02b001b0054006801f0326040416b825f0036062416d86290d7a1aa40fe817d047e0dac1da42db85b618943108635074b08ec1418bcd1651064e12f801b001a10fc21c801f002a0ae426f8b690a16040c25084a904aa0e9433c867d0326186a1dac5430a8a2a2429485310b92256408a84190cb203441f982a1076a1b4a218c4bf15160ee21d2c3a50d521ad43108193832612fa1d2c01f002a040c1d286290db6102e07a89d0874b0aa414182c10b0a162c54485db14fa0dac10884ad1406123c59d425584aa2d9a12fc00d0036007c00a83a504be093c08082d708160054006801f02020b5c0fe8015001a007c08089d0881718a4312861b0c6a300419242db802a007c08081fd13a10b5e16b82db08150e9600683a48817104c26e83be874b10fc21881ed066e24e40dc84c917ea1024266849e83fb03cc07a86c2832715041ad417d95a207f415486bc803706240e982b517ca062400682b516d2007c00a810302fa110c0fa8295087e006c13f81d903250c4e07c89d083fb2b440dd86c283130dac0fe800d003e00540c48601056a2da4081860d02fa17ec2958b2883fb0aa41088a1704d60b14140800d003e15ac0fe8bf50c320e944dd810f096d08461fa8287148507f60f682a1181905f621f843909be2b9c1298ad90465057615a8b56801b00341ee841501db0dac1be8a1c814b0ad45aa400d814a2d841b583d5074a0f3420c85cb0a52003437b866d17fe2a4c35a400d87aa) (ReplayFast.packedGroup 6 0xb34169821d0c120fc42fd822f96de172c25d84fe843b0b4c16782d106ee10e420f85c90baa16cc2c783ad075e0b14078821d050616f41f886bf03d61ac2071c05701c618e430b822f07e22dc4318422f80ae18e416782d3045e134c1d685170b9a09b420b422f85a60b3c11782b9088e188a117c0570c72142c250822f04db015c1b58638845f0b3c16885a306a9038e07a80e2826f0b4c1688afc81c70d7407182cf05a60ebc2dd85330a9611f418883ef07e604dc3328c070cad04de09b809d05321774068811504722c0a071c35d00ae19c437c847d01ea09b436f85b50b76152c0718611013a04da071c4070bba03442ca80770526015c07186b7045e1a3c5818b6f0a0608e425d848f129d00de150840d0a0a04bc01b83a305d2116c2fa435d80ae0b4c168847d04da145c1f083f107ee19c436f86ef155607760178610811718fc15a84ef1685015e590808b00ae0f6c313405781160da432b843307f2035416683d70d960b4c1cc85af0b32042c1c88b5f06ba015c2ff810713ce093c1bc86bb0d4e01bc0ee823f13810da6219808b07ae1b2c16682d30246100c22085b50b7216ac2cc839907ee0a641b4805688830f1c045826d0db1100e20184330116034406b8b7b0d4d10ce0458b21079e1b521b4c08b07ae0da43654343855e118a188c2d3059e0d0a12ccb5b16bd022e1ed8259062210cc1b7808b0cc20f3c22086ea888f03e45948ac3075d10ce12c808b0c5a0dbe1bc83ff0a410c46045831116c218b2188c3c701162d8423e86ec84b30f6c18885eb020e17e415283d70c0a0d9c16782d108662b442a3841104b10c461b7831085cb0bc4179842b000a0b92219c4630be50c46154809d0865015e16682cf00ae0c421a6c34d0731022e22382a107ae0b341678b7116de12f459d808b08b2298c0a4825f0a5611e223ec26d158612fa223c47d050e0fec15482d305a2111a23ec411080224e42b683c70c9619441d2866a88d317dc1714463814210ca12cc51904b22d8a223c5bf0b1a0b12222c2bb0255039625d80e488830b3416983f901aa20e45fd4343868616d41d7443b854204aa219c2cf05a22acc09d438b8c4e1b5459c865685331b442ff8b610cad09b616982cf01ea0eba04fc09f054e0db414c8acf0a9a09b45a085c886870b44169858084d70a0c0698940849f100427984ef0a0209d457f422381b600820eec4010392144417041c98686132a077c2b5052a102407741c796322d843ea8b3a836706cc0e3877101b21f020e3c0d301ae20620d9c7fd0f4e0354469400b8016118a077c00b01dd069e00584fa82eb002c2b741518016199a0a4c00b0c01051e00584e2828b002c3034143801618d2095c00b0c4100860058020801b002c00640bb8016069a055c00b0bb1028e00584e0811f002c2a4406780160e2a022c00b0a5d009e00584c2803b002c2234019808a11a2009c951002629340b98970802706040ba89568017171c005801d088210ec009801909521a5c0558a908017007404781d1039a0aec33b86870cda1954013806700161b72033c28d011e05140a3814306d60fd416385cb0b9e14a42ed812b096212bc0cc84a113d602f40e3402788fa18aa00ec01d011e110421d800b004e019c25481d1039a0aec336861f0446028c126826b0b0a2a24154865908622b44078836b028a0524108864f173e19a2051c0910c29019e00e800b004e028c033861d01530dac25180a1053211ea051c08f028a051c0a181d10576071c33680bb0312187a033c01d0016009c03380a30542182c054810995a22a2c53d40a98d0a174c34940a38026006405582230c5202461fa8ae480cf00740058027011e028c14f8aa30026006405582b906d62a4434981c90d320fcc0234027888210ec00980190c6e009c25480ab0d3a2b7c05440278552023c220843b08660514222814903a2073415d867f0d1a093414284310cb21bf407880f3173e1b1200ec00b011e10ec2198027012206cc209801d0c3e0544033862a803b023c0e8824f0039009e0478145028615b44f889fb004e06cc26e8109003a0744047861f163219b415d81dc82b709840ad409185420242051c089014518ae0a2814313e2288c0ba89fa82e305c4527460f94b2291c0ba8a3a8c170ae45514151828a050c0a845fd97a20b12231c295034d10f621e849e841b118c106423189b207cc11845f7800a0bca2fac2a10eb90e761ce83ec8b8b17144ac45f196f22ffa242c2830909067e1fc819e85ef0c244b240a3853e028a127c4df05ed07ae12781ea83f70a240fd45ed854e255201cc4cb007115be20984e30a1913ee2098295056a03be0778ac4871f0a145474325856a2da214cc2a707be0d642b785a704da0a62189c7cd0b910ade15d827e836706cc220843b0952128c515410982ea13b4511401d8d26004c00e810906261a6a111c285050e19020e4c38f0c39039e1548bdb165102c626982228123023c220843301cd023e04881c90b8e17f405880910bda0a1c0a3814902860aa41628587011e27c44c5827f053e0a6c2f885f5032e066451481fb09f628b2058c091039217b42e385fd050e0a8c15c85f7058a161454480911652182c0a284dd13f602c451741c98cb619b415d8bf2836308ec0f48c048123024433682a3024f2a9c03b8b908163087c53e4091824e)) (q (ReplayFast.packedGroup 6 0x24f20c7c18f056d08be39081e30e4508ae4b582f70672296a05cc41f045602e2110c28309a105860b0822081fb03f4225420b80ae105459e826d0702000c02b81cb013a029c4ca41a184162c042fa842f0879027e2068003052a027c0d08b9d05950686001812784c62c0a04fcb2f0005025e008800501d5005e20680168007049c04b81a113ce027c00141278342204c02b8127012e2cf443b8079020e2a7c47341a1824e096404b412780ae025c1408127045e100408383970532068454f88f08343025c02b8281024e08bc2008397020e279c04f81a105d20f6c3ba87ab0f66198c3c742e9820e027c1748baa834309bc152880910da2f7c5eb81a0845f279c04f8107045e0c4446b8bb111e10c4604e837503c61fda093c2810552049c02b42e98486092446142d3853e15aa140c09700ae240c169809d082211145b18281054212841b1881285a722ac0f18902858303a4047421b811e26420fac0950532262a04bc09706fd027e14382831005025e0fa8057012e0c4404f8b7706d1027e1c787e6812f015c0fa8813012e2ddc43b409783ea027c40983f500ae15342e485cb0a52166c04b890308120e5a04bc3f500f6148c4bc844b012e0c9c466848f0b7a2ecc1c98906813f015c1b682c100ae07d4174809f16ee086a04fc09f0fed0b060fa82d300ad07d602b836d03e9005e1cb801683eb0e24160801785760a840f6838b16de2cec25e84c50faa02ac2c58ae7041607d400b812e87170a845b78201017612f41c542c180ae0e24160838f04350e261c483a3881a0e5e0748145171e0e2e05584db13210e2602b8b3d013a029c5c142c180ae0a842b58b3b120e123c1f8841d0b92173c54485db095a128457382c086ff00bc02b43698c5e1f9a1aec4d701550d3615081ed0ad603aa1a2cb1d050a172c2ea855f0b1e0684137894a834301f424881a08687126424a801c8623015c1bb82e9967a2eea169c8ab0c8a204a168c4a30cb90b3e28e8bd8859b0f641bf422f854e08ba160cac711cd0a6614c807d00f61f9a14cc88100f22082136c37717cd000e547805680030004001425581a6035446d422f854a228210dc859013f128c04f41f3856a2d220f5c29f0255078e25181dd8142133c558865c826304c4568415983c6124403f847104de2f5c5e54109854e2b3a02bc109163e015a084c71d02121d5414382a900ae0a7c0ac84450bfa1cf20acc057167a1d7c3b3838106be2872084c0570212015c5908767167a1d7c099c313163904260e5873c80af015c15081090eaa1ccc0998767088a2cec39e848f02b104ce084875505521ccc4a5858d0b822c743af805705422cec1b5813282b3302c2f6410996421d9c1b58bbb16421d9c02b836b16760a4c099405780ae1d54154871d0e66252c0f185870ebe14a40ac873d0c1a1d9c2228b6505361294253874517fe1d8c01381eb0e9a04241e8870882b3174c39940578e3a1ccc590876700361d7c20485d30e7a24e402b4137814e267202bc733052a1d1425981cf02b22d6439240018002015c1fa813682eb101401384fc8293150411940e583e62e3202bc05702921b7c15a8be500ae0394363821b0df205d437f800103e21ada072c05702921b7c14a821b0df200041698bed17d6039435b414980ae0aa410d86f9000207743638bed0d6e2ffc29a85291512161c09c84cf02921a7a0eec05702ea077437f421d8faa2bb210dc057180e1b7c2b5829f0d1e09d426382771582101449c86b7037a05d437f800105520e9436384df15ce174c34f81eb01561bbc0df82390e7107ae202850109fa09dc24b8493014605441c480aa83630a1c07c865882eb137420980570a1a09d415d869f02ea015c28084090dde0d841a1417580ae058c37c800109ba104c28682b50dbe2b4c36384bb03f2132435b416389ba104c28682750ad5052615d80f10552015c5b486ff01f21b1c26f81eb04aa1adc1608680828f128c1578b50826b0a74042813481ff2a6c0d840e3854214ac05d84870285037e0a381750c760aec5d1400181c6037c5b784bb054215ac0a48057059a0b4c07f80010dfe1bd437683f1072e2cf42d883e70d1500065b78b3b054215ac2068001068a2a9a07fc2a10ad6052402b821b01fe0fc410e86ff02c61b7a07fc2a10ad6086c5b784bb00ae0b3416983970b522ab4117852b064a128407f86de845f2dbc25d82d3059a0a842b5821b072e16ac2e58057058e1bfa10dc6eb0dea1b540b1c41301dd052619682a1081a015c59d8b6f0ad62bac10e8001026e1bfa000c4bd08b210a41668001084e0b3c26e8b690a560aec0a4854115c229845248a5d09aa2e742ef8a510ab6086c0bc816281ff0b3c168836b06a9038e06f866b01c60c9432b40e38552015c3388b7306d617bc1a1841f0c8e17542c7802b039a190a06fc0df00ae19c409b80df00ae19c41f8866507aa038a07ec59b0b2d037e0718b3901bd008607e80ff0041087602b826d0df20fdc37740df81be0874117826d87e20fcc375422f81be04dc10ec057059a0b4c16886f90dde2d741fb80d10699037e5b080de83bb0b4c167844681bf038c10e80df16ba03440ee82cd05a608bc1f883990b562b52117c2a10c120ddc0998b3a843b08740eec05703b90876071810b043a17fc1c583f1059a0b4c1bb822f082d08760718b390552) (ReplayFast.packedGroup 6 0x1632006c15107e2011c014812f001a03f41508beb098e240424288d482a3011c014812f001a03f420d85c9151210340a8839702bd03f6150890311ae0aa4161858d0b8217ec2b58912801b04bc039836b001a03f420f85c9151206ec1578c07002e15a2006c12f06d6011c0068188825f2fb40148047025e20843ff8485101e0dfc3ff8485101e03d421481a30fe602740e98718825f00a402383f50866054c20d85c90b962a242948b0f025d054e16b890282a312fc21488a6825f12fc46440cb92060b5c410400d82aa027c20680f5056a2cec5b78459092a072c0a9800d02a207b416981d5171e094c2a08a83046604bc00480ca82ab0ad40aa807283130a542b68beb15ce0f8c2628aef16a502d60f480b482a710641a485c9055e2a240a9851282ff133c4544043850a010a07bc28500930fcc021c35f148500a602483f3082a106c2ea858f06e22eb450e838106fa0c8418d831f062e02b417d8949141e288c50a80290085012602480ad01ee03f6023809f03e903de1f98373083217245448152810b0fcc1b5849101f9012602481ed01ee012404283f3008e05fc20d85c90b962a242948b2917da0f620bfc813003621da07bc1f300930fcc042804901ee057e5b78b3b098a127c243825b054613a428540f7808e021402480f710ee12444668b1d0b9615cc2af839b108a173c2ed805706ae074445540f7881a2cec5368459093e121c274817c80e70a4c15a8b3b16ba2a9c0e98b03038e2bb4039817d04fe089c5a54049810a03dc1cc83f3008e015c20d85cb0a520f7c238829501ea10a45198b0313a2057c38981cf045a0024024870d160a062207bc08507e6011c07b817f0882106c2e585290abe0f9c12d87fb0fc209bc24881d1080505fe409817f163903de042804701ee067c1f9841b0b9616ac0fe820b03a60db2105cc07052a2fac0e984bb0fd61ed43fa41fd87e610a20cfc3f30836172c2d585290b9211c40cf8b0f180e218a0b0c2551006035c41240f7963a172c189852903a6082a05ac2ab02c1021605a808503e603da08ac297099206e407484950c2503de0238105081607f2042c0b507e6011c117838b03fa02145198748810b0e8c04283f3083617342988447025e034407b8429113103de07b811483fb0fcc1af81fc87170fcc20d85cb0a5228cc1c543998e2a17143a0438b917a2564403422f839602d4023839903b20fcc20d85c9151210a428940b597da02d41d180b507e608bc20d85cb0a5207341c5422f839602d602380b5087210fc11783f3087e2c64225422f87e607640ea822f049610a439b443f8732110a21cc3f3087210fc220c41b0b9614a4223842912b21fba21fc1d9067110e6023843e816b0fcc02380b50882110c21c844b88521cea21cc08507e6106c2e68531087204ba223c4291119110e09988aa888310540ec825307020dac52a439983b2015a05ac04701690e2e38a8b0f0e81067e1c2819f01aa0e6205ac3f3087e11040ec841b0b9a14c4214838b0169110620d85cd0a6210a405a888d01a61fba21fc057163a0fcc2e5852903b2204c58788cc887b0a0c0a58be104e2080a21cc0d10169059e39684710e29032e065816701d5058612281608427034410943998e5e0e62219c2951621082e42c84710fed07d602b820b03e907f60fe88e687370a24125814b0106067403b82710735100e3f0828908061f4a217cb7d01962d72214c2af04b5011e5b58046880b09242024427850a0a0c4304417855211aa203cb7912b10b5e14383f50552106c5c582d7096d101612188c08807052c0ce4115847e04521efc70f161e1caa1e1c76900561dba1d7c59f0af10e6e585812e82ff17542c785cb0a52172454483f307ce05fc53e41b7855606da1b6c5c90b962a242948ad106d9011e192804686ff301c10b437587e228ca1b6c7ed08e221421aac3551375057e0af871085af043c16b435786c20eba01ac36d006906c615681b084d70924135428f85160dfa105c3570415039626c80e483e70a3c0f9436587e20e6a1aac10b087d0bae1af836511f1011e1b5804685d30fd41f987f282ff0a1c53f810f0771011e0bf82e90f362b4c5b4889d04ea03cc2b58569008d0ba6054837482ff0dd415483f3083a17242e585d5151214a42c7817f0a0e0b0c1748ad30786222c44f81ed17f61fb20bfc2e906ea0aa41f9841d0b922a2409c80f10baa163c556841309ba2b4c295879509420884193879306aa24e4175817e85d30fcc174837586ea229c3cb83f3083a17245448ad115a622621bacad308060dd447180f3099e028425180470a8e0f7c59644038f720dd61f982af06e90f9e2388b0f10b90f66420880687971e0c238876a875f128c1d743bf81aa232a1d7c49109590eb61428ad682bf11c4394403586be1d4a018c15f006a00c4097439386d60c4c20f438b8e22034c39b43898886274a13cc41304f105fe1f283be82e3183c0b8817902fe28da0b8c17114810dfe0f480d317490b2e1658a2286eb028422b436986260b1a1abc3cb06ad0d8e2558a2284fb0dac13e4357882a0dac57c4339882a0c461c0836b143900e6170845f00710bde193835f06ad0ba6050847a859f0fd41f8881085970bfc50a42b791f620345ff88c685330dcc167426d84da0a0614082ff16190a06509830d127d09b65028a09060e)))) (q (q (q (ReplayFast.packedGroup 6 0x2fb405588d905520b0c2c28a8903762b4c48b413981e2050c5008087027205245498bc1038905260cf8bc1058616145448ad102d104e65f680f1033e0924569814301e2280409c848503b904e621888de81e304e45b5813905520af403284090286280407882011272067c5b4820504ea0afc2b58587104e0792092c5730a52049410182070332065c0fd4139857a01942048143140203c449c82bd00ca04e4055820482730aa415e8065057e161405581f881e32fb415e806501560aa415e8065028606440a480f1023a067c1ea81e50272150c2948bff0403174c3fc414984720ae420484df0291064615c82a9057a0194204814314020afc2c28a8909be047412b813901e2052660481488177174c41940ab8576080410780bb04ee084c05581910039084e25e8ac0841f10d4253821a840b174c5fc41f995120774594816883cb174c45c41dd8ba622ea0a4c2b909be2fac1188ae70292140a051c493092e028a0a1c0870542050c241888282870a84241814282d3174c451414382d20aa41428143010e071623588f282d30a842418168837f09fc0e28236833f174c44b41698286048c0b4418b82322b9a0a1c2a1057a120c032411d8ba61e82043c087065a0af403281430fd20fec3f482a9031621bc121811c83172fb45698865146222220a1c08705420af4196806503da15ac5b7811910ca221c25d852b01ae0aa41fb864d111103761248a9d0585036e0df8142810f0af41968065010e0cb40ac8169050a0372043c32d057a01940ac816903da0464295828501b600ac24285851512021a0b4cbed15a62b9c08c812d900a1214414411d85de160c443833710c90376154846b1015036e154846b1189021e56888f680630a84206846100610196043890500ca073445b8b19104602be14382a90bf9019604380b11106019407288f30576241414282a901b62dac057882280cb021c03288b6815f245c1d28b2911b2150c5448939098214a42c283e307de0afc5b18129048202ac06880af109501962e988828043099c032802102d2062c119408781620374043811d11d20c9c1b081b1115a128c05083590b4e152c0f28bf6823b073408e4087833e039415d88790922036c40a81f907f60a3404385a10a7e04b406881dd119e24e42648261037213041f1821508ba08720eecb09177d067e43c819f1159050e3fc819f0fd1037606e814303630aec1134143963202c408e81e30ff20f34109411d853e095c26f8beb15ce2ba425e84a10a0615045708233023a075c0d6820f03ba20ca090c0a105a10376058822d036208b406e87e90576095206ec22d06c20aec07280db02420374402412196d60aec49c81b909820f8c3ea8b630a1a2bd4055845d08b60f74292837d103a0bc4090822a81bb039415d80db10162dac414859106c20c9c1c280dd03a21f6206ec3f7047607a424882850296050c2b085650aea167c10280dd0405050e1fb849107c2170c2ba859d087a253406ec3950669036e2068b5d01ba0a840e38b6f0286036c117422d837e0c9c11687e910b62ce4050888705a20fdc28c85c3070a0f34444422d850a12440cf87f9081a2a9c5ae80dd167208b45b7807701a2225c45c88a317f212ec1fb81e9040e0ebc0434255881a2d7406e82a101b603940e38b6f028608be28a8552845b071c59d8aed15cd089e1cb83e316c6143425282c084270b4c0f188bb114622e459481f10a86225c294811504c2180c13d821283632dac0d8421d81562d8a0dfc0e303c6216a0d8c1591112078c42d82bb01ca21bc59481b1048208ec2a1882d10ca14a449c84c10c060f8c0688b63015e02aa072c56d09be2b9c12b83e907c6129c25280e5003a13140df84fc84170f9424a834309f20b0425c41f990f201fc40a41bd81f21db2095c29b0255067e1b08b4c831f063c1208ab4831f1dec12387a283130d445ff40e387f612440c740b18162038c017870a81c702c43e380e30f22078c0e687a081c702c43e3849103c61e8407181f90eed038e15d82a116ba2df40e38143069a03342a940b19642067c05880e30f72078c3cb40e3816206243c6879b13ce1ea408387b104760eb42c28587151214a4071877317fe1f0c2b581bd043a2af2071c1070f622cec3ea80e316521f120c4c0b10312078c3c141898162057c2e984910ed606241e5415f96de2cec262849f090e13a412f40b181621ee43c48491041607e43b740b182be279c3d4810716d60aec57f87b101621f120fcc3fb031d057e105815f02b207e42c28a89020e2dac3c38b290f1d057e10581f90b0a2a24083815e84170a8422241f9855228d41e141898a760fec03f8188833f07e40cf87b90f36279c3d48283054e01143d881fd84762e520fcc29f088907d63b787bb01b21e920cfcb5f033e2c8c081419f853e100428084bb088a01144f3856b03c61e5c3b587950f2607e43ce418f88e201fc29d81898b3a021a0afc76d16522dac3ba40cb853a063a014c1d90311003609781ed02a200340148047020a102c065415183e604be006804702a204bc04f81050815054e04a897c82a300340148047020a04bc150840d00e615ac0a880f5173a274c20288e30af628ca0a8c8f111ae08fc47888d704e6240a097c00d008e0414014840b11e2208446b805f02a6301c489400d801a07b409740fd84fa) (ReplayFast.packedGroup 6 0x2ffc1e9887482ff2ddc2e980ab0e7505e605b801f14221c5205bc01f0c1a04f40bc870f016e1f720bcc285055200ac1b58585159e2a245e2871a82ef2dac07289031652238a00fc3d5003d04b60bc82cf025a0b3c2f8817682f30da4454417786d20162096c3690fdd007e0968177042e04f420d85cb0a52007c094c12910ea2ffc42e412988e204a448080d91191007e0bb812d101e1f842488179003e1fba0bcc12d027a05dc10b880f0fc205e40e887d282f30dc4248841b0b9e176c2e5852909620f7423f82b6825b05dc10b82a902d204b20bbc177059e106c2e485cb151214a40bc816717fe02ac0bf41678836172454480ab02cd05e60bb82cf0836172454480ab099e1fba0bbc17705520b6c154816907e21f9407e894a82ef0aa4096c2db025905a61418ae4825b04f4400812d0fb9059e267805882b7229c03f8b3e82b32ddc42e41438fb6052c3e7413d83ee044c08880ed882a02ac1ee80ec8273059c3a9411183ee044c0d881ed03ee044c1598a9302222fb40068047020a27440de80f90f62179c3d6413187ea0fcc3b94111801a011c08a80b90eea05643c7410f8222043a094c28d07ea04a2097c09d0e09047659487ac8233174c3f34115801a1f12089c39300b102e600687bc80b3044c08a811d111a0764089873706ee04c44488b1d0b922a24089811d111a04e4594888b0562046408a81d516aa20bc3f5807b017201640974131967a045208ec113027a04c408e413d82261cdc08c829107aa224a09cc11302320f3444a413196320452097c3dd111d0456089812f112a04544468119052a301c44985fb0b922a245948251111504be0898115064a223208ec60d0fd50456089884f050a044c154811907aa0ed4449411383e604640898261099224e408a81b901d20f8c13d84950416023c27b846d0a11044e08c83d5023204e409782a902622a4c5f683cd027a0474089885702b222ca089c5fb096e175407c8112827b1fdc42c8159116904be549812e82732db408c413187ea0fc43fa41138b1e044a097c8a70fde006c4294119826204e444a81310f2603d40978c0711260fc42fd8385034617242d9811915f904e6192812f82621e4c097888d055204e444a84bf04b62a241f88585112600ac2638aa1109d04e6098888d02621e4c16b87eb02621e4c150856b15a6224c1ba888a826307cc0988797055207b43b582db0f2d047608e86530fe904c6549800c8227044c44c412d850a04961f88ae4823b00ac3ed411380562142088c389022604444d4410f926a2574087892c803f0dac251801e82330d4c2f440cf87562852043c4bb06c902061578b1480e701cc04081790306255a040ca4d02ee25c2039ca5712b605ec5224007800e00145d04065800e2e5a014c029167a00a40ec8029039a033c03980650052046408584c916de0b4c3c08115010e020415180f3023a0354312411d9172078c48a411983ae00a2067cbed00e700a40ec8072810f033c45140819046078c3fc407380e606c40144073827202040398065118a090c5e08029053e021c4028287057e161c2948b890ad62372039c08700ca0924040810b00520a7c2b5807303ae09a2067c1e311e502060328029053e020445688cf120a15ac5698beb055e242448584bb07ee03d405087b50c3204f2040c06500520a7c154856b15a6020425f8543151214a42c28087025a0a1c5c482c311b9020645d81e3122d01ce085806f00e626bc040880481770fec2c1406580522cf401481d900c9021e58c802880e701bc3e589ae8053021c039887902ba00a2039c029019e00a405d810b010e01cc08c8be504f6056a08cca9300c901ce0ed8072817700a405d80cf83a6033a06dc9ef0a5a27b2067c10b0156019205dc029010e01cc14a82651622076c582819f02d202ec11e8aa480e7174c4564029810e00a403988790f2205543f48337110e03545f6886f01e60ab4312824503b620b2039c029152601cc014893903720f8c3ea81d315da2b12039c029010e174c456807301562412039c08703da038c40a4029810e00a403988790f22219455587e901a60a2c2048a6d0976076c416824b019e02ac42d40cf899e0b242a1827117d101ce0148087023a01cc2048a6d09762d4c24781a71556033c06d80ab03b6046208ec0ab033d0466069828903ba02ec125814b041215c42bb8a890ac606ec137819c81b702ac08e40cf81560802039c5d3015622b2014c0870162033c43c888310ca01cc3f483fb161e14d45448ad1005221ba067c0b1019e046406d80e3024a08fc4794125851a038c47982ad15a204942a1411981c6236206dc0870052038c48240cf8162021c0c88189019e055408c823f11d1033e40a882310160ad406d813109a605f428684a507c62d4c0678a6c8233021c058818902aa23a4079814316d604645b78105132213ac4e94143810e050a0c8c8cf00e620120c4c0870312062c0e98814831308040a1c155027324140f188ac81e30a9414282bf024a161a043c0f10272021c0558882827303c409c886f10b6050c043888314022a4c43282a703f904e6078814310b604e43c8818917da21920c4c2a702932f44161413997da216c09c83d5110d04e643281890fd103c60788143010e04e40a48190824b034c0f481248323280405582a90389052609c80f1010e)) (q (ReplayFast.packedGroup 6 0x2c40e408180161c7a033c00b0e4d018e005870a80c3002c3ad405f89ca2afa02cc36704550126024805880bb10040a2405985762bfa024c35d16c900a60058028806b002c1ed8028805f17d41a08066801b00341e6809e80570a0c0314017801600ba006c017001900860058060803f159c0a3400d801a0af45f9400d814a003412c801a801b0294006401b801600bc3ab400d967200341668b5e801b002c4828757115a242404e8327070a0fdc57982d0801704f4010801b004202ac0058021005606c4006801f0f0a1c1c1a287a88017002c010401b8156006a005c0ab001600ac00680ed0f490086010802b0109008601580590016017400d8021167a0202015c0490b8a012402f802b00160124006839300690126041801b009202ac0158099010e0a0c048408781521daa041c00b06722cf405b40498016012404c801b167a02ac3cb84a301050126024805d814e002c01581e1133a0b4c04e805d0e29017e124828301fa0ee2015c02b0672002c00b8b3d03c100c615d84e7037e09e2005c03103a6002a024c41506d60562018c415062202ac005c11300be00c414a84b3092e124c2048a6d01de104c59e810b001607dc04381550172301c25e808f03b601bc1ad817d160a17245708541151201244df87d1173a05c205cc1190fed021e02f8031167a021a02fc00b082a02e406c80e1014a0dac02f40e1801602e406c815d0ee61dac0bc87028173026400d8155167a1dac2e9876880bf0e04053812f133d002e1fa8407180e0c941fa8123052a02e404c801b03b62cf400584090966136c536848f02fa12ec250805f03fe0da43ce40b982ba02e206ccb3d003e02e6097813681370ad41298ae709be2c440e08a86810f049c0ef405f80be1fdc2e2879e80bf301c08c84330136021c3c7888500be21b204dc77f109a017c41f4087831a0a2c0a5819d0aba15942b3853d036e25643d9408381c21e22040c5d310b901761fa812c8093055c0a1404783ea0efc021c0d301ae204201dc49d023500ae5b0801b80360264023800d052a0554088856b005602043d587750f922c742d28bfe8057006c0e9801b052a15ac04c811102aa003401d802b001a02e409980590ed607c43ca403b8866006a015c7a90f621dcc0f887c28037003404c802b0f72020c58e85c91512047401d8797039a1e2400d818b0edd00ee04c800d005604cc3dc402b810e0264088800d00561ea41f98043039a1e12015c087013200341418049039a1e34015858d0b8217ec3e1805d16e200ea02ec00d00b9021e04c8047001a021c3cf81330101021e04c8111001a021c04d87a901ee1e1204dc00d01360a0c00683f300bb0174521408781320444006808700b204cc3d44087801a0264043809b81521e6a043c00d0132026c206813501a22dc402e80b9010e2dba05cc1330f39026e1f98283053e0444006809b0ad60174037841d1376172406c8a89099e1e7204dc03b0ee61dac1b881088133007c0ec801f039a0f541b5809901360fd420e85c90b962a2429484cf02fd026e1b582110133007c0ec801f1632026400f81b107261fba04cc09b02d2026405c80a905d102e659e801e8137021404cc1cd003d021605480588107011c05c4081808e045202ec36b016100ee00681308063042c0a8402183ee044a006c10b0019007e0ae803b01320084439801f154e01dc1f9836b01cd008600f8aa700ee0214010803116e2007a018c03b01321d4c00f813d0af6114c02e88a68043007c5ae80d1013200ec59c813d0062232401088e3079a026401d89010af60204481402196ba2a9c11180771672240401083dd1676210c175848f159216dc0414081870a00ec04c801f027a03e402e88a716de020425d81af0a8500ee01d80ff00930a0c024403b8076026409e801f01fe0a0c04d87311502017442a40ff813600ec04c813d10c21cac1f989f281370f3404d835f003e026c1f98aa700ee039e20e85cb0b3608a459d409b803e2a9c5ae8223167204f401882a900760264213886110fe22041f880e7171621ac1238021105500ee1e6803a80c703fc268403b87aa0a14024803a80bb10341508501098a12f407282bb041e162c0d08b5c8077026400f813d0076000c46b8031154e27c459d80770296123c42485ed03a222d201dc2a9050a026400f813d006e00c4092803b002e0b142c28a89159a04ec2a8809b0ad100ee5b784bb021602b45ae8aa7141e27c40688223029e05340a5803b00c6252402e851f0b260b7c16e830b06c90496142813d024a235204cc099016f02ac0f0409996c2007e09c83f5016e007c04c813d02ce0dac20e851b0b92172c55685290252056c439832705ee0f142c083a910ed056e05b813902ce0fd400f809906d6115c20e85cb0a52166c2e48a89055e056c238817682cf0dac0b3417f80b22ffc454416787aa04e41fa801f0132115c05b841d0b9614a4157816717fe02ac454417987e60a620acc0ab177504e600f80b70272203c1b883f301320c9c58e84570a3617241568aad0b7a201c17b865d0752128413c8812827302dc3f085d3006b02ac3f7401f803e05e405b803502fe0fd420e85cb0a5204e453281590a4621ca0bfc0950e2a1f84407807d12ed056609e815882f3105400f813d016e05e41fa817f0e5a21741b582c7013a172c4ca85290706) (ReplayFast.packedGroup 6 0xd41ed80150f6d00f600e804301320f3c00e804301322cf44388411006a00f447d85e50ea2047c03c812b118e2c2429d8527006a00f403c825c80872c840304035808e011401a8aab0085011e0458045806a2d8400e8045013100d601a8060808b00740234035806a0112023c11f087501165b88b7d154e2d744f383db108e2c7c04940359646057a00ec061008a104400e8b230bca057a00ec06107b6007401a879900162cf42e9878a806b00f402b803500c2279c00e80670552012444780471161012659e80670092174c42f40498552092406b82ef00d60124569891080af015c01e801d01a603540328b3d00ee217c2e9888e80cb234419b890c80af0cb401ac04500c2041c01a89e70092002c1e783c7049e01bc0d98243020a178c4d2404580c2015c59e8045078e0f6c127806480af007415e81e0803b0aec030843b00ae02ac00e4057807a01ec15d80610552015c1bc807d00fe04ac4688081121a0fe42c1808681030aec030807b06f204ac4688057050a0f440058249078210c4487407d80c201ec1bc803d05760aa403e83fb07f2243409583d111a209ac005407d80c201ec1bc803d05760aa402b88670a52161c071812b11a200d4161807c80f72d7c030401d8576015c030801d087601ea00ec06100ae065415d82a90eb210ec00e8b9080cb0194005407d8156002a03dc0e30079015e15d806108760aec0308411007a0a1c0f5812b0a1e143442f8473094a0aa402b85870a522ffc43e83d102ea1e2c20b80bb0092028c43d405780c2088402b407793ce0182033c3cf00c101960858049020a178c16a40618052010e00b8060802b00f44f3810b036601bc00a88fb11a6243456e83fb0085005601e83f9002a019403388a503de23f2033c3f915ba010e25d804308660122032c9e711a2078c44740158216279c03388c703a6073c0e5801d012a019441b806d0029019e01e83f917fe14e42d680671656072c25d87b511f9019e01e806703a600740a9406791f2038c438406593ce1d0a007c2f1086e10d4179800f00220b6202ec2451179007600e8466807b020c1e783db0ee2020c1e3881b13ce1ff440c803d0162203201ec08313ce01bc3b883c7086600f202bc10700930124470805d00ad012603388eb0092074c0324067813e0dbc024c04910d21d2c04f838f16422382024c09f167a03a4475804900cb078c44d405d87b6027a02bc7af013e015c124805c80af027c02b805d93ce22fa02bc7af013e0a0c21883c711d901561e082e28097019c00dc04b014a078c02580a50036020405480550396038c047405580aa039405b405580aa150c5948b6b0005015629484710362023a00dc01b014a012e0558b3d0152174c047401b8096018c04083fb00aa015c0dd8a310a86024429481f3066e006c5fd809c80ab2dac0f180a880970abc15682a9015202dc04d80a6808f0fe42c1404395520a3a01ec1050366178c4d1401d832a007438b8079102d00ee02380430ff500e64b984ab12e9007638b807b00fa0212003c029000e128412f84db00b9001e0808411000e075c0e6801d141a281c21680c3017a0de41bd852d127a264c504803b007209b424083b308462e0406f403980ca00e201dc181030605ec4f489fd011227d200ecb5f039a012c2f0842d1646075c0ec80c306f20dec296801d007622bc40b80af11f100ee025837906f6073421685e10186075c29680ad006a2c8c01d80c1017a00f400e805503b201940c0818302f601dc4bf8981130602260d281a9044a05aa03bc37b06620cbc30d88a50fe20aa42c189e7111d01560e6842d03ae14b405e80c10186246c48e8039066625140d6847700aa01960f18076803b0a042408475076e122c00e403d8a5a250c4c38997007a0194140403d8a5a250c01e819500720ccc50f81ad08ee036c02a854e80cb120454a8a85078228e4062404b882207340568a1b0186030405e837906f6251c4c4899900960c3451084ed0a11012e01e819500720ccc51281ad13de153c0b9818113f206145104039814222ba016c3190095001e1eb83cf000e00b4171839f1541001e01c81cd079e0194171848d000d00e61bd83791572030c01d8b23006a075c0e683cf05c20b8c01c832b085600140b680e0807700d40058379011200ea073c18f15c61e92044c1cd006a039c005837901120f3c1eb831d000e0b9a073c03500160de401a800b0936046c22f8aa081c301bc02a835481b3273c4a2810d137103164e6810d136d01961bc8089018a01941ff85e5069e0fac1a540b585e211e423a825e811b0e1c1c680ea810b021404683db0ed1023605a87e1064a02343f340b581b21f7404284850fce0f043f2810b072202d406cc9e70109035e3df8220816b1f74037866e8163092406b806a811b0214208856d0fbe2b442a2851701f206ac26983b1079e1f92043c3db001501de418837b010d019e04880b7011a02a4553807716ba03442068b53039e123c0e58067168e023a046c08d024e019a046caa700ee2d7406880b7012207a411e80b1011e00340468063014a03cc05a857d0a320482058c289031a052c0e1819a8017002c05840b780161d3a054c00b0e7d029e0058756814b002c3b0409f801623ba04ec00b0ec9026600588fe8123002c3a3408f80161cd2043c00b1065021600587e88107))) (q (q (ReplayFast.packedGroup 5 0x1841f683b300230bcc17880110969018603080770739011e4ec804713c1018e0318a1c80bf24c4497805f1265015652689a1036a29e2000c0010aaa0592006c055001901ee5cc800c80f3103c006407788420032037c3d1001901961e4800c80c30ff40064043884a003201ec423001900ee1ff800c80570f6c006402987ae003200fc103001900761e7800c803701f400d4017802e286200dc04314cd002600485d0802f005c023805912c1005e52f806112cd001e03f801b0056005c015801f00f6001c014803b003a006c1548065110a236c01e810711e90196015801f00f600a41fc82ef0b06090c08388c2803b001c015801f003a074405c401d8076007c01582a9000e01dc03d80290fae093415f85890a620f5c00e801b02c2045a01dc01f005601944098029003e001c015806510ee241c03d81930a6a2a240838ad111cd00de4ee806113ad007e00d8037074e005c014807b01ea042c032803b020e01fc082806f003e093c4d2403b874e005c01b807900f608fc08580650052041c03f803b100e23940e883f903de226203cc07b00ca001c01487fb10ba0a34083807f117a232c56885d7171100de1d3801700f6001c25f807700f1005e03d810b16e22d845538b6f16ba071c01b80c1017e025c17c84f1002d01fe1e7802880f700a41b7807a80fb01f4023805912c501f64b4806114c501ee043802880972524507804b142901e65448585170900860108a7480ef0a1c1428084808725bc0258a70806b0034208800b0bca00c401a83d7008601d60108a1480bb2c84006403b8076017441e823f10690176571805c809301d449e8943009224fa03ac0751412012c509407580b60054502406b879a11a2033c00505cd01965908028802b0c3400a405380a60052031c36700290186185801480bf0c2400a405b860e005202cc3050029015e181801480970c0400a404985fe0052023c2fd002901161878014808700c405a401b93ce006a01ec24301e100ee0c780e70ef900d6590800280630f1c006c029001900be5a9800280570f1c014401b8052006a013c0150596283a010c2ed0029007e085803a803b016c00a40178646016400a400d802e003200dc021001b00340f6801a801b006c006801f003a15fc5ae80cd019600d4054401f96e2006a00ec01d014e007c048801b001a018c24280030506104c02f82a9081a0a845538b5d16fa0344046818700ea266c01783290976009c06e802b085e079c01880b6803f023c00f80a8806b007405382a70122006c006814900c5007e00e80a70122006c006806304920eb400f8584803b10cc025401580ce00f400e80430132) (ReplayFast.packedGroup 4 0xa40334013808e276a006c007003d001602f8037002a01144ea4001801a00040028017003a0cac01d853700660d3c021400d800a0004006896712da015c4b8400d801a011402c8a72801b29dc02d8a6e800b000401e8007006200840174001801a00040028971007200c42404005802a287a000c005007e01ac028807b00de29340a08041003205bc029801300e61224106806902c627244c682f1009e0134240847908ca278c4d08055144e087c0648071000100660288a4d00ca2a1422889e3144e087c00c85550aae2adc10c8025074e01e41d98163068e0cfc24489c9131a28fc18a8023089210ac09f82f503ee025a012c451144e01445268a8513c600642ac823500c229dc033804d074226844e480b3004901be037807b807e29a4006c03108dd001650582e5001a001417a842b02c60b82037c45508de2abc002816305cd00fe01f806b92c200c4037403f808a29ac01f806b05ca018403383a1138e043454289de80d700fc02283bd00d6018450c406b889e036201fc04500d60184032806f074e058c1dd83bd0912289c4ef89eb12a6014401f844d0302292c10f80190aaa155c55b8219027e0d1c07d81f7138e031c266406f803a019e179806705e10196032806f00f60bcc033c42b00cd01ae005806f00d5018601e80770676)) (q (ReplayFast.packedGroup 3 0x28bc01e800709ea00a4018801d0092072400c802e80130014018802b020a094c0038031002e000a002c029002a0024013803100520014015801d005a2a141798a39021e00d2002c00516b6002a004c4ed006200a4237805d000e000c00a802b145e012c0048018801700a40314005801a002c002400d80522a14006400580620014014846f001900160068015005200c400e8013000a01dc01e800e80270034018802c801b00a400a801b001a004c005c02b0016017401880f5000e000a00dc00d005600a4018801b000e002200dc029002a006a00cc0cf13a1005602e80070062000c00a8017805201d200ac031003a) (q (ReplayFast.packedGroup 1 0x41b18a2a800f0074018802900ee00f4001800f00220cf41f64003800a13bc5178007005200c40158009001a01b4131801900050036004800509de) (ReplayFast.packedGroup 0 0x16001427a80290062000c0168481000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16565 : (runProg 6 (evenMask 217) (s16565,get4 s16565 0) p16565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h15 h16 h24 h39 h56 h64 h79 h80 h103 h108 h120 h124 h126 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u124 Z3291 124) 126) 127)
  have u13 := (R (R (R (R Z6345 u16 16) u64 64) u80 80) u128 128)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u61 := (R (R (R (R Z6347 u16 16) u64 64) u80 80) u128 128)
  have u88 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u128 128)
  have good : Claims4 f s16565 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z5120,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1323,(R (R Z7438 u16 16) u80 80),Z1323,Z1323⟩,(R u126 (R u109 Z2358 109) 126),Z4008⟩,⟨⟨Z275,Z5475,Z275,Z275⟩,Z1500,(R Z2652 u60 60),Z4295⟩,⟨⟨(R Z559 u79 79),Z5718,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1822,(R (R u126 (R Z3207 u125 125) 126) u128 128),Z4676⟩,⟨⟨Z1005,(R (R Z6933 u16 16) u80 80),Z1005,Z1005⟩,(R (R Z2080 u103 103) u120 120),Z3594,Z4947⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5159,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1381,(R (R Z7475 u16 16) u80 80),Z1381,Z1381⟩,(R u108 Z2466 108),Z4072⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z5526,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,(R u126 (R u93 Z1536 93) 126),Z2787,Z4404⟩,⟨⟨(R u108 Z606 108),Z6750,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u108 Z1862 108),Z3357,Z4785⟩,⟨⟨(R Z1119 u24 24),Z7158,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u108 Z2177 108),Z3679,Z4974⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5358,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1418,(R (R Z7556 u64 64) u128 128),Z1418,Z1418⟩,(R u113 Z2517 113),Z4130⟩,⟨⟨(R u88 Z395 88),Z5589,(R u88 Z395 88),(R u88 Z395 88)⟩,(R (R Z1628 u24 24) u64 64),(R u124 Z2976 124),Z4488⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z6785 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1960,Z3460,Z4827⟩,⟨⟨(R u88 Z1181 88),Z7238,(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u108 Z2269 108),Z3737,Z5014⟩⟩,⟨⟨⟨Z165,Z5434,Z165,Z165⟩,⟨(R u124 Z1455 124),Z7739,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u113 Z2557 113),Z4155⟩,⟨⟨Z501,Z5653,Z501,Z501⟩,Z1759,(R u124 Z3034 124),Z4536⟩,⟨⟨Z941,Z6843,Z941,Z941⟩,(R u56 (R u39 Z2033 39) 56),Z3530,Z4871⟩,⟨⟨(R (R u88 Z1251 88) u120 120),(R (R Z7376 u64 64) u128 128),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z3861,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5132,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1333,(R (R Z7447 u16 16) u80 80),Z1333,Z1333⟩,(R u126 (R u109 Z2363 109) 126),Z4023⟩,⟨⟨Z289,Z5494,Z289,Z289⟩,(R u29 Z1505 29),(R u113 Z2714 113),Z4334⟩,⟨⟨(R Z564 u79 79),Z5733,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1830,(R (R u127 (R Z3258 u125 125) 127) u128 128),Z4745⟩,⟨⟨Z1031,(R (R Z6942 u16 16) u80 80),Z1031,Z1031⟩,(R u109 Z2115 109),Z3616,Z4955⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5178,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1391,(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128),Z1391,Z1391⟩,(R u49 Z2502 49),Z4080⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z5535,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R u29 (R u15 Z1556 15) 29),(R (R Z2836 u103 103) u120 120),Z4428⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z6758,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,(R u109 Z1905 109),Z3397,Z4799⟩,⟨⟨(R u88 Z1132 88),(R (R Z7187 u64 64) u128 128),(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z2204,Z3707,Z4982⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5384,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1425,Z7588,Z1425,Z1425⟩,Z2522,Z4138⟩,⟨⟨(R u1 Z408 1),Z5599,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u126 (R u124 Z2985 124) 126),Z4496⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1969,Z3465,Z4838⟩,⟨⟨(R u88 Z1228 88),Z7278,(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u108 Z2275 108),Z3758,Z5036⟩⟩,⟨⟨⟨Z188,Z5444,Z188,Z188⟩,⟨Z1460,Z7754,Z1460,Z1460⟩,(R u49 Z2590 49),Z4166⟩,⟨⟨Z508,Z5658,Z508,Z508⟩,Z1763,(R u124 (R u108 Z3081 108) 124),Z4572⟩,⟨⟨Z970,(R (R Z6855 u64 64) u128 128),Z970,Z970⟩,(R u39 Z2037 39),Z3538,Z4906⟩,⟨⟨(R u29 Z1255 29),(R (R Z7401 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2318 109),Z3881,Z5097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5141,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1355,(R (R Z7453 u16 16) u80 80),Z1355,Z1355⟩,(R u127 (R u109 Z2411 109) 127),Z4031⟩,⟨⟨Z295,Z5512,Z295,Z295⟩,(R u93 Z1528 93),(R u56 Z2750 56),Z4352⟩,⟨⟨Z573,Z5768,Z573,Z573⟩,(R Z1840 u44 44),(R u127 (R Z3263 u125 125) 127),Z4754⟩,⟨⟨(R u93 Z1083 93),(R (R Z7071 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2136,Z3620,Z4961⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5330,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1409,Z7490,Z1409,Z1409⟩,(R u113 Z2509 113),Z4095⟩,⟨⟨Z357,Z5544,Z357,Z357⟩,(R u93 Z1580 93),(R (R u56 (R Z2866 u24 24) 56) u64 64),Z4443⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z6771,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,Z1942,Z3434,Z4804⟩,⟨⟨Z1146,(R (R Z7192 u16 16) u80 80),Z1146,Z1146⟩,(R (R Z2212 u44 44) u47 47),Z3715,Z4993⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5419,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1445,Z7688,Z1445,Z1445⟩,(R u49 Z2532 49),Z4143⟩,⟨⟨Z459,Z5608,Z459,Z459⟩,(R u49 (R u1 Z1678 1) 49),(R u126 Z2991 126),Z4519⟩,⟨⟨Z906,Z6801,Z906,Z906⟩,Z1976,Z3495,Z4849⟩,⟨⟨(R u88 Z1233 88),(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128),(R u88 Z1233 88),(R u88 Z1233 88)⟩,(R u108 Z2281 108),Z3762,Z5075⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5454,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1477 29),(R (R Z7775 u64 64) u128 128),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2605 113),Z4171⟩,⟨⟨Z512,Z5674,Z512,Z512⟩,(R Z1812 u103 103),(R u124 (R u108 Z3092 108) 124),Z4604⟩,⟨⟨Z991,Z6869,Z991,Z991⟩,(R u56 Z2044 56),Z3563,Z4911⟩,⟨⟨(R u93 Z1292 93),(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2330 45),Z3990,Z5105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5150,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1359,(R (R Z7463 u16 16) u80 80),Z1359,Z1359⟩,(R (R (R Z2457 u16 16) u44 44) u47 47),Z4052⟩,⟨⟨Z300,Z5521,Z300,Z300⟩,(R u93 Z1532 93),(R u126 Z2778 126),Z4386⟩,⟨⟨(R u108 Z595 108),Z6714,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u108 Z1853 108),Z3335,Z4759⟩,⟨⟨Z1114,(R (R Z7078 u16 16) u80 80),Z1114,Z1114⟩,(R Z2158 u44 44),Z3656,Z4969⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5345,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1413,Z7516,Z1413,Z1413⟩,(R u113 Z2513 113),Z4103⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5567,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R u127 (R u93 Z1592 93) 127),(R Z2942 u125 125),Z4452⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R Z6780 u16 16) u80 80),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,Z1948,Z3454,Z4814⟩,⟨⟨(R Z1172 u24 24),(R (R Z7197 u16 16) u80 80),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u108 Z2222 108),Z3721,Z5003⟩⟩,⟨⟨⟨Z160,Z5425,Z160,Z160⟩,⟨Z1451,(R (R Z7722 u64 64) u128 128),Z1451,Z1451⟩,(R u113 Z2553 113),Z4148⟩,⟨⟨Z478,Z5620,Z478,Z478⟩,(R u113 (R u65 Z1704 65) 113),(R u124 Z3029 124),Z4531⟩,⟨⟨Z931,Z6833,Z931,Z931⟩,(R (R u39 Z2001 39) u47 47),Z3505,Z4859⟩,⟨⟨(R u88 Z1241 88),(R (R Z7361 u64 64) u128 128),(R u88 Z1241 88),(R u88 Z1241 88)⟩,(R u108 Z2286 108),Z3823,Z5083⟩⟩,⟨⟨⟨Z261,Z5459,Z261,Z261⟩,⟨(R u93 Z1486 93),Z7833,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2615 113),Z4272⟩,⟨⟨(R u15 Z531 15),Z5708,(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z1817 u103 103),(R u126 Z3201 126),Z4655⟩,⟨⟨Z998,Z6887,Z998,Z998⟩,Z2071,Z3569,Z4939⟩,⟨⟨Z1315,(R (R Z7419 u16 16) u80 80),Z1315,Z1315⟩,(R u45 Z2336 45),Z4003,Z5110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5121,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1328,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128),Z1328,Z1328⟩,(R u109 Z2359 109),Z4010⟩,⟨⟨Z284,Z5476,Z284,Z284⟩,(R u29 Z1501 29),(R u124 Z2669 124),Z4296⟩,⟨⟨(R Z560 u79 79),Z5719,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1824,(R (R u126 (R Z3208 u125 125) 126) u128 128),Z4733⟩,⟨⟨Z1009,(R (R Z6935 u16 16) u80 80),Z1009,Z1009⟩,(R (R Z2081 u103 103) u120 120),Z3613,Z4952⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5160,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1383,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128),Z1383,Z1383⟩,(R u108 Z2472 108),Z4075⟩,⟨⟨(R Z347 u79 79),Z5527,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1553,(R u56 (R u39 Z2797 39) 56),Z4424⟩,⟨⟨Z671,Z6753,Z671,Z671⟩,Z1867,Z3359,Z4790⟩,⟨⟨(R Z1121 u24 24),(R (R Z7173 u16 16) u80 80),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2182,Z3680,Z4979⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5364,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1419,Z7582,Z1419,Z1419⟩,(R u113 Z2518 113),Z4131⟩,⟨⟨(R u88 Z398 88),Z5592,(R u88 Z398 88),(R u88 Z398 88)⟩,(R (R Z1629 u16 16) u64 64),(R u126 Z2978 126),Z4492⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6787 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1962,Z3462,Z4828⟩,⟨⟨(R u88 Z1184 88),Z7257,(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u124 (R u108 Z2271 108) 124),Z3738,Z5022⟩⟩,⟨⟨⟨Z172,Z5436,Z172,Z172⟩,⟨(R u124 Z1457 124),(R (R Z7740 u64 64) u128 128),(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u113 Z2558 113),Z4162⟩,⟨⟨Z504,Z5654,Z504,Z504⟩,Z1760,(R u127 Z3037 127),Z4562⟩,⟨⟨Z960,(R (R Z6847 u64 64) u128 128),Z960,Z960⟩,(R u39 Z2034 39),Z3531,Z4883⟩,⟨⟨(R (R u88 Z1252 88) u120 120),Z7383,(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,(R u109 Z2313 109),Z3866,Z5092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5133,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1343,(R (R Z7448 u16 16) u80 80),Z1343,Z1343⟩,(R u109 Z2364 109),Z4026⟩,⟨⟨Z291,Z5509,Z291,Z291⟩,(R u29 Z1506 29),(R u113 Z2719 113),Z4347⟩,⟨⟨Z565,Z5738,Z565,Z565⟩,Z1831,(R (R u127 (R Z3259 u125 125) 127) u128 128),Z4746⟩,⟨⟨Z1039,(R (R (R (R Z6945 u16 16) u64 64) u80 80) u128 128),Z1039,Z1039⟩,(R u109 Z2121 109),Z3617,Z4956⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5318,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1393,(R (R (R (R Z7485 u16 16) u64 64) u80 80) u128 128),Z1393,Z1393⟩,(R u113 Z2506 113),Z4082⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z5536,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R u29 Z1564 29),(R u56 Z2841 56),Z4430⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z6761,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R Z1920 u103 103),Z3399,Z4800⟩,⟨⟨(R u88 Z1133 88),(R (R Z7188 u16 16) u80 80),(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2209,Z3708,Z4985⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5385,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1427,Z7607,Z1427,Z1427⟩,(R u49 Z2525 49),Z4139⟩,⟨⟨(R u65 Z434 65),Z5601,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1655 u80 80) u128 128),(R u124 Z2986 124),Z4515⟩,⟨⟨Z894,Z6793,Z894,Z894⟩,Z1972,Z3467,Z4839⟩,⟨⟨(R u88 Z1229 88),(R (R Z7296 u16 16) u80 80),(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R u124 (R u108 Z2276 108) 124),Z3759,Z5037⟩⟩,⟨⟨⟨Z189,Z5445,Z189,Z189⟩,⟨(R u29 Z1468 29),(R (R Z7762 u64 64) u128 128),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2591 49),Z4167⟩,⟨⟨Z509,Z5663,Z509,Z509⟩,Z1765,(R u124 Z3082 124),Z4595⟩,⟨⟨Z984,Z6857,Z984,Z984⟩,(R u56 (R u39 Z2038 39) 56),Z3540,Z4907⟩,⟨⟨(R u93 Z1281 93),(R (R Z7403 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u109 Z2319 109),Z3975,Z5102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5142,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1356,(R (R Z7455 u16 16) u80 80),Z1356,Z1356⟩,(R u127 (R u109 Z2420 109) 127),Z4032⟩,⟨⟨Z296,Z5514,Z296,Z296⟩,(R u93 Z1529 93),(R u126 Z2768 126),Z4374⟩,⟨⟨Z579,Z5796,Z579,Z579⟩,(R Z1843 u44 44),Z3319,Z4756⟩,⟨⟨Z1091,(R (R Z7072 u16 16) u80 80),Z1091,Z1091⟩,Z2145,Z3633,Z4966⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5335,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1410,Z7495,Z1410,Z1410⟩,(R u113 Z2510 113),Z4098⟩,⟨⟨Z360,Z5552,Z360,Z360⟩,(R u93 Z1581 93),(R u113 Z2921 113),Z4444⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z6773,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,Z1943,Z3439,Z4807⟩,⟨⟨Z1148,(R (R Z7193 u16 16) u80 80),Z1148,Z1148⟩,(R u108 Z2217 108),Z3716,Z4996⟩⟩,⟨⟨⟨Z157,Z5420,Z157,Z157⟩,⟨(R u124 Z1446 124),Z7699,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u113 Z2549 113),Z4144⟩,⟨⟨Z471,Z5610,Z471,Z471⟩,(R u49 (R u1 Z1679 1) 49),Z2999,Z4520⟩,⟨⟨Z907,Z6807,Z907,Z907⟩,(R u39 Z1990 39),Z3498,Z4850⟩,⟨⟨(R u88 Z1235 88),(R (R Z7352 u64 64) u128 128),(R u88 Z1235 88),(R u88 Z1235 88)⟩,(R u108 Z2283 108),Z3763,Z5077⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5455,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7782,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u113 Z2612 113),Z4172⟩,⟨⟨(R u15 Z518 15),Z5675,(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1813 u103 103),(R u124 (R u108 Z3094 108) 124),Z4650⟩,⟨⟨Z992,(R (R Z6877 u64 64) u128 128),Z992,Z992⟩,Z2045,Z3564,Z4912⟩,⟨⟨(R u93 Z1293 93),(R (R Z7412 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2331 45),Z3995,Z5106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5151,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1369,(R (R Z7464 u16 16) u80 80),Z1369,Z1369⟩,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z4060⟩,⟨⟨(R u15 Z308 15),Z5522,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u126 (R u93 Z1533 93) 126),Z2779,Z4398⟩,⟨⟨Z599,(R (R Z6716 u16 16) u80 80),Z599,Z599⟩,(R u108 Z1855 108),Z3337,Z4761⟩,⟨⟨(R Z1116 u24 24),(R (R Z7080 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R Z2159 u44 44),Z3672,Z4970⟩⟩,⟨⟨⟨Z88,Z5347,Z88,Z88⟩,⟨Z1414,(R (R Z7521 u64 64) u128 128),Z1414,Z1414⟩,(R u113 Z2514 113),Z4104⟩,⟨⟨(R u88 Z385 88),Z5572,(R u88 Z385 88),(R u88 Z385 88)⟩,(R u127 (R u93 Z1594 93) 127),Z2946,Z4471⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R Z6782 u16 16) u80 80),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,Z1951,Z3455,Z4815⟩,⟨⟨(R Z1173 u24 24),(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u108 Z2223 108),Z3724,Z5005⟩⟩,⟨⟨⟨Z161,Z5426,Z161,Z161⟩,⟨(R u124 Z1452 124),Z7733,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u113 Z2554 113),Z4150⟩,⟨⟨Z486,Z5632,Z486,Z486⟩,(R u113 (R u65 Z1705 65) 113),(R u127 (R u124 Z3030 124) 127),Z4532⟩,⟨⟨Z932,Z6834,Z932,Z932⟩,(R (R u39 Z2002 39) u47 47),Z3506,Z4863⟩,⟨⟨(R u88 Z1244 88),(R (R Z7369 u64 64) u128 128),(R u88 Z1244 88),(R u88 Z1244 88)⟩,(R u124 (R u108 Z2287 108) 124),Z3829,Z5088⟩⟩,⟨⟨⟨Z262,Z5464,Z262,Z262⟩,(R u93 Z1489 93),(R u113 Z2617 113),Z4288⟩,⟨⟨Z536,Z5710,Z536,Z536⟩,Z1818,(R u126 Z3202 126),Z4656⟩,⟨⟨Z999,(R (R Z6902 u16 16) u80 80),Z999,Z999⟩,Z2074,Z3575,Z4940⟩,⟨⟨Z1316,(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128),Z1316,Z1316⟩,(R u45 Z2338 45),Z4004,Z5116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5122,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1329,(R (R Z7444 u16 16) u80 80),Z1329,Z1329⟩,(R u126 (R u109 Z2361 109) 126),Z4011⟩,⟨⟨Z287,Z5488,Z287,Z287⟩,(R u29 Z1502 29),(R Z2677 u120 120),Z4322⟩,⟨⟨(R Z561 u79 79),Z5720,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1825,(R u126 (R Z3209 u125 125) 126),Z4737⟩,⟨⟨(R u88 Z1022 88),(R (R Z6938 u16 16) u80 80),(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R u45 Z2084 45),Z3614,Z4953⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5172,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1388,(R (R Z7479 u16 16) u80 80),Z1388,Z1388⟩,(R (R Z2485 u80 80) u128 128),Z4076⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z5532,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R u29 Z1554 29),(R u127 Z2828 127),Z4426⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z6754,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,Z1871,Z3393,Z4793⟩,⟨⟨(R u88 Z1122 88),Z7177,(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z2187,Z3684,Z4980⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5367,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1421,Z7583,Z1421,Z1421⟩,(R u113 Z2519 113),Z4134⟩,⟨⟨(R Z401 u80 80),Z5593,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u126 (R u124 Z2983 124) 126),Z4494⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6788 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1966,Z3463,Z4832⟩,⟨⟨Z1187,Z7259,Z1187,Z1187⟩,(R u108 Z2272 108),Z3739,Z5023⟩⟩,⟨⟨⟨Z184,Z5438,Z184,Z184⟩,⟨(R u124 Z1458 124),Z7742,(R u124 Z1458 124),(R u124 Z1458 124)⟩,Z2575,Z4163⟩,⟨⟨Z506,Z5656,Z506,Z506⟩,Z1761,(R u127 Z3042 127),Z4564⟩,⟨⟨Z962,Z6848,Z962,Z962⟩,(R u39 Z2035 39),Z3533,Z4884⟩,⟨⟨(R (R u88 Z1253 88) u120 120),(R (R Z7398 u16 16) u80 80),(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,(R u109 Z2314 109),Z3868,Z5095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5138,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1347,(R (R Z7449 u16 16) u80 80),Z1347,Z1347⟩,(R u126 (R u109 Z2365 109) 126),Z4028⟩,⟨⟨Z293,Z5510,Z293,Z293⟩,(R u29 Z1508 29),(R Z2731 u125 125),Z4350⟩,⟨⟨Z567,Z5754,Z567,Z567⟩,Z1834,(R (R u127 (R Z3260 u125 125) 127) u128 128),Z4752⟩,⟨⟨(R u29 Z1044 29),Z7022,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u109 Z2122 109),Z3618,Z4957⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5322,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1394,(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128),Z1394,Z1394⟩,(R u113 Z2507 113),Z4087⟩,⟨⟨Z353,Z5537,Z353,Z353⟩,(R u29 (R u15 Z1565 15) 29),(R (R u56 (R Z2864 u24 24) 56) u64 64),Z4432⟩,⟨⟨(R Z696 u13 13),(R (R Z6763 u64 64) u128 128),(R Z696 u13 13),(R Z696 u13 13)⟩,Z1924,Z3427,Z4802⟩,⟨⟨(R u88 Z1134 88),(R (R Z7189 u16 16) u80 80),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R (R Z2210 u44 44) u47 47),Z3710,Z4991⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5397,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1430,Z7618,Z1430,Z1430⟩,(R u49 Z2526 49),Z4140⟩,⟨⟨(R u65 Z440 65),Z5602,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u49 (R u1 Z1669 1) 49),(R u124 Z2987 124),Z4516⟩,⟨⟨Z900,Z6795,Z900,Z900⟩,Z1973,Z3488,Z4843⟩,⟨⟨(R u88 Z1230 88),(R (R Z7301 u16 16) u80 80),(R u88 Z1230 88),(R u88 Z1230 88)⟩,(R u124 (R u108 Z2278 108) 124),Z3760,Z5042⟩⟩,⟨⟨⟨Z192,Z5448,Z192,Z192⟩,⟨(R u29 Z1470 29),Z7770,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2602 113),Z4168⟩,⟨⟨Z510,Z5666,Z510,Z510⟩,(R u39 Z1770 39),(R u124 (R u108 Z3086 108) 124),Z4599⟩,⟨⟨Z985,Z6858,Z985,Z985⟩,(R u39 Z2039 39),Z3542,Z4909⟩,⟨⟨(R u93 Z1286 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3978,Z5103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5143,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1357,(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128),Z1357,Z1357⟩,Z2435,Z4050⟩,⟨⟨Z297,Z5515,Z297,Z297⟩,(R u126 (R u93 Z1530 93) 126),(R u126 Z2769 126),Z4376⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5797,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R u108 Z1846 108),Z3320,Z4757⟩,⟨⟨Z1095,(R (R Z7074 u16 16) u80 80),Z1095,Z1095⟩,Z2156,Z3639,Z4967⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5341,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1411,Z7496,Z1411,Z1411⟩,(R u113 Z2511 113),Z4100⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5553,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R u127 (R u93 Z1583 93) 127),(R u113 Z2928 113),Z4448⟩,⟨⟨(R Z722 u77 77),(R (R Z6778 u64 64) u128 128),(R Z722 u77 77),(R Z722 u77 77)⟩,Z1945,Z3451,Z4808⟩,⟨⟨Z1167,(R (R Z7194 u16 16) u80 80),Z1167,Z1167⟩,(R u108 Z2219 108),Z3718,Z4997⟩⟩,⟨⟨⟨Z158,Z5422,Z158,Z158⟩,⟨(R u124 Z1448 124),(R (R Z7711 u64 64) u128 128),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u113 Z2551 113),Z4146⟩,⟨⟨Z472,Z5618,Z472,Z472⟩,(R u113 (R u65 Z1695 65) 113),(R (R Z3020 u60 60) u63 63),Z4527⟩,⟨⟨Z920,Z6812,Z920,Z920⟩,(R (R u39 Z1998 39) u47 47),Z3500,Z4853⟩,⟨⟨(R u88 Z1238 88),Z7354,(R u88 Z1238 88),(R u88 Z1238 88)⟩,(R u124 (R u108 Z2284 108) 124),Z3764,Z5081⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5457,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1484 93),(R (R Z7790 u64 64) u128 128),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2613 113),Z4264⟩,⟨⟨(R u15 Z519 15),Z5687,(R u15 Z519 15),(R u15 Z519 15)⟩,(R Z1814 u103 103),(R u124 (R u108 Z3098 108) 124),Z4651⟩,⟨⟨Z993,(R (R Z6880 u64 64) u128 128),Z993,Z993⟩,(R u56 Z2046 56),Z3566,Z4915⟩,⟨⟨Z1304,(R (R Z7413 u16 16) u80 80),Z1304,Z1304⟩,(R u45 Z2333 45),Z3998,Z5108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5152,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1370,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u128 128),Z1370,Z1370⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z4066⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z5523,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,(R u93 Z1534 93),(R u126 Z2780 126),Z4402⟩,⟨⟨(R u108 Z600 108),(R (R Z6733 u16 16) u80 80),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u108 Z1859 108),Z3339,Z4762⟩,⟨⟨(R Z1117 u24 24),(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u108 Z2164 108),Z3675,Z4972⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5352,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1415,Z7533,Z1415,Z1415⟩,(R u113 Z2515 113),Z4126⟩,⟨⟨(R u88 Z389 88),Z5587,(R u88 Z389 88),(R u88 Z389 88)⟩,Z1606,(R u126 (R u124 Z2973 124) 126),Z4472⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R Z6783 u16 16) u80 80),(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,Z1953,Z3456,Z4820⟩,⟨⟨(R u88 Z1177 88),Z7211,(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R u108 Z2224 108),Z3733,Z5006⟩⟩,⟨⟨⟨Z162,Z5432,Z162,Z162⟩,⟨Z1453,Z7735,Z1453,Z1453⟩,(R u113 Z2555 113),Z4152⟩,⟨⟨Z497,Z5633,Z497,Z497⟩,Z1735,(R u127 (R u124 Z3031 124) 127),Z4534⟩,⟨⟨Z933,(R (R Z6838 u64 64) u128 128),Z933,Z933⟩,Z2030,Z3527,Z4869⟩,⟨⟨(R (R u88 Z1249 88) u120 120),Z7371,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,(R u124 (R u108 Z2288 108) 124),Z3830,Z5089⟩⟩,⟨⟨⟨Z263,Z5466,Z263,Z263⟩,(R u93 Z1493 93),Z2628,Z4292⟩,⟨⟨Z541,Z5711,Z541,Z541⟩,Z1819,(R (R u126 (R Z3205 u125 125) 126) u128 128),Z4674⟩,⟨⟨Z1003,(R (R Z6916 u64 64) u128 128),Z1003,Z1003⟩,(R (R Z2077 u103 103) u120 120),Z3577,Z4941⟩,⟨⟨Z1321,(R (R Z7434 u16 16) u80 80),Z1321,Z1321⟩,(R u109 Z2356 109),Z4006,Z5117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5127,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1330,(R (R Z7445 u16 16) u80 80),Z1330,Z1330⟩,(R u109 Z2362 109),Z4012⟩,⟨⟨Z288,Z5489,Z288,Z288⟩,(R u29 Z1503 29),(R u113 Z2708 113),Z4326⟩,⟨⟨(R Z563 u79 79),Z5732,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1828,(R u127 Z3255 127),Z4738⟩,⟨⟨Z1025,(R (R Z6940 u16 16) u80 80),Z1025,Z1025⟩,(R u109 Z2110 109),Z3615,Z4954⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5173,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1390,(R (R Z7481 u16 16) u80 80),Z1390,Z1390⟩,(R u49 Z2497 49),Z4079⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z5533,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R u29 Z1555 29),(R u127 Z2831 127),Z4427⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z6755,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,(R u45 (R u39 Z1873 39) 45),Z3395,Z4794⟩,⟨⟨Z1131,Z7179,Z1131,Z1131⟩,Z2189,Z3688,Z4981⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5368,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1424,(R (R Z7587 u64 64) u128 128),Z1424,Z1424⟩,(R u113 Z2521 113),Z4135⟩,⟨⟨Z406,Z5598,Z406,Z406⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u126 (R u124 Z2984 124) 126),Z4495⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6789 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1968,Z3464,Z4833⟩,⟨⟨Z1200,Z7267,Z1200,Z1200⟩,(R u124 (R u108 Z2274 108) 124),Z3756,Z5024⟩⟩,⟨⟨⟨Z185,Z5443,Z185,Z185⟩,⟨(R u124 Z1459 124),(R (R Z7747 u64 64) u128 128),(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u49 Z2578 49),Z4164⟩,⟨⟨Z507,Z5657,Z507,Z507⟩,Z1762,(R u127 Z3044 127),Z4566⟩,⟨⟨Z967,Z6851,Z967,Z967⟩,(R u56 (R u39 Z2036 39) 56),Z3536,Z4889⟩,⟨⟨Z1254,(R (R Z7400 u16 16) u80 80),Z1254,Z1254⟩,(R u109 Z2315 109),Z3875,Z5096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5139,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1349,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128),Z1349,Z1349⟩,(R u109 Z2409 109),Z4030⟩,⟨⟨Z294,Z5511,Z294,Z294⟩,(R u93 Z1527 93),Z2734,Z4351⟩,⟨⟨Z568,Z5755,Z568,Z568⟩,Z1837,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z4753⟩,⟨⟨(R u93 Z1070 93),(R (R Z7053 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2133,Z3619,Z4960⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5327,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1408,(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128),Z1408,Z1408⟩,(R u113 Z2508 113),Z4094⟩,⟨⟨Z354,Z5542,Z354,Z354⟩,(R u29 (R u15 Z1567 15) 29),(R (R u56 (R Z2865 u24 24) 56) u64 64),Z4442⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z6769,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,Z1931,Z3433,Z4803⟩,⟨⟨(R u88 Z1137 88),(R (R Z7191 u16 16) u80 80),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R (R Z2211 u44 44) u47 47),Z3712,Z4992⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5418,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u124 Z1443 124),(R (R Z7622 u64 64) u128 128),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u49 Z2531 49),Z4142⟩,⟨⟨(R u65 Z446 65),Z5603,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u49 (R u1 Z1675 1) 49),(R u126 Z2989 126),Z4518⟩,⟨⟨Z901,Z6800,Z901,Z901⟩,Z1974,Z3489,Z4844⟩,⟨⟨(R u88 Z1232 88),(R (R Z7302 u16 16) u80 80),(R u88 Z1232 88),(R u88 Z1232 88)⟩,(R u124 (R u108 Z2280 108) 124),Z3761,Z5074⟩⟩,⟨⟨⟨Z193,Z5449,Z193,Z193⟩,⟨(R u29 Z1474 29),Z7771,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2604 113),Z4170⟩,⟨⟨Z511,Z5667,Z511,Z511⟩,Z1789,(R u124 (R u108 Z3088 108) 124),Z4603⟩,⟨⟨Z989,(R (R Z6862 u64 64) u128 128),Z989,Z989⟩,(R u56 (R u39 Z2040 39) 56),Z3543,Z4910⟩,⟨⟨(R u93 Z1287 93),(R (R Z7407 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2329,Z3979,Z5104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5148,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1358,(R (R Z7462 u16 16) u80 80),Z1358,Z1358⟩,(R (R (R Z2456 u44 44) u47 47) u64 64),Z4051⟩,⟨⟨Z299,Z5516,Z299,Z299⟩,(R u93 Z1531 93),(R u126 Z2777 126),Z4378⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5802,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,(R u108 Z1849 108),Z3333,Z4758⟩,⟨⟨Z1101,(R (R Z7076 u16 16) u80 80),Z1101,Z1101⟩,(R Z2157 u44 44),Z3651,Z4968⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5342,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1412,(R (R Z7500 u64 64) u128 128),Z1412,Z1412⟩,(R u113 Z2512 113),Z4102⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5554,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R u93 Z1590 93),(R u113 Z2934 113),Z4451⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R Z6779 u16 16) u80 80),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,Z1946,Z3452,Z4813⟩,⟨⟨(R Z1170 u24 24),(R (R Z7196 u16 16) u80 80),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u108 Z2220 108),Z3719,Z5002⟩⟩,⟨⟨⟨Z159,Z5424,Z159,Z159⟩,⟨(R u124 Z1449 124),Z7718,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u113 Z2552 113),Z4147⟩,⟨⟨Z475,Z5619,Z475,Z475⟩,(R u113 (R u65 Z1701 65) 113),(R u127 (R u124 Z3026 124) 127),Z4528⟩,⟨⟨Z924,Z6813,Z924,Z924⟩,(R (R u39 Z1999 39) u47 47),Z3503,Z4854⟩,⟨⟨(R u88 Z1239 88),Z7356,(R u88 Z1239 88),(R u88 Z1239 88)⟩,(R u124 (R u108 Z2285 108) 124),Z3799,Z5082⟩⟩,⟨⟨⟨Z247,Z5458,Z247,Z247⟩,⟨(R u93 Z1485 93),Z7803,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2614 113),Z4270⟩,⟨⟨Z522,Z5693,Z522,Z522⟩,Z1815,(R (R u124 Z3100 124) u128 128),Z4652⟩,⟨⟨Z997,(R (R Z6886 u16 16) u80 80),Z997,Z997⟩,(R u56 Z2050 56),Z3568,Z4916⟩,⟨⟨Z1307,(R (R Z7417 u16 16) u80 80),Z1307,Z1307⟩,(R u45 Z2334 45),Z4002,Z5109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5158,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1380,(R (R Z7474 u16 16) u80 80),Z1380,Z1380⟩,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z4070⟩,⟨⟨(R u39 Z310 39),Z5525,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u126 (R u93 Z1535 93) 126),(R Z2783 u120 120),Z4403⟩,⟨⟨(R u108 Z601 108),(R (R Z6749 u16 16) u80 80),(R u108 Z601 108),(R u108 Z601 108)⟩,(R u108 Z1861 108),Z3352,Z4763⟩,⟨⟨(R Z1118 u24 24),(R (R Z7151 u64 64) u128 128),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u108 Z2176 108),Z3677,Z4973⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5357,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1416,Z7552,Z1416,Z1416⟩,(R u113 Z2516 113),Z4128⟩,⟨⟨(R u88 Z391 88),Z5588,(R u88 Z391 88),(R u88 Z391 88)⟩,(R (R Z1627 u16 16) u24 24),(R u124 Z2975 124),Z4487⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6784 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1957,Z3458,Z4821⟩,⟨⟨(R u88 Z1178 88),(R (R Z7214 u64 64) u128 128),(R u88 Z1178 88),(R u88 Z1178 88)⟩,Z2241,Z3735,Z5007⟩⟩,⟨⟨⟨Z164,Z5433,Z164,Z164⟩,⟨(R u124 Z1454 124),Z7736,(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R u113 Z2556 113),Z4154⟩,⟨⟨Z498,Z5638,Z498,Z498⟩,Z1737,(R u127 (R u124 Z3032 124) 127),Z4535⟩,⟨⟨Z934,Z6840,Z934,Z934⟩,(R u39 Z2032 39),Z3528,Z4870⟩,⟨⟨(R (R u88 Z1250 88) u120 120),Z7372,(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,(R u45 Z2299 45),Z3857,Z5090⟩⟩,⟨⟨⟨Z267,Z5474,Z267,Z267⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u56 Z2647 56),Z4294⟩,⟨⟨Z546,Z5712,Z546,Z546⟩,Z1821,(R (R u126 (R Z3206 u125 125) 126) u128 128),Z4675⟩,⟨⟨Z1004,(R (R Z6932 u16 16) u80 80),Z1004,Z1004⟩,(R (R Z2079 u103 103) u120 120),Z3591,Z4946⟩,⟨⟨Z1322,(R (R Z7436 u16 16) u80 80),Z1322,Z1322⟩,(R u109 Z2357 109),Z4007,Z5118⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16565 ok16565)
