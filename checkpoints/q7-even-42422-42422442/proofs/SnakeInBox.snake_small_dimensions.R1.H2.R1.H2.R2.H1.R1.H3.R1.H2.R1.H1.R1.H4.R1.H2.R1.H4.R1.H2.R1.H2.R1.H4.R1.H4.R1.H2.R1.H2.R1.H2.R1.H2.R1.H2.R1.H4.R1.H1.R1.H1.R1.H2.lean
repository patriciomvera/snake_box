import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s37410 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195157) (lf 57349) (lf 57349)) (node (lf 30239724216359) (lf 1144019866924638272) (lf 30239724216359) (lf 30239724216359)) (node (lf 140750441922748) (lf 1130485978969063432) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564549) (lf 8560036937906308562980) (lf 7852564549) (lf 7852564549))) (node (node (lf 13355835527) (lf 3359067) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 98966515908636) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 1130512369127571492) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930605) (lf 8560262118987189125158) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1215980696489771014) (lf 918841536031588368) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 8929043885775664726162) (lf 139650862661696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309182611) (lf 1130534363923857512) (lf 16309182611) (lf 16309182611)) (node (lf 140753663541480) (lf 9076861052532334362712) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 810733704834072708) (lf 864783498371137576) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107974313) (lf 9371846801737359360040) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728715) (lf 140746884251660) (lf 1728715) (lf 1728715)) (lf 2056427))) (node (node (node (lf 1204359) (lf 3211559) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 92368640737296) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11953940561512599404548) (lf 1130493675819008012) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 7305793448880598712356) (lf 7047274567) (lf 7047274567))) (node (node (lf 110512261111941) (lf 3342697) (lf 110512261111941) (lf 110512261111941)) (node (lf 3154468903) (lf 112161460944936) (lf 3154468903) (lf 3154468903)) (node (lf 1925323) (lf 1130534359494672422) (lf 1925323) (lf 1925323)) (node (lf 139104127393965) (lf 1107986671322398776) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1433743) (lf 11544059948) (lf 1433743) (lf 1433743)) (node (lf 134702591025317) (lf 138553498501216) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443285653) (lf 6124994647185017716744) (lf 16443285653) (lf 16443285653)) (lf 16443662517)) (node (node (lf 1946329101) (lf 900814494413422636) (lf 1946329101) (lf 1946329101)) (node (lf 1564843) (lf 7379517379178834346028) (lf 1564843) (lf 1564843)) (node (lf 2072797) (lf 8707601871202370748430) (lf 2072797) (lf 2072797)) (lf 14093884496544365527102))) (node (node (node (lf 4630618117) (lf 3178809) (lf 4630618117) (lf 4630618117)) (node (lf 31338833158153) (lf 6346436645261274316816) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503794375) (lf 1130511268139532302) (lf 15503794375) (lf 15503794375)) (node (lf 16577781927) (lf 972867685371740196) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 3154485289) (lf 98967723868206) (lf 3154485289) (lf 3154485289)) (node (lf 130306960629901) (lf 138001863278660) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194347) (lf 8781623064364780814404) (lf 16175194347) (lf 16175194347))) (node (node (lf 5435957261) (lf 13690830915) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855654) (lf 9298077833243826683932) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038389123694614) (lf 8560172030501967134728) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 65428660084791)) (node (node (lf 12751913102) (lf 918841538044854318) (lf 12751913102) (lf 12751913102)) (node (lf 12953559197) (lf 8265006131814288850990) (lf 12953559197) (lf 12953559197)) (node (lf 17181712600) (lf 8781623034677966864398) (lf 17181712600) (lf 17181712600)) (lf 141304224686273))) (node (node (node (lf 1006706695) (lf 3293511) (lf 1006706695) (lf 1006706695)) (node (lf 128104447385737) (lf 7084333429808762830864) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745223) (lf 1130533258775068692) (lf 57730333745223) (lf 57730333745223)) (node (lf 1049465172316979368) (lf 9076843009546522525732) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112709673787525) (lf 13087408144) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362412049) (lf 131953475846196) (lf 4362412049) (lf 4362412049)) (node (lf 62128917192781) (lf 1130538759688732742) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 9003056051943247773766) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013707411) (lf 774708756574732316) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 7896017203845363302440) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288983) (lf 639588118269378572) (lf 6510288983) (lf 6510288983)) (lf 7986815065)) (node (node (lf 88255274414894044227608610) (lf 900827140072210486) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575599) (lf 9371846809433940754486) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 6789140491931134230550) (lf 1892547) (lf 1892547)) (lf 3449251)))) (node (node (node (node (lf 286727) (lf 3277079) (lf 286727) (lf 286727)) (node (lf 88859811084653856798556166) (lf 963880282359513160) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581699) (lf 1130511267736879112) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 9076545771971115532324) (lf 16443580645) (lf 16443580645))) (node (node (lf 1122313) (lf 3375457) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 112160655638556) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 1130533259848810532) (lf 128107668906181) (lf 128107668906181)) (node (lf 110016382146554406048989228) (lf 9076843010646034153510) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9731956875) (lf 1080953530431176720) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864341) (lf 138551887888456) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443400389) (lf 1130534364192292972) (lf 16443400389) (lf 16443400389)) (node (lf 16577896691) (lf 1153055660595642472) (lf 16577896691) (lf 16577896691))) (node (node (lf 10256777044238822162438) (lf 918841537642201128) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717040857256) (lf 9371864816135868874792) (lf 101717040857256) (lf 101717040857256)) (node (lf 1810525) (lf 9076861010750892507148) (lf 1810525) (lf 1810525)) (lf 141304224719085))) (node (node (node (lf 1335435) (lf 3326247) (lf 1335435) (lf 1335435)) (node (lf 31338833174565) (lf 100065222246416) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490495621) (lf 1130512367516958732) (lf 13490495621) (lf 13490495621)) (node (lf 7449927719) (lf 8707745998485074772004) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454313395251101828) (lf 3162479) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449600047) (lf 138549740404776) (lf 7449600047) (lf 7449600047)) (node (lf 44535388872717) (lf 1130511270958104632) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368015970476) (lf 7969885260326791331908) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 44531361898509) (lf 11677491246) (lf 44531361898509) (lf 44531361898509)) (node (lf 6936804533563976614036) (lf 139654889193596) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098997070428668052) (lf 9002749773083725561864) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 16443547829)) (node (node (lf 121508719730837) (lf 1080958479508570156) (lf 121508719730837) (lf 121508719730837)) (node (lf 2056363) (lf 7527172396562072010796) (lf 2056363) (lf 2056363)) (node (lf 16980353181) (lf 1153011674090078222) (lf 16980353181) (lf 16980353181)) (lf 140204310388927))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 7046897705) (lf 7379454313390888255504) (lf 7046897705) (lf 7046897705)) (node (lf 15503909063) (lf 1130531059349127182) (lf 15503909063) (lf 15503909063)) (node (lf 7584161865) (lf 1098968476817162276) (lf 7584161865) (lf 7584161865))) (node (node (lf 42334217707533) (lf 3416479) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362461225) (lf 112161863598126) (lf 4362461225) (lf 4362461225)) (node (lf 8707854107422429315212) (lf 1130533261996294212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058031) (lf 1153056757691367492) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 663569) (lf 15033720928) (lf 663569) (lf 663569)) (node (lf 101717107957927) (lf 7379472340983537303592) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 8560181037701221892104) (lf 119311441649815) (lf 119311441649815)) (lf 140204310323415)) (node (node (lf 6510092305) (lf 1144009973803499566) (lf 6510092305) (lf 6510092305)) (node (lf 16980091061) (lf 8855355985369596788782) (lf 16980091061) (lf 16980091061)) (node (lf 827427) (lf 9076861011850404134926) (lf 827427) (lf 827427)) (lf 1157564759124345024))) (node (node (node (lf 1543626759) (lf 3457357) (lf 1543626759) (lf 1543626759)) (node (lf 1044928033423917192) (lf 8855301925681393827856) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874309) (lf 140754333892628) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 1153055656032239652) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049477) (lf 774708755769425936) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124835161132335144) (lf 109963377180726) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 62127843385361) (lf 138004547862608) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584211025) (lf 1044953867785797712) (lf 7584211025) (lf 7584211025))) (node (node (lf 945853788350218387) (lf 878297595318222876) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 35737953558581) (lf 7379517376979811090472) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564384969) (lf 9002749775282748817420) (lf 14564384969) (lf 14564384969)) (lf 7852597305)) (node (node (lf 95119098552453) (lf 900825483422752832) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564855) (lf 9371954895824997842998) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 8560027923010472411158) (lf 1925283) (lf 1925283)) (lf 3260681)))) (node (node (node (node (lf 548883) (lf 3277089) (lf 548883) (lf 548883)) (node (lf 127005338443943) (lf 1144024269602144328) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630403) (lf 1130531058946473992) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 828752496758816804) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205152082650513412) (lf 3514795) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130303739076749) (lf 138548935098396) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296258756) (lf 140754334023716) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 139104127639757) (lf 882806687403638840) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11745239183) (lf 1144003925214478352) (lf 11745239183) (lf 11745239183)) (node (lf 101716973740197) (lf 131955086458956) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443482329) (lf 140754334613612) (lf 16443482329) (lf 16443482329)) (lf 16577880243)) (node (node (lf 118209782145171) (lf 1134999476013858856) (lf 118209782145171) (lf 118209782145171)) (node (lf 516123) (lf 9372080988917983051816) (lf 516123) (lf 516123)) (node (lf 8389369933) (lf 6051207674188580175886) (lf 8389369933) (lf 8389369933)) (lf 9445872513900345131228))) (node (node (node (lf 7158066364012550996100) (lf 3244337) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 117657408552976) (lf 2751782921) (lf 2751782921)) (node (lf 8412634141899923931268) (lf 1130533258238197772) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040927463) (lf 1153029267752779812) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 3309935) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 105564659515436) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 1130531062167699512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826572574767) (lf 972885277557784644) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 139279) (lf 12214362166) (lf 139279) (lf 139279)) (node (lf 9002857884217955877012) (lf 9371729701549977747484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 8560036922513145774088) (lf 65426915254343) (lf 65426915254343)) (lf 7986896983)) (node (node (lf 120958896808084) (lf 1144021519279570988) (lf 120958896808084) (lf 120958896808084)) (node (lf 8389140541) (lf 8855355984270085161004) (lf 8389140541) (lf 8389140541)) (node (lf 1843297) (lf 7969822180245194080270) (lf 1843297) (lf 1843297)) (lf 1148555360443678910))) (node (node (node (lf 10000375941) (lf 3227973) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335525) (lf 8855193839290336739344) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 140754333843470) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 8707836070477622345764) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 86321394720907) (lf 3359103) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583834159) (lf 138550143057966) (lf 7583834159) (lf 7583834159)) (node (lf 16040681615) (lf 140754334285892) (lf 16040681615) (lf 16040681615)) (node (lf 17114718443) (lf 1107994367903793222) (lf 17114718443) (lf 17114718443))) (node (node (lf 79724123619464) (lf 16107044931) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802102669479) (lf 7084333443002902364200) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 1044909887320621064) (lf 135804116066455) (lf 135804116066455)) (lf 1144050111280365750)) (node (node (lf 303139) (lf 864790095440904244) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 7379562419573154644020) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 8560027921910960783380) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1157563658807279808))) (node (node (node (lf 4764917767) (lf 3244369) (lf 4764917767) (lf 4764917767)) (node (lf 1400875) (lf 8855337954478412857360) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 137998776270870) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 9076626837863919976486) (lf 16040943787) (lf 16040943787))) (node (node (lf 6346382602072256233604) (lf 819744752043212816) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124835160998084624) (lf 138550679928886) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 12396716473473078722576) (lf 17181925456) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584161873) (lf 1108004263508508752) (lf 7584161873) (lf 7584161873))) (node (node (lf 1243022085866012676) (lf 918841536836894748) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 4362543159) (lf 7527136365566029725736) (lf 4362543159) (lf 4362543159)) (node (lf 778333) (lf 8707691942095406694412) (lf 778333) (lf 778333)) (lf 1693418338862694456)) (node (node (lf 99517413499013) (lf 1008911880586788928) (lf 99517413499013) (lf 99517413499013)) (node (lf 2089151) (lf 9371909865326282195008) (lf 2089151) (lf 2089151)) (node (lf 1876069) (lf 1153011674626949142) (lf 1876069) (lf 1876069)) (lf 3178765)))) (node (node (node (node (lf 1204357) (lf 3260709) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 1135030262339436640) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940561512800755778) (lf 1130538755527983112) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15369543845) (lf 8781478931584518651940) (lf 15369543845) (lf 15369543845))) (node (node (lf 110510650499207) (lf 3178857) (lf 110510650499207) (lf 110510650499207)) (node (lf 1062944631225090188) (lf 98967321215016) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044953874296242312) (lf 137999850012710) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104396091597) (lf 7969885253729721565240) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1171595) (lf 13087506460) (lf 1171595) (lf 1171595)) (node (lf 103916265447589) (lf 131955757547606) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443449493) (lf 1130538762775740532) (lf 16443449493) (lf 16443449493)) (lf 8389566579)) (node (node (lf 118209782145159) (lf 810742501865848876) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548467) (lf 8855220876281263800364) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 7305649321597894688782) (lf 15101305037) (lf 15101305037)) (lf 2089087))) (node (node (node (lf 2483101701) (lf 3473717) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 139647641436176) (lf 57727112241161) (lf 57727112241161)) (node (lf 12027736542807803314182) (lf 140754333827084) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577847527) (lf 8781541981979301953572) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 123156845821996) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 1130538758749208632) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503584177088541573166) (lf 1107993268392165444) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1140957193) (lf 13087801408) (lf 1140957193) (lf 1140957193)) (node (lf 65424767508519) (lf 7896071240443822080028) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151174) (lf 8560117987306438590472) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8523800631)) (node (node (lf 12751913102) (lf 864786796906020910) (lf 12751913102) (lf 12751913102)) (node (lf 8389107757) (lf 7379517380278345973806) (lf 8389107757) (lf 8389107757)) (node (lf 141302345474265) (lf 972855590743834638) (lf 141302345474265) (lf 141302345474265)) (lf 141304358904033))) (node (node (node (lf 13221666949) (lf 3162439) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160359) (lf 7084324422609508073488) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 1130511268542185492) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789388457) (lf 1153040262869221412) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112710479093899) (lf 3506559) (lf 112710479093899) (lf 112710479093899)) (node (lf 7583670313) (lf 109963242962996) (lf 7583670313) (lf 7583670313)) (node (lf 15973564558) (lf 1130531063107223622) (lf 15973564558) (lf 15973564558)) (node (lf 17114718383) (lf 8781623065464292442182) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 17046986878) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 8855220874082240544808) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108004270018969750) (lf 8560262102494514708488) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 9372058511608756486326)) (node (node (lf 1400995) (lf 1008905283517022260) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 9298023804341949300790) (lf 4228309039) (lf 4228309039)) (node (lf 1876163) (lf 9076861015148939018260) (lf 1876163) (lf 1876163)) (lf 3219847))) (node (node (node (lf 11208302727) (lf 3408215) (lf 11208302727) (lf 11208302727)) (node (lf 15772000427) (lf 8855401004873196158992) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 140754333909014) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792478797) (lf 7969885243834116915238) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7527046286980775231620) (lf 900799095143686160) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 117660629778496) (lf 12148170899) (lf 12148170899)) (node (lf 1990867) (lf 1130537661385048152) (lf 1990867) (lf 1990867)) (node (lf 141303419347177) (lf 140753058463824) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 99516339626117) (lf 1135014318951071772) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825639465) (lf 7896107275837910876200) (lf 3825639465) (lf 3825639465)) (node (lf 104576584825608356753915930) (lf 1062926485121794060) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1040507)) (node (node (lf 8412490009117514285188) (lf 1135012670153392192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197728441) (lf 9371954913417183887446) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258149) (lf 7231871364596804927524) (lf 7047258149) (lf 7047258149)) (lf 3211535))))) (node (node (node (node (node (lf 90117) (lf 3277077) (lf 90117) (lf 90117)) (node (lf 56628540203047) (lf 1144021520621748288) (lf 56628540203047) (lf 56628540203047)) (node (lf 140750441922744) (lf 1130493675550572552) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564517) (lf 8707610890496253411364) (lf 7852564517) (lf 7852564517))) (node (node (lf 11208417415) (lf 3391835) (lf 11208417415) (lf 11208417415)) (node (lf 3020201997) (lf 100066027552796) (lf 3020201997) (lf 3020201997)) (node (lf 128107668906183) (lf 137999715794980) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129722466349) (lf 8781623047872106397734) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961448974183116652550) (lf 963859940119330832) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1482805) (lf 117661166649416) (lf 1482805) (lf 1482805)) (node (lf 14564352197) (lf 1130537662458789992) (lf 14564352197) (lf 14564352197)) (node (lf 140753663525096) (lf 1153056759033544792) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1237015) (lf 900812295390167080) (lf 1237015) (lf 1237015)) (node (lf 106115288719529) (lf 7896125290236420390952) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056403) (lf 9002983962463372509196) (lf 2056403) (lf 2056403)) (lf 2072701))) (node (node (node (lf 1335431) (lf 3227943) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 94567664025616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758963909) (lf 1130494775330652172) (lf 13758963909) (lf 13758963909)) (node (lf 7047274535) (lf 882795692287361060) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261177481) (lf 3195245) (lf 110512261177481) (lf 110512261177481)) (node (lf 7449468971) (lf 117659019165736) (lf 7449468971) (lf 7449468971)) (node (lf 1663115) (lf 1130537658029604902) (lf 1663115) (lf 1663115)) (node (lf 9298240007368016167116) (lf 9076861034940148318264) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1187857) (lf 11543273516) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 139653010145376) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269854691524) (lf 7305586267904576503816) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 16980549861)) (node (node (lf 85837127663780156267462668) (lf 900814488306475052) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056383) (lf 7527136367765052981292) (lf 2056383) (lf 2056383)) (node (lf 1810589) (lf 8781388847497343172622) (lf 1810589) (lf 1810589)) (lf 141304358953199))) (node (node (node (lf 2483200005) (lf 3277113) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 6420223621556246741008) (lf 57728185999397) (lf 57728185999397)) (node (lf 13490512007) (lf 1130512367651176462) (lf 13490512007) (lf 13490512007)) (node (lf 15503777959) (lf 1044925280483409956) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143932939) (lf 3219847) (lf 42333143932939) (lf 42333143932939)) (node (lf 4362461229) (lf 100067235512366) (lf 4362461229) (lf 4362461229)) (node (lf 1062970472097464516) (lf 972885277557686299) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192090799) (lf 1153040265016705092) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 139273) (lf 13691805772) (lf 139273) (lf 139273)) (node (lf 93696104730989123407855638) (lf 6420241649148895789096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 9076680864566774104072) (lf 119311441748167) (lf 119311441748167)) (lf 69826975031351)) (node (node (lf 4362313745) (lf 1008901984982138926) (lf 4362313745) (lf 4362313745)) (node (lf 16980123837) (lf 8855301942174068244526) (lf 16980123837) (lf 16980123837)) (node (lf 843877) (lf 9002983963562884136974) (lf 843877) (lf 843877)) (lf 141304224555201))) (node (node (node (lf 1543577607) (lf 3342663) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160329) (lf 7379481334988652527632) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964745) (lf 1130534358286712852) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080992019110232232) (lf 1153049058962374692) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 95118293082253) (lf 734172510832263184) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583834153) (lf 138550545711156) (lf 7583834153) (lf 7583834153)) (node (lf 53331750395921) (lf 140754334302278) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584211053) (lf 9076843028238220197958) (lf 7584211053) (lf 7584211053))) (node (node (lf 14161191059) (lf 878296495806578716) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 8264952085320225423400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401673) (lf 8559955859918876213260) (lf 5973401673) (lf 5973401673)) (lf 7986815033)) (node (node (lf 88255274378863047984037892) (lf 963877534855512118) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581247) (lf 8265105215404137693238) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 7231862349700968775702) (lf 1892515) (lf 1892515)) (lf 3178761)))) (node (node (node (node (lf 155659) (lf 3391773) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 963880284506996808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 614467) (lf 1130512367248523272) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1153012775078117412) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740061023700435124228) (lf 3408225) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130303739125901) (lf 117658213859356) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502109321) (lf 1130534359360454692) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091627) (lf 9076861025044543668262) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731956875) (lf 1134996725959720976) (lf 9731956875) (lf 9731956875)) (node (lf 64324987297813) (lf 139651399532616) (lf 64324987297813) (lf 64324987297813)) (node (lf 14161584277) (lf 1130537662727225452) (lf 14161584277) (lf 14161584277)) (node (lf 16443662547) (lf 9076870070726705397868) (lf 16443662547) (lf 16443662547))) (node (node (lf 1252047979033059334) (lf 963877533915988008) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 105565532897448) (lf 8855401018067335692328) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510321741) (lf 1153051256375050252) (lf 6510321741) (lf 6510321741)) (lf 141304224653533))) (node (node (node (lf 1597579) (lf 3457321) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 105562780467216) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907571875973) (lf 137998105182220) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986798663) (lf 8781532974780047196196) (lf 7986798663) (lf 7986798663))) (node (node (lf 900812293645844612) (lf 3211631) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449468943) (lf 95669054717996) (lf 7449468943) (lf 7449468943)) (node (lf 59928820162573) (lf 1130512370469748792) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 8560181070686570725444) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1140973577) (lf 12080930868) (lf 1140973577) (lf 1140973577)) (node (lf 9002857885867424759972) (lf 7084306414808068325404) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269451923604) (lf 6789149491433807593480) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 1135041812513980596)) (node (node (lf 121508719730829) (lf 1135001675037114412) (lf 121508719730829) (lf 121508719730829)) (node (lf 1126004373065187498) (lf 8855337969871575646252) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510338135) (lf 7969741115451901263886) (lf 6510338135) (lf 6510338135)) (lf 9445881521099734106302))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 7046766601) (lf 7527028265980833103888) (lf 7046766601) (lf 7046766601)) (node (lf 14430036103) (lf 1130533258372415502) (lf 14430036103) (lf 14430036103)) (node (lf 7584161833) (lf 1107975676206120996) (lf 7584161833) (lf 7584161833))) (node (node (lf 42334217805837) (lf 3441021) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154452497) (lf 117659421818926) (lf 3154452497) (lf 3154452497)) (node (lf 1062970472097415308) (lf 1130534361507938372) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114734831) (lf 972886377069412422) (lf 17114734831) (lf 17114734831))) (node (node (lf 79724190736521) (lf 15033172035) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957911) (lf 7527046293573482151976) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 9002902895471056437256) (lf 135804250415255) (lf 135804250415255)) (lf 140204310323383)) (node (node (lf 158333969596432) (lf 1144009971319988270) (lf 158333969596432) (lf 158333969596432)) (node (lf 12684992669) (lf 9298077843139431333934) (lf 12684992669) (lf 12684992669)) (node (lf 876647) (lf 6789140490831622602772) (lf 876647) (lf 876647)) (lf 1157564759124213952))) (node (node (node (lf 2617368583) (lf 3490125) (lf 2617368583) (lf 2617368583)) (node (lf 8560118005452542083208) (lf 9298023783451228373008) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120437257) (lf 1130494776001740822) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 1153056755543883812) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093893) (lf 774698305241579536) (lf 112710479093893) (lf 112710479093893)) (node (lf 11216124825265393434640) (lf 117659958689846) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 62128917192721) (lf 138004682096720) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 1062968266563715152) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 864780749122306076) (lf 1220629) (lf 1220629)) (node (lf 31339772813353) (lf 7896026211044618059816) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709622509769) (lf 6789149493632830849036) (lf 123709622509769) (lf 123709622509769)) (lf 7852466233)) (node (node (lf 125905692598437) (lf 918839882200670272) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325175) (lf 8265042170506912530496) (lf 17114325175) (lf 17114325175)) (node (lf 1990851) (lf 8781388851895389683734) (lf 1990851) (lf 1990851)) (lf 3293449)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100616656707719) (lf 1080976073842098252) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 1130533257969762312) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 7969822192339821985828) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205152083120300038) (lf 3162467) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130304812884109) (lf 139648446742556) (lf 130304812884109) (lf 130304812884109)) (node (lf 972888033719779464) (lf 1130504672680280102) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104396091621) (lf 7969876246530466807864) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1187983) (lf 1143993478645571600) (lf 1187983) (lf 1187983)) (node (lf 101716973740181) (lf 138552156323916) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832836757) (lf 1130537662861443182) (lf 14832836757) (lf 14832836757)) (lf 16309182643)) (node (node (lf 12282159239) (lf 1135014319756378152) (lf 12282159239) (lf 12282159239)) (node (lf 417835) (lf 7084333445201925619756) (lf 417835) (lf 417835)) (node (lf 6241755165) (lf 6125057700878335901710) (lf 6241755165) (lf 6241755165)) (lf 9445872513900345000124))) (node (node (node (lf 1089541) (lf 3309873) (lf 1089541) (lf 1089541)) (node (lf 7046766631) (lf 123154966773776) (lf 7046766631) (lf 7046766631)) (node (lf 1630279) (lf 1130534357749841932) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 891802891542118436) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 3342703) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971431) (lf 109962706092076) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939107644646129676) (lf 1130533261190987832) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503584177088541573222) (lf 1044942872669454404) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 5435957263) (lf 12885426211) (lf 5435957263) (lf 5435957263)) (node (lf 9002857885867424645268) (lf 7084360458003596869660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 9002758780282980319240) (lf 48934106488855) (lf 48934106488855)) (lf 7986896951)) (node (node (lf 120958896808076) (lf 810743601377476654) (lf 120958896808076) (lf 120958896808076)) (node (lf 4094074925) (lf 9371864818334892130348) (lf 4094074925) (lf 4094074925)) (node (lf 6510338129) (lf 8560117990604973473806) (lf 6510338129) (lf 6510338129)) (lf 141304359002353))) (node (node (node (lf 11074117765) (lf 3260741) (lf 11074117765) (lf 11074117765)) (node (lf 92919941079177) (lf 9371702673355143708688) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453701) (lf 1130493676355878932) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789404841) (lf 8781623046772594769956) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 95117487743115) (lf 3383707) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583686673) (lf 139649654702126) (lf 7583686673) (lf 7583686673)) (node (lf 16040648847) (lf 138001997496390) (lf 16040648847) (lf 16040648847)) (node (lf 140203773485231) (lf 140750776565830) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9731948684) (lf 16912769148) (lf 9731948684) (lf 9731948684)) (node (lf 135802102669463) (lf 7379481348182792060968) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108004270019068102) (lf 1098953083654373384) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1144050111280234678)) (node (node (lf 319523) (lf 918833290969448500) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 7379562420672666271798) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 6789149498030877360148) (lf 1892581) (lf 1892581)) (lf 3162371))) (node (node (node (lf 4765048839) (lf 3293521) (lf 4765048839) (lf 4765048839)) (node (lf 3154485291) (lf 9371846788543219826704) (lf 3154485291) (lf 3154485291)) (node (lf 57730333810761) (lf 1130531059885998102) (lf 57730333810761) (lf 57730333810761)) (node (lf 9224444023324234301610) (lf 1153022670817132582) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7526974222789667537028) (lf 864780748316999696) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 139650191573046) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461164236816) (lf 1130531064315183192) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192107241) (lf 140751984590928) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516339626131) (lf 963856087936163868) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655849) (lf 8265006128515753967656) (lf 3825655849) (lf 3825655849)) (node (lf 761939) (lf 882782498147827724) (lf 761939) (lf 761939)) (lf 1693418338057388088)) (node (node (lf 125906229502117) (lf 1008913531800387648) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 8855355999663247949896) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 7305658333195195957270) (lf 7315726437) (lf 7315726437)) (lf 3195149)))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 1144037461594194016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953832472922519257092) (lf 140754333794312) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 9002839860469435924516) (lf 1892455) (lf 1892455))) (node (node (lf 110512261111943) (lf 3211625) (lf 110512261111943) (lf 110512261111943)) (node (lf 1062952877763674252) (lf 100066832859176) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5167996939) (lf 1130522264866586662) (lf 5167996939) (lf 5167996939)) (node (lf 139104396091565) (lf 972878680488017976) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745222795) (lf 11275624488) (lf 11745222795) (lf 11745222795)) (node (lf 103916265447573) (lf 138552827412566) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443482309) (lf 140754334679156) (lf 16443482309) (lf 16443482309)) (lf 8389566517)) (node (node (lf 963870385950048390) (lf 819749701120606252) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548459) (lf 7084360466799689891884) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 738668409583337486) (lf 16980386013) (lf 16980386013)) (lf 14093884496544902529118))) (node (node (node (lf 4630585349) (lf 3359031) (lf 4630585349) (lf 4630585349)) (node (lf 3825541157) (lf 6198808649475800924176) (lf 3825541157) (lf 3825541157)) (node (lf 98531217821732469624815622) (lf 1130493675953225742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 9002902910864219226148) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (node (lf 855780147877691534) (lf 131952938975276) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306960629957) (lf 140754334187576) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503584177088541540398) (lf 140750642348100) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 44531361882121) (lf 13423108168) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508503) (lf 8855301932278463594524) (lf 65424767508503) (lf 65424767508503)) (node (lf 103366625961301253300994070) (lf 7305793433487435923464) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 7986798679)) (node (node (lf 1228942) (lf 864786790463569966) (lf 1228942) (lf 1228942)) (node (lf 8389107741) (lf 7896026214343152943150) (lf 8389107741) (lf 8389107741)) (node (lf 15101296856) (lf 1044913185855504398) (lf 15101296856) (lf 15101296856)) (lf 141304358904001))) (node (node (node (lf 13221798021) (lf 3211591) (lf 13221798021) (lf 13221798021)) (node (lf 128104447402121) (lf 7379472327789397770256) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933703852103) (lf 1130512368053829652) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789159081) (lf 8707908128071660404772) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112711552835723) (lf 3539327) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362444817) (lf 112162266251316) (lf 4362444817) (lf 4362444817)) (node (lf 15973531790) (lf 1130533262130511942) (lf 15973531790) (lf 15973531790)) (node (lf 9372026984762366017710) (lf 9002983994349209714758) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1543675923) (lf 17046683715) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 6715425583125804515368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 9003056017858387312648) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 7986913385)) (node (node (lf 1466531) (lf 1080962877555081268) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 9371810780636921724982) (lf 8523341879) (lf 8523341879)) (node (lf 1876131) (lf 1153051256911921172) (lf 1876131) (lf 1876131)) (lf 3252619))) (node (node (node (lf 13355786375) (lf 3424599) (lf 13355786375) (lf 13355786375)) (node (lf 11745452171) (lf 92369446043676) (lf 11745452171) (lf 11745452171)) (node (lf 99135754527527676485877828) (lf 1130494776941264932) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 68726792478765) (lf 8560181054193896308774) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7527046286980976582788) (lf 900827137522073616) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16308936883) (lf 123158187999296) (lf 16308936883) (lf 16308936883)) (node (lf 1728659) (lf 1130538760896692312) (lf 1728659) (lf 1728659)) (node (lf 1153054011731837160) (lf 1108015258624950352) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537312389) (lf 1144021518205829148) (lf 10537312389) (lf 10537312389)) (node (lf 4362543145) (lf 8265042157312772997160) (lf 4362543145) (lf 4362543145)) (node (lf 1810643) (lf 1071933684510752780) (lf 1810643) (lf 1810643)) (lf 2072827)) (node (node (lf 8412526037914533249156) (lf 1135012667535679552) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115624304824) (lf 1130480481410842632) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852630117) (lf 7305658340891777351716) (lf 7852630117) (lf 7852630117)) (lf 3244303))))) (node (node (node (node (node (lf 155653) (lf 3162391) (lf 155653) (lf 155653)) (node (lf 88858040197222780681601030) (lf 918844280247222307) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140750441906360) (lf 1130494775062216712) (lf 140750441906360) (lf 140750441906360)) (node (lf 6778560549) (lf 8781397866791225835556) (lf 6778560549) (lf 6778560549))) (node (node (lf 13355901063) (lf 3440987) (lf 13355901063) (lf 13355901063)) (node (lf 7315234853) (lf 105563585773596) (lf 7315234853) (lf 7315234853)) (node (lf 119310502125705) (lf 1130522264732368932) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792429645) (lf 9076770953051996094502) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1215997189231337482) (lf 963849490866397200) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 31339638464533) (lf 123158724870216) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443449555) (lf 1130538761970434152) (lf 16443449555) (lf 16443449555)) (node (lf 1990771) (lf 9076861061328427384936) (lf 1990771) (lf 1990771))) (node (node (lf 1252030384766599174) (lf 900827139132686376) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 106115288703145) (lf 8855355982071061905448) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056395) (lf 9076770938758344933388) (lf 2056395) (lf 2056395)) (lf 14020088513050675216444))) (node (node (node (lf 1597575) (lf 3260711) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 95667175669776) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 1130504670935449612) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986864231) (lf 7969876235535350530084) (lf 7986864231) (lf 7986864231))) (node (node (lf 756683911430455428) (lf 3244397) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3154436111) (lf 123156577386536) (lf 3154436111) (lf 3154436111)) (node (lf 1679437) (lf 1130538757541249062) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167084) (lf 1153056756886061112) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9346855575561) (lf 13087637548) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859460757) (lf 138554572243056) (lf 134702859460757) (lf 134702859460757)) (node (lf 990910679371776148) (lf 738665111048454152) (lf 990910679371776148) (lf 990910679371776148)) (lf 139104664461493)) (node (node (lf 103914386137229) (lf 918828892922937388) (lf 103914386137229) (lf 103914386137229)) (node (lf 1466539) (lf 8265006130714777223212) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 9002749776382260445198) (lf 16980353229) (lf 16980353229)) (lf 141304358953151))) (node (node (node (lf 4630683653) (lf 3359035) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 6715371526736136437776) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 137998239399950) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266164902) (lf 1062939679261327396) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957921293) (lf 3375485) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154485265) (lf 105564793733166) (lf 3154485265) (lf 3154485265)) (node (lf 990904631520952460) (lf 1130522266879852612) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203907735783) (lf 9076843027138708570180) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5435957257) (lf 14362632278) (lf 5435957257) (lf 5435957257)) (node (lf 93696104703966975552176150) (lf 6641602578033813061672) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441748119) (lf 891787498379329544) (lf 119311441748119) (lf 119311441748119)) (lf 140204310421719)) (node (node (lf 6509797393) (lf 1080959579020197934) (lf 6509797393) (lf 6509797393)) (node (lf 12685058221) (lf 7527172397661583638574) (lf 12685058221) (lf 12685058221)) (node (lf 876645) (lf 9076770939857856561166) (lf 876645) (lf 876645)) (lf 141303419248833))) (node (node (node (lf 2617319431) (lf 3375433) (lf 2617319431) (lf 2617319431)) (node (lf 828755251310133384) (lf 8855220860888101011472) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259986953) (lf 1130537656821645332) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992018976014504) (lf 9076861023945032040484) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 112710479126669) (lf 702640711203520528) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583834129) (lf 139650057355316) (lf 7583834129) (lf 7583834129)) (node (lf 62127843418129) (lf 138003205521488) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856913489) (lf 9076861042636729712710) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 783715955829489692) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 9371756729744811786280) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 1153002877862707212) (lf 6510288969) (lf 6510288969)) (lf 7986683961)) (node (node (lf 88255274414891845003001860) (lf 1008906383028650038) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114341567) (lf 8855401025763917086774) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 738672807629848598) (lf 1990891) (lf 1990891)) (lf 3211529)))) (node (node (node (node (lf 286731) (lf 3178785) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 1080973874818842696) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 680003) (lf 137997836746760) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 7231952429390097743908) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740205138888510980100) (lf 3440993) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915460010125) (lf 123155772080156) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595131529) (lf 1130537657895387172) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873101) (lf 1153055656166457382) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9731956871) (lf 1134986279256612880) (lf 9731956871) (lf 9731956871)) (node (lf 93091568025198314593337364) (lf 117661435084876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443400341) (lf 1108015258624950299) (lf 16443400341) (lf 16443400341)) (node (lf 16443662515) (lf 9076897092324469669996) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 1008898686447255592) (lf 12282159251) (lf 12282159251)) (node (lf 105565532881064) (lf 9371909852132142661672) (lf 105565532881064) (lf 105565532881064)) (node (lf 8389402717) (lf 9076897039547911536652) (lf 8389402717) (lf 8389402717)) (lf 141304224653501))) (node (node (node (lf 1335443) (lf 3178801) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 109960827043856) (lf 57727112241189) (lf 57727112241189)) (node (lf 15369609413) (lf 1130522263121756172) (lf 15369609413) (lf 15369609413)) (node (lf 7986798631) (lf 9002893903664964468772) (lf 7986798631) (lf 7986798631))) (node (node (lf 900812294115631238) (lf 3244399) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 61026049810471) (lf 98967589650476) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 138001057972280) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007367613317292) (lf 9076689904751377694788) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1140973577) (lf 12080144436) (lf 1140973577) (lf 1140973577)) (node (lf 9002857885867424759956) (lf 7379454319987958022172) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269854576788) (lf 7305658325498614562824) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 2023543)) (node (node (lf 103364630315148) (lf 1144008874291871788) (lf 103364630315148) (lf 103364630315148)) (node (lf 1548349) (lf 9298059827641410191404) (lf 1548349) (lf 1548349)) (node (lf 8523620447) (lf 9076545759876487626766) (lf 8523620447) (lf 8523620447)) (lf 1153061709118619838))) (node (node (node (lf 11074084997) (lf 3178821) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999369) (lf 7895963147455695224848) (lf 57728185999369) (lf 57728185999369)) (node (lf 127008023044231) (lf 1130537656418992142) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047028777) (lf 140748494864420) (lf 7047028777) (lf 7047028777))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583686697) (lf 123156980039726) (lf 7583686697) (lf 7583686697)) (node (lf 16040681671) (lf 1130537660042870852) (lf 16040681671) (lf 16040681671)) (node (lf 140203907735727) (lf 1044943972181082182) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 79724123619464) (lf 15033983072) (lf 79724123619464) (lf 79724123619464)) (node (lf 105015777091751) (lf 8855211866882985787432) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164807) (lf 9076689871766028861448) (lf 135804116164807) (lf 135804116164807)) (lf 140204310192311)) (node (node (lf 158336117375004) (lf 1144021519413788718) (lf 158336117375004) (lf 158336117375004)) (node (lf 16980091053) (lf 7379517383576880857140) (lf 16980091053) (lf 16980091053)) (node (lf 843843) (lf 7305649324896429572116) (lf 843843) (lf 843843)) (lf 9482770506746634698944))) (node (node (node (lf 4764852231) (lf 3178833) (lf 4764852231) (lf 4764852231)) (node (lf 1044936279962468488) (lf 9371810759746200797200) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745221) (lf 1130504671606538262) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 7969822193439333613606) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 783715955024183312) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124835161132335120) (lf 123157516910646) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 12396716465226405969936) (lf 138005084799056) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584194665) (lf 1071975465952673872) (lf 7584194665) (lf 7584194665))) (node (node (lf 10182836931262867980292) (lf 900805692213452828) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3825655861) (lf 9371765736944066543656) (lf 3825655861) (lf 3825655861)) (node (lf 15101272265) (lf 747674509326467084) (lf 15101272265) (lf 15101272265)) (lf 7047159865)) (node (node (lf 99517145063557) (lf 918841539252813888) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564847) (lf 8855355995265201438784) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 9002749780780306956310) (lf 1990819) (lf 1990819)) (lf 3326217)))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1106053) (lf 1106053)) (node (lf 127004935774343) (lf 1135019269370642508) (lf 127004935774343) (lf 127004935774343)) (node (lf 1728707) (lf 1130534357481406472) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 8560118002699601379364) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205152083120300036) (lf 3195235) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 846771849111306380) (lf 94569274638376) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044945627757707400) (lf 1130511269750145062) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057823949) (lf 8560172056890246201400) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11745239183) (lf 10940022812) (lf 11745239183) (lf 11745239183)) (node (lf 134702591025331) (lf 139651667968076) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443449541) (lf 1130538762373087342) (lf 16443449541) (lf 16443449541)) (lf 9224480056519836713138)) (node (node (lf 14429642887) (lf 1144021519011135528) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558540946620442) (lf 7379481350381815316524) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369885) (lf 6789140487533087719438) (lf 8389369885) (lf 8389369885)) (lf 9445872513899808129212))) (node (node (node (lf 872488965) (lf 3326257) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 131951059927056) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736550504451858498) (lf 1130537656284774412) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638257863) (lf 7969885242734605287460) (lf 15638257863) (lf 15638257863))) (node (node (lf 80396297311661228071944203) (lf 3482023) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 105015105872015) (lf 112161729380396) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871749) (lf 1130534360702631992) (lf 130305886871749) (lf 130305886871749)) (node (lf 110621361578709332567834670) (lf 1062957271447371844) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5435957263) (lf 12886237248) (lf 5435957263) (lf 5435957263)) (node (lf 1499191) (lf 7084369465202851627036) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 7231952413996934955016) (lf 65426915254295) (lf 65426915254295)) (lf 8523800679)) (node (node (lf 990895282651824268) (lf 819750800632234030) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4094074909) (lf 7527082325669036064814) (lf 4094074909) (lf 4094074909)) (node (lf 6510288977) (lf 9002839848374808018958) (lf 6510288977) (lf 6510288977)) (lf 141304359002337))) (node (node (node (lf 13221601413) (lf 3293509) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402149) (lf 6420241635954756255760) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166964805) (lf 1130494775867523092) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608430249) (lf 9002983975657512042532) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112709673787531) (lf 3408255) (lf 112709673787531) (lf 112709673787531)) (node (lf 4362444841) (lf 100067638165556) (lf 4362444841) (lf 4362444841)) (node (lf 15973564614) (lf 972886377069330459) (lf 15973564614) (lf 15973564614)) (node (lf 17114718439) (lf 8560262136579375169606) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731948680) (lf 16912449603) (lf 9731948680) (lf 9731948680)) (node (lf 135801968418983) (lf 7527055300772736909352) (lf 135801968418983) (lf 135801968418983)) (node (lf 972895731106496662) (lf 1107960283043332104) (lf 972895731106496662) (lf 972895731106496662)) (lf 1112522164304265398)) (node (node (lf 1351843) (lf 918841538447507508) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 7896071254737473241142) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 9002983966861419020308) (lf 1925349) (lf 1925349)) (lf 3187075))) (node (node (node (lf 9597689991) (lf 3342673) (lf 9597689991) (lf 9597689991)) (node (lf 11745468587) (lf 7896125277042280857616) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 1130534358420930582) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 882796791798988838) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 900799095143424016) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691405331) (lf 109964048269376) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 1130533263338471512) (lf 1728595) (lf 1728595)) (node (lf 141303419363565) (lf 1099005860212703312) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10537312403) (lf 1080953531236483100) (lf 10537312403) (lf 10537312403)) (node (lf 35737953542185) (lf 9298023796645367906344) (lf 35737953542185) (lf 35737953542185)) (node (lf 778267) (lf 972854491232206860) (lf 778267) (lf 778267)) (lf 1693417238545760312)) (node (node (lf 6641602578041397330052) (lf 1080969474624847936) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 532537) (lf 9298077857433082495048) (lf 532537) (lf 532537)) (node (lf 7852597349) (lf 9076861016248450646038) (lf 7852597349) (lf 7852597349)) (lf 3244301)))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 1597573) (lf 1597573)) (node (lf 8486322024707362447522) (lf 1135039058432458864) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681079912863791333380) (lf 1130481581190922252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 9076626836764408348708) (lf 7449944167) (lf 7449944167))) (node (node (lf 92918464454789) (lf 3228009) (lf 92918464454789) (lf 92918464454789)) (node (lf 1062952877763625100) (lf 105564391079976) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679563) (lf 1130531060959739942) (lf 1679563) (lf 1679563)) (node (lf 132507057627309) (lf 1044936275599687736) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11745222791) (lf 11274838056) (lf 11745222791) (lf 11745222791)) (node (lf 134702859493557) (lf 139652339056726) (lf 134702859493557) (lf 134702859493557)) (node (lf 14832672917) (lf 140754334695542) (lf 14832672917) (lf 14832672917)) (lf 16980549875)) (node (node (lf 237595) (lf 864785697394393132) (lf 237595) (lf 237595)) (node (lf 2056381) (lf 7379508371979579588652) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 7969732108252646506510) (lf 15101304989) (lf 15101304989)) (lf 14093884496544902529086))) (node (node (node (lf 1409392645) (lf 3424567) (lf 1409392645) (lf 1409392645)) (node (lf 2751766537) (lf 6715317483540607893520) (lf 2751766537) (lf 2751766537)) (node (lf 12027736550504384708614) (lf 1130494775464869902) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911015) (lf 9076689887159191650340) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260774) (lf 138550008840236) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121509793800333) (lf 891820483057057819) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503584176538450182190) (lf 8560262135479863541828) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 139277) (lf 13422362691) (lf 139277) (lf 139277)) (node (lf 65424633159703) (lf 9371810766343270563868) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 882780299124572168) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986667575)) (node (node (lf 1556630) (lf 878307492130979886) (lf 1556630) (lf 1556630)) (node (lf 12953559221) (lf 9371765740242601426990) (lf 12953559221) (lf 12953559221)) (node (lf 140752589652184) (lf 1098956382189256718) (lf 140752589652184) (lf 140752589652184)) (lf 141304358772929))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716168319113) (lf 7527046280379342618640) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874311) (lf 137998642053140) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080992019110461640) (lf 8781695104366632828964) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 86321394720901) (lf 10939924496) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583834157) (lf 117659824472116) (lf 7583834157) (lf 7583834157)) (node (lf 53331750395977) (lf 1130534361642156102) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 9076770970644182138950) (lf 1974385) (lf 1974385))) (node (node (lf 3422740499) (lf 17047249022) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651925158) (lf 7084360464600666636328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 9076842994153359736840) (lf 1777753) (lf 1777753)) (lf 7986913369)) (node (node (lf 1351717) (lf 1144013272338382900) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 7896107283534492270646) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 9076897043945958047764) (lf 1925351) (lf 1925351)) (lf 3318163))) (node (node (node (lf 10134610055) (lf 3490135) (lf 10134610055) (lf 10134610055)) (node (lf 15772016811) (lf 94568469331996) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125765) (lf 1130504672546062372) (lf 119310502125765) (lf 119310502125765)) (node (lf 59930564993069) (lf 972868784883367974) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1171471) (lf 918823943845543952) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 131954281152576) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 140754334449752) (lf 16309215443) (lf 16309215443)) (node (lf 132507124990184) (lf 1108019656671526992) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12147990677) (lf 774711505823563816) (lf 12147990677) (lf 12147990677)) (node (lf 11511056563710617616424) (lf 8855337967672552390696) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1810635) (lf 1098955282677628940) (lf 1810635) (lf 1810635)) (lf 2089211)) (node (node (lf 8412526040113556504708) (lf 1135014321366990912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 1130481580922486792) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 747687703466000420) (lf 7315693637) (lf 7315693637)) (lf 3260687))))) (node (node (node (node (node (lf 90119) (lf 3227927) (lf 90119) (lf 90119)) (node (lf 88859811120685952419553314) (lf 918844288233209928) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 565315) (lf 1130504670667014152) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 9002758795676143108132) (lf 15906709733) (lf 15906709733))) (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 7315234829) (lf 109961632350236) (lf 7315234829) (lf 7315234829)) (node (lf 128106595147913) (lf 1130531060825522212) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792233005) (lf 9003056034351061729318) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1215997189231337478) (lf 1008895936393117712) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 64325255864357) (lf 131954818023496) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564352149) (lf 140754334580840) (lf 14564352149) (lf 14564352149)) (node (lf 7986913395) (lf 9076897090125446414440) (lf 7986913395) (lf 7986913395))) (node (node (lf 1252047976952643590) (lf 918826688060915747) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 105565532897460) (lf 9298077839840896450600) (lf 105565532897460) (lf 105565532897460)) (node (lf 137453719142602) (lf 9076842996352382992396) (lf 137453719142602) (lf 137453719142602)) (lf 14020088513050138345532))) (node (node (node (lf 1204363) (lf 3309863) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 98965710602256) (lf 2751782949) (lf 2751782949)) (node (lf 15369576645) (lf 1130511268005314572) (lf 15369576645) (lf 15369576645)) (node (lf 7449927751) (lf 8560172045895129923620) (lf 7449927751) (lf 7449927751))) (node (node (lf 900799099506311300) (lf 3309933) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468967) (lf 131952670539816) (lf 7449468967) (lf 7449468967)) (node (lf 59928820162629) (lf 140754334040102) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855504637150434525356) (lf 891820483728162884) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1140973581) (lf 11678277678) (lf 1140973581) (lf 1140973581)) (node (lf 134702322458773) (lf 139654083887216) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269854691476) (lf 7969732104954111623176) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 16980549813)) (node (node (lf 121506572181645) (lf 1008900885470511148) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056371) (lf 8855301941074556616748) (lf 2056371) (lf 2056371)) (node (lf 14832738461) (lf 9076536752677232869390) (lf 14832738461) (lf 14832738461)) (lf 141304358887615))) (node (node (node (lf 4630814725) (lf 3522875) (lf 4630814725) (lf 4630814725)) (node (lf 3825541129) (lf 7084306408210998558736) (lf 3825541129) (lf 3825541129)) (node (lf 118210990497927) (lf 1130522263255973902) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 1071946878650286116) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 3391869) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583686701) (lf 109962840309806) (lf 7583686701) (lf 7583686701)) (node (lf 1062970472097464460) (lf 1130531062973005892) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194343) (lf 9076861041537218084932) (lf 16175194343) (lf 16175194343))) (node (node (lf 5435957257) (lf 14362001475) (lf 5435957257) (lf 5435957257)) (node (lf 93696104730989123407757334) (lf 7084324435803647606824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415303) (lf 7969885227341442498568) (lf 135804250415303) (lf 135804250415303)) (lf 140204310421687)) (node (node (lf 6510092317) (lf 1135002774548742190) (lf 6510092317) (lf 6510092317)) (node (lf 12685058205) (lf 8855337970971087274030) (lf 12685058205) (lf 12685058205)) (node (lf 827459) (lf 9003056021156922195982) (lf 827459) (lf 827459)) (lf 1157564759124345056))) (node (node (node (lf 4764803079) (lf 3391821) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279962468516) (lf 7379562399781945344016) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933703852101) (lf 1130538756333289492) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925227) (lf 9076897052742051069988) (lf 1925227) (lf 1925227))) (node (node (lf 112711552868493) (lf 756694357259911184) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908652483279650832) (lf 105565330604086) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 53331750363153) (lf 138004279394384) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584211049) (lf 9076897071433748742214) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161207443) (lf 783712101566103580) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 7084369471799921393704) (lf 1515577) (lf 1515577)) (node (lf 15101272279) (lf 738667310071709708) (lf 15101272279) (lf 15101272279)) (lf 7852597337)) (node (node (lf 99517413531813) (lf 1144021519950659638) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 9371909859828724056118) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 7969732112650693017622) (lf 1925315) (lf 1925315)) (lf 3227913)))) (node (node (node (node (lf 286739) (lf 3211553) (lf 286739) (lf 286739)) (node (lf 100617059377319) (lf 1144024267454660680) (lf 100617059377319) (lf 100617059377319)) (node (lf 1614019) (lf 1130522262853320712) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 7305739405685070168100) (lf 16443613413) (lf 16443613413))) (node (node (lf 79791760605864921497911300) (lf 3490145) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304812884133) (lf 131951865233436) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906121) (lf 1130538757407031332) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057873069) (lf 7305793459875714990136) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731956871) (lf 1135014318145765392) (lf 9731956871) (lf 9731956871)) (node (lf 93091568007182266614972436) (lf 123158993305676) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832836805) (lf 1130538762238869612) (lf 14832836805) (lf 14832836805)) (node (lf 16577880275) (lf 1153056760375722092) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642899) (lf 1080971124227833896) (lf 14429642899) (lf 14429642899)) (node (lf 516147) (lf 9372026945722454507560) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 6051198666989325418510) (lf 6510321693) (lf 6510321693)) (lf 139104664527037))) (node (node (node (lf 1597587) (lf 3211569) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 112159850332176) (lf 3825541159) (lf 3825541159)) (node (lf 13758931077) (lf 1130531059214909452) (lf 13758931077) (lf 13758931077)) (node (lf 6912794663) (lf 9076680879959936892964) (lf 6912794663) (lf 6912794663))) (node (node (lf 900812294115631236) (lf 3285391) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 61026049777679) (lf 100067101294636) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 1130522266074546232) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 1153030369411907652) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898505) (lf 12215148598) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002839869819446395028) (lf 7084333436405832597532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 7969741112153366380552) (lf 1761367) (lf 1761367)) (lf 8523800691)) (node (node (lf 120956816359564) (lf 1144008871808360492) (lf 120956816359564) (lf 120956816359564)) (node (lf 4362575901) (lf 9371846803936382615596) (lf 4362575901) (lf 4362575901)) (node (lf 8523604055) (lf 828740402130911246) (lf 8523604055) (lf 8523604055)) (lf 1153061709118554302))) (node (node (node (lf 13221568645) (lf 3195205) (lf 13221568645) (lf 13221568645)) (node (lf 89464347826474012186542088) (lf 8264898028930557345808) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 8486466154191170060422) (lf 1130538755930636302) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807456308923179341512744) (lf 8560262117887677497380) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81000834017453136398098436) (lf 3506557) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 4362461201) (lf 131953073193006) (lf 4362461201) (lf 4362461201)) (node (lf 13624729743) (lf 1130538759554515012) (lf 13624729743) (lf 13624729743)) (node (lf 16175194287) (lf 1098987168514834502) (lf 16175194287) (lf 16175194287))) (node (node (lf 79724123619464) (lf 16107462768) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107859607) (lf 6715398561528040243240) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 972852292208951304) (lf 118211661586583) (lf 118211661586583)) (lf 1144050111280365782)) (node (node (lf 158336117374992) (lf 819754099167117364) (lf 158336117374992) (lf 158336117374992)) (node (lf 16980091037) (lf 8855256909476329340980) (lf 16980091037) (lf 16980091037)) (node (lf 876579) (lf 738671708118220820) (lf 876579) (lf 876579)) (lf 1157564758318907584))) (node (node (node (lf 2617434119) (lf 3211601) (lf 2617434119) (lf 2617434119)) (node (lf 1044936279962452104) (lf 7896107262643771342864) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933166948361) (lf 1130512368188047382) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726059) (lf 8560118003799113007142) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552966797) (lf 810737552788455440) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124835161132302352) (lf 131953610063926) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 12396716473473078755344) (lf 138005219033168) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7584194641) (lf 1098997064119550032) (lf 7584194641) (lf 7584194641))) (node (node (lf 1243008891726479364) (lf 900827138327379996) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 35737953558569) (lf 7379562412976084877352) (lf 35737953558569) (lf 35737953558569)) (node (lf 123159866687688) (lf 828739302619283468) (lf 123159866687688) (lf 123159866687688)) (lf 1693418338862825528)) (node (node (lf 125906229469349) (lf 963875879145463872) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 9298077853035035983936) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 9076536757075279380502) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522827)))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 1144031961552699459) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 1130537656016338952) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 8707691955289546227748) (lf 16443547813) (lf 16443547813))) (node (node (lf 92918464454791) (lf 3342691) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062952877763674276) (lf 95668786282536) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044953874296258696) (lf 1130512369261789222) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057823917) (lf 891813886658396216) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745222795) (lf 10469531676) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573461) (lf 123159664394326) (lf 134702322573461) (lf 134702322573461)) (node (lf 14564237461) (lf 140754334629998) (lf 14564237461) (lf 14564237461)) (lf 2007157)) (node (node (lf 14429905047) (lf 783720904101576748) (lf 14429905047) (lf 14429905047)) (node (lf 1564861) (lf 8264925065921484406828) (lf 1564861) (lf 1564861)) (node (lf 1843421) (lf 7231862345302922264590) (lf 1843421) (lf 1843421)) (lf 9335178535360133824700))) (node (node (node (lf 1409359877) (lf 3391797) (lf 1409359877) (lf 1409359877)) (node (lf 57728185999399) (lf 138548129792016) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027664485213765386246) (lf 1130538755796418572) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257831) (lf 8560181053094384680996) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 117659287601196) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 1130537659237564472) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143666995246) (lf 1071964470836330564) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1140957193) (lf 12885450816) (lf 1140957193) (lf 1140957193)) (node (lf 31339772698647) (lf 7527136358968959959068) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 828737103596027912) (lf 65426780905495) (lf 65426780905495)) (lf 8523800663)) (node (node (lf 12819030159) (lf 878301994572759086) (lf 12819030159) (lf 12819030159)) (node (lf 8389107765) (lf 7084369475098456277038) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517712) (lf 9076626824669780443150) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304359002305))) (node (node (node (lf 11074183301) (lf 3342661) (lf 11074183301) (lf 11074183301)) (node (lf 101716168335497) (lf 6715389541134645952528) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 1130504671472320532) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789388489) (lf 9076770951952484466724) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95118293049483) (lf 3441023) (lf 95118293049483) (lf 95118293049483)) (node (lf 3020234769) (lf 105565196386356) (lf 3020234769) (lf 3020234769)) (node (lf 13557612686) (lf 1130522267014070342) (lf 13557612686) (lf 13557612686)) (node (lf 16040911023) (lf 8707836089169320017990) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731932296) (lf 16913031292) (lf 9731932296) (lf 9731932296)) (node (lf 135802505322663) (lf 8264925063722461151272) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004270019068054) (lf 140746615816200) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1144050110474928310)) (node (node (lf 1368227) (lf 963869287243235380) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 8265006136212335362102) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 9076843000750429503508) (lf 1990885) (lf 1990885)) (lf 3195139))) (node (node (node (lf 10134560903) (lf 3359063) (lf 10134560903) (lf 10134560903)) (node (lf 11611234443) (lf 8855355968876922372112) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 1130538756467507222) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930667) (lf 7969876236634862157862) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7527046286980976582794) (lf 900809545336029200) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282405043) (lf 112163071557696) (lf 12282405043) (lf 12282405043)) (node (lf 1761491) (lf 1130534362850115672) (lf 1761491) (lf 1761491)) (node (lf 141303419363561) (lf 1108013059601662032) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12147925139) (lf 1134996726765027356) (lf 12147925139) (lf 12147925139)) (node (lf 4362543157) (lf 7527172394363048755240) (lf 4362543157) (lf 4362543157)) (node (lf 680011) (lf 1044912086343876620) (lf 680011) (lf 680011)) (lf 1024123)) (node (node (lf 8412526040113757855906) (lf 1080969471201927232) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744825) (lf 9372081006510169096264) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258181) (lf 6789149506826970382372) (lf 7047258181) (lf 7047258181)) (lf 3162383)))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 1138823) (lf 1138823)) (node (lf 8486285992611741450374) (lf 85771570872336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940559313576148996) (lf 1130484879725854732) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986815079) (lf 1153022670682914852) (lf 7986815079) (lf 7986815079))) (node (node (lf 110510650499205) (lf 3309929) (lf 110510650499205) (lf 110510650499205)) (node (lf 1433647) (lf 109962437656616) (lf 1433647) (lf 1433647)) (node (lf 13758980235) (lf 1130533259983028262) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590605) (lf 1098979471933440056) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1171591) (lf 13087604776) (lf 1171591) (lf 1171591)) (node (lf 101716973625493) (lf 131956428636256) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443482261) (lf 630578719991365640) (lf 16443482261) (lf 16443482261)) (lf 139104664576181)) (node (node (lf 1286173) (lf 878307491996762156) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 7527082324569524437036) (lf 1564851) (lf 1564851)) (node (lf 1810637) (lf 8560027918612425900046) (lf 1810637) (lf 1810637)) (lf 14093884496544902398014))) (node (node (node (lf 2483134469) (lf 3522871) (lf 2483134469) (lf 2483134469)) (node (lf 7046766629) (lf 9371648630159615164432) (lf 7046766629) (lf 7046766629)) (node (lf 14430052551) (lf 1130504671069667342) (lf 14430052551) (lf 14430052551)) (node (lf 16577781959) (lf 1153030367264423972) (lf 16577781959) (lf 16577781959))) (node (node (lf 909820592747806859) (lf 3539321) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1071961176664260750) (lf 139649520484396) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886822541) (lf 1130512371275055172) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735787) (lf 8707836088069808390212) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5435957261) (lf 13423370312) (lf 5435957261) (lf 5435957261)) (node (lf 93694038668630720082395158) (lf 8855337961075482624028) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215052822) (lf 7969876220142187741192) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 69826975260727)) (node (node (lf 1556622) (lf 900815593925050414) (lf 1556622) (lf 1556622)) (node (lf 12953559213) (lf 7379562416274619760686) (lf 12953559213) (lf 12953559213)) (node (lf 17181712604) (lf 8560262105793049591822) (lf 17181712604) (lf 17181712604)) (lf 141304224686305))) (node (node (node (lf 1105927) (lf 3260743) (lf 1105927) (lf 1105927)) (node (lf 128105521160357) (lf 8855211853688846254096) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453641) (lf 1130531059751780372) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080992019110461608) (lf 9003056033251550101540) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 95117487743109) (lf 9664225296) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583670289) (lf 123157382692916) (lf 7583670289) (lf 7583670289)) (node (lf 62127843418185) (lf 1130537660177088582) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946281) (lf 1153040265150922822) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 756694358065217564) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 7379508369780556333096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 9076861008551869251592) (lf 53332287348809) (lf 53332287348809)) (lf 7986913337)) (node (node (lf 29140078370853) (lf 864791194952532022) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575607) (lf 9298059833138968330294) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 6125057705276382412822) (lf 1990887) (lf 1990887)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3539287) (lf 11208351879) (lf 11208351879)) (node (lf 8633859947400709554314) (lf 95667980976156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 1130511269615927332) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930637) (lf 140748629082150) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9961448974183116652550) (lf 918813493921603600) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16308953267) (lf 138551351017536) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 1130533264412213352) (lf 14430134419) (lf 14430134419)) (node (lf 140753663541484) (lf 140753998102608) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12147925125) (lf 810740302842593320) (lf 12147925125) (lf 12147925125)) (node (lf 106115288719541) (lf 9298059825442386935848) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 1107962482066587660) (lf 2056413) (lf 2056413)) (lf 2056435)) (node (node (lf 1368103) (lf 1144019869408149568) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 1130484879457419272) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 7969741127546529169444) (lf 7315693605) (lf 7315693605)) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p37410 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d40a947db877e0fec02784bb096a12fc308840f1e6a3b9c13b8edd1e6a013c207815300ea078e01884fb0b0d033e59f84bb096a12fc35084a50c22103c14082930dea3a147f385e30c3618c431e863b1dee34146c38f071d123b8c0a481d31db6013c6ee83bf1b0a0fec77e8ee702a60a2413b80751cc200c401f8603044e078c40b87db0fea033c0d08dd702c6161a6c2c7a71b0a1f1a77ec3bf009e34142078edd07f53b9e14a83ab04ba0c440fd4edd8b0e06f40b380770062029413b825d05293b6e20480731dee05246c38d5d006a08c422f8ffc9d0b103c7f04ddd8fa236167f485869b07023c40ac81518cb230c3f24b3f897612d425f80ef0d421844207828105261bd47f08fe70c3618f431d8ff518ca360c2fa8767167e33bc8028ef0967f2cfc22e8ce1200a3b7259fc6f1167e16ec7428d850fa208cc0a083f30c9e0bc444e8831916e20c259fc48b0a2e140c59f8587186e06846334dd58c9e08246c6cf211131360e77e8d8d1dce1bc422e8d8290e7221c4394d839a32161c211850b167e06846ee4c658eb61d84632877d0b0e108c281850b1dde360c76d90071ba9319663287c6a01323044164c658eb6108c2dd85030a2e161c7f98cdf186a3194803c6f108ba068459f4ff58c7612ec25a84bf0d421bd40ab86d50f8e16ec7fa90058a06161a801cfbb1fee023a800cfd110d93ffe2048ffd88723fee0478ff990b23fde46087e29feb3fcc7f786f10292108c5384ff399da3fc63ad8cee9fdf11dc22e8c0a9fdb09d415d4feb996e0c146324fe7897612d425f86a10c221bd43898f850efa1e9c7f385871e6a0efc3e88fe98a0616ea7c2c7c90db60efc7c24fe7881e17bc7f2c77f09f2161a7f1c07509ad1c4e25d84b50d42184420786f503aa0a3c14485ef0efe3f8c3d387129fc71dfc36d8f1f0e270eac38985869fc31e8c31c87c90db60efc13a829503aa3f7e2f7877f0e1e161a7ddc40903a6207c42c820b0e7a10ea149c60f0dea1e24351829309763eec28a85ba9fbb122432e4fbb8f121bd43e3877d1f753f6e318865e9fb3234c42242938c1e1bd43c486a305263f027ebc73d1177232c3b887e18fc222ea7eac407083910d620484349fa7204c7e8c8c110b13f3e0e28a7e9f9b0ce45b44fcb83a2078a7e4c1c315f93f1609e81491aed12e603b80a685273f143be82930c1e1bd43c486a3097213047e3c5050b0d3f1614986f50c1e1e2435286a30f121bd43e385b90f923ddc1df860f01ce0a4425c828b1f6a1cac282858707463f141fd4fb58efe3ed27e2c3151e360eac2b680af0cc63f147e38c831982303411f814308e229227e3c6f1029229c43268a509f8b339c6088cc7029211ac51642938dea183c3c486a305261f1c2cc8fb69f870c541d542938f4e1df437a860f0f121a943518fc30972130414582930b76161c1d587d10e160fec18a872a9f87183c37a87890d463f062cf8f749f7f101c2fb846908393ef613a83aa9f7712d425d8fb98a12161a7dbc5bb0f8d3ed638585869f670c142fc804303c903ee393879281ef0fc43d7401781ee005c07d4fb18b3e108c262471d8e461c742f74faf87721a1c3c34fad87ca1eba7d5ca8d03862bea3cac5a50f293e763bd87930f2a1c2430785ee880b07540268617064209740fd4403880a0e5c20140af815e00540564f8d80ee02b23ecc0130fb21f5a6e2c8d1111136de32386431f1a36dc6e28db10aa20d643aa87690e12370a6dbc6430eda1d9c6db8db50aa23e727d4c3ef0f613e9e0eb834f04b208827d2c5f903c53e8e2a3844e9f43146c2c34f9f8c6e08827cec35910393e6e31f870906a61d527ccc2ff07553e5e2cf84c69cdb39b43b08e709f2b1db43b18e849f270bdc1ae4ea19f263a6c74e87611d413e4e7c98ee90eca3bda7c9c76d0ec63bc27c8c84f083d3e3e0af819a9f1b3e346df87631b613e363b287611b651ec63be87b0908722bc4214f8b881e075402d80309f1313dc2c34f878b3e161a7c2c27505293e0e46188009f032264454c8c111513dfe7bc889a9efb186402d84309ef7221c42a4f799186205240ec7090ea91f7e3ef881c90a7214c20f4f778b323dd624e84c49ee71df4111863d0c821ec27b8c64104413dbe0eb82229edb167478a4f6b82f63da60ba80309ecf17943954f6584ea0afa7b1c59f0a493d8609081be9ebf075c32182229ebb21447adc8b70fe93d661e1840090a705c44298803915e200a452c8b711493d5e3bd87949eab230c4274f538c86088243bc8d310ed21f6448887c9ea31f8443d4f4f8b4e3d361e081b29e972154443881a81df169c0774f478b523d1a3d5c77d0f553d2642788c311353d1e1e781b29e8b1c6c1db87849e8719ac352466584ea0af2331c6630ba619927a0c6390ea13cfe0bf842f0a593cf63cf8f3b91a2231279cc3bf07f53c961da8f249e6f03ac0d94f3583b2076c1d54f3384ea0a6a791c7771e453c963bb85950e361e121e9c3d31e49202e464880a9e6304740df4f2f82ce06f241bc8c9106d3cb620984150b0d3cae17b8f2984ea0f141d54f27945a070c5434f2585e60d0a791c5950f093c86460881e91271f5444985d09e3f0fbc1f087c89e3b057c01848c79192231a468c8d311a13c6e1c28f19877a0fea78bc3c5052d03be0778f15879606ca789cd790dc635ea788c4a109a9) (ReplayFast.packedGroup 6 0x123405080a30b8236d43e183f9077a3a846df8e9f8e1218543954dbf9afa36fc6dc4db5891636d26e3c397037d370e08c80309b7f02dc74380f49b770fa41f682228ea7122c3d487529b6b404c6da4db187ce0d6a6becd7d026636fc6d84db58b2e36ea6d9c5d30baa1b6a6d8cdb11b661d9c6da4dbf9b7e1db43b48dc29b7f36fc3b58dc681930f8c0df40c5818a071453e80c9151135fe42488a0818b2a340628ab88fab1f5444c4d7d9afa3bd4774876b1d3935f66be8eef0ed23a6a6bec76d0ece3a7a3a9c48b091a1d4c0a48d7d0b4606ca6becd6107c6100478d83fb070604f47e28d750ece1d846be8d7f0c2a1c24395900d0f121f0478990109b73052409e8fc51aea1d9c6be4753819e122c246809b0142028c6dc87529fb305f41964db98746103c1f18d61203236e405b80f50062127425e858702c606c26dcd0071b711d4e06780a101461d4a7b4c0b701e93cf63be877b0f951d4e21180f50ce302dc0df42718ea6177c3ab40cf89161204246840f0136028405180cf0ce20efc7b483e31e360fec12e838304e23cf48058fe9052e3f946de90169e7b3f6479e829504ea0b4c7e74fd99fb20a5413a82d315993f662078fe920360a5c25b84bd07523cbc7f24f3d8846406a138c3bf07c6100480a8fe920160a54138827520221a743e087bb1e7a2b345918b21151a2b7c576877907ba06741dd8f2505e60e547ec88c49e7b3f3c0e28a8915222a045418a930b161ddc7a283d90e7216b479e5015881e1bf414b8fe51b7a405c808cb1f038a2a3a797cf2f0b0d3f9e0ba8fe69fd3103c25f901b0b4640547f49010a0371e2c0df5015881e168c0d890110a1605d42f685e30ea24052805c1ad0a3a06ca7fec1d71f7b19041114f6989161ea2743c5990b7519c62458671019e12046de85ba8ce3028404d84810ce2033c6dec57d09a919c66b083cb2032103c6de40cf8916103c04d80a1019e17a433887a91ac20f2c2d18dbd8366035c7b481b08ce3033c3358671077e3ff23d4c5970b75033e2458481013602840678e87200a17046b090191b7a0f2c8038639081e06cc0d8901101ae0fa43d4803102be058c80585550eb13a1e24580cf0b82103c04d80a11f7a40147438d6107d2404480cc949039224d280bceff03613a1e24585c10902103c04d80a1200a358407783cb036606c406b8e87202200b479a8583202b154c0cd81bca0230f2c0d980d7036200c477fc15f03793a1e1f88d611d0e07244a48f689d0f2b9c7438b010e723bfa802c3bf1fff0f8c2004fbd819e3ef46de848b091a028405183bf0806097414b82950976168c28d80f3016e36e27decdbd07360e8420040cf881e026c05080a3019e3ef41df8fff07423f941fd825d20224012809c59d0b75211e46d83951096211a1a1c34311ae20f645e883ca02306f40af8fe6a01f1cf439b8af2a01b18e43d18750a01714042d181750a4d401e2d18521036140161df84231f553ffe7de83bf019e3ff614b825d1feb0f8c1fd4fe78b4606c27dec0cf0916026c0508dbd1b760f2c0d881b301ae3ef47f382969fd31df479a4fe782ea3e2a7decdbb079606c420781751fc93eae14b829d04ee03ca7b0c3ed1ec13bf63a8874f06b21552743caf709c62bea6dcc1491b7136f62d185971ac11e9e3d383e10db536ee2dd8d619f5607240e28a848f1702dc07940cf8dea18442458481091a103c04d80a101460a4c06786a30f161e34743825d1f7a178c2dd8d609b7304c46dd8db90ece36f26b0c78d0f161dec37a8efd1fce3f9414584fb1ac213442c34d61829204f40988d609fcf1dec14a83ab1fce03cc05b80b909ad3f9e06b81b102c200c27dec77b0b763bf479a85ef09f2149c7de8715074a058418982950062035c0c04fbd8f461c447de86da9d0f3a8431c87a31d0d3a860a48ea09fcb076413b80309fc30b8c7c2cff901253c1e0338ffe9dfb1e9c1fb87ce9db70ce41054e878db616ec3e783e107f539ee03380391ffd36163f187d58faa358e42c82e2967f13e438a47db804617ba389c62f05c7102421c428f837e06ec1f4819a85131024039843a819f12ec25a8fe5097e2cfc6c28fc50fb6055c06784bb096a1a84308840f05261bd476d8ee70512358c743828e851312fc3508611081e1bd414485ef0e260764484829505c60efc4794d63881e184477384bf167e1f6c6c28fc502ae358c30d8e7a9dcf075c31e85ee9ac71bd414986110d4212fc25a84bb167e033c3ed8d851db63f140ab840f1ac63a1e31d8e7b8bde1c4c13488e6851f0a3c6a480731a610a3e03280671cf50a2631e85e30b06184437a82251d0e08c411e82471c0239bc147828900b607ec18883ab0f4e0fdc3e44d639ac63a1e6ad875d0a0635623eec8270fba218421e4d639ac63a1c77a875d0a063ba2771c1d3067a022c1058e899e421f8a6b1c037006a142c6b14e879d123a1c3ae85031d013a2676e85031d113b6e2078edb0c3618f431d8587185e339c64e8cd9182200d40a0807304623b7622f90029db717bc0ea8f851bbb1df42c34d858dea18c430884230cb91f6e25d84b50d421bd43ed83a31b091f6e25d84b50d421bd43ed8ddc9d133b843ae8ed49d0b095c31e8079043d37763e4877d1bb91f6e02784bb097e1a8437a83bf07f61f6c1d4877d052a1f1c12e85bb1baf122c05580af1b0f)) (q (ReplayFast.packedGroup 6 0x74c8528e230c16197472686f71c8e18a482446b98dba1e643658e470cd20a9c35c50a5880e424a851c4f70a3a428625b8586a13b134c7c2c2a51b3519f62a88de48bcb074c31a820b0c52391c37b87a30cba143621f874e802339147c28e410c6a075c2868e111f4e09646f28221043e018c19a8351053e024c72587e50fda1fac3f185351186212444388c1112a213c4598833100a0624008800f000a096431a875d1c923934304901d0cbe11fc36e86f71c460bac723841d0cfa18942f286b48a1b075c722850d213a3d7a84fc6350822113c3aa847f0e12388c84c8e48a13b39147c28e410c6a104464187650ed639347258e490c121c2480685ef04fa1284339509b89a60552632cc65109d426601d9042a12700ec20f450d866a3e1472081d70c6a10443b2876b1c9639241ac86090e1237942f7806301261f943f687e311862124460884f1166201484d85cd0a1a06242979099089e00ec849450d9906056c6e7851f094214342c3509b8cce392c72487091c9a18d484d852f0315426e3a787990f46391c37186b2a13318d4208852f089e107c849c47f1c453e1631a84110906113c2a485471bca392c03180930fca1fb43f587e31186212444388c1112a22cc41388051f0a37f40e9862d067a082a7c2c6350822120c22785471c9615246f281d71f0a0cd419d837504b238427c2c6350822120c22785471c9615246f2852f03ae3e147088259043e198c14f86dd0d9e391c33486250d6d3e16031875f031239247268011001e182432e86dd0dee391c33486250d66179639785d0844739147218e331f0a390c0339085011e1fac443882704460cd48448dfd0c6e1fb442488630812424c6f290291c9642643138e471c9a1e8c37b85e5041e197c2eb909a8bcb102436d85e5213710dc297874ea1334214783509787ea0df284ac5152115424e0339085011e1fac443882704460cd48448dfd0fda212445990871c9618ac783508983a618bc105422380ce421404787ed109222cc43184090112088c6f290291c96422436942238fd6221c41987ed109222cc3f288c3109e22543f188c10446384483a8dfd1f7718dc7d346d38e2637f2111c4092126392c3158fbb0ebe37f4724860907ea18dc0eb8223053e0bbc17386dd0d061974369841d1c45424e2048633210e152c6fe82710eaa074c31787050ba219a4848ce47211f1e8c726508d8a2e422e20f8e22a11318dc0eb840904460a7c72690890c4e391c3d182710a5e10da844c409087614bc13887990f46391c33486e30d69421e31b81d706b2152c1118271053e1e6472687a31c8e19a437186270d69421601d80371b9e41de28b8e229f0b38cc0338e4120de384483b8dfd03ae18dc12c822106a23e1283bd0771c65420e37b8e4ca1030a94104506f80ce10243b2876b012639347258e490fda1fac31987091092221c431882720fe37f4840835920de3792840c4090eaa40342978e470c4e10ea83fc40903a618bc105843b066a14bc3aa507780ce41da83ece331c82019c7c2ce4b1f0a41b283dc8c10fc6024a83cc7a30c5e074c204900d04e2179429786db08760a7c430905d041141de04990758fda41ce42488630e2541c67198e41081241be2998436a0db10243158531087541ae820905aa0d30fc40de506789ee156a832c81d1c91418e7aa885aa083410441450619092218a82fc15b1b9d41764438826a0b7074c105903104120cd4725829f0c721e8c80690598bca1b6a82bc03b083941560418dfd010a38cc31780771a4a118c03e8d9b00be04ac7f050538a8a161a828c8b30d6d413e7e88898a09b020c6fe80851c6618bc03e8d9b0006000480b504b86a6392a2e7c5cf0b9641261538208a08f101c17782e70dc60a047228e4d0f12411606284a50835410e2038601083d1b4e692845108fe122471980670da6391c31381431fc14106424886305c540fe18481708da73494033840f03ae0ae46cd812d01261fb442488631a4a019c20484371c8214c472586d30e1240f63b58e488da71d4436985eea07704546cd50398e1218542f7503780c2366a81ac40700e2115c29b902920560622819c063031200140485031867a3fa2817c039006a359a816c4090876061c815cf1310bd40a631585370875409e44387eaa04b01dc05543638c7e01ec227436186c20e7c1b150238092052c7b4502180d2061a80fc4f70a5140763048660a03701a405980129f6707447d94fe983a63fa280cc19b0032044c053501783a60a9410480ff202b208c808c8b70ff5402e2a4844ea00f074c11a82091d1202427f4c62300de082a7e2c1d302b60cdc1058f5383122094789c8af101136d6131848f015d0cce0f6817f065f0ccc1cc832e8ea710fc2a94375810e3d4a1b5c36b06ea2b9a356c37b15ad1aa624e84d68bab057c0c041a98b2e033e2b685ba818b1ab42ea86a881431efc2df409b8ea6033c245848d013602840518db5018a06a2750c61903f906ae1ac835304cd06a66b09019073a0e5c20781bd037e06a475081ab016e00c407a84b71e5d3a866b08d818b4606ba0d4c40f02be06a405e803083530e740d48d7d8a16161a062c397078235f40df811901e2108c06281491b0135f61e083bd07860fe46be4db98cd61b6a6becea11d3e35f46dc8eef816e03c26dfc7090e5536d63a980cf0916) (q (ReplayFast.packedGroup 6 0x21544438833050e0fd417648b180e2060c7088409044a096c6fe81d30c5e0cdc10588291092218c21d85331c82123c7088ae921d60fd457a48359c2238cc41a88b1045e37f285fc84f118601cc85f48b19c6620d41128e1103ae18dc11090ef091e39044588de521eb0d6485548b19c6620d4877848f1c8218dc11281d7043e0a7c708853300e210243b58e491c9a182432f86dd0df21bdc7228e470c4e19a4458843aa1df18dc11281d7043e08841f380491c2202a4330814b0c1239248778de506b243ce3af8e4aa1df060c0dc48359c2220d487750f184120bbc804d009103d43be6fe862f00e6074c70890ed091e39043b2876b1c963934724870921de42241048335054e403472350ef8c5e01cc82050ed9c220fd46fe8a2d15ea052c6cd82a5158e0f841fd839b057543ae1ef835b07320fea41ac04903ae096c31b8221106a37941ac8e4b204a123c873c7651c8120d631b825b03ae088410f83e7053e01c4873848f1c8214cc3b58e490c12197c1fa84090dba0bbc41a884910c610ec31390e9a106391a873c1831492052c0dc50e58c6e096c866c48d2199438e022815b083e062442690e191822012008c1430021437e2678586a11718d412c90cf1c4617f48458e44a1bb0cdc105507d881e015483e46b98a2e146435c8e22a1b741b482e8edaa0eb41d404850d9893a136276dc1d31db542d685a902e8cfb0ce419b867d1c95435e3348688a1ab22bc404818aa18f197c331860b092543062978270a17b056c0c450bb80a23c72805c6350822402a85ac411190600cc01d80371c46373c305847f214f10c484fc4bd096e35f2805c4832015078e208860b00aa11fc21884bd03c5424e204833d2052422482ed05d10c141f625f8430a0f712f4850506f8c1642d2823c54d0b0d41162a5819a9f4718bc204833506a642246f288290a662124431843a9f4302443f288c3109e424a3c7c4110c66120c7d140938c4e0b8a008ce430022024c8608093044a17c40eb86370442197c33083350f1e392c1238e111f4e37947d08e230bfa400e8538e449f43122423f8e410b9e38ca3c7c63703ae024c11290c68d73180472443579ff202521aac06705c5088e033906c812717242e1822306ae0d5472585f10126088c35c8e410c6a422c7d043558b86088c2e4835506af37f403290bc86ab024c04a90a70fd6221c41987e51186213c0eb85f10126088c31a84111906197423f8e230076180472487090bde19ac336866f1c8e1e3c1aa8f5f213e1d4414f854d07de411c3d7858707e61e242cb87d086ab0d541ab83aa8f1f17c42e3878f0e560f1482246b98c6a120c83d42239c66019c2e18fe0812717c42e485c31c8a17ec2fe8e491c46088c86785151c821ae4725809300ca400c6fe409381261fac4438827200642ec6fe500384b23e863b28e108d7318d4207847f089e19747228c830e1215442a68de500c6024c3f687eb1092221c45988270da637f410583350d721d42369c40f03ae40e42508fa08447170c7198067044618dc3198dfd1c9641f484290028447019c72285fd1c4617ec72485151c8202543f6884910c641b472587090b8e170c3f687eb1092221c4318827087641fc2978533044637f2008ce430da600422e7c62b0b9d1b4e369906f0c6e4302868c8c3112a1742837c607044a41ba865c1d704411b4e36990c091eb1d7472446d38da623d48688225219e388c7208635215638447d390cb1bc9434611290cf1c4600ec8688dfd21a70194852884f11861f9404650d18c6a08940eb90c7a18e0882867c63508fe43363058660a197018c203803b011a1f94864c8c31f21431e1a882471c2123d63698635082239141128483089e1984331901d0a92151c2ed860b1c9237947258e230e0e018c20388f5043e430247ac6dd053e1b3c72386690c4a1adc45588b31186212444a87ff0ba2003447a903b820640ea862c003020522c643086b7110e22c2369ce33048e1b4c70850c38a2a3922369c2250da643061188dfc8b9f019c20485330b9e10ea85fc85b0e2542be83a808c8da7019c20481d70c6e3e9c1108de5066a0d4472590290a6e173e42c885f118222bc3f18809011a00140c440119c86004436986350b9e392c8578e11211637f40e980650c5a42f604987eb110e209c85dd0ad041142e672384d31b35422e303908aa16f074c0328edb8c5a3b6a857d0af1c82173c855c7651c95025604980010129173e31a8607215637f403280930fca1fb43f588c31092221c42788b3104e4294711847f0cba1b743798e470c52173c15386b6a16b11fc32e50b386a20882855d0ab0002018c04a8de50fca15441ac88c3109e427a855c0930fca230c42786350c0e393437c90ab0cb942be31a84830c0e41ea854c52f0a663e3c6f246d39c861b4c008507ba14e1972369ce3300ce1b4c70890af1bfa074c317907b2112082419a90b1210a41f43198e4d0df241e485450b18c5e3c1a83dc06720f6207a857c6070c6e422e12c906fa14e197a369c06720de3904842808f0fda212443186d300ce41bc7209085011e1f94461884f0c6e42142048607214e3f7484550a78df23932111c75506b23792008ce43044600446fe8065214e024a856d09d2151429e3f58887104e1f94461884f214e42ae23f90a51c45429e31a90a6a1530a9c72350a780ca) (ReplayFast.packedGroup 6 0x8d40488e890159030e317907f015b0cdc84440119c86004469280c3024602b424387f504c602ba3fac6350822121c2278e11116218d424381231bca1fd472088390cc2182480f48399c2218d42088487089e14bc112825b1bfa19f46f28dfd00de074c0988d9b09a6391c15386290412435441247f59c2218d42088487089e14bc3c78e4b039a373c28f852da03a20e228fc22504b637f4037862d1f89073602580a6815b030c09180111a4a390c0568263039902b67198123015a07363fa80a4815b38440568de50812048c112825b1bfa074c039862f0fea029c247848d0caa196c720882b1c96147c0e6843b10c2221c413908904120cd41538e4720f239320e6c15f1bfa01cc297819b066a422440f88c1101a21041fa837d060615840e685d48a3f38446fe82251c8220ac7258e230c5e01cc0e984091b9e011428f843b10b621844618887109e209c82190890412392419a836d06e20b4c3848afd15c21d441f28f1a8a3f39047088dfd1056392c039852f0ed639243848755066a147a0e6c19f039902b6204812300e2414405680a50a5a123c246804b1c82388c6e78533123d414603884090246089412d8dfd0c5e0cdc84488211052230c424884f1002218c21d85331c82123c0538033009e012c0248e231b9e359c20d815b018e05ba825c755066a3e7a296c335066e14b248fd0e30be2247a80fd03d1c213e7e039851f8a3e42223fac049027a359a061c0111a4a390c3fa80c291eb075c1ba47f58c6a1044243844f0fea402c2a88e411c963e7c7088263203a23d27cfc6350822121c22787f511631544725900b21cd1fd631a84871162098c86786630cc2388c36e85f10c0e101c72280ab006601246b384ad083e21544288887116e229c3fa82870d12033433480b3217122c631a8411090e320c7088f9f1c8224ec3b587651c92392c72686090e1222c432e85ef04b61be437b84a11bfa391c33982a704fa2b1a7cfc635090e1e3c7cf80ab203a012c1274f9f9bca3844725833b04b60d845744f4d9052391c4248629054e414279cc76b1c8120e67248e110f1e43ca296cdfd03ae3e7a294c5290af614b2415c07321b5147e8398828861f0fd416c8af91e722ada176c3bf0529093e6e78e111c920cbc1848ad882bb168c7a640c39c86004469282ed04c638cc87f848f091a3904711824f0186029400c804b0092359c0ae8a31203e13dc30485250b3e154c5178633095a400c32f415d8a5e14c4825819a8187390472180111a4a098c71984091bca01c4299815d03a618bc21d885b1186213c3eb8801014a00cc02580491b9e359c0ad801302de030c20d424f9c8600446928e3305da43fc2468e23091e39041319101049e3eec6fe862f00e6359c020840902a60c3c1c4838b077a147c19190a91c9210ec83190428a3f359c6e781ad034229ec5418201022229fa187c07306a6418472582a720da391c42d88c3109e410c7248e4d0c121bdc7ed424f9c8600446928e3305da43fc2468e232202359c020809f091e390413184091bca01c4299815d0c5e10ec42d885f118622bc42788011012410c724824f1b9e0c8c1c4838d066a06240ac81810a3e3d32127c04102b606840b7415d9c6639046f2853300e2390c0088d2504c60d9c2048dfd03ae18dc110833506a2392c2ac90291546217c127875d115e20ac7248809116a062441c815d02b60c3c6e7832315b9440671982ed21fe123c72082630296366c03691011bfa18bc15291031bca4184882c0c9071503fe00580fea0c318bc0e9833506a60834725882920c241b2881c06d081214cc21d902d10ba002c45b87fb01fd44060eb86371f4e08841a681b8a1ff098c87a80ab009643e66e78d670342360454350f5809202aa876c6f31c8941fe82e843aa08b422476d8335208a392a78fc19b106b0fa40df42ed9c2238cc17685f1106a22c4247848d1c82388c48fc5fd123e39125b4c1032022217248fc7651c9a392c37c90f8916338443308637220120d62f88e1104b637f441a86550cb6123c24680a31c82388c47088dd0bfa18043b28e451c92393472587890e1217bc335866f1c8e0a9c5128f1f057920d64588de504b637f48768b6885db38447198409106a0bb46f2907f21fe123c2468e411c4643d46fe891f1acd43e6319865e923f08bc48f891b0ed61d947268e491c961824384863321f2197c2f788550dba1be433388871c8a229c14384ad0d1143d62478e4103ae18dc87a8220a1ff43fc880cdfd045e2a7a87fc1d70c6e088433083590c12392c87ec75f1c9141fe6b38e110812089412d8dfd00e62da432a848f091a3904711876b0eca3924725870921f2215442688871182209c42c907ea1f3010420f4b699ace28b4112809d16d2366c0db8e1107ea2bd41fd8f1b07822a1c2ea81a11b9d2da631780730166405a176ce111c6610240c1807111620bb46fe862f066e2da42478e410a6610ec4308887104e08bc84450eb8c6642aa5b4cdfd1c2208bc1fa8b6921d62dba6d8cdb107ce0e9415d42ed9c6622c441a8d671c22075c31b8221043e43e417650fb9fa210ea87cce3321ca388c2478e411ace01041f381830372102403885330572391c31390f78876432442d50ef8cbe17bc13e86c3057d0bb68728e23008218dc0eb821f053e102433186610dba181c72284ad083a)))) (q (q (ReplayFast.packedGroup 6 0xa9c17350d59c220fd436e822f1f8a431e15390e89f8b074c8784841845e18bc03985331f8a373c290903c8187030c719437d809602aa173c66904121adc0e5c829109222ca061c8451bfa18bc03981d31c22102400884511c8608bc5cf8d2501860df42ec85db0c0e39140e58d9b054a42341048821103e208c46188c1116e213c41687fb05ce20346e7815f009600c40588102901b182c71185f1008a1082173c3f505ce1a0c17741cb9c860df43038e450c16388c2ed85d9108a2e7c69280c31bfa3844117801108a2072c0af804b039a21040188123029620840588d671186010414384ad0fe603320e5ce4306fa182472485d30bae030c4228b9f1a4a37f4708801108a243cc6e7822f00e6152c2b787550b620cd4844881f118220340e583f50246073a1bec845173e34946fe8e11045e18bc03981d3002211441be8d9b215f0a941048823116e1fec083908d8246049c05390738092359a1bec845173e34940618dfd1c2208bc00884511c860df40af804b039a210440f88c1105a413432e85e10bc641160848030908301cc822437d908a2e7c69280c31bfa38441178073002211447218dcf20e6423472583391db6207c460880d105a21040e58123209a19741fa85df0c620df4723875f06060a9c7268e490e560bbc3c486e31c89072e05380491ace0fd40d0813d039542a6297843ca11b18cc2a5865d0ade165c84687090e1e14aa846c74f21071ee42df50739b9e38440278515014e3924197850f02960c240d78d6703422a02061c845173e34946fe8e11045e01cc204801108a2390c6f280ad1042208c46188b7109e20043fd90730be2182c3038e231c8a030c6e781cd0246420c6cd9087854a041a841c14b1ace0104256842081871824724860b1c4601140615073908a37f40398e11045e379405688291092218c317840920e642067258537087941ce4228dfd00e638441178de5015a207c460882d0022114472186330cba41cc6cd82a5026241fe36e907987ea0bba839cde51c2221145cf8d25002211447218dfd00e608bc056881f118220b4319865d209a07346e78825115e2024838c33702b60612826c6dd045e048c0a58d6707ea0bbc17882a7050e43b47234b9f80221144721808908b20994711860b0cc218cc8268e4a908b00442288e4303ae18dc5cf8e41108a019c0368d251b36096c831c21f20c304540574b9f8022390c23184551a4a439471148459c22390c5cf8d9b20c62114721863703ae0044228854b06b208843aa822504b6175c692865d210a04b483050639bca2e7c721863703ae40fc692825b043e08841f381b8a07f366c708801108b24214123812d207e388a5cfce431c222e7c83188459c962114837c60921f92116721863700221144330825b1a4a11648268e22872b234c4228394a09b413470850639c8618dc0eb801108a2152c1ac87550442175c112825b0cba3494842814320c3022c3f688491166421c801504d8a2a43f25cfce430c6e075c708801108a2413412d90e50cc2087c80e8e230c0e0ac47248e4520c2012c0248dcf065e359c14c8309095a0a1c5cf84cb8b3e132a830c01120ab1144055505189f605a2826cde51c2200446928459210a091c7118143207f022c3f288c31002145c28a8dcf1c92030e0ad903e8023390c00880c30102366c03d8d25010e37f402f8231025a02543f287eb1186221c42788271b62170c31490a51c8e388c84184378c6a41ba061c0111c8638cc06180791bfa01d46cd82a50c5e01dc6f28131086e440c72044379b360a9424784368feb0f943dd8400886f10dc56340c39c86004469280c31bfa38cc31787f500fa366c02f8231025a36c440f88c10fc64134047501f9c8e19a47224db183a608c484047f5818637947198dfd0c5e102402f87f51c8214cc21d885911821f8c692823116d3050c04a47f59a4a050c6929085018638cc6fe805f215d173e384874e830f392c723908f04e1030e69280831bca36c4720807f1b36030c12c86371c66017c011812b0a66320c3fa81870006373c2e7838907160874189831b07c20a7c1d582b31c8e2da404945cf866a0d442e78e4a9b63030c842807f1b36020c6f282590c6e38cc02f802302561fd62048c83011a1fb442488632052024c7258e4706a20e241c5821d077a0f8415983ab06260bec6e787550a5e061a21bc3ed0371061e01b84370119030e71980c300f237f43178e1100ee3794204805f030e01e403a8077091e37f47088de5066e366c57482a51b622b1a0c3ce410a6610ec4308887104e08bc05640c39c2238cc02f8d25030e39043fa8dfd046a030c6f290551c81030e29980c28feb349403f8d9b025a38cc69281871c82020c6f2853300fe366c02f901f000a408481688090c4e22bc72387e90fea089404a501f9c6634940c380831bca017c04687ed1092218c83847f58c6e420c86341879c22017c0c380831bfa421411a9074830f4214708805f1bca1fd46fe8de5210a102402f807f1b3604ac04687e5030e230c42786b92119061e204805f0fca1fb43f188c3109223044278863100a40a472581870912388c20f891f8b860b8a21bc7ed1092218c109c409086d061e6e7815b0c6e017c127901d0e12084c3aa852f030d030e20480c291630a7c083483982aa0fd452383e30371030e11a80c28feb) (ReplayFast.packedGroup 6 0x366c1528205103e208c41288c1116e22bc3f187fb10121892007c01108a2030c72186350cfa379400481d3001e2024457882504160814314909d1c8d1af6004806503a6030c721878f001a02047c282048cfb10440428551089d1896008846f1c46002403280c3001e02046cd812d054a4314045400f9c86030c31a841100221144641844f0a5e15340c4852d20bd003641188b70ff600240328e4301861e3c0408d9b025a421a004cdfd001e34940058e43018618d4008845104b24074724808703ae08841a88e4b0e0e087c14f90e50cc619848458e230dba1b3c30384071c8e391431286690d6e22ac45988c3109222543ff85d1001200343ae8e411b6a048c81d400f8186021c721863500163e9c6f280630022114412c901d1c92075c11083511c961c1c19a821f053e1044227852f219e198c330908b1c461b743678607080e391c72286250cd21adc45588ad118622dc44a8807001d147e2cf85268017147c7208e11001640f22f2c2a72171072e03781d3054a08144118825116e22bc3fd88090312423407f400b8a3e390470890ab1c8618243848e4d001637f40618e430c6a00442288411039601ec22785511bca01bc330865d0dba0894708867d0bca1bdc80f8f4c8a3f390c06181cb00f61e3c7258e1121fa002c6fe8e430186072c03d900b1bca01bc3c78e4b0c6a00442288411089e14bc7088609203a1974112851f1db6373c40f81cd1182048c416907f209a3e12296c0590862147442241cb801637f47088d25046a01940618e430da602140408de51b3614b43058e230076072c725862d02563b8a0e5c0111c86182c711846f1c82181c72285d71c2237940058dfd066e366c11a8065018618d42a3874f0f3242440e98629055e19a410581cb0d7914b6061800b1c8618d400884510a591b4e0058e111a4a390c06180110da639243af8e4b0f1e39042378e2304ca433a369c0c300221144721863500161824296c2650cc1078e0f18d668017030c00884511c8618d40438e110016096c33086091c923ce4721801108a2030c31a852c80173844692800b1a4a39048558e4101861044721801108de388c2288c830c6a021c227854d0da640f2005ce430186021c708878f1c9641bc005400f8ba2003c0c4400b8022114472180c30c6a19747088247010e402c6f280630f1e392c19d90b50822113c29787051b3604b404587e311821fdc40281890016040c15590e88e0b00442288e43018618d470880870f1e392c208844f0a86320c26785870a2243f2061c0c300be38cc2048e43173e349403b807900ea37946fe8d9b03a618bc38286310c66391c72582af0a6e0cf43ee4705973e34943828e43002238cc13190cd1c4611547208db50246114433086071c8a198c06180751b3601e46fe805f108243a2850c823210322dc3fd810690830a9431790a1116621243ff81068e0b38cc0618b9f1a4a01e46fe862f00ee379402f84091c86384411780ad1052212443188411c821c1431990809083030c03c8dfd00ee3794719801108aa210471147058186017c7198b9f1a4a01dc6f280791bfa384411780ad1052212445980751b360a94317870521ce388c04b85150a2e39246e7832f061204c4513470581862e7c69280791bfa01dc6f28e111c6618bc02f8409045e02b4414884910c61c1484050e78022114472186630cc2181c72290a121d11c16061805f1c662e7c69280771bca01e46fe822f015a20a442488b310c601d46cd82a50c5e390c38286071c8a4284723908f0bae1024854874ea14319a437186b68e0b030c5cf8d2500be38cc03b8de500f237f411780ad1052212445988211186225403a8d9b054a18bc0e98023004a102400884511c86197485087050e12392430085d11c9a407e37b86f9203d428636e85ef0cce1adc8744b9f8186017c71980111c86118c22c8e411c46421428b8dcf173e186c31b86310c6637f47238e4b03a608c41538f530412379440f807d1182366c3f1903f825a022a5cfc0c300be004471984631c8211647118e4308a2182c330865d173e09646fe862f044a009400a85030862167c28a8e49207e3932451c8c3114540fe0e986dd094a320c37b86f91c8e391415386690bf6082441088c311461a2414390a11acd2e7e0088e3308c63904061805f173e020c03f903f1bc91f763ee820c908b12742c340c39c6600442288e4301862114720846308aa34947118263009e02aa86dc103200723043fb4855916e22b2422c40900221144721884504c636d4331837d01561b746e7804f0092388c6b3880d0c3618dc31886331bfa391c72581d3054e01cc0a981a110aa083441088c31146400c598c2870bfa12b486b4855866a0e241c583bd07c604440d687b10e722cc2406c01108a2390c33186dd0cc217c43038e45050e12b44068855110e229c344866921d121167218d2500ce4214422861b0c6e18c46fe8e4703a608c41538209103e23043f190d58286022a7a9c06702b63d4a422cd2502863494721801108a21164711860b0cc209646fe862f03a61974112908500ce2112863d00905d53d4e19e85371ea64222422c08b0fd6221c41390c70411030e71980c31c22390472190eb002211447218e4108aa388c305865d0dba38444228dfd045e18bc03990d5027a359c83e8e4521d20b9e317807303a6)) (q (ReplayFast.packedGroup 6 0x75c1ba88c1066a20140c447e99a4a390420e8451001211c4711800b1066092c64181430ade2884281859721be0552336cd25001210742388e231c822164708441d906639040058d250012092c20e8dcf006e19b4708891d107214bc2a385491c9637940ad80910fd61f8c3f488871182260c4138805206206246fe833506e920e66928e41001620cc20e8dcf0cda384401b8838923b019448e81d71bf91fa63f287e90fd920e64198e4100163494004824b12362a7c48e809110721f943f68e4b0fd3230c424884f11421fa241cc0090496024431f88391bfa075c1a883748cdb39040048e431c820024125866d1bca050c04a87ed109222847d08e4b0c7e3e146be90369f431d8c0044f858c7e20e46fe8f4d83ae0d641ba466d801235fc01b80090496018c04887e51186213c720863f107237f4336847d1c4622f620385f7083d221629c887b8af221ec45e8884883b39040058d25083a00241258569153d22b60088e4a8fd30024125847d0fd2388c25284070bee415a41cc0090c46092c3f687eb1092221c45088271afa22b220ece4110723844419800b1a4a0024125891b083a247603280631bfa3794406c34f06e9107669288331c820024125800b153e11f4711803b0bee247440680910fca230c427841d094a1fa4725863f1afa366c096815514413ce63118db0907320cc72080091c8620cc2088e4100163494004824b107202140af8143123628840ab8155021201440184e458172161a41cc8331c82002c69280090496379403188590ec6388c725880d0c7e35f46cd812d1071390e2a38d7f8ec6392a6bec08108220024227847d09a6388c7238b9f8bee1874373864e915b36c46cd48ab8272023a44ac07d037d216600488458ed2430a296c52d0875210632090b28fef092c5b4466d83ae00243238c83130a1da43b18e491c96393438486410e9e1e8c72386e716fa1bf430785ef0a0a1444336858680170024323826f04d23494125800b1bca020c1a788330822190c2a48f5f089e0a7c090845108fa366c7118061025a00ec083808f1fee1fda419cd251c66019c00484650c4210242968438901b00ec004824b113e221c3f580c38286023a005cd2500c60024323826f04d2092c00584510186021c23e8e23080e17dc01d80910fca1fb44618849109e2284459841d094a1fa472585470fad1fa6004847d1c4617dc228861f0c9e1d6c36e86ed0dce39347248e451c8e183c33587890d451f5e0eb800906a23ef4138829f0db21e64723861d0dce1aea061c00b08a2349403180090c8e09bc134824b1c661024310852d205210ec725852f0c820d4406141e38fda35fc327400b9a4a0024323826f04d2002c19a87d71c66104404386431ebe113c29785471c961f740f18dcf006e056c3f484711c46002428a875b1c91201e6bf87ec8fd3018c004824b01221f8c4608143100a40846cd81150e7229ca0f1c00903c61ce458547dd8db23ea23ebc0630012092c204862108ca14b4814843b1c9614bc32080c3903a09c472485f50186373c01b80910fda212472688a10f46193c382c6e71c8d14b600484650496216421bc8c10fc62da21abc6ed0c9d030e00484650812145c35c8e2300763e82005c0630012092c0058dcf006e056c0618e330822021c321844f0a5e062440488af0fd24352061c00b1b9e056c01b80630012092c23280910fc6230440281848017002c71980870c86104422785470186392a0f1c47120ed030e00480118eb6003e28c8e488017018c004824b0812119457483510706083c7258af5158e40a4167835680130044228800b00123494061807b1c86098c1be8dcf219e388c2038635101a41cc055400da19e14a2004c0090462002403281d31c86030c31a8411002211440068de5010a19f422790b52016392c2a78e410c5a11bc71187050fba1af4104400d801e0cd400480651c86030c31a841100221144641833d1c960034720846f1c46182c21b86dd03c6005404084311b36167c09682a50fae411c2088755103a1c3c29685268faf12dc25a8d67205e391404582870fd60bac443883283c7390c0618011001e002419e8e4b001a39042378e23086e182c19a806503a618d420884511906113c85a854d0a5a373c0ad87050fba022c3f287eb1186221c3eb88270412173431480131c8e02c426986cb099a366c3a8901b0bda078a3eece430c16030c208801108a2320c3ee4705801242b4061400d801e0cd4004806503a6390c0618635002211443c7854701021d541388d9b0bae1974365800d1c8e0a9431482088c4b0214805400f9c86003c3058e230076002403281d3018618940408d9b025a0a9410286bd903e23043f1808a8a0f141c2c346258022390c007860b1c4611bc720800900ca074c061878f0c49003e004806503a6390c0618635082200442288c83001e392c316820b103e23043f186bd1c8211bc71187051bca021422790b50a9e022c3eec12d0272366c6b384cf00aa161c25e84308e0b00442378e230012074c032862d041620944578809103e23043f180c3082211446418535031200140ad808b1b9e04e402c90a71acd1b4e28e8d7c8d7b00240e98065001e1896725862d0416421440f88c10fc6002403290d4801f00442288e43018618d4004806503a619f46f286bd1c8211bc711800f0102) (q (ReplayFast.packedGroup 6 0x3e8a007c03d1c660024007845720ed093e03c82571081003e01e86b91c6617946fe800f1c221ad46f28e4d049e230444c80090c4208cc1c4864f1c8e1b7483547a5909220a2382c7a304e11ad6005800900ee1464724875b1c960d4c2a58f8e8bcb002c01e800900f217947088257108222b22f2c03d001f00243b4800e86af09241ab43498ec6392c320854b06b21792110c3350a5e066a105c49f098d06ae1108349075500f60048e331b9e06ac3828dfd007a11843b087671c9639247268709030e0024230862108120cd41a98de50a6642f4815843a830f00248068e4702db074c310840904661b9c153838904121714414884910c622cc21d87eb0d6900f63828dfd035638cc0048e41030e114422b8e230c9a1924004800b0a2a3924726875b1c96013c6e7820b1bca056c01e83351fd2402c412403d8012188420487a5104220a440f8823104a230c42488c1116e22bc4008863116620b43fd8809007a0a9c72387a3215209c201ecdcf02b6002c419812305de0fcc1c38303020e366c0a58d67007a06840b648338016013c00486210812029c03a8d9b1066391c21e86bb0fd714bc3f548338f4609c429790208f4b002c027840f03a6002410482a7054a391c6cd905b201a1bd403a85d7014e10c40a5850f0eaf1274263420b801601dc1a9854b014e09c42b7908f0f4a1ee472381bf054e04445674187835639043828dfd1b9e002471986210812061c6f2820b106639242fa875b1c9639341198389153e211472383350c721e8c2b48756908b00242fa800b153e3fa424588211c46230c0228f909067002428a8e23008a17dc310840905c6216c461884f212914b631c8832841700243108409044a424c725820b1c9217d41c48e4d1c8e1e8c296884910523fa482d83350dba09c4327852f21f62262105d0931c96002431085150e12388c2fb804504160cd41c48e47201a39321c4c1d31b19082e00485f708123fa48648820830f373c0058e41030e2474711804500121884204820b0876216c461800b123a388c00485f708123e42105c00b1c82061c48e8e23008a00242fb8077081214bc10583350712066c181815910a5082e004823303a6002431088450415061e72081d30012188411281871c9217d43ad8e4b06a6152c138908f1c8e363615386e71ba9358e6c6864e830f390400486210812145471185f7008a43dc11281d30012188429788452112082419a873d054e061a48ec04f09164092422c009107318848204705801606ac12b80791c660024382845108ae02ac0278e228e0b002c0d5825700f221047258dcf001238cc31087051bca056c7d347058012002c12b80791082392c3ad8e4903ae320c1a7821b04420e241c5863d077a0c541f083ab0562136a20fc6210fa906ae0d58e42849f00243108d62835738440048e330356115c4228e22835738440048e330c42107c6f2824f1c4617dc0d58dfd046e1d8c725854b0faa193c82088390c721c120d5c00b083e379400480771c2206ac6bf843983ae0d647b841ab801235fc00486470a9606ac32085e4849f002c28a848b049d107e7088dcf1c66002c20f8dfd00f2247421c441f801208dc20f44399b9e056c708800b0012092420f8dfd03ae2a7c2458e23203e392c3208439044222bc19a8ff6923b373c0ad81831c2200247198621044a107c6fe891d205a14dc725864103ae36ec0dc491d8016373c7088225083e37f40eb815b00121884204891d09163ef27d4d04f0c9d24760058fa9029643e220fc009081224743b488211c92230c28a884f1c4617dc022841e9f7b388c2fb80452036407c7258fbd0572391c373864f2192226a80fc33b2069406e19a8439201722bc7fbc809030910e600486210812217c21c4fa98012191c13381d71b9e056c708800b1906029c127804f1c4617dc7d48ae90676392c32087091f7a1d4415c82b506e2391c3d78af50dce1eec5834fa9945a089419a820f158e0b4c327818521c222627d3c53720593e861a8838a9f0b127426a484183ae210279cc7890e553b8e1818170900b10244024e438fae39026bec407083d20e600485e510720cd41ac8e471bfa1874692c1d3041524760e9862321b921663108d84907300243b48e491c9a1c24419c7a30e9d1fae3cc82708fd3020c0eb83591f791796004876920c914b64318009086f1884171400b9a4a002c2f287eb0fd20024125852f0a5a38cc42c8dfd123a11e421b47e98fd6349400585e50012191c3f482688fef20e400447e9801211e41258b69001220e4297852d1c66021c004824b08f21fb442487e91ebe0a7c45988a10c8600243b38e491c9a1c2480687511c8e1e6430e86e70d6a171432747e98fee00223ebc7e9001114b6004847908121884033852c8bcb349400588330fd61f5c2f2480d83ae20322f2c91d001211e412588591bfa10de2f28437103d1796004862303a6092c1048f390bc9216600481d706ea1fde1a888388faf1fac41980091a4a002c3238269010e002423c87f70fda21243eb88398ec2392a3ebc8b30fad046e08d80308fef1fdc00448058a6610ea3f5c00900161fa63b68e108cdb190c31d8dfd1c8e10760e99048801720cc720800b1a4a002420e84711c4619b43f4852f0a8e15247258de5123a145c6e7803702b6002430f824b02863b8c0458dfd0fc6) (ReplayFast.packedGroup 6 0x1174727478d80ee1e340554d8d8946135a6bfc8630f4a08226b3c249045e380259fc54d0b75232631e821e9183230471a84531c492306233845b1c411e3603b80a702463c7c0af81671192054c3c688c08f4f0b8c42e87f309e216c42b7478d80ee22d426d863d04b63c7c0af836700122cfc581878d0d961b3c58587e907ea2bd420187c50ade1cdc72b478d86ce2c1c1fa86f10dde2bd46e88e631cb619ac3d383fb1e360efc3c68ad90d4a0c243078e5e99071bc471b4b3f80122cfc36787e9190611742298e4f1cc2389c28a875f1cbd320e71b87631c792cfe1b38c8308ba114c6e88e4f1c4e06ac28a8e5b065e397c3778b3e99070d9c71a8e371b9a1bc42348e210a2a0cbc71d8b3f86122b82460c36704ce22cc26d863111822cfc32e856f10a618242cb852a967f1bdc2b78b318b2e16fa460c36707ea2302469c3f1037d23261b38077001216d44648267116a230a464c55d116622bc58b85631609230e2ae8009115e22dc58248c19b3a089400482671bfe22cc152806b09b638d4318862f1f8a1b743778e510c0e197245bc47308b638da45ac643089d22ce31a844e915f0acc2dd48ad8c5a3b720b6c07302d922863208efc912f01f480c489180ca401a1c4c62307110d5e2f98356852719ac149488f9f2a39b2443c1d71ee5220e3718b30910301946d84871881e40e2435c073212521a62049028815b01cc056486783a23e92430c7771f5d03ee3bd80fa90a7182c7ee484f8b3e3cfa425c5a71e6d07860e881e083cb07440f241a3833a068a20cc4070831106e203841a8843101c21043d386d20f4a106c1d3041908160e982048877102421d420983a60822103c1d3040d21261f68f308f3b1de43ce479f8ef21e7a3cdc7790f3521163bb8f448f0b1ddc3c2443d881210f23c3c7770f0d1e863bc87a08fd711b43f540b5909602d241fc84b107d20ee448888e9067224443547ff90921ffa3f6c8490fd920b64438860905322d443447d391921f4a40fc8c910cd15e646985789023234c41d4809915e20423f9c8b710e11fbe46187f28027230400945d1912e17422bcc8810af11f4e4418578816b1fbc05a40138fa6004a049c06d012520062b387a88ff701cc844422388c6088a3fbc1d71b751f5e0ea8ea08f5f075c74247ad8efe2cfa389c0730e251e563bd87948f2f090c7d947938efa3eb238ac77f0e2909fe0ec827e8f231df43d6467d8efa1eba10fc1d7043d08760eb821c83fb07540fe41fb83aa07ea0fbc1d503ed07e60ea81f88437075c10d46738f0219ca336c77b0f2514363bd8790889f1044227430183b60c020fac1d503e910e63bd879688630eec791439b881e10c21a4c08308710a7631f867c8323020c7dd40f78efa03da008c0871ebd003e2078f7c801701b40398d9280130a74719800f00e637f40eb806d1b36002c00880770736143400480a50216045410f821b0bc20644018400980120d2414e839b0016191c027856909210e6e286829d1c66003c0368d9b02260a74719800f00e637f4005801100ee029400c819b069e0e6a286c29d1c66003c0398dfd0022002c12b839a86930a74719800f00e637f40368d9b001600441a48e1104ae044c7c6450589ee154a1cdc3491c210a76208800b002201dc004864719060e6c14e8e410d6a15242b78e4b089e165c30f875b0ba61774321863b1c9a39246fe8e470a0a161c267849d1b3601ac15782330dce04c43368829103e212446088b3105a20cc1758b1905021bf43df86aa8737002c242829d1c810dd612b880c853b0044004876d0ec21d9c7088e4b1c9215447cd4011802238440058de50012143403883751c650a6614c839b053915362be84d88a1b003c00580111c2200241bac375100239021bac0110fad072e36786fc8023072c005850d1c82004412b807903ae379403880691c66366c321848520c5072e005850d1c82004412b807903ae379400784110c860dd4242821f066a0df405580af089e0a7c8308dcf0092048c2978d9b02b6359c0c480b31012072c081450d8016004412787f686c720240e5c8af0ff900466f28dfd00223904037800f0012188c00581cb08a2120471185f70712391c31d87610ece392c7248e4d0e121e8c28641cb80223904005806f001e1044004862303a6320c0e5833d1c960d8c2a682330ff6366c26784d30b0e391c37382a7041220a442488a111661adc2e2864f08da1d9c711851b1c911fee0048233001601bc007807b0c46074c85741cb80de003c0088e410ff6002c03d8411001221141128fe9104a22bc40490bd0312373c0ac804b014e072c6cd84d3021604547238031054e249a422c00f0ff6002c03d800906fa02ac6e7804f1c46101c2fb846d21c50046005806f001e1ad4725833d001208cc7f48829104a212445788b3101220cc0c4815b0022373a419c00900161ad4725848500f61044311852f089e18ec72386e7054e1cdc35d47fb88221fec00548018d6a35fa3fdc52f0a6a0d8c72547eb808a22f21c4c23307111ae6242807b082218ec2278543099a14442c346b5890a10442a38362869300243b683491c8117960278490856715f426b41ab8c2241f20c3c3e71e5500f612b807903ae3a1431e82b3056e06aa007ce33001600240078e4108c21db43b087671c22392c7248e4d049e1c246fe81870466))))) (q (q (q (ReplayFast.packedGroup 6 0x38dc79f8c83202a40dc79b462d890a38a2106c1bb0eaa01ac004813300161e342288a4f0b6a08cc152910500120cd41a98e610c5a1d741068e5f1cc6208c3f984f11bfa0a4c7364a4f8aba00242da87a915491d56004813300161e346b38a4f013237340dd80090b6a38442ae806b0f1a12046d887551b962a943b585c1167e40a472f4e418c62181c379865e9c53393c31182332015293e5268561149d38863b187691b4e36948148da886970d2c6f747059c021c146ff4dcd9c6e1db47074dcb9c2201ac3b687670c46383c6e58e1b1c3e120431f8709205238343aa874f1c321fac3258799055e37326fbc4a71f7d37c67be84ec820317dc08080031af937b66fd84851bfd37ae6f584851c4137ae71a84811c49373642688a90d75293e2ae87a9149d1c163b68df689e71fcc279434b9bd637c48148dec82db0d2c0cd400b8f1a1144112800b091e121c32a826302da37dc6ff876b0eca381c7048e291c1505b60b68d951b3a36643b587651b4a369c384904a82db01ac0b68dcd1c6905b67198e0f0ed61d9471d8ea12069002e004800b1b3e380409a82a50e0a18a43168e5d1cc205b46cf806b044a0cd4723470f8e1e14b2382c225201638020b6c7051cc5002e3c6822508a20024005816d1b2601bc31186f11c8236644358da71e7236742458d970bee3cdc1c488991b463c847f483350e0a36a279cc7671b4a38a46d44e4188a212142408d9d1b2e1d843b385f71b4e36946d483892052368a0b6c0090f1a099c00580a3044a1144034816d1e7237ec09a86f10c420b8c7e888991e6e37e42458e410a6628c279cc78d044a114400486231e723cac37888271e4220b444c87131e6e38d4710c48b1c413ce622887610ece40d47958827105a1c4c71d8ea19c7e38a681484da82db08942288485090205b46ff8df90de21d843b38e091c0e382c31f870920521d3c70287990c3a0aac35d8f811e6d05b611286232076188c11287610ece1bc47958f2111323cdc3278e2f1c5a38c42f885f30c7e20743848e2907023ce2005c2670f1a089422880091f363a846c88d931b32188c378800b02da36742458d970faa3cda0b6c7610ece369c6d28da906a640a40b68da29d4300243c682671f36028c1128451207a37ec09a86f100da18841718ea11fa2226479b8df909163904820c561146140f60048623044a402a81ac06b1b9a38f27cdc22508a212142408ddf206a36446ce87610ece369c7cd8da49bbf377c6ff87610ece38247cd8e06a06b188c81a903ba072389281ac6230ec21d9c81a90398bee1bc4327903791323c8479550359bc638bc7cd8e2c9f530b8c3728fa8a0632264726cfd10e251d5670a86231c2638346e58e4d0fd618fc42687671e42386c6928709066a1d52817c599098540b63278f370bea1db46cb8da50a2a3672800d00109d940ae0bb81689c87010472150298e1214b2810cf490831407e692905d08753eee276864f094a3eea80dc2a504114066027860b0735391e7238106a02b188c3178e36a01b0bdc195500b826a3a12803c6330cc11ffe377810709de1ffc43a4ff78d9e087a7eec3c103613ef602290429f7717c41cd4fb39bce14c46f74faf866e3e7a7d6c2f902d13e9e37b865c9f4b096c03c80a88b9f18cc2e74fa383ae18f4865803105fa05a26b3cd671c2a08cc6fb4f958b4e06ba7c8d01d0a553e362c084c49efb1fcc4284e4b8c221d5a708ce111c953dce03d88b29ee318c426d449f893e02fa3c6c78d03753d7e3b18d949e8b12a47ea491f923e3f523c6c0770f1a006478f4dd59baa383a79fce37046637ea77ec2b31bca1492581cf491e6d22de79b85f7008a226c3d3cf551af91e3603b80ab00ee1e9c459878d0012089412d82631bee3654707806b1b9a114c706860b0d520e6a439c56116051e9e3c68077001222dc81280a702463bf44398f3f04ae365470a87a71c1d3cfe11280090ade16c4750cea11b3e36646c986f11e63230c3894ea19d4213c44368f211fa23cc471b87131c013cc67958dfb001610da795c06b054a188c1044ea199061bc47954873844a002422788b51e46186c2e9856f0b62136424e839b1d42367c6cb8e6d1e6e13c4439889e9d4316c41128e6d09e21fcc44e8f311e6e3a847004f378bee193a798cea11bf13c8e31d844e9dfb01dc0538123204a1e340048efd1e46095c70a845d1c1d3c8e0048f31044a3c8a798cd9f08ba3662791cf2308ba3cae700862f1d093c8e71b8dfb0c463a1277ec009089e22d430d85d30c76136424e839b1dfa3a846cf84691b2d3bf670084691bf13a861128e84916f1e3403b8ea1116e02aa76ec6210de20b8c461d00109e122de11280091dba22dc12b88c31c253b7600488c31c6922de00488b71c82230e2da88c29d4301dc004844f116a186c31d8b3f014e02ac09182251d423bf47428edd1b393bf66ff8edd8b6a2c12750cea11d0a36742398d9e9d4337fc2398e009d0b01ac15290a1041139b637886e91cb939367098e4b9c3a1d8470a4e49a0ba1fea723d0150409390e2548fbe9c83002c6ce8dcd1bfd38ce0368dcc9aff35fc3894e238c220e6a3d3c06d0c421bc43d34e118eca1db47304dfd8de21bbc72d4de58b02135a6eac2491c6d373e06880309b9b1c4c31782a51afd36ee3e284029b63057c78f4d9b8b3a06ba45bc8b71c6a) (ReplayFast.packedGroup 6 0xd2e6c8807108a2089412d82571b3e365431086f10faa40b21a4c005063a366400580790f1a00241a583491b4e0d346ce848f1b3e0d8c31e90cb069e3d7a1b1c31d09b50d361a48da708a20d346cf81910eca36521a6c3491b4e14c42da862b00f20d3431e90cb069e36541248aa2869b368c37288c308690d2e002831d1b32002c3c684510012089412d82571b3e365431086f107ea40b444e883105de0a7c3f487631b4d0c7600580790c8600143c684871b3e12146ce8009069a36441b1821f06961b3c3788b19063a2a9a1a5cd9d001216d459f834b162d0d8e12b876d1b290d361ba8db6863b14d4124831d1b4d0d2e29a8da70eda0c764208d9485270104254827d89da21bc4368f551fa2247a0c5c2f706510616320821e8267148419541078b021362082c107000e0412080c169006100160058005049e040403680090f1a11440c2848f032204cc42e82e304261cec7d985331cad04ce03c82570c6e087c14f813321010616004800b000a093c12b810100da01e43c68451030a122c13e863d0f5e432c14f834f03160b8c10986210e7639820c5c13300da216c42e8f552022293c0818de91bc6000c45e4185801204cc002810100da002c3c68451030a393c31082e310ba4044083829f05561ebc7294185801204cc0058005049e095c080806d0f1a11442da8edd190e3984406875d007a397c18e8e62800b0024080800b00f21e342288133069a00142478637091a087c865829f066a0614396834904fa1abc720818b1c4a379c7288a4f094e1bbc801886d09d9062e099806d0b6a062c7068e17094e1ffa0c5c06d0ed60d2c2998a4f06c6062a0c2c78d08a2002c080834d000a123c2468637001204cc03688091c8206147128e571ca218ac25386ef20020b8a0c2ce410b6a061470e8e0d1c2e41b425386ef09e621720c2c76b0eca399c73586090dee197a002c34d001204cc080806d001601e43c684510cce122c3aa8e151c4e0a4c73086410692087c8658de9053e0cd408387f90ffa40447aa8f1310ba061417180050b8635f2149c78d0916389c0048133020201b4228862b0ebe0b8c72f8e6310ba1fcc40482931bfa396c25384ec901309f408047558f1a002c03c8101069a199c2458009026601b421984510c420b8c42e87f30eaa2154378824909da38747068e1f094e1d6c70b8e1b0526136a3aac06d0c420b8c42e901102661904458821e8ccf002409984510cce38442da86410692087c14f87551c2a0fd440447558c421db48818de0869b0024080806d0866002c3c68451044a096c1a686670916215470a8e2703761d54730862b0ebe0b8c72f885b1eaa398c28c8dd1008a35f42fe84db0526396a42ac06d0c421bc4171885d1fa2215444c8f370c9e38c470685c50bea1d8c4578e2d1c5e40a4715466780da002421981d708a212447098e4f0ec61da431086f11cae395472c82e30c8221c4814885d0cce394c42a88ae869b1e340808433069922be15586b6901337a452781cf10121ff2406ce5d1cda230c04947559ec21fa21a6c55d0012028c09985b5115e28ca13ec43309b508362ee86a28203002c3c68451001204046f5820d0bee09f4640834d04ae093c71e875b1c7638fc35dc4db007a0c7618e83f907190d3637886471baa383c3b187691c7a38ec71f86410e1240a43a786bb1c7109f600486f10bee04d400580790f1a114424286430eaa384c1ba8257049e379c47a821f1cae0d3414f875b149e395472c900310da13b425284a71ca20a4c3078789057e09f413a86aa8eab09243b187691cae395472c870920521d3c72986bb8f32187415586bb1f02193a080c00b0eaa00242da81011c6e18dc03c825b2196087c1f381d7190620343b587651c7638fc71e86090b9e1c2432f87bb21de1ee44f94c8387ea203670781910375040600580790c86002409a81010f1a028c0d48a328eab002c32387551b9a1d841278e3c8eab0024378813500161e3422884810eaa16d4278886d200601e4321821f053e191c3b68761149e320c406824f1bdd320e7088f4d1bc1293e03481068eab1bc4323813508a2089412b80a30eaa13c43f9889d0eda1d9c7088e0d1c3e386c79b90290c3a38623aac135208108361068e37091e38d2106c485090e393a080cf61043d002e00481490202364c004878d001636741068d9908a2123c6cf86f10916365c317823320623cda005c0090f1a114400581011b2608346cc87550b6a3cc23aac6f10dde1ba46cf8da11c82368a106c451090a121c2408d9d1b3e365c31182330de23cdc44e87f30292293a080c20d00da0024005878d08a204cc3aa81011c02123c2468dff1bf216d464184f110de21b47aa8fd105c6024c2e18e051c8210642538e029907002437786e91c063904702410180da114431086f105c6216c42e8f5520221fcc27885b51bfe122c0808df8949f16d427847558f1a114410680090e262174808813300da421a382c5fd0166010414380cd1eba3f5216cc2a5026a01ac05980410952040c3fc90031eaa1fbc4368fd5019a13b42e182d9202d08363c68451001204cc1068dfb1bda16d424284871c021bc4278886d20061c143b087671bbe38247038e0b00d240a408382ab1c0908360dd878d041a123c243848d00ee36c477e462d9ec22b32106c78d08a200241068deb0c5a)) (q (ReplayFast.packedGroup 6 0x3bea42ac1f90ab3185c35d40999dca156476382210146026422881dd1cca013468784911b2e183474581fb10aa3a8c1178e331b92052c6c4885d899612a455048558ab23b1c22881dd1cca101418f8f0d1bb2180402288b08ab31234299cf0503ba399478087671e1a1db42028ea283bb088478081dd0a6615640a58efb1b120a6401f828310aa3b9422d885d091a3c1411f85f90de2219c31088c39ef2226c327485d9e0208842ac85330296077414c8d89050629d242ac48109a6217477d8f0b0dd23c1437e84731755156677d88c31bea1ff46e485331e0216d4780855900d601b47458ee506ea3a8c87288548ab308840918b0300ee247c2ac8f04923f08840918f0108e61bc476e84f11dca21b47908f2b123d15667808d0f2032167c24e85bb1f1222cc772845b1c6615645bd4b0388a212042468ee51dba3c1253acefb156611cc782885da032167c3ab45339df614cc11087eb029606ea3f5cec703ba362414c84cb050612a455a45339d8e08840918f010ffa14cc3f58d890296372477d84670b6a217475183f514ea203c0e74a9590ae1f7c0f24a75808e18143d3485d9d8e3c0477d846700ee217474583750322095c24880aa90bb1d547198f051dca121c13180aa8fd71ff4023860505063f2c40d8f7b1afa2174780453383ba0884024809d1b120a641418a9484433c0429987eb1dca2c0c6c78e65044200cc02780491d8e362422a82830e75088629980770442114405342219e0214cc3f58ee51b1e29d47828e65044218146d08ec6844329d47828e65160601dc6d082211d8e057c0238dd91afa215c3ef81e5060a364c0524d9d80e618bc20e4221960601dc6ce882110b6029412d8e8b00e618bc3fd82210875367603b8f550ed636747634da180ee367624680a694eb399453a8d9d0f1929d6019804f00923b1c6c4828314e936762fc84610c422c0c59f82571d163bec3788d99a062193a6c7c5331e0201346c78f050eda3a8c12e8b3e9b1f01342998261167d2c0e11287fd1cca013459f47fd847e089c11d8f051d16064475147eb9e021fac019804f009a01247638e651b120a0c3fe8b03044a02ba581c28310ba1cea53ac23f08da1cea3fec451090e1cec11f8f048fd714cc78087fd1b921fac1128b3e8fd7104403b8a751d1612e42288481090e3b1c7828efb0bee188c378864f0312226c6c48f55016e1ffc3f58e651bb2075478e4a7594ea3e9477d8f0509a61bc423986fd029229c253ac3751d46121c42a47fd8a663c0407e84b9090e3c143fe891f9d160dd43c648c980d60a943118fc4851b0a340fa47fd88a22c0a299c533118637d2299c5331b12012403a87fd01491ebe22880750902121c7638f051df608cc3d747fd8a6636246fa8f011b1e1ff4745825704b623223fec45114ea3994112891f1dca12042438ec71e0a1ff431187fe923f07fc53a8e65044a18bc48f8e4d04c6226478285f91b41363e2998d8900ea29de02480a6903318c47d347dd854e1f74772455984b63a2a299cf011b1e37242998559103229d612e82611191206609e80750182399414c828314b621747638803809e029a0b8c819100605c2526c04d05311cee3028fcb1e9635f22acc075018202a4027804d1d8e399414c828310ba04f452d45339b1e372403a80c11b3204f42998ee50902121c7638f051df6132c37884a914ee292c37e8233063a3a2a299cf011bea366409e84330a6615645268a750e763c1253ac0c1091a3b1c77d84cb095229d239dc249047e1cea6ccc13d044a11446fa8d991d163674751825d04c63994782803f050617e431188671ef2226c6d0c64f1b3f1bc477d4d9d86ce0cdc1b08a289b3303041298e6505320a0c5114d978c6e1834865821f03f6061c0fc4d958c3207ea6c9c2631d4536461618a229b1f03f40dd4c838c3207e261dc54903752cfe03b80a49607120411b4aa39afa3b1a4f9c5171d8d247e2ae8183086615642998e8b1d460d8419b8aea91931e3478248c3830606ea458d0bf1af921762338efa90ab1db4782480d86ce0d8419b8b6a90131db478048058ed23c323ffc0470bf2193c44d8f551ef23f547e584a50502408a3fecefb0dca1f762698f0a8f5f188c3ee87af0ff3052c05247dd80921ebe6c486f1031108de77d8ec71e0208dc3aa8dc88f1b1db4751476b808e35f23aac623207108de11682370e77399475184050d771d9c786466788a211f47638efb0dca3cda289c1210021141e3118239041113ce228847711663c120e5c6471df6004447a829f0fba08940e581470de20bbc27883f30b621f3a21ac62f00e60a9c6bf434d83ae10443218121061e3dba1a5c62108ba0b8c42e8fd10fe622647dd434982be411218ec2b911910c6e1f481bc861f063401841899606390a01ec5130a0d001600281490011002e0388804800b0014005878d08a2002418e8d9906923644038834b069a3674299830f049e369c434885f1e26136c61d80790c7a00f48658335217a363c025831b014a054c0d2818902b20602187c005063a36641a48d91069a367429980090f1a002c1a584db1546365403c863d043e0adc1248d9f086a0c3c58c44358dee36a21a6c0090f1a002c002831d1b320d241a58c3b091e367c1a68d95049e369c3ad8da50d7636a21b1c03d09b50d36002878d063a136c2478e211b3d) (q (ReplayFast.packedGroup 6 0x3c046d387e3012a36a623a8efa9b4f004c6af812d0556018486d4da1860e3682082cf0b011a0aac0098d5f025a01846d287e3200604126d2c0130116357a6d1c6051fa9368630181e494eb18147a2413b8c4e00d409d8f0694af0bdc1af4a4f88a2198a42ece8b0c5208223eec60b0912198235cc145011d0266744820881271fac048408d9e16004c6af80930d723c143ee808d1b12014c04c408d8d723c1401980131abe08c4123823d02723a2c7518e650322016c6fa8ec700c602343f387f31df61ff60098d5f02721ba425484ec8fe318d424186608fd71e9c3f247dd8fba39943068451044a004c6af82311d1618dc33047dd802608f46af479788fe0e6a35cc0130496357a1b1c643043d0b663138067006a04ec01f82e2851b004c6af823788be3bea049c0131abe024c04cc23d1cc9024e0098d5f01323a8c04982311d15026600982471abd024e7858efb044a004c6af8d0f028e092c782860d1b2e07ec02f808700fe0c7c7728dc91bb2117c01b8093007f3fe404640139a1e026435c8ea30026012401f8225046e12142478f05047e08cc7328e8b00f202940a5836306320a3211bc03f044a004c02480ab00f601e403a8e8b044e08cc7328f050c1a3dc4330403f8132004c01f8ee500f6012435c8ea3090a029c77d80ab04c63c146cf82571d16188c11b814b1b923cac79088990c9e11a476385151e1a208c80888211ef201ac152825d1cca048c80b8a4f000637d40f28549061636c46ec403f8026012404c86b91d4600fc310862f1e0a3a2c247826303bb01e4055403f8026012404c86b91d4600fc782848f1b6a098c091814b0156372403c8e851d1500fe11b803f00f201d47458dc91e563c8444c82d8807f004c02486b91d4600fc05580a704ae052c7458efb1b921174719403f846e0264228848b1df63b1c03481dd1b1e2262009c013044a1ae475182571d161e5c6fa806f04c63c14311825d1cca362401f828310ce204c790901b1b9208241538f0b1ef2226c11b84d31dca0b6677d80698de2117432740139df60264009804f1bad004e6c481410f2e37d47638407008212a43ee87eb1b9202cc034801300f601e47728e8b08a60b62009c7971bea36241be80ab1bb201340ad8e6503a20a0c00987f101991fae03a80ab009a1fac73247dd81321144242848f1dca3c1403886f104f91e5e6c480990f2e247476387dd08a2123c77d8f05028212a472186f11be11f766c480990f2e24747639025009a399414c87fd05063bec25484cb16951e5e35c8ea3044a097413182571cca3c1474585f90506188c5818813102e3de4790883111363cac6e48efb0de2050432782eb08ba1f7235cc0990f2e123c77d86b91b4236240a0885d04c2295c73282991bea0a0c31284b914b63b9402784531d8d21766d08a7510b9295e0c18efb1b4236240a086b90f2e0d9c130825b1cca0a64745836105060cdc52b4da18d7202643cb848f009212e46fa879700921ae404c848f1f4a3a2c77d836703060cdc1b0814914511ae604c8797091e1ae453a885d0092052c6d14a7594ea1e5c1b3809921ca247474583611bea0cdc54d485d9b1229d477d885d1d8d1ae677d879704c2096c7328e8b0d7237240a58d8905320a0c3f580990a2e368235cca751df61ae48054da3a04a06ea53ac7971a1e08ec1178e6514ea3a2a3d7c0490f5d36866c48dd91b02068453e47979e0a1e5c77d4d939faa3d24327479781321da478685151d8e092435c86f108d23cdc44c8797090a3b940ee8d8f9c9a3a2a0eec4690de206246c480491e6e22647e8807905c601b46e4814b03b91e5e12480990ed23c3428a8ec70d7211a437881891b12012479b889d10621e5c73286171b1e3a2c03c8253015207e4091828107ea0bc26c7c24901321da478685151d8e1ae423486f10312362402487551b922d8e03a87af8296029a3cbc6b9049202643b48f0d0a2a3b1c23486f11e6e226c7bc87970a32376235cc0991a1e1ebc78287690c3a18847868f0b0d723b923d7c61b0132123c77d87af044a08ec330860d1cc91ebe04c8d8f0f5e3a2c31786291dca3c2c31284d31bea37240378337054a08123d7c099091e186c2e183671a1e01e4872825b14ea3b1c1be901d1cca011c6ec832f0f5e0c145af881b08a63dec7728421116a13742b38b629b1f026424785c31a1e20844118f792022363c745807921ca096c53a8ec706fa39943d78dd89b1f026431786291dca3c2c31284d31bea37241528135149d2c0e01f82831f95215640c8f0e8f5f011418281e48f1b123c026826120491566297843c8a6701bc19b8d24846f02642fb82218bea3b1c28a8f0c83bb1ffc05282531cc9061e30b81fa8133343c78081dd1cca013404c807b04421e3478282371d1623d42998643043e061c42a45338f1a3c1411081dd1cca0134780855903f508de04c8b0309021e34782853304421ebc11b4b03813201ec11081dd1cca2a8602680aa8f1b088404c81dd1cca183424386350cc114ce110809900f60774732804d20a908860ee8e6504c23c14780825d0f1902662998ee51e02026422d8efa813307747328261009a02641108dc900ea02aa110cee51a1e07747328a751d1618bc130804d013208840918f01054a440c8128df494eb098402680791b2d247e30681f891631aec78040998132) (ReplayFast.packedGroup 6 0x367c55341cb81060d3c865415b80ae185c19381fa81630d340098d5f1b920184125812d0162172476340b1811a0aa477280870026357c6e4812d00c2343c0e5834d0026357c1258425011e409c44f8d9f0fce1fcc41887e51ef21db43b38ea31e1a3c3c1288e6503a217e443386b30c9e0a046c485cd00aa3bec2908dd902b6171c058415b869a004c0ad8d5e8b8f129427644258026357c01c80371cca37641288ea30a2e2022154c0131abe11943108dc900c204b46c2885c82df004c6af8dc9025a018436e82a9044a171c333816f1dca088473282511d4620240098d5f0c4211940098d5f0a2e376401b8f0682df199c0468d0f010e05bc0e5cf0108fa22d4266850f1f1105be21286670d6e362402a834d044a1b740098d5f10ba1f943f390271ef220c43f9889f0eda1d9c7878ea31e1a094473281d1007217e443385210c9e0a046ec85cd0162056e0ad8df5069e072a058cf830fb205bc058819f01f1109635b8d89069a199c2078225094a12dc25e8efb0fd6109423e86bb1e012176112870b802602546af46bb811a343c36085871dce1c2c35d47eb810e1b7404680131abe343c45a86cf0a5e13b42c3801110da21d42a7833521c21fb48198df48d6f0d3433382250dba004c6af8035011e1adc3f384a50fe613b477d46b78026357c01a8225011e1f947bc86b31cca09440078ea308fa2022359c5f91605199e11280131abe3b1c23885c9807617dc3f5808e8b8f171c04642a99b92023415485c79e0a171637b8f0e8b670a0c52042a98026357c096808d0c7a092c7fb80131abe01840438ee508ca18847f042218c42119401c85f903c5041613f83aa816b00ec048408d9e1602340828f05016a362415482211cca150e2fc861d0dce230c58142219e16041478286e70b663c042a19027113e08822d9c5430fc63c84785808d0026357c2d98e8b00ca0ac22d9c85d0a86409c44f82a91e160414782861d011a3cdc3278ec70be217d43b6805b1e1a3a8c190825103f5150e15480b51b1202340098d5f026f04dc04a44f38a2a3c02110c2a91e160414782861d011a193c79b822089370b8c77241e383c6023a1a6c01302e2357a154c0131abe04140b88f048547150c2c340b5820a3c140098d5f016a05c623b8efa82b305c40f240b59e160414782861d011a004c6af80b51cca17e4373864f113e409c5b440c38026030c6af40b5916202340098d5f016a37240308159025a023a0acc0b51b923c2c0828f050c3a02343f190271152227c373864f0b8a22ba05ac0b500a613cc77280b711623c2c0828f051df61b94040861d011a004c6af81470dfa29c421f8a7902b23c04333889f204e023c03180651bea0d347454159828e1b9404a87e70fe6158427840b580a613cc772841103aa020405b803101fa22c40608f0b020a3c1430e808d0026357c68781231df61b9404a9027113e3cdc3278ec70bea3c3405a80631bea059c28d90de816b023478581051e0a1b9430e80131abe0254813889f0c9e17242e385c50fce1fcc3f188a90fca056468687d90d6e13b427886b305520a8c24d85b30f3e02d446d49f38a423c32458c4f31dca004c6af8d0f0002000c01d80371d8e376477d88b113e63724785808d0026357c155810320221f9c04a49f3899e1b4a458c013028a357a42ec1051e0a1b9c78544f389e63bea3fec521116113ce0098d5f00ce3c2c0828f05011a069427985f70bea00dc7638f0d0a423762279c0131abe3c2c0828f050c3a023420ec1471e0d069630e8fa8820b004c6af8143034a3b941468f0b034a3b940468105086a3a2a082c4f31d8e3c2c0d28ee50c4e004c6af8105011a343c03f841d1cf6399220ec05b083913ce78581a51dca189c0098d5f011a00ec78341a5820a023478580131abe343c0408efb0dd20694000806300ca37d474586251e0211d404a87e50fce21747aa87f31d8e13cc732841d00a61ff46c444f39df6004c6af86251e0211d40eb8081082229d44f98d891bb202dc85d41a5820a3bec04080131abe343c0d284f308ea11ac7808ec70a86143c86f41a59e1602340098d5f034a376401b808b0fc63c841588e8b0fce1fcc3f28f55020a3bec37480811a1e217476387fd1b1227cc7328053083927ce0098d5f006e18146be485d8fce1fcc3f28f791df60204687860b08fe22cc26784ed094a003c3cb8f891cca015428d8d891e1a180c58141a5820a3bec04080131abe343c15a81a5007200ec01a8e651d8e362423f800f214622ca15ac0131abe11d423589f31e01069678581051df61ba40408411011a004c6af808f0fca1f8c3f38f551e4220c43f982b11d16075c15a8d89016e01440d2803102be37d215ac2b500ae01647328a751d8d0ad615a84ec883b09546cb42b5894a12a4763860b0f2d06960c18f0b011a0ac474581d7020a3bec37480810c6a104405b8051034a3dbc10f803104aa058c17e8259056a0d7c1cb83a1052e13b425280f8856b343c0d390de856318a420e41a580a23c2c0828efb0dd20234687829f05d60bbc14083f31b960fd475181a5056a21720d2c1a500a202dc04084111e6a00c40b0817307560ac41b283869b9704547774105820a37226dbc0131abe00cc01c80371cca37646dac25f0c1a369e18f81fa820b004c6af812d011a3c2c0828003007600dc7638dd90a2e)))) (q (q (ReplayFast.packedGroup 6 0x171619883a5052d14760be81b089e71f8446b44bd87c2100224dc59d1fb9121e3a1879e89070f6c39c879e88ff0bcc1ca441d822206fa1a6c111057d0c7631b821c856f21f446c42b59066233a154c8cb051b1f843ba423781c606ca02cc52300b2388a0fbc3df06fe3c620d3c05703e904ae30681f6818716740d940b18162030c03980711a41030e0588d2d00de348a058c06300ca019c6f940938c0a2c0a046c4871ee500fe03e8f1c802700fc04680131abe343c2688093007600dc76386d31bb1024e049808d007e134c77280131abe3bec22f812b01621ae2049c08d007e134c77280131abe3bec22f84d10256030c04980b11a1e1f943f18f551ef23f4438982e31d16170c0eb807f04aa09647328ea3160600e46d08fcb03ca36247868281060a02dc6ec80510a423b1c7ea84a501f2069c796858702c600c20b7c07d02be3e2a097c62f041104ae046803f002604ac6af40c3807e02340098d5f018604ae033812a818700fc046812b0026357c061803b1d8e00dc6ec8f050a2e1ff2061c0131abe3c1423286211b0a02c40614093807e02342698ee51df6024c732808d007e03fc745862f025e004c6af803901621072097c03f011a134c1468ee4812700fc04680131abe024c26982371dc9024e046803f012604ae2698ee4824b227c32740938026357c0498dd9006e023401f80ff1d16019405890748127024c782808d024a004c6af803f01fe3a2c03280b100ae36d4095815f02de1f8c097809082e314bc19a901e82df023401f80ff1b1d024e0098d5f011a00fc07f8e8b00ca02c40b8816f1bb2015c0ad831f1e1a07ec2fa809282df023401f80ff1d16004c6af8065016205ba0b8c08d007e03fc74580131abe01940588ea302e2056c402412f807600d47638d89016e3e2a092c03f00fa020477280131abe049478284650256023407f8e8b025e004c6af84650162019418f81719bb205be01b9074825f004c6af803f01023b940928f0508ca005404680ff1d16019405881fb0be2024e30c8ec70076024a095c08d007e03fc7458df501623ebc75141258c1a02342e28fda816300fc046822501fe02c474540ff80fe0c72058c0130462357a01fc0131abe02c474580ff007e08ac09280571cc900fe09580131abe04bc6e48061007e3b1c01d808f0fca3d546be812f0026357c6e48061007e3b1c01d812b011e1f8c79080b11d16170c80d412f8026357c01f8ec708d63bea01fc0ff00b2049401f85171e01049607f80b11d16004c6af822b046a08e47328ea31b6a3c1201fc0ff1b92004c6af8efb025e0ad4385803f024a3c1201fc7e31fa200fc6c480ff00b202c47458d0f0c163bec15a87131dca427c3cb412581fe1d9c4f9403f81fe00fc78285211e1a04943b38f00824b145c07f403f9b92004c6af8125006a03fc0588e8b00c2145c780816f1dca18bc2318171007e0d320b8c0ff0c16030402c839b0a3a131c30580ff00b212741cd416f8c1603fc02c8797093a03fc30580590a3a1e5c06084c681ff02c474580131abe3724030808d1a1e376401b80ff1d4608d40b7812301161f941548f551bea05c42e1862f0c463b9478280850c4a3c0415b8ec70c1611fc79184cd0a9e161c0a88055097a0e6a15bc037093505c66e480131abe01840588e8b1bb200dc07f8ea3046a05c20b7cdd90026357c07f8ea301623a2c11a80371b92018477d812f01161f8c790901b1b92004c6af806101623a2c6ec803701fe3a8c11a8efb025e022c1548df50fca3d542e1862f0c463b9478286251e0211d40b78aa285531f8c870907082df05bc78280131abe376401b80b11d1603fc75182351b92018477d812f01161f8c7e887131dca11fc516416f81fe3a8c3b4876d02dd05c677d812f01161f8c790901a82df13cc78640ff9bb203fc0b78f04825704ac6e4416f81623a2c0098d5f047200dc6e48061025a3cac413902702e2023a07fc0b11d16004c6af80ff1cca08ac01b8dc900c240fc0588e8b0026357c07f8e65045600dc6e480610fca1f8c7aa8f21025a406c33385c30c5e3c34772860905523c046d4816e85530234241885482df004c6af8037011a35f4763847f10a904ae009812b1abd03fe6e480b11d160a940098d5f025a08c412f860d006e018404587e50fc63c84801901b0b9a03fc7c180131abe00dc0588e8b03a6372403087d9016636240298ee303f502c60098d5f1b920184046812d02de02c478282a91d4636dc12c85c71e1a0adc6ec86670b923992333c23d0c060c2c045881503c90ade0588f0505523a8c0098d5f084a399411e82b6884b015c6da42b781623c141548ea304b236dc0b780131abe37240968061056e206c8138a4f011d0ade046816f01623c141548ea30b8e3c343018db71f9602c478282a91d4609640b7808d154e0b1c54b82b701623c141548ea3032206e2154c0b11e0a004c6af82470552399401c8dc900c204b46d287e51ef2368478686091eaa05bc046863d084a0c146ec865d08a2148476386050ed50aa60588f0502de0aa404645c98c1a3f6a2e3c60904b23f6a24dc46f1af90c063868300884b004c6af8247007204b4030808b0fca3de46d08f0d0c121f8c7e881e50b861814763865d069b004c6af806106990aa630682a8869b11fc228849a855309547ed40b18026357c12580b102de) (ReplayFast.packedGroup 6 0x370e367812121b10e4e0ed874a84f31e0413c83aa8683047c6e142ad87260ab41a04fb385f23ca208dc11d02353ebe0f8878a9f533c4405d84da9f4f108c6ea4fa58106087a7cdc17302f200c27c1c37115d93e0638b87709efb167c7a24f73878e3f62443c88700ff01fc0df4f71837a3cbc0cd4f6785f61c523a5c2f900611d1e3a587469ebf167c2614f5d8b0213527a7c1b11e9e06ca7acc07f21953d3e02880f49e9b3e3c1984f4b85f60eaa7a4c3ab1e6a09e42f74e278826389a79fc3c51e7d05f60be8e88804f009c0cd4b5785c20b3c5ab4f458846130a05dc0bb04fd3cfe14b8f3986220eaa798c3f10f6106d60be81b48e8f1d1c2f74ee38b463b8a795c3e9075514761e3851c9d130f140f38e8906613c762c084c29a1b19fc6864f0f990607e402684989e1b1b0436385ee9e170f1c0d84e4b878a07cc71cc275052d1b0e36186c90bdd1dbe1ed876e8527114c149400b8c5e002a0d2c45d03491af611886bc9c33188c71c4e0d88c6383270ac4631c29232611988c880d31884034418988d206223aac4690ea921561ee88549bf712747254d638c06358a6efc2cf1c311cee0e48dde8e0b00dc6fd4127824e1c122a1c23f0a850b6622f82d884430914110416d808e1cea0b2c16502d921ce2b288729e0b01ac80d448787b6121a6d1c0471b451e8e31c87a2825f01cc09743ff87860ffa780c46f213108de1e582368a3b168c28e486984663caa25ac07110d10c5e30984b482c30c5c0b04c8380b6320a6d4c5a91b513bf62469018916b021c45a47d780b61f5a77dc00f03560a52772c1b31bc203d2771c1b1036602dc7b54edd82f606d2243c5af090d3b1e1f587909d470fb409081c09c97392c2624ea18226053a745c7c11eb121f608981be8ae70fc43c845718ae615c41eb873710fa1e7a07bc6cb01ed3a261d2839903ce0a5a35cc2bd057e02dc35c4e8587420e5c34e829a9cf701fc7fe4e6d8b4e06ca25dc3f1038112d6029829103f90e3e25a84bb0b0d0d1e3078e0e868b0d1c1c7834486031fdc0de416182c20c02283c0650a0d399e2cf849d1f11399603b8f8e8017002c82e85329cc7151c1384d63861607920d2c07303491e9e02387a68413358c1044e618bee11b41c44e578c0a395a54ac605008e2a5272fc0e70d4535fe0398d7e9caf011c72b4a95a0860c2c54a4e5d8ad214b272dc0470c0a3f2a72cc69d01e51f6e01287da9caf3f547a58fca9aff18bc6bf47f184b21fc272ac0650711394e2fb8fd48f4719ac3d186f50db539460298613052207e2723c72706610566301830b02b138fe30280471b07360c7e54e3d81fa135a71dc22b011d38e62f982390c9d38de2ca83bb0f0d0d8e04383629c671acc718c82f05d538be1528b428277117c09d4e2d854e431c1584093808e18140498f4b1fa938ae6f88e429c53104426b4e2788221352712c43309a9001e25480068fdf0c1c5a240cd846242c2003c453008213b4149886f000e1fbc0664e218c6e197a70fc6e909d929a614a80c48d7b019435e82b094cb299470c8a59058e29a270cc2c305a2297a532ca551c32299270ecf670d49386616e8a609c2f189c7834e1580ce3fec111422180ce0882709c0730711054626981508d6708fc3594e1180ce10ea707c66b1dcd38360338e0b84820242704c5dd0d5538163ef85d09c070ce45ad4e018c2e14aa6fdc063011502ce05981270199078e03386ed0be6092c232862103c537e6632808e8e0b12b43824df5914e3dec7ea482f9ef220ba6f9c2ab024e0baa6f7c2a70c5201941759009041137b62a3835e918708fc461886681f716841e480fa9bd71a3434a85ee9bd3184430785229bcf07640eb82ba9bc7168c05e80b70b0e0e740d94de19e8e01446c44ddf838e287a6ecc18f032a00c26ebc5ad0ef206742c787d29bab13dc2b485248e4b103c20984c28d271a4c34585ee8e3f1c7c39285ee9ba30fa40cb81bc97e316ac2d68bf09b9b0fa40c981b89b970f3c2d4877b0d32127421c8fb9098511163288445092137261f183f10f9d132624e84c89b6f3acc6a884591d9936d615184d69b530f3c33649f38b5227ca6c4c5a91b1121862c5866710c1369634c84c29b3f1cb41ae4bcd86ee0dc45e64d9781ca3d1a6c7c59b0f6a16fa6c4c3cf036102862cd80a0835f03940d74d858b1a21126afc44b0d51086e03f821a9a5b166c2df4d23853a22d41ae43ff87ca1edc1ff4d21894602fa687c61303f1177e2ef90589a1b16443c348478ef21ce417988470f3d16f628c85bc96d3166c3e185be960722ec2184aa38f7a16fa54bc59d0b7d29e62cc908294eb1ac43ce4a4f81ca3d3a4f9c3cf1ead236e2c88860919f127426148cb8d9e045426c468f8d2e1a3c2f748b187ae1f662d787d8915f0f5c3cf48a9822a0aea43ec2b70a7921761c183fa906716b424146b7879a1ada06fc0df1065215635887a09067034c01842b5856a12ba40ac64b0ee51ade2cd86b6901318f410e476f8e721e7c279876e8f2f0f2c3cb480591a21e823fec6cf05791ade3df86b68fd71efc2e047d98e6e1e7a3cbc59d046d1e2646288448e1b079c3868789052d1c360f3832a8e1713dc2aa46d381c63d1a35dc0e303591ae603f80308d6f1a6c7ab4667919e20ec2db45cd8d3a039c14d45c98f8a16fa20ec3ed0839171e46a88c71089)) (q (ReplayFast.packedGroup 6 0x292c3a990e30aca19bc5214753801209142d98d748cdf0b0453144278932109c21487810cde1d2a006d0ed06fe04841c2821b07ee0ef428e811f02320d9c87786fd0c8e43e400b8a530ea6410400687170642349c3ba47539c4e13dc3a990f309aa154c7e390068ea719443a9400d837a047c5818f8f00191d4e27b843f0ea63ea47a58750a213047c08c83410e9613ec0db82f8a20f1a6c7dc4a4b8b6a091452549019202137447d5039a072091c1258cb0a20b10542f585e10ea2154a881cf9b036144060ec8296a1cf184c355504b8c8637aa525ca4b21ce29226ffc5a91e8e02dc7724d2f8c1218341954d2b838a29ea581c121023e06f426a8165020928fe1e2811f07c63f943a544f389e628e45148a37147b1ce458144f3947e13cc51e4d1f87921c7c21c4a538292347a522d04b148a08cc1248d2a948b412c698822f1a71140628085ee8eeb294c52284f3906613cc3ba4d279bfe34bc1138d269bff08f41188dfe8fd31fa42a9502b863e40aa180c6410fd20c02874c1d521d123b647688f313720b144ce48eda20223b416188e8a2030b6c1678996a1df436c87740e181c200c287cc49d1ebe433c26a502b801e43e217cc2f9205543fe2ed85e90d5538262e98e08a1e718d486786610bb61ca4294817f21e543f6390868e8a37146c28490dea1f7013c1cd50f9864214aa530c31f14c12d062c6858f0b162d0287bc7210f5943ce0bb8030884f126421184270d553f1e2be85810e523d3630585228a2314447e34b2b848a43cc5964a3b9476291c0e28b2a947707240e38a3a965b29240e28b2c864b15f42c085250a4605fc0bb83251e9943ce5258f38a1e33cc41f8829d037943be3dd90ed8a3a402a7a4c3c51e9143ae0518154a1d3075c1324f399d963ba42328d4e8b8b0f142e24e8180f60134054431986323ce2727ca9b06e22a72525c4e709ba292a122ce4f1d0208b41228d2e9d03349c11c8dfe9c9f393c6ac822b1d01438e2b28a9ea01716c439d8d6114552fbe30e864e96a33eac14c829700a2402a5a3cf552149290e2b28a5a948329045214a61801e0c842944a598b1a162c5f7474b9e6a1d2c1d54a4394c229645218b4694c32e4c5a882d714c13a0e15582a51d0529068718a409cdb039473650e789c62dda521c2c1058a291a520ca4114aa0b5452150e385b60b3c1708b42804f16ac29c401f803e009a520c2c30592290252cc2cb05822962870c49d01ce3e5a86ec3e910f9436e08988d2a1ab215479d8d0c846f168c11b50cb87c621f280ac6170e553d3679a834083d307a480a481d86a637647fb881d1e99347e0a1813d1a3d0086010902ca1930134052478989a61242156c2ad0f11431e58f82d30c5943162798772a13342644224edd8b460f2c0748edca1870f8c0de50bf87621e1a2bac4a717e50ab61db88d1055a15d42414fdf8c7e3f7a85dc49d1f6a3c327ffc3c11ffd41f62e9861320f93d0e7a1866b215542e679a85a7109612747978fe0a16b0f341d550378cb240da38ac6130d4512de2cf8587096e14aa23fc3d908fd140628087149bcf0fb40908de6a16716847ab50b187be2172156c2f3055942be0ea81d704cd42b60f480ed053142ae2e986daa1530efc20042ad8ef21ce415647098e121d427fdc3eb1ff5429e31a85eea1470f6c3a18343090d38763078e1ca1430bf41d5509f8c1a07ea84ecf2521333cec3ec4d9580b636525fcc6090e55008600c80210149061e029818697d300a400d80f297c72fe45f18be897f31ce439e8bf8a0371f3c07d4f839f06406c07a50958bf207927c1c01f002a03d2752c2711d491b667c18afa893f048424e86d909b109ee13d80d9093d3d8e2118f62a127183c35248bf907e22fa848c1d903ae0af2187c5dd0d49064e0c9830e9e971dfc7a5508f80a2014c197508d8b4a1a643ab508b8e32224a844c49d0d961362843c4f70a56149c2b481aaa10b0adc29c508189fe161a7f0cf2d1fc141fe79d9030a0c7127426c86c120c53cae17b8f2aa0fb099c13780791edd41de2d08699087141d63bd8e66855b0f644688811055a0e52839c177065941661f29058a0e31d5c26180551ddd41be24e8f5ea0db1ca43908f0c9e330f8c78c506b8c7e1d42832c6410ea104162c280bd09420412831c4d90d8e17bc6f586150985417e2c1857f0a4941663dd8fbaa06b18c481a4b739fba01447d5436f86de41645b94b5796ae2dcc1658bc094eb0f6453a505b878a07c480a505986e62bb282bc63d0db5413e33e87910da21d1a826c7c101f5412e123824b046239ba824c3410375411e22084da9eb3072c7ac81b897c71cdc5f1504588ae3512258c4e50961396672c8294912b22540de503f878a05e407481aca07b231446884869faf3f5c218503b8092029281ccc070492304281bc6530bdd40d631987b0a06718cc3a8503187ba1f62816c0770335407e41e8344a03700640cd501984320af280bc07921953ff6137826700f23ff2794c3ed1e51392e34b8e4aa02b03a414a5011830606f20dac5a3036937966f2855486df2bb41b78aa4910f0fc4443500b874a0cc2800c3b10f093fee3a687b09ff31b2c3d84ff7873e0be47f0c341037d29d639c8a74855b0ab43ce4fdd83ce0a627ecc69d05313d767ae85549f7316841e48fb89f771b2c33e47958d321e527dcc7270871) (q (ReplayFast.packedGroup 6 0x343a706ce0d192632a43118e3b9e6e1bc46564e0d88221e042c2877f0afe07547068fdf0bde18ec71d8763199d38ee5cf87631a29383630986171b82188c3b48ca29b830d5c6d5c7691a152cb65968dab1bea370414f8e0d192e3254714c5f700d23262706cd7f197e3cdc3788cd29b8337d46e08cab195217dc0348cac9beb18843118c969b831e043be83571b8218e436d86dd1e6e33243d18cd09b831d8c6678ce10bee01a46774dab8f021dfc0ea840f0c3217bc31c8d0e9aeb324c6b1c7631949343e6878d278eda1d8465c4d0f9a1e32bc65c85151a471d6c65b4d0f8ed22d465a88c3b8ec633ea5a8c5150ec63462596cb2d195633745cf87690eda32fc66f851519ad2cb65968cb50ed2344c5a88ccb0a2a1db467b4b518bee01a46754b2d8c421b9c5cf864f0bea2cb421a8c94965b10d46498ca30eda145464d4b2b99b2331c22c8c10960717dc2fa8ccc815301e412b80a894c708cc039820894c301ac11982a5041120be41782f0949718c431e8268887b01c429b843c9487114c25385fd05c600047ea4a3f8b3e3e3429542098c46082251dc5990b7d23de34e86fe915b12747c341878642061a005c229001522ae03b837c91071ba4716484f866a1fea3a5c74b1da63abc2338ede85d301cc15382b120120ba23a5c74b1d86114c779474b8866116c3a54847866a3c843fd481d80ea029a406c035046222aa3d6c0391c751dd60328231011d0a2631782888eab12b40208df511051d4e74b84551d211d2e75d84551da51ca645d90008e470f0c3e087948e431a7c39184388e1b1cdc29f46b98072383234ac2330ea91a360218d628cdf424435c45b387b6211a28dc3c50e1909f6229827c8a1f060c406434980fa0d22280c073115913ce0428d2289a317643304449889205fa221c54900b90fde20881d720950e967418dab054e37021c9c39706bd0cc62098e28801b0034197c11302a904ce0998328862b14541964311a1d21982147c58509b1041637b84da80bb021422740598c8617ba006c00d21de16c402c86f51f72041202cc00d00b201742d884db187615ba02cc00d00ba016487785b1020b03243e540599f721c9c2d086990dea13642c080590209017600690ef0b620172082c5810afa149a02ec0c90f963ee439385a10dea136426d8581087e110c02e852708fa14aa02ec177051d005e2d688ae801b005c1e2831107c60fec18883e3023e046400686f5002e0f1419286c709a243bc1bf81bd020a167c7af842d0e4a42ec2178f0d0726017440e87ac820b003418883e3037a0dfc1c290ef002e1bd41e2851d023e1b1c26984d10d9e1bdc18c83a9066204141e28325062a0cbc8364331892e12542b4850f1ee10c565308314865f00bc882819a864b0754880432391c2072449c4319878a0a5c7d7829a862b0f145a841658b5210e200bc00d0dea43bc00b8f191f7216c43e5401786220e141fb83bd001a1bd48778fb90a3a0c5426986f7023e06f40b280168623003437a85b121de0c4218ac4d10b3e41c200bc01714a6109c18a4165892e12542b48c830a2e14540b283308627423c3c5417f8b0a135205dc3c501760cac19781db02fe3fda05dc3c5023e04640ea81f106820e4c839400d801a3c6428e8121001a43bc2d887cb1e7a0f247dc87270b42441c3458f2d0df202ec795831921d20c4a18cc21b148a28ea189c333221106d61e381b486233ee43e542fb88ee150a17cc4fb05f10416082805d05162382082c2991f560a5c02883a90a22171202ec1f30209003609090ef0b62389c00683c5220e1f2c1fb837f070a06f410d805d06221be4189856f0a92152c26a86450b0a3cd434782fb21ed0c4e34b83c5023e15a4138819b1f1e05940168313020a0c62189c4410c890c4602e855d0b6243bc00691070f960dfc090838507ee06f41e28e270a3a04641b386fd0c8e43e431283111b7a13542b785810b0a063c8158f3f147e0e940bf83310e2e13cc145c1c51a560b2c53f405d8b6243bc00691070f960fdc0de838506fe0f14713851d02320c4c37c869d06460174079805103560a2c82f8fc30a510176530812104360f14713851d023e04645298295074a0ea40ec83251bb205fc02e83310a362cac213c56514590c961b3819b1f1e21cc00c8331048a388c38b8a4b165a1dd46a784711d610c8e34b83c5023e125c220843f020a066c7c78165005a0c6687e833086270f14713811f02321bf487c831121e6298426a82991f56161402a832486230f143288657020a0a647d5829700a20e941d485c50e423d22082c3c5023207540f88311064237641a0827904e21402006ce270a3a047c08c81210b6243b41de87c107ee0dfc1c281bd001a0c8c213856f0a923ea426a8f110b0a127408286ab0e960c6400b83130c220172213c1bd0a3a047c2b4819b16063e3c0b28019099e3bbc6878fb106621ca428887810d550c8e006855d21da0e141fb81bd0f820ef428e90ef0dfa43e431280171606294c2b48315945e28e45168a370b5a13744308a22801b43b41bf8121070a086c1fb81bd0f820ef4713811f0232003437c84270cde1a5434680bb0ea60c8c19083150756417c0d5842f14a616cc439856511ee37622d9c245185a16cc64247538a3a047c08c884f1dde0e4c0fc8a53066205dc46e83408cdf147400b8a6114a6) (ReplayFast.packedGroup 6 0x339245eccaf08c232aa412c8251955210e4218cb90ed23462421c7631a4520963b48cde84bb11b42398cc0840f0a9c5dd41eb8ec632a2037c06f111d02b665d87631a3901be037845104ba094c1d183a700ee07ac14e835d015a152444b8f23051d07f66938204815b0974037845103d60a74056820503d601bc228825d053a349c05641eb815a01bc12e8253044a07ac103884283d7114402681eb0b9a12e42a5851703f907ae228804d07460e9c0f5835d1cca209425c81fd0b9b173422e8469197d17366698457198107f6228804d07520e741d386190736145419681fd0b9a22f422e8bb999de2ede3b18cac917b0e741d3832d07460d746558c9719c2316c66f8cd306720c243788bce904b2094421ccd708e6334a412c461040b30ec65741eb83d60814103c46108ba3392102cf49195507ae6fa8451009a1df425c812303d632ac64b82050c72337437382a704e20cd41038823106241e2102c77f0efa1d3a0f5c4510efe1df422b845d0e9e013425c8123073a0e9c2e986391aea32646758cc10dce145428b8e2d065a0a040fe40ad80de09741298261044a1df46588c9d03d63364039862f015a081419a83391a0a209431c8d010562209c416855904e120963bf877d1d8620943ac420599621dfc1ce83a30afe1dec3be820507f60fd45ed8d070f96210c7a08d050b761cdc2b38bd4908732741d483a3057a340415388bc840b327466c862f00e601341d183a706ba210c31c8d01196211441ce83a307f60fd410281230971210e3bf877d1d861d3c412ccc70a96115467942058ef61df41538fc50dba1f2468340ad84c2094c64e81eb19b20974658822507460e9c1ad8c73015a0cdc412884319621dfc1ce83a30ef60fec1fa909717b20c0c38d90151a0507ae1308253193a097410281eb193a32c46398337074e0e8c1ad83a9176e134c15e88bc976f32746588c73066e0e9c1d1835b07522ee2102c26104a6327412e8cb100de11441d483a3074e0a74682835d067208145db8bb9857622f6658839d074622f25dbc20504c2094c64e825d196201bc228829d1a0a0ce41d383a306ba0ea41ce84d3057a22f61fd83f5176d08161308253193a07ae15388bc80df09741298261044a0e8c1d38eaf1e4207ac6588c9d00de31cc5dc8cd9040a1ad42428d0506ba343c2214bb983d6098475782531c9a3272102c1eb04c208947578f2104ba32c41298c9d00de31cc3bf877d17723124152806b1e0a081476d861b066a3e1c6824bb984c2094c12e81eb177210441128eaf1e4232c464e87810b0a15fc0ea84d31a0218a41538207165a0ce47ef8d04965b15fc2c18eba80df01bc05683370562336410288bd9d0634020f5c1eb111f0e8c0de41eb844a094c12e8b2d11363d540f5861b0c4622f46fa41eb844a09747578f210efe1df40f5888f10d2349419a8c4f1e3218fc7c3c5510eb13c667e882251e420ac469283351e321dfc3be8f870eb218e43898cdc9f0f14bc2a5843b1e931db466b4f198efe1df465a86390eb214bc2a8843b1955313e1128eaf1e420ac412e8c4f187e32d42698e4d1955313e1128eaf1e420ac47e88edb189e3454269871319c1223e0f582531d5e3f4444782e3192d223e129825d19260894596889b1eaa223c6b148bd874e0e8c129825d111e0d7420887810efe15fc2c181d51d8617bc64a861719463ef462a8e650a92148a447c4110f0216142bf81d50c7e3f7c76186130c2e325464c8c9f0bf6328a0f5c22504c2094c12e8eaf165a226c7aa8f210f0216143bf857f0efa0754000888f117a104431f86b50aa20a747ef8ec30eb2028c309861703d60cd478c8c952086328a78cc869040e0a7c1538f191882410c6264f19873a0e8c3c486fd19d60fec0a48a64917b223c000822504a609747578b2d11363d547908f4900e63e1c45e8f19054e337431c8ec3197e394c6ba84a51bee390c66d8c290522408a78ccf19073a0e8c1fd83f5158922f61d483a3057a18e476188bd197d3d26129825d1e320e741d183fb07ea2bd40518a2b02923262447c25304ba223c7a44f8790d201cc6214f499e32358c0398f3f8ec6338278cccab00e6324a6bacc9900e6334a447c25304ba35d477983a3074e0d7444b888f112e3c647778cb89e33225c19c876d19f53bce1d181be9aeb094c12e8eaf1e423bcc6ba8869189e1d8c61f4ef3874e0e8c129825d06ba08947578f211e32081c7794f1984a63c6465282a709a6345278cc3a70746094c12e835d112e3bba779c897193615fc64c85bb0b6a2bb2777c7630ec232ba44bc4850a92225a757c89904ba094c130822507460e9c5968cb1193a3abc396833906ba32c41ce83a307f60fd45734eaf84c2094c112825d11322cb47578cd91dde35fc64e4eef84c234147578cd904a63274112877f0efa0a9c6808f9f066a3d02761c7810efe075420786190bdd17ee2fd84a708313abe130825304ba1e042c2857f0b0607542088bb91d5e34147ef86b51d77185c2914eaf84c2094c12e841119621e043bf83a3074e0754396835d1a1e17bc30b875f1a053a0e15284d31891343e64e833907520e8c31d82bd1a020a9c5614bb9882232746588781075216143bf83a30afe0e9c0ea861909023f7c2f78d0506ba18ec19c82bd1a020a9c5dc4b2d8f0216142bf81d5165a104470686191fbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d8468c4b4786622d1a5e5c5f7179520360f78f211132209c81380cd0c4602c411281d506622f4c2078619101a2f52411ccdf0eb63382406c0650be617d44118cdf1a1611dc406847d035630d25eacbd508ee1bc43274bd58f0216142bf8cd319da3f7c7f84bd381620cc40f78f211132209c81388211eaa03341128b4796062d1c23b8bd188e233025a3c6230c9e2d1c3788cc0968f188c32780650076394c04784e519a60e240968b4719d52f2e23890a483df0194066822503de11dc232886990d20ac45dacceb19a62d1e2698c44904717d467641ef81621dfc3bd816f019a07bc411889f204e2d1c01d81430ee92d1e0328225019a07bc44c82b110d2332c62084d31c9a32fa411cb03044a019415886231a4a0cd432786f119da1d6c411803b0a0e0b4c86948238efe1df46678f411995201e5a3889a86631dfc3bd816e83df019406686230162089415881ef19d61bc40a3833106420c7c6898c630bea00dc278c64f100e1dd2198c0650562186420786231a4a0cd43c085850afe1df40ea83311a2a3f7c66e8095083f1f8c7e890c105110cc603282b10efe1dec3ad833083df0334761822500ca02c43bf877b0c7213c442c880d1046107c0f7875b176a2f2c18b901518692f2e3bf877b202a342a5dac6190f021dec19081e71a1630d425f86aa883f03340588065083e13c2411ccef0d7b051c04a44f19d8618e431d877f0ef633843ad816f19bd0cc680a8d1283df1bb470c416f86424052066c6bd0162097c0378c11193a0194112877f0efa339c0a381ef066234042698cd91f3e033419a803b006a00dc7a08cc7185e317c68280b7067a05bc63943318ef61df431482a705621ba47e2882307e61fcc27885b10f96341a0f7c0b104be32746738781075216143bf83a30afe1dec0ea82bb18920a3c26b8331054a18ec76185ef198e184c30b81ef19fe233c68184a717961c6c5da46bd8162097c0378c110d7a2f366638bbd88d6339a35ec0b104be01bc60886bd142333644f0c45f19cd1f5e3718e2c8d7b3b0c058825f193a01bc6088225032e18ec3eb8d01063e050c62f80370d79195621a8d00832f0a0476180650c7634040cb8c2f052233fc67386e3028e38b20cbcec30c7634041408065027238b43748ce682e31dfc3be874f0ea214bc19a8a0a8117089404540b1816201bc13640b182e230ec037839d07460e9c05886530c661954318835d032e2f6c1fe89e093cf1cdc68e49e195d20dc457a4559979a2f4c1b68bd0832f0e9c1d1835d03aa18347778583032e15646708bbd18ee154a2acc45f17b633c20cbcbdb13c6338a058c1d50c1a3bbc0b88c3b016201bc3c0877f1d8617bc2ac8cbf0076065c448c46b19a5065e112877f0efa22443a781970ea1224664b806519c242dc4139027011e051c66945598ab200ec22c8bd511220e9c1d1835d044a1df44f38be70cb6284439c89e097cf2f6c65349e78672279c39b8a0a91230894652862f1122196c62784351a29224632e88911a3a0a9c37b8d1497ab156422c82250efe0e741d1877b0efa1d3c3a8852f066a282c49f865b17b2329a505ce4905111566112877f0efa32543178559199e1d3c3a8852f0a960cd45ea87fb20ba38422accc950c5e08941d183a70e5a42dc19c835d104e20b43be89e700ce1cdc21d845f198105c65f38c3b016201bc0ea8c110c1a3bbc60585591d8605c46044559980a18bc039822507520e8c3be83a70c6618c41ae8c19057a305476d8339054e209c505882d0ab105c620b8eef181630143bf877d1e3230640b88bd51e93152c3a741718c5e01cc112877f0efa1d3c0b887509e33302c602822506723e7c605845318193bbe3c0877f0822429a757c46500ce107a741c7810b0a15fc6678cbf08223f7a6bac76d0ed233e2691c035006e307a687c76919d9335e3b48c1698ef14543af8cde98eb3b0c30c840f0f0216142bf81d51fbe18ec3b18d150dbe004a636c75b1dde145465b4c3b987632a47618be71962194c635cbdb197530ee037826d00de301c61d8cab08b2324c1128c6b0c6231b2635cc93044a31ac636c435196931ae1128c4f0dee32ea627c7810efa1b6c14f8d7e98771e043bf81d508222f9c658860d214d2f9e037864704d92f962568fd490d7145467940b588e202d221ec5470eb1081e2328471197d02c61d383a306b601bc112858304da2f3c435861b0ca618c431a855b01622f6c68e40b181620e8c1d3835b040e10f45dec3a907460af43be8c9719ba0ce45de443d87520e8c15e877d087a31ac650833b0a6e282c5f386b117c910f63be8edb0672209c416843d18ea2ef61538a0b97761cdc5de420787520e8c15e83a706b6324c6368cab196a0cf429b820693c7334422c8c1a90d707541d383a306b601bc136860d179e1e043bf8ec30bde09b42c184110ab60e9c1d1835b10d6282c61d89e31832338422c8cce93c71df44f18339067a31b261dcc05192e116464a486b88220e9c1d1835b044a114432d886b17b6329c2c184110ab61df468e833913c7279c39b89e297b70e741d1877b0efa2f661fd87c890d7324c6368cab10d632e2505c5830822156c1d383a306b61df44f08a0b14221d0c65c8ca5066e31da5eacbd5181e335c22c8cc497ab2f546048463197d2f5622a846f18152f3e3bf877d2065097612e8cc508d2) (ReplayFast.packedGroup 6 0x117c22c8cc0912330342298c0883f710f42288a11001e07ec6058891197d2846508845100de2d646418ec30c62198c34e90f896b301bc2c2857f098a39442614a1196b210f40fd8a1118212d660fd843d1541081e1038c0b08ae30225a8cd61201628ca550cfef181a1194669443d874610f4506c07500ee07024f0ccd9198e114c673443d88a201bc5504291866e0fd45b341fb88a20a4412a843c83eb01bc1d4839d03ea07ec309829a90730a9c5ac425580de0952148c29104a220e4663819784a2075430c8059193a01bc6418231032d20e6148847708f220e44f087630eb631b41988cec93c310440ea857f0f02161430c8fdf19dd20e63bf877d198a209441c8cce904b1d8c3ad8ca90662333236fc4110f0216142bf81d5199618647ef85151a2a1d6c68945c38cd21b7c344443d83aa0a446048619082215fc3c085851fbe30641288c11181a11cc6078515062b1d6c60b4125982a30141d483a3057a08cc092406b8dce08cc0358e2c85230a44234847108a201bc12a8c0c852301bc1288bbd1822114412ac07b154109460ea860d1ddd04961538b4e81631dfc3be863f0879022e47a8ded116901be03780b104aa049404586431d8609441488bbd18210a462388469181909466048cc708ee3302045c125011602c412a806f1816336423b8cd2824b04940458cd301620954128812503aa016430b8ce71a1e32b2109cd75196e1d9c65741378c8232ac79f8cd8824b022c058825104aa0754092861700b232ac66c8137197e3b0c3208f3e826f075405881250c2e0164045821319b6095466c8137028e08943c0877b062a129425486ab052230a218ac5f700763f544f08856842702c412a808b03aa049430b805919b21bc403787810b0a1dfc2bf86750426130c24a8cbf094e281c5f98ee70df9084e09b80b101160754092861700b2051c12a8cd904a232ac1128ec30c3620941ab4125826e02c412a81d504260c542e186431d8601642f88225024921d66588ca918ae1bac45b4125828e1bbc43a84ed012a129c8138125198d21d643a89e18fda02522e1c3150cea084c09b808b0162094412a8225195633646e0814710490d5601d8df6862b022c058825103aa0c542e1861906a9209644f87d5a04e02522e1c315042604dc05882510b86184c6598cc91b82315444d45c3862a022c058825103aa0d5641280598f021dfc2088058862b022c05882550f021dfc0ea8cd919fe10443218354842704dc04580b104a209543c0877f03aa186c7618213062a336467f841106ab184c2f7431581620954128808b026e186c761806f03aa084c18a87810efe187419386130bde104424a8cdd141a1bd467143279b5632ca18ac6f1011602c412a877f19b233fc37484110c26383c68042138dde084c171cca9198e1da466642138b8600ec2538fd510a21fcc0a384ec826f022c058825104aa01bc3c0877f03aa30446038c0b0822190c17185ee8117022c0378213181204dc0588255182218841288c07044a1dfc3bd8769182e306c80a832717b62ffc36e88b685c7185c66b4213816210cc3c085850efe103c30c816f9dce135209bc0b104aa01bc0458c1108662f9a05ac5170629022e0588255016a27840588255016a09446588067026e3b0c3208d0502de218c3f6808b006e317c28b876519e507b62528e1e82df04dc761861b06a904de0588255016a019c663803b026e022e0a1808a826f019c3f18fd1026e341431582e2826f019c066852f042502d605880b51d86190409b87690eda2d4209bc0b1016a3b0c320825118da32e205ac4650c42019c0588251044a05bc05a8ca9196e1f540f681e71c7600ec44d889f1eaa409c729808f094a048c09c812d184a3da461f40b5816a04da635c54b019902d60338225016a1f9462acf5517951f563bf877b202904de0b78ccd08ca1884033822505c6218c41687ed113e024409b8357006e309c6648c59064e0c5a12fc77f0efa19041ac875882df02c4128816f0ed232a20b7c22501620944232862100ce1f540b740cd8efe1df4066416f8c423cdc3b486dd18d50336320874e8163089405880cd02de097c64a8c01192e38a444d8f5502de03340378c0504be2f2c64a4c019802326c1988ca3189e1d6c6524c4f8efe1df441c4c0188221e042c2857f03aa1d846528fdf0c2e300212fc16f0162033412f8c971877103c0ea86190afe1e042c28fdf194a0cc43ad8ca284bf016c037816f180a02c4066825f044a10cc0338b47092e32643788147069530063b38ca2968f32641988ca30bea11940338069028e227c813808f006e145c62a41ef8efe1df4835416f83de2264790806f016205bc06682250662305c3ad87671832303c5a3833506a63fa46004b478efe1df47318f411816367460a41ef80de02c40b780cd0c4608943c085850afe07540f78c09081e18645a38331182e17d43ad864f18323f7c5f3cfef18192d1e3788c0c901b30342398c0e83df01bc058816f019a188c0f78c170ece303c3bf877d0eb6306460d880d08ae302c41cc63f0a8e1d3a406c2250efe1dec3be8f37173e1b7460a87c907063d020f7c331016105be06681ef02de1194032883882df07bc7908899104e409c4108f55019a188c05882250efe1dec4068b4702de2f4e30c840f0f0216142bf81d517aa17d466f8cf91fbe)) (q (ReplayFast.packedGroup 6 0x1bc0968cc70c1a1dfc3c0863101fe32543ed8007046230240fac14b2191069e219815b8b0a135a096cef3000e01bc124824b046632a46048c9500ea2104300400796b207ec03780071982109462c815b025a331c3108b0303ea309c7288cc90dd6193c44c889d1fa220c40a4831317fe0c7c2e981a705020bac14f8713086e325402f821e86270e741d1877b16e232a20fac0c1025a01bc003842518b2056c02b81f5063e0b8a096c00716b21e043bd860d0626332409686a2884b001c5ac84330f021dec2128cc90c261a8c0bf86f519a110960b5800719822d640fd806f0f021dfc3bd877d03aa19d41898cc70c4217cc375864f113210944c28b7d0dfa19dc66b8ee7199e12d464a46778afe160c7004425800e0c4c663862103f633042198495084a174c30b8677199e1cfc0b88c948e7f3334663816b049e1da443a4677800e0c4c66385f30c4207ec66086eb0c9e22645ac843300de16143bd877d096a319c64a865581fe135a212c313000e331c2128601904a333a25acfd11e4210240e987fb05121d043a18893172219e45c44425800e0c4c66385f319821e043bf81d5084a17bc3208639192a0694665442588660c4c2488007198e3304375867500de1dfc4c787031cba1bf2189c00716b201bc3c0877f0ef60754306812d0626333c31985ef1326262433f898e883718c40bf431380de07ec003860d025a33043be86ef171e388439c873714163252096c43319a2024637b817e800f2d6420481fb00de1e043bf877b0efa07540968045000e17f4189860d0122129c5bb8b871312261c5c48fd50bde213430d86310c6619445c286e10cee3454397889281230c4c30680070bfa04b4022816b03f601bc82f8d7d109a215c7e887ed01223034026848f204a401c63884b519dd02460338090862704b40b5857f0b06380400385fd025a01145ac840903f601bc3c0877f0ef61df40ea83130836339c2538b871312261c5c48fd5170a19dc2f7884d0dc2186c7908d0111263b9c31c8c9d1a0a1cfc3fd441b8c42001c09681fb0dda22da189c12d03f61b7418986dd000e17f4096804516b210cc0fd806f0efe075467384a716ee26247ea849510a2013445281f90502435c7868d00800f04b45ac81fb0f021dec0038ce90c261a8c36e8ded19ce0c4e31088b6800f04b40b5800720bd05be03787810efe1dec0ea8e510c2630bc2f786510d45001e096816b16b207ec2bf85830a56185c198831303aa1dfc2c2878100de07ec2198617000e15a42b3898516ee2dec2f784e116fa1b1c26a40078662185c219806f0f0216143bf83a30efa0e9c003872d0836262c5c6873916d605bc1ae441b8e5a1e043bf83a30efa0e9c39b873d132a2db41ae84199dce05fa003c61703f601bc3c0877b0832394435186ab0dba0a0420d8c370282001a20dc77f0efa173c066874f193a18e432a44198efa33fc2e7801286271e043bd877d0c4222dc36e86e50d4634446598d090f8e1d8c4009029002504b65ac81fb00de15fc3be858318ba056c291812d083201042548b7713122e2420d8569109a3d545c18f2111361cdc189878d0c0201a4212478d8f021dfc3bd81d50c1a17bc31986510d46004a189c1fb141a0c4c212c77d1a0a0334138884f19391066096806f18ba056c2c1857f0a462d640fd877f0ef61df421286010f1a19d42538b77171210642b4856d1eaa2e0c44d8737141a341c68287c70a5a1bf2506c6210dd63cda3c6c06f02b6109430081fb0f1a2ffc3098cff18ee01a23c6c06f02b61e342128a0d1ca2343c6124a0d99661da467f478d80de342c7288c348c0317dc3008d02884b01bc0ad83130f1a35d42128e510c02342a3c6c06f0746123c3c6837d00ea0702212c1fb00de35d47288c1300ce00ec85281471bf10c4e30681fb00de1e043bf877b0efa07542538b7713122e242b4856d0bde2e0c31986510e6e1f1c68e412d80de31740ad85830afe148c02b8b5903f60e9c0ea8ced0c023704673860d084a427c5ba8f7319d2387c2568c2b141a3034033803b214a215c3f6808f024604b41898c449c3f1e043bf877b0efa2ddc4c4856d0bde33c432887c69b8331745ac8e1f19d21884037815b19da18040fd86ed0c9e31de44d88991eaa3f4463b4b758c1a1e043bd8ded0d45283670f806f02b6015c0fd83a3141a339c3c681bc941b32b4674839d07461dec3108dc10dda22744188a0d02462dc61fd83f516ea2dc434382f0941b0e8c50680a497cb01045f24e1f80de056c67687810ef6184c3518bff195a37b43b48ce69bdb1be46784dab8d461bcc0bf4da7886a34226bac60d03f61e043bd8bfb186200ec35186f3028e385c6194d0f8ed230ba633c43302fd317662e8d7516b207ec037857f0b0614ac82f861718ce0cc462f8d0f18ad35d603784a7095231847288c1e98cf1df45bb8b890ad22e0c2e7873718cd343e3c0877b0c42343c60f81890dba1bac3518c609a1f17dc0fd806f1ca23184253902106ad335e7e887810efe26142f786410e26325263bcd7d000210da62acc55198d31b63bf877d0c820d443a84c559f7a21347e88c550c821c4c64e4c558efe1df43a787510a5e0d441448c9c97ff015c6d34be78eb6224467c4bbd9a0e28463ad8d1a846b08d485b489180de056c82f443d8462329a0fdc451087a284400781fb1122) (q (ReplayFast.packedGroup 6 0xc4c33b86dd17dd04fe0938045008204fc64f862300ca349419a87390162004a09fc04503aa016430b813e82572d640fd806f16ee049e0228251082201045ac877f03aa092c1188cff193a0c4c09486430d1d0116020808900da2d6400181fb00de32fc0228cd9092a049c66d8e51185212a41258b76824f000c65f804519b217dc0368041011212542038b5903f601bc2c2877b094e0d545fa8a0516ee213412682391956325c198865519be3374334861d211501160208003197e00ec0368b5903f601bc0ea860d024e336c2fe84a71faa21444528045050204ac66e831f0dba3f6a095c6e121ad01160018cbf00da049c66d84a7008200ec0fd85fd1faa2134790860d080e01bc3c0877f03aa04ac48f801d0bde18cc31b81d319c2325c66f8235064232aa020c06d16b2000c0ea80410c1a094465f8045024e336c253817f063f1e043bf86310bde284c37b8ce2824f000c1288b5906261be4671404580060104128806d16b21b74377831319b5010600180450082302a059c5851fc501060368003197e33640208cdb009a07ec03780b31852049c64b8695188609f603a87f8824f05fc037831e81671bac2fb8755024e109466e80ff188501060018cbf00da2d640fd806f1ca20c4c0948c290dba0a0402084a91c8621447aa8f5b113602cc621842501fe33745cf824904fa32aa212cc971bea172a022c06d16b201bc0ea8045084a12d46098c091ca2184c189867717f6016436e861d0b96301233bc41100da2d6403787810efe07547288613062601642f786dd0c3618ec6198ca10b9708cc0c4452d88221e043bf81d51992332c309863b0bdd12d625a841116b21dfc0ea88910a5a1d9c3b08d0b1a320c4c094863f0d1d14b620887810b0a15fc0ea8cf519f2184c3ad8fdf19f512d6026806f0746121481281bc884b0114208806d16b207ec037878107521dfc1d1857f0b06075467f8cc7182239443098c2f00b217bc2548c9d0c76340415e82a7178a2d54242822f19620cc42914045808a109429684b51a0114b61d1852d087a332a296c04d00de14b42e1c07b0b9514b60ea852d165a0162296c06d094e1bac33a841116b207ec03787810efe0754296863b0bde185c2e18ca30cee1d9c64d467780f615fc2c184850bf70df429545c38466170a2e5c4850155170e31184a70dd617cc327889b113a3d543f984d30bf613b409a8c4c8a5b328437e8233170912d61d1843d89a606fa212c04508221e043bf81d51822305431d85ef0c2e0a4e60b81f98eb61d9c60c8c4f181d011603680451812129c60886e10d5e19d45ac806f07520e8c14986fd17922e1421e82bd207202044208331062a3062022c06d0dc21abc33a8b5903f601bc026807b084a17cc37e81f9094e1d545f98485087a1fe40228c2d0c2e1d9c61a443d970a1abc1d483a3057e0d8c5e482ab096907e62f9807b0dc21abc1d483a303f21fe415f8c4106c6298464a41f98cea0ea41ce829b184e12ac1438bb0808b000c0ea812d009a01bc0fc8281082207542bf87810b0a3f7c2f9807b00da129c2e188a71ef6390c6fb8c37008a1d845f38c1f090a0df2212c06d0dc219d466384a70d5e2d640fd857f0b061bf45f984851d7607ec5ac8bf30d5e01bc1d181d500b23c3c64e8665054e2f220e9c61b0c6218cc31b8cdd19c2325c334870703a6224a104c23900ca0822149c29f054e0d8c602427d849e101441141f598ca1dd20d3c2310272019404c8774827f342c3ad8c4f002504b64128e8280db000c669825119ce01b40018cd304a2339c20887810b0a15fc0ea86171fbe0cc45dc41298f021dec873406d99da001e3ad876719de313c67240038006001c0368ce7025233b41258249046630346568c99049e3fc2094c24b049230342028cac80db10cc0bf80030c1a01bc7ed86f719e1000e096800716b207ec03787810efe0754633806d0c1a18c43ed85ef003a247c07e8fdb07520e7436e86f7053604a4253800318a203fc21e8103183504a60d380ff193e08c46098103829640ea07ec7810ef61bcc351406d825a01bc03684a7095203f467f8e51185d03f6633812d00da12a433b406d98ce04b45ac843303f601bc0368313020633fc0ad80fd0dde2fcc24a80752192052c6838425185d040e5ac806d0626319c096843303f601bc0ad80ff0a5a390c42688511fa21fcc09f871309da1bac64f406d98ce01bc094806d1ca230bc149852d183901b609486dd18ce04b400381fb00de1c5467f8c2f0006312407f8c9d046207d460840038bfa01b409a84ed04fa21bc436800311463d547e890031486040c2e582c10d111c5663381290cef10cc2c284d70a5b001c03780ff0a5a19dc12581f5180919de119800683eb01d40fa452d8466308a149c4330b0a38f2094c293025a1b740948c6716b207ec03781410e0638ac212c0c107520e7414d877f0efa33fc62485fd17ca0a1c07f884d176632747e882890a5e1cdc2968d048527319c37a861318ce001c0378425194e08c465380070466304400381fb00de08cc1178cb1080a2ffc6818bbd18be3154682412980da04a414944b5989208cc61e442588660c7e2c2865486271e043bd8714825b2d6421987810ef604b4663860d062636ac664431398ce069c33a812d198e1834037878107521dfc1ce81d50c6217bc00e81f90536) (ReplayFast.packedGroup 6 0x8cc1248c92807700dc001806f0c3215fc2c18089091600ec020c405008100ee01b8003011212342458cf3007633647618619081e07ec3c0877f1962049420c8c9c824b08bc41584351a0a18e46804089800600dc01d806f00b616147f180aa8077000c2408254806f00ec001861900de04b40448bff024a04dc0cb80031d86186c0fd806f19b6336462d8e510c6218dc01b8c2919ba074c64b4137824a01bc001861901122ffc6ca8321025a00ec761861b19060a0420781fb0f021dfc0ea813719b6337c62d8e510bea00dc614814704961bc40948bd5192e227444f8ee71062409c66e82eb1be61c1414f8c4318de04fe1a7821a826f0754001861900b2022461d80031d8618ec378806f1b2a04940ea86190496051c207857f0f0216147ef8089064204b401d861b19060a0420b81fb00ca05bc0479027113e2f4c71686de824b01bc0018d9501120c840968c0b182e09440fc8c10811304b40018ec30c32103c03787810b0a0e8c2bf83a703aa02246058c0704a201647ef863b182230141ae8c1906720492044c12d00063b0c04486370c8604da044c147025a01bc0018c8305023b0c044819719b232ac64b8631048e01944418cdc8113051c096803b00063b0c30d81fb00de191c81c81451ca202246148cab192e00d40d38763054e338431c8cdc8113191c0a380031d86186c0378c830502186420781fb0f0216142bf81d51fbe18ec3788089027e061c65a81d31925061e6b180650ec638b468a414580de000c64182811d86336c6598c9f0c7631d40328e2d1a1104b621987810006103c3bf8619083207ec0018ec3025a05140a3803b0c3601bc0c386310c7233fc64e8e51046204fc7834187807601bc0c38c9f1942394416c8c22830f051c01d80031d8601bc0fd8231086a34246808e510c66061c68a80350a010516219841b182104b60fd812d028a301460a823308690516323843300063b0c322803b00de07ec3be8067049605140fa8147011e00d40c38e511b4d07d63f18847083d061e21a8c32828b00ec0378c9f1942394409d8c22825b191c01d80031d8601bc31c812d0496051464f8ca51ca2051c09f8e1519362d1c3b18c92828b000c7618639007605bc03381fb028e05143ba416f8c8e000c30c806f006e04fc728801318c21d8c5ff8cb2828b07ec42c413f8006186403780351a462ffc044412d80063b0c31c806f1b2a30643b18c0706420c5201dc0031d86186c30c81fb00de16140ea8675007604b409f8c110dd617cc0a28c0b09aa18f460282331b31051660883a90746016431d8c050dfa305415e8233107104fe0378003190619d41d4839d053604fc001806f00b6161413e84d6827f01bc0018c8309023a04073800e825b000c761812b84a2106a093c63902fd01160568d06807719d4022803a811330bc036cc370ec63092022c0031d860114128863b0df901160018ec30836000c30c840f0efe075478686fc807700ec044867500063b0c02281970dde106c24b806c81b701940a382310fad011601d80890cea191c375804500db000c30c81fb00de16142bf8583001e2df42639039030e2ffc28f40458c8e00ec04480031d86110424b404197fe149a01dc14700761bac001806f0082092c036847d02b6044c528403b80de000c0368ec3008a18e431e804108fa122401d81fb0efa336464e8d050dde08c45c78b8b0e863e7a036c003008a1864207877f03aa3c32022c003008211f40bf40418cea000c761806f190607ec2c2857f001e131c073804104a218ec37e8044808301040bf4045828e1bbc5384041800601bc2c28675001e320c2bf84c701ce00ec76181fb0efa18c431c814514de292453987370496341201dc67500063b0c0378c8300b6103c2c2857f0b06075401d84c701b60114020800308923b0a022c0031d8601bc6ca844d0a920be47c540418c7237642ad403b8ad2003a001c1d5008a049c02c85f100060944020806d03f604ac663803b094e3f540a386ef1be104ae001804100da07ec095835510ae1fb412586bc82570754022812700b2185c12882e3008a049c03788f506a21802093c003008a0944020806d03f6049c37585f302563254530806518820e242698cca825701b400181fb0082011412881270dd60d547aa889b1c32092c6008e0c824f331c64e803b0bfa129c0a381f51fa9000e0228251008201b40fd8003199233fc01d85f7024e327c094c2390c46051c37884f0824f000c0ea877f0f02011420881291a1218ec2f786171a160104664803b04a233fc03681fb00de0d8c07f829f024e312c0a386f100c2023c3f3883105de1d6c1f980131f420c9a094c003008a094467f804100da01bc1d483a30d5e1b940948c9f06c6049c37e82bf028e0454528412980063324022825119fe17dc02081fb1ca9000e095804504a21044020806d16b207ec037877f03aa3944309831302521a3c02c863b000612a46178c33184617dc72a400383aa01143098251000604b4663412b808a2d6403783a9074607540958cc90a5a184c3578059024e0af464a82a716a904ae095804504a210440208b5903f61dfc0ea803b027e33fc309831302521a3c0b780590c3618ec64e8d0103a70a9c0d3413f808200ec044804504a201b4095849916b207ec037877d0bee3efc4268f551e42226c0938b89027e)))) (q (q (ReplayFast.packedGroup 6 0x2920aec15d07ff086c1ff441f8d9e00ea208c3e31d15103e10d88e103f6138c20781c913d9103e27181fb082600ec36789c10d5e16b41ee87a111aa231c2128411003a103c22084190782107c50a83e3037a11bc20086f7092a2cfc422838513a9110627181fb038a25c2212c90109c6139c5034413807608144ae42ef8a320ca2052c0250822007420780a50882125449f42e3850a02d2124c5f7008e08fc6c941fb8826103c7af821b0076092433a869d03f60b8c37a8fff084a0bbc48781c913f90bbe2c682ef0f0d109601d82490cea1a740fd82e30dea3ffc10288c511a210944d88a030586370c4e6442580761abc2d687a107ae0f7436789bc85df0ec41dc899e85c700ec10286af12f625e44b185ad0b1a0ee4367878712d223141ee880483f7071410d88e0807712240fd84250076165c0fd877d0826168c01e82ef0b3e0b8a212c425091200ec0fd85b90b421f42212c4250912432c1ff894d0b2e07ea1ffc3ff123110962128488864339344098320892736a428c8d88882b000c14b42ef8826103c20a803d0a220bba103c207165512262f385e108f91136226877b083d120600183a9073a0a5a01dc5e10bce00ec23ecf610db50ffe0e288e0807700ec1f887a9129a17842ec8411081e124c248865f04c6028c1ff832308df0f041fd43ff87e21ea44a6802f003a17ac207900b07fe3c6c0c08bf90a5100ee3d4894d007607ec2d1896f038a436c47d444d8b123cb2220c411081e11046db84570893119469e44418822103c75382391d9910962d181fa88430f3434d90b2883f16342c58a14883739a41138e8c840b1044209820488331f047ff440586e23f5a18ace6d0da60c521c4c0e302a50d562d483cf13e61e541964331830214aa124c5a504910cb634d8ee4836b03940da43278d3638e218ac6a713e50b9e1de82e6835f169c0d742f98e4e0bbe2d0852a8463381c1188d2885d3168429242e785ee0dfc19642e38bce176400e802b12860b8c48c81a105ce03e43558d8b124a1a1c4ab42e39286179c2ec82e312f20ba435589630d0e376a171c943003a00ac17380f905c63592174c91905cf25340e3900512710b8e065892485631d3c4f3427d99a2114c678424d9b8a16da124c413081e369211ac3e11fd9074e2528420807700ec20881d3046a115423684671d99074e13e803b03a6092422a846705c6098c49c8403049a1f142b2894c849311442f085d90cc21044124840f03a6098c753827d007611442f085d90b6a253449c8dbb0cb90926208840f0e9611442f085d90cc2103c01d845b04921be475a86f71d6e1b740e9827d044a098412d83151cea0a14174427d80760b9c22d82b1046a103c208845103a609f41fa875285cf103c158841108a2074c01d823504fa0fd4747427d8bc2176413e42b187ea00ec233846d08aa074c22885e10bb210447668e9704fb098c33042358822103c11a8eab08e63a9a11ac46108b63aca01dc1d30822103c17c822500760bbc12d82351cee0ac43a586dd05de1bdc37c827d05ce3afa158c03b081e09241774235881e00ec17784510bc2176432e803b08a608d4775840f05de104437c874a846b00ec0e982f9081e0bbc12d84531cfa01cc131832704c20c5411284510bc217ac19088131e420ac43fd8edb1dda0cd477882350d961d42193ce9308a63a6a190c2851cb50c7e1d0887c80770be40e98411081e3aa401d8e7904b60c7a01dc411081e3aa417c81d300763a64131831e80770c9c19082f906ce104471a81ff044a099c01d81491d9500ee208840f1d5218140238edf0dba1bdc37c8ed91dae0a9c1428e3100750c9e208840f1d5211442f085d91d9611a432e8ed4864310442078ea905f2074c130831f9daa11a476543158822103c460800886270efc3fa42f9803a009482a81d285df0bbc75884571dd10bbe22e84531d790b8e22885e109a109f677684531d81074e0e9827c85b3104420a855284fb1044207827d1a7e351c2298d4e84fb1044207827d08be11ac754427d8822103c75884591d9509561f681be84a31664392424d8822103c753846d1d9a092622882358bc2176432e41d383a610442078234847311c48224235846a34ec22d8d3c846b119c22a8d4483a711bc0e9422f8b2a0ad471b421b8822104c08984d6840b1b2c26a41fb8efa3cb20fac7170a55074e208840f08ea118c75341978ba61774353418780f20df209bc063026d05be03380391b0505162fc864e826f00e4705412d87721a042c68786812712a4049412b8dfa0a645d540b58c060c1c1fa882f03c101a62fc823f00d101be33590ab0d4500ee142823b1f9500de31f8870800700ec01b8ce500063b0c0378d95025632b41908ced0ece1d7405a412b8eca1db405accef0c66339a02dccbb0eda341a01dc03b00de000c6ca839d074e02d201dc03700063b0c0378d95064200ec3208ff300063b0c01d8637006e339a01dc03700063b0c01d812b19cd00ee01d803700de000c6778d9506421d6c676403b80de000c6ca832100063b0c31c86330c7e00dc0fd8cd319da32646738ceb0bea384a01bc00300de320c02d80370076122c00780ab015e01d4093c0e702a500ee0018ec3007618fc0934125a0fe38da020ccf50eda32ca01dc03b0082349c01d8205008300dc001861900de15fc2c180408113) (ReplayFast.packedGroup 6 0x191c22b813719a101fe22e8cf080fb000c11f8c90808b000c648804500fa08fc683407d808a1264112857f0b0618d480e852b0afe160c3ee8526808b00740228d1d00161e043bf83a3074e01f467e807f01fa341c31a86250c1631e43f885ef194e0d9419e892e826f14545de40fd80fa33f403f80451a3a02b628a8a1080ff01fc60d80ad000632446688605008e01f467e8cf1028e04dc683862518f2018c0478e3f0fca0a147aa8d111faa129403e8cfd001618d43c0877b0c0e19743f880fd0d561b746538d17050238b209bc07f183633c40a380ad000632446688605008e01f467e80451a3a187c09486f11e6e329c44f88b5204e1524047806318f101fe0568cd1008a347403f8d070c3e04be678800319220e8c378809318721ffc0df40ad99a202b4683846919e102b6668807f183611ac678407f8c6a002c2bf858300f6098c1be8f9080fb01f4668807f08ce33c203fc01d008a34743b08d070c6a1e043bf807f127617ba03fc6090eba346a03ec04500fa18d403f40838ec2347203fc07f1a3901f60228d1d00fa01fe3b08d0680fb007400587810efe182c2f7893b219e098c67884751835016e867901d0a45011614e888e8017002c65d8045179e34743af87651a360bbc67e40459976000c3bf839d0ef61df41d38d0700b61da40568cfd1a361d442e9825e801701f403f8ce3116a002c683805b015a151c67e400b80fa075c03f8ce300b2190c0228cbb000632440058c1b048200e41d183a70c12182c68d8cd11b42206c7bd8f0119fa1e3c221835e80ff007403e81d7001632ec0018c910f020ea43bf839d074e01fc68386370bde182430586071a5e346c4f18d11052e0c1c1428b9c80ff10cc03e8cbb000632440058c1b048200e43bf83a30efa0e9c2c184650bf201fc63c835f026e1f947bc88a1030a079203fc07d06b202b203ec3351976000c648800b1836090401c83a30efa0e9c653835d06b60a7467187fb1042209c7bc90271b421ae468d8cfd030a152c0f285cf0bf2341a022ccbb000632440058c1b048200e41d1877d074e011419a807d00fe329c1ad8199010a338c3fd8821104e3de48138da10d72346c67e85cf030a4254683407f874601fa03ec3a3074e0d74041835e808b32ec0018c910016306c12087810efe160c02280870106338c63c807d1a3a156c19d853716d62f7410a89e308ca1f6c3058d0680fb1dfc3be9064808b011468e807d03de338a03ecca71976000c648800b18360904317812f104e14cc63c807d11023142097cca70c5e011468e8cbb000632440058c1b048200e43bf877d204e3dec35c8cfd0382346c6d088131e4204bc2998c7900fa152c6288759055e18e468b41c18a2a2f3c6688bcb1a0d0116653805f1976000c648800b1836090401c83391db620844138f79105a368468d8045010a338c0e08f9e808b32ec0018c910016306c1208039194e017c76d88211ef2368468d8827105a409c63c81370382011467141c19836088c4f1851519f901161d180810381002e65d800319220ea41d183a70b0608ec005807500f201ec03b8c510576329c6718c7906b60a9419b85891a3a156c29b8bba8017002c02283fd0afe160c177845521ca096c2fd44558efe0e8c3be83a706ba0d6c3198f4885df000c3bf839d0ef60e9c17743fd808a002c001839d0efe1dec1d383fd05df0bbc5fc43fd979e347465d875f1a35011665d800b030a011212fc2ef1b7d06160018c91060e0c1468d851918d10116683800b008a1ad46718003192217e465d823b030a1454668804708ae079440d8f7b0ed506166838cbb0ed2346a005ccbb19fa14b40058ca703ae097c02c83fd04b6181c0c286630d9e1bfa1fec05b19f9097e3bf877d0b06097c450855284bf33f44478cbb04be14b20ffc01d03ae1e043bf846108aa341c66886370c1617ba005ccfd0006324465d83fd18f207fc6718501001507fe1d183a703fe0d6c0f78c7903fe33f40018c91197608ec2c18d1d0aae14d445982670a1d0ff667e8cbb07fa0a7429643fd997633f40ff839d07460ff41d48ce30aa2147c68b82bd054e14041fa8bbe8b13000c3bf877d169e40cc7fe455199fa32ec296c7651a39147e0018c91047618e40b8850188b633c2278c51718d112e602584b889cf174c3a744d18c7205c225ac3a3074e1cb41ae8fcc893308940018c91047a089c60d8187194d058e0b18f2f072e06c2244c01d1bc23762237c4bb0aa2136a226c23f050638ca070c77b0efa1f2206ac01d01aa0382220c01d01ba373a212ca9d06ee2a6220fc01d0c26383a20acc790a6e3472209c3ed0699103e1bf8f9287ff16b442a43db87c21992191c3731ce10b66071829484a30934419421b8f6e1e4a102cd67047608fc1138e6e83f721142b0866681eb3d546d1403b80060a14004402f87521052015c45d08ee34ea00ec01d1c4d009679d88da803b00944a6802f0b3a3cb42df8025129a00bc2ce839d0366086c00183a90076007401586f5052e094407a415d847a089c11f8d30805f00ec012894d005e02963e28b30805f24e410d88e103862462012c21b0646086c20784130b5a07ec01d82050d5e17840178025003a17ac01583e3083e11340de83ff02ba03d4854846f0dee02941c1875103360b642ae85b7111223443d083dd07b626da052c21b081e)) (q (ReplayFast.packedGroup 6 0x1df414b84c300fa330463f8cc719921bc40e885ff050a08fc04c8bad175e2ea44d18b490cf212ac61380ad04d230246368039199e219c30f872f1c0902b612b80ac813302642e98cc70746173412e80cd888606f204cccc7000631fc11f8cc9050a17fc66086f10efe1dec3be80cd08ee173412e80991812333403d872b02920c0c0f0881710620bc41f98f3d0f92159c79186fc819b0074663800318fe08fc66482850bfe3304378857f0b0a130c1d4839d052e1e043bf8ba9175626845a484ab0dfa17bc5258c271dce02b68118c9514c2310204cc5cd04ba313c3ad8cce80fb011403e857f0b0a130c00183a9073a0a5c05680990c3e188c06680db094e2ea41428c8f18da31ea06dccef18da3262066c4690b9a09746278cee815b000c1d4839d052e01141d18c8719ce0a1425386ef17522ec422986fd087a336204cc5fd0afe1614261800307520e7414b86ed0132115c23485cd08e2002401d8c0d008e08fc433807b1026205c79088a5015a12b46159023009231140558f0504ae3262056c03b1696435c12b8bb51e0a326204cc6ed0bfa000c0418009094e2ea41438c21013208941258233180631ec03c90f48133408432740838dda17f40238285118501f60018ce9191233fc3788605047e11a403e861f0c46004c6368c9e80ff181403ecf3700e31e9c44d4045874601140c881bc80b70a1c610404580161e041d483a30efa01f4022863509a61bdc15d86da808b18d42bf8583019a016c066800307520e741d1857f0ef61df41318045057a0a5c03f8c1519ee33ac684807108ea1bbc4d080ad175501fe00180990106321464d8c0f00fe33d204cc003001232646748285054e1b8c04c408380061ba40418c051806304c153828501332e644cb80ac810708940018475028e020c64f8c89054e18a403280990f59020e37485850afe036c777860b0cb2130c2ba808281b7000c4d089bf050a0a9c63d40cd8c4a223a056c6591ddd020e0018cc1192a33246048c7f199601fe14280da80fb002c04887810b0a1df426a863108f901ce048866280e3000c64582851a11011637c8fb6801701f4683800b00fe12641128003192215fc2c18227194e18dc7c8400b80fe089403e8d070006324400587dd0c6e020a005c01d008a338c03e8d0700fe0894005860b200e3474315849918d2000c64887810efe160c67e85530a6202b40388a0910be17bc7898637194e08ac0398c1b009e409463c833d217902b667e807f008a338c0018c9103fe020e1138ca680ff01fc0228ce3010605c4005804519c601f4683807f025e01f4683804519c601fc13e860b0efa160c8038d1d015a31e42ad85371719020e03f807d1a0e0114671800b0b06020c3198bcf019a0d4c2aa80fd0331020e03f804519c6160c04185530ab603f413e80ad923a02b207ec04519c601fc03e81371a0d020e68e808300fe01f4683804519c6002c07e8c79030a33f40e0825904c6329c60d89e31ea613c20e0c00b008a338c03e8d0700fe020c68e80fd030a33f41d183a70e722dac1b2863703331f7413e418598f234741d183a708c607fc60d8ca706ca098c19e8b6a81fb01fc03e8d07008a338c0058191194e1ce43fd88211ef203f40b8c50119f903f603f804519c609f400180fd192104de005812f84c602b660d845f19e1020e03f807d1a0e0114671800b000632442978083194e033468e85310e8602b467e87fb04c620844f18f7901fb145428b8d1b0d1a31a2066c77f0efa18cc3a740ad80fa341c0228ce300fe14c467e8cf102fe114c31887dd19a1020e2978191019a105203fc07d1a0e002c3be807f0a5e020c6538259019a279c5c04083803a0114671807d1a0e01fc3c0877f0efa020c68b8631015a17bc507852f0efe1df415840ad80063244305860719a20c846884083808a10d4671407f80fa341c0228ce30016020c03f8d170c4e01c443187a5015a367465340ad8b0602b2038c2890876329c038819118f101fe00e808300fa341c0228ce30016000c64887810efe160c318807f130617bc2f8860b19a21e9c42d8289194e02b60c88c6d0ab501fe001807f1921020e03e8d07008a338c005800319222de403fc25904c6329c60d82890072218c3f680fd0ee901f603e8cfd0106002c6368ca7008a338c03f8d1700fa33f42308003192217e4709407f808a338c03e8cfd0efe1df42c1807f194e228403e808319f901fe0418003192208b423084d080fb0114671807f001602b46368ca700fa000c64885f9008a338c0b886391c26345a056c04519c602b460d84650006324401c8d1d00fa18842fc8647081207443bd877d025e329c7578145177a061436e8335026e1fec5058d1110421e9439b87311ef217445fb867b10cd06160228ce308ca000c64880390c4217e43be818503821cf40cc8e111fa63f2a0e0ca0b0e6e2f820ccc2810c8e2ef42328003192200e431085f9081207443bd873d0e66384442d882d1ef2434444f81e50cf605141818d110dba38720c2c77b0efa2fdc39c8bde82db2ebc39c8ba0826f000c64887810ef6424c140851502da3342097c04519c60074232862100063244323877f025e05145de86e70dda345c1a38d10825f11940018c9100ce00e444f9027011e03f60a38cf0815b34740228ce300fa188407e80ad025e334207ec04519c6) (q (ReplayFast.packedGroup 6 0xbac1f98061094a13bc2d88f3c80c3007402a805f073a0e6c2ed80611892020405b8ee301f101860018c87007208f40a38061054a023c64e8475116a33cc2b38f3c80d700d402f85850afe131c02d806b19ce33fc6088c2f0dde12ac0a38bb114ba054437e406b806a016c2bf8585098e017c001806b00fa08fc0378c1317f612ac03f8b4b134a185402c826880df1bc423b814700dd01fe378805b000605040378477052501f60018c891806308425584771751016e001807d00b6322203ec285050630c2037c12b02a2296a035c433000600246068c2b047e1acc031c8131e42018c64c81d700b21854059406380ca21a201ac05f00061e043bf877b0c2206ac35286ab0dba1bd41fb826900c600d40048c0d185633ac64c8139054e113201ac3a907460af40358233006901ae0018c0518f6328417d8c22806b000c311806b00de300c6458c2108ee0a9c01a81a680df17e4141812f17f501ae5a48b4308ee0a9c60a40638006321c6738c11185e340464e815d028e0a0c6f7405f80060ea41ce8295035600ba003c01d008a000c3bf807d000e321c6738cc70c0a01ac140806f182211ac0a3823d1c7e05bc02f806100c6019466c8c4918e63274269834f03ae190c7b78d010d1e04543748a7080df0ea41ce8003052a0a046438605008e02a464e82271f96204c03f806f19b101fe2298e4c80df01241d1807b014e052c0df406b808a001c6638ce700fa002c1d1877b0efa01ac229846b08ce33646088cf300f601bc038828f019a16142bf877b1c121ebc26240718dea3d0a037c3a9074601bc15f86f500fd01be1d483a309a60af412b906080d701140018007190e0e8c0358225044e08f464e8c11015e06fc0de841d027d01ae0228007198e000c6438605008e339c03e800b0f021dfc2bf877b0b0601ac03786ab094a368c42b87df03ca0c0c395852280df15fc2c18de880d71dec3be806b0dba1ba46808f611e8501ae1d181bd037e05240018c87012630bc023877b0efa01c4680806b00de129407a886e80e31bd47a1841d14e101be0f6806b8ef6382481184431822385c66c400780fa002c001806b00123304302823f00de33ac0388003001208fc0378ceb013233042e68471181a01ec00386b318560124053814b051d001e00180090c0a011c3c0877b10363dec0038ced0c1e074c35540998dce000c004823f1982011c1d4839d05020a5443388171ef220c444d8b9f0b9a11c4606804900f602a40538c9902460a9c175406f9982000c00487810ef61df437a807f181a11c40378281018a3d0c84984a5053e33b46d1884d1e42141c04c406f88e21bd40018009008e1e043bd877d1cae219c252881300de1a8c790829f0c1e141c059cced01331d6c06d407f8166000c1d48585073a15fc3bd80fc80d701f40058003075216141ce857f0ef601ac04c807f0dea02cc07ec4c514d102ce05683a90746160c02480b30f5e056c15d88b504ae093c1ba85c30aad02ce3bd877d01fa3d0a056c07b016501fe234800300fe322c11f80ad026d01fe00183a90b0a0e741d1857f0ef601fc0b48225046631ec05684c5052a06f4704834f1eb105a630e86f10006062461080ad80920e8c5b181be80ff187423486f1047e01fa04cc00b00fa01ac23485f70de2000c1d48585073a15fc3bd8099098a0a5406286f5015a092c09b861d173e062444d87a7184104de0018c8b012630ca056c1371829026600e800b008a01f403584690f0216143bf877d013202b409b8c150dea0d1c82b8c17057207e426b41378006300c11f85f700e102b6005807d00d611a42fb86f10006051c12580ad026e1bd46458807173d04de23483a310fa29c2056c1470016011404c84690de21e043be813714e202b482b82b902a902b62c280ac826f1bc40a38221049611a42fb86f5026e01c60388b9e826f00740eb85850746337402c84d90c1e02dc6898a9518c6014401f81bc813311a437880030b0a09a404c8c7b180a08fc0a38b7d14921bd4056c11309b1026623485f70de2000c1d483a304662df437a82bd16a60a9c6458c15008e04a2035c6f1000631fc2fc806b0506309c04c8c95015a3024097c477007204a2056cc95000631fc2fc8049015a29845b18c40815b012464a85cd00f6029c091814b188223241f980e10dea0a3a04cc00318fe01ac1418c2701323024024825703b902660018c7f0de20e8c0a38221197e22d40df8dd10a2501ae0018c7f047e01ac6048477028e00e443387d5103501ae1d4839d0006026414a8c7f0bf208fc3788049015a332c0548c95034a32fc03d80a70246052c0358c408153007402483a70b06075c12b818700f202a4812816901bd02b600e83a9073a000c14a80490b061bd407e80ad0c7a095c0e5818700f202a40698fa281fb01243c0877b0efa1b6c037863b0d52039c40e40ad992a000c63f85f907520e8c14f82bb09a632fc2e68a628133000c63f823f0de21e041d483a30efa026460480ad0b9a052407e863b0dea134c5a686db04ae0aea07ec07b07520e8c07e864304ae087c1a680ae81fb332c0018c7f07520e8c64a82bd054e01ac52a844d1882052c61340ad87520e8c5d58b490dea095c6658c95057a0a9c5ca4099800631fc23b80391756219c37a8f791996226c30e814480fb01140058003075216141ce857f0ef6) (ReplayFast.packedGroup 6 0x1db463e40658072010402f800100161e043be8065195208fc03e808300fe1b743739057196901fe654808d011e32d403f85431849023e6548003075216141ce857f0dea32b4659829709860a142538ba880ff08fc03f408d847e1e043be9057178e32d4155861d0a8630fc3ff8c24810708fc1ce83a30afe1dec3be8cad0de2024c612807f0d9e023a03fccb5051e18743ff407d8c8e000c2c28c0704de0d8c65686f1028e2df44658a4880cb1db402f40418002017c01c80410e2e084a020c1d7008232bc45e8cb708da016430a8ca880ab18543078cc880831db467c825d003a075c3c0877f0c2a17bc32081fc8073017c03e805500be0004001807d0efa1dec005839d07460e9c0fe8213008200e45ec40418a420ca474f40398dba000c020876d181e321464d85f9007204a4672404183fa000c6578c7d180e324c65485f90412188c0328e6101060a7c65a87a3008101f6000800300be191c133807f111e22ac1d1839d07f60224046807d07ea024203ec003074e0e7419483a30afe1dec2c18b6716ba0d7403e806e811b0e7400183a700020ca41d183fb00be02640468b5c81330dc4048ccaf08e632b203fc3a30002000c02f864704ce022403f800100060e741d3832916be0236046806e811f0fec2dd87cc811b1dfc2bf877b0b061cac30a852480fb3a7c2924073995e0c1c67c406b9832000c6018c0707460e9c602835d0452380a02fc05f0002002c0018781075216143bf839d0afe1dec03e808d17f201cc5ed86f9052e0244047806b013201bc28b84c301520024656830719d902a605480ad08d632a41838ccc815b1dec5bf8b490e360a1468540a9800631fc644846b094e2dda04cc00307520e7414b8b5f168a00ec235845f01320a1463f90cf1901026666490cf19b5024600e90e9206d01ae0478003180e300c03587ef182d023e001808f180e08ec601408f800608f41238c7c80e7002c00085830ef61dfc0468bf90afe3d3400e80030f021dfc039408d803a000c3c0877f073a0e9c6978073811a3bbc2f7863700e6099433140738ca601ca046c5e3062101f602f800b00020e8c1ce83fb01c21dec3be87cb01222004046406f800601bc63e8c8d0612314a037cfeb060e0c2c62b40698c0e019e37c86a480bf0004037805f00060e9c1ce832919620e8c1fd83f515ad017e037807d000601a4133804b00f2029c02f8cc719620fd41d1839d07f6000c64383a90b0a15fc6738ef3029630bc14a84c5050612a45d1405f99620fd41d1839d07f6000c64383a700be14841958b9b011e0a14033406f8006321c658807d00d242bc133807906060c140378c5e811f0fd40018c8707520e74617829505062ac2037c04b073a0e8c2bf81bd02be17540538441036501a603e8003190e32c411d83a300d2331c037808f16be0c1403f8c5e811f01f4001839d07460e9c194807f915606f2034c003190e32c411d839d074e01fc099806880ff000c6438307060a340c2908c5e80df01bc20b804480df01f40018c87196208ec1ce83a3074e023c0378307060a340c62f88ab0a4231cc663807f07f632741ad8290811f01ec001839d074e0df4194406f8006321c658823b0efe0e8c3be83a700d2331c03f806f193a32c41d183a71a0a0d74701407f87460e9c45a8ce708ce33cc2a4808a80fb000c6438cb104760e741d38c1104de01f41958d03060e2d7c5e680698006321c02f8b45050a0a0c034407d800609bc6088c87196208ec0478ce7028e01fc5248099193a01f425a8d048133260c2c2805906c6183c4658cff0dde2df2047c003190e09bc658823b073a0e8c04783fb07ea2dba047cc1119b2081c231886a80ff11d42358cf30a2a331a03ec77f07461df41d3806f853a18fc1ad875080d330bc033c1ab19fd018e001823f046631ea030c06108ee11a4604406197a2303202ac80d08ee11e467240458b9a2782003cc2f185611746144001800e0004022804f074621f40534045815a000201ac23f044e3272019cc49188a11746214001800e017c022800b000600d402a8061000200246fe8c871912300c64081470496019c0f1803306950006001877d00c62a8411f8baf169209a4034889b11323de47e88867000200e421b8c0a80d308fc0348ce919a61bb4310814480d308fc3788069028a1cd46368ce080c7339c67f8c1119b2051c2ff823d08be05ba030c05f0f021dec30886a50dea05fa02ac05f00061e043bd80550c2206ac35286dd0dea01840048c87180632046108c8b049604ea030c283185e30ac5fd8c29028e088202ac003007601ac0a38055191233fc66d86f104410156035814700b6015400182850dde321c640824b00ce0d2a01ac007008a002c001803500c201ac0318c87050a33fa035c00318060a14609406380160114003803500c200ec3788477028e018c1978a7080c70e8c21e86fc807700ec67440618866000c030806b0012303411f803900c6219a035c14900c2000c02f803500d6300c11f86f100de020426986fd169a297c134864301c204541c18f6e80df0184001805f006a01ac601823f00de2ff400183a9074609a415d8e2f180901be00e828f0f021dfc7738615052501ae3788477028e2eac52d909b0df9018603580350006321c6738cff18221bbc2ff8147047a00e47e58817103620c43f9902705e2))))) (q (q (q (ReplayFast.packedGroup 6 0x176c00d802907f60f0407889ab005e05c44d4867f134a19740cc865e82e30ef44cc89ab078225840b8802f83ae0754017417183ae07640ed84031b761eec37b89a71e4a26b415e88c50b5a265c46883dd10661e7c6cf899a81e30fec1e083bd075a075c0ec85ed03aa03c4102840317f205c46dd87bb0dee0af40c282c1138d061649581df03aa0de40d281891c3505c60ea81d7040a08942f185db0cbd03c60b48009075a0ef41e0840312a6246c34085ed215e2fe40d385e30bb6006c0ea8029030a19740b880a301e1069e85781d703b236ec3dd86f7057a245449581a5929225642d6819d03ae076c09c8927086209cc1ee88c50b6623444978d9f0f3d0666051848d01e2132a0b8c287050a35a20b4c00902d206641de85db0bda1cac09c81d502e239a20ccc169080105c6142892082d300240ec81db0756006c01483c102d2048c0788a5282d30fe41e083bd0cea075c2f681d5033208145fc81d503ae05a410290e90bc6176c00d80290cc205c40ab80f9003600b42cf842309861604198419987f243a448d416982d208c20c9c19b2185002600490cb11b9026e102891a80133cd41e08193003600a409180f10bd2176c09e814903321a9487f86dd094a294c0d286f31aee05240eb813d1ada188c0ea80090246006c01181bd167e029c228809b049235ca0d2c14903ae04f46b681d9057a35ec15389c3038a25920c9c01b0052048c0788193033304f40a48d78832717a42ed86a521fe06463e28a3a83131c6c4bb418783b2076c1df83aa830b276c38d8a1c82ff276438d8a1882e3242c38d88ee82df0f8c0b6c3c31e6905a611e82271a6505761df801b03b207540148e590649056e49a8151838624520a3c183214505162f485db01de0f2c351832482830b6c17289a8827f1dec1e78f348277266438d89aa827324ac38d8952826f25fc38d8990826b253c340895282670f7c1e08f34825f1a2c33e839707423d5c2be867282571b343d8406d857e424403c402f84ce08144be400380060ea401782950dea01b2094c43f0d51046e1299016822b044c0dd410187e2234c03e849d1e5d03f61f680b2806700cc3c840f58782167406180db036103860df889500dd037e3a487450061036e86180ab019103362d287210ef622b427c849d09b21aa4066803f0a1210e2066c49d09b21aa401f8f5e818b0f8c85c40bb887e155205ac2751eca0aec799841f052902ce0df801d037902c638d83770e5102b636a86d1006102ae05b8051003902a60df8397036502662cd83cf0362030c6f081bf037a02dc00e40338c723d5c3358032807f19ac31d8030803b007401f4093803a440a048c01d1a3d023e00e80ba811b00747cd408b803a064a044c01d2091021e00e906281070074786407f803a413a03ec01d068101e600e811a80e700743a3406f803a3b8a036c01d0cdd01ae00e868e80cb00743614061803a376202fc01d0d25016e00e8dea80b3007438f4055803a3daa023c01d01bd011600e8348807700747f24037803a1c72019c01d1f3900c600e85ee8017007401840078f7e124c3f540018016000402f8037000e00cc0448647000616141ce83a30efa0e9c01d8045053a110c2a4835d0c76136444b826b00c2145c194851500de2d6c0358b6516c211dc3a18cee808b00ec1d183a706b602c40228515008e33bc2348cce808f011c2348bb6808f14540f5404580760e8c1d3835b0162210a01dc003074e0e745508647008a14541d1877d04ce0fec48e8f3d06b6210c40082708067001c02f86470002000c133803280733c9c57a40338002017c0038089153d001e003803b000e00cc005800100be00dc1d181bd003a00e40018781075216143bf839d0afe1df463580591dce415c37a829709ae011c3ab805b175201b40018055195a00246698ce90d6618847bf835680ab000c1ce83a7095212ac02a8cb319120cac68583071739016601c817e808f01245b140078016000402f8037008e191c01c8045009e14545ed86dd00f2000c0ad88030246052c00380ab044a019422e8cab1902016466f4065800632b40048ced00b30a0c05a40478016000402f803700722a82019c00b0002017c01b803900662a84019803b80be191c000800304de40e454f40338016000401b805f00060e741d183a700f200cc1fd841d039a0ca403c800307521dfc1ce877d015e029c108820f00921d442ac829518fa32e4612828302d900ce00e864700720114027807917b6075c3c0877f00660ae437e86110bde0844055403380720e8c32380450a2a2f6c36e800307520afc01986f5008e0894098805908ba32b40048ced007602d202cc0031956320466f82e319b5011e02781dc8083007448e804f020100e601c8643116a021c1d383a30886022c2a3835f0022191c02381d700b201043088003075215fc2c1826f057e04540e6852a808f075c02c860f0072010637e8bda80730e9c45a85470746190c221835f00221b3c5ed403780be00043c0803903ae01040fe8213006e01f2020c0410072075c02f8001000601946428caf198a090c03e8059008e21bc44d8b9f19ee134c6728c470de204d42768213094e183c67a4047800632140238caf048617e47bc8e5b03ca01cc307828519e9019601c805f0002019403ec77f0efa160c45081fc80cb017c000800300ca) (ReplayFast.packedGroup 6 0x23cc47181890365000e00d802d028a249c0ec81d5052a00a4071816d0b3a000c2ed85ed0e5604e41f680f2800705b400d802d03b60fb479480030b7d05b60b6893481e7006c0168f350006346a014c3250d3a07640ea8295003600a40798199027600d20ccc01b005a051649384bd07c2000c0e04135805e24840a281cd03ba04d44938145033107360a283bf026b379c01ac9651372071c0c489c2805f07540ec8921026a077c01a802f03a5069e1e681cc82df039c7ec402f924200bc5984135806a24d401a816f005e05b435b8a97031100be01a802f02de069c16782c911ce04d447181c7120e1adc0c4413583ae006c01181d5079603bc1928135039a23f433a86f91222242c2c890bf04d2231446887cb2026029c818856b1205069e01a802f02de075c0ea88f301360b2c4c0815b07960c9409a86f904d21f2c00d8023034b06a4053415b82b623ca0b7c29f03c627d40d388f2805f00bc0ae813303b905760ec81db03a20782017c02f02670e5c43e402f83aa07640ef80350bc6075c2f68325052a04d40e686750df200bc1e883e90f9606244b589ff13f2277c3a88e370e722314468879d054e0aac0898dac805f075c0ea8f35005e06fc0a582691302257c0c481c7131900d60ec81d5077e0c9414a815d0d361a7486581eb003600a407980350266242c48888fd11e216447ff87c5120e20cc46a88c70a3a2114477413382920f8c0eb818708021bd467582a7193100d609983df08020fec37c8383006905761df83250cea07ac0b781dd028a05740f28e37118a23440f68909034a0b341ef885d11cd07b6169894e834b24240d2891083d707640ed877d07ca0eaa0aec15d12160b4c50e41e591c60574169897483c70b3c168890883c31dec85a4199853e075c00d81d903aa0f6c0e083bf046a120400082950f16114425284bf09a606640eb81d503c235fc63d8e57192907866408e57197d077e1e582d883bb17a42ed81d903aa0a5472f832483a305a41f8813b0bd2178c36d816902de07443e7859b004600b43e785bb07d20454089819b0a92136a0e8c39703a205bc69681d382e224d20c3c187001107460b485e90bb60c520d9c1c7120d069653a88f082d3237404dc1a5027e0fa404d816f02d227c40d2813f03a227440d988d507da0fc44dc89ff07fe27d46e581d283a314740d241b3906e074438b8169036605bc4ef82f3034a36240b581d301de26741d9836d0619074e0d283cf0b52048c01481cd1e9d07460d283cf0b52048c0148439036641dc19641b3834a05bc0b4813f07da06ca0b4c09b02d1073634d832483970f3419341c187c2061a0d9c9b905a627d20d3c2e50365026e09180290b3606941e7809b0d6e1efc3ca8ee48137069409f83e9034a069c28e809a826f15ac2dd409b87e6048c1c3809b035204da04dc5e30bb6075c0ea865f0135069e0d387c30f7e27d40d2813f07da06ce16989b8834f06946d4859b126a16f424d41a582b605be3bd816e83330efc11281d707b60f8419281871c8200ba0c4c801031224540e190db11b9062648a895312b225141eb81d903aa1f6446a88c71c6e10c433a81c30272237478b841d12420616161892682ff1ee407b4171922a071c4a4416d91ba05a60e489488283269c16189c28277075c0ec83ed115104de2f185db03ae006c01181d5014e197413441358efa0fc479a40f181e2050447482dd121103c647989f505be2672034c069132e26e416e89c480d301a44ce82d1135101a616182c713e9019e142878680130f8c00440638a0641ea004c0090ef6254c00480630bb617b43bd872b00ce0e74200877d01e21f1c36e80690e36277400480630bb617b43bd872b00ce0e74200877d01e21f1c36e80690e360fec09a858d077200042c2857f0b0607542d6813b026e05a4644413ba1fe04ec7d841378e360ee400085850afe04dc0b4c6871e8a274a09bc71b0ef6075c3c38c9f118a089c468813709060e0c4e7413b83ae076433a90ff0dea1e1c25f82bd118a148c4d988d10ad240c44eb4069800211443bd85e903ae07546468ca305060a1461a8d0b21fe01a425284bf1a0633343118248826b176c2f6877b0e561df42f181d513b205fc50d8c8d03be26341c1875113ca1ce468c40f18012033e000857f019d019e03185db0bda00243bd872b0bd204ec68d80670f8a1a944d48d0b0dde33b2033c1d500c6176c2f680090ef61cac09d8c8d03ae328c113897d13561df44d68d1b000226644d387c70b1a16b432d8845215e23141c188d10906266a031cf1b00120e741fd806306fe246c00480670efa26b40eb81d905ae0b0448888a91391019e2f6877d0bc61d442ed865f03ae07540338ca7044e3242033c77b0bd2176c0eb81d903aa1bdc03382bd01e2322c63d8c8f054e1ce44da40f183ae089c6528c9f0e720a144cd406380c600d40044063870a42ba01ac91b005f075c0ea8063006a321a004c16d0bb617b40048169005e03c479a83bd07820fe4395818502e219d4381813482e3178c2ed82630cc24334247852881e307640ed80f1077a0eaa078c02f02d200240ec81db075619d42ed85ed07f203c4395813b02e225f41318702830b006c016818082e3075c0ea841a81e30fe44d485db03ae17b40ea872b02763a3473486ed044e3c24131897c805f05a400486750bc6)) (q (ReplayFast.packedGroup 6 0x162c4a0858d12aa1dec46f8211018a24da108c0d50392252a013c0d51296103420482130e5a009c09f895b10fe20fc3969069030614740ec892d126e0f4c1088930842704fc4ad906903060fc406a894b0b561034204853b1ea222342db90db1ff2237c2758950842303544a581c921ba237a107c10d1b9908261f4901083ff07fc45642078d0e12ca0eac3cf03a907fe27d806483fb077446940338b4200ca0f7c02d1b0107b61e781e587d202420eec10d03b907661e081d587c602420e8c201068906168348f471b1202ac469413f83a20e440c240d581aa24dc09f895b02c7165c551413f827e07640ea8801218602340c1897302c63d4446b8f612062259a0ecc0d5126d075640085af011a25ca09fc19d01aa06a42068409027e07942d7873703aa27a40ec89eb0ac6165429c89fb1ea2235c05089f710aa074c4dd41d583ca0674861818303aa16545b4895483cb20044a3413f833a164c0ec8597027e16ea0ecc80101aa06a44f489ef0ac607420eac779081a102c2d7887b02c507463bc840d0812102c2d78737110904fe2ae8593033a20048618183128e1de42d7840d081204fa0a0c5671d0d03560ea80d512b60f5c40081d1128d035606a8141128103560d481df01aa3e120c3d0350cb903560d481df03aa07643248a790b321df420384091d0e127486d81870daa03540f284e91d4e214c76641e591ca00f40758f9483bf234c26990f0830f436c0cf818711bd0776084802d035d076653c895083af011c0dd41d3893a1664751812121b21aa436b805d0a9e00042c341d18ac606120a0c1410f51056e1e58f6d01ae06c407480b2828305040ad895a8283050407b81d0828305043dc895083a305044a8415b8ace056a0c3c1c3122d056e2ae815a83031854286415b830e251a0a0c14102b63d84168896682b7056c04c83ed05a224a20adc955028206a4203840b0cfe16441d88d0d0302233441484af0966137c060896d11f216740f241418386056c0e990db0282363c486415b92b606a40ad89550cfe074449e415b87ae101c204859b0b7615740ea84df02b6192423d415b90ca2344400815a83ab06a449e41d38352137c86d88f88283101c205814083a3101c20584df045d06962b581370b82166c3e441938b3a0f2c7b680ab036106061d88591030106262148dd4830f0f5c0c2c40d08121cdc3ec85af21090606203840b09ca19fc15a8d0c82e310fc2aa8f5d1bca13f427f86f70f1201ac2158064827f04fc43c853a82db236c34388cd105212ca0b4c7c52151058e20684090e6e15020adc7d9128d054633f8e36828319fc117405384ea0e6417e82971e66014c005413f881610343e9413b86e20db456b41018b3610e207ec079037903d62c685c7106503c62ce9082803b12742d3806501c20e8c1ce81bd003a06c2070c1630b0d03161e080c481bf0f3c6ff40b58226136a001c003016900ce0018032806b000c01a40ab800602aa066c003019900fe001803e815b000c05640db8006037a06ac003020102ce00180fc8137000c05940938006036a048c00301c1023600180f48083000c020408b80061222044c0030881021e00180d4803b000c00e40838006024a03fc003012101f6001808c80f3000c045407380060222037c003010d01ae001808280d3000c7f04067800601fa032c00300f90186001807880bf000c039405b800601ba02cc00300d501560018064808f000c03040378006017a018c00300b500be0018058805b000c02a40298006011a011c003006d006e00180308017000c0054009859e070c53f40038012006c00182d505ae0b040fe88f2803701a400d802321b6002409d8003030a16c43e5800313f243741dc858d13fe178c2f681d50ea2277c419873911aa39ac46380668047006c2d8800902d9006e0148009003627c401181ef120d008e0ec81d503be04ec017401b8036008c0168113022a200478f401b923600a4004859d0b7e000c14080f103ae006c0ec8023005a075404d865b0dee029c132851d070e0fa403688ec8137246c0eb801b004607540d2826880d300a409f83ed0012000c0c28934805f05044f8400980120a040014029805201a404d802f001223cc0e881d280d300a448d85db00360764011802d0bda0754034815b001207b41df829717d213040a88383070a0604395908703250546014806902b600241df8ff480d3246c0eb81d500d200240f683e3030e0efc802848103ba032437c814b04d101a649a802987e60624014813b07e600bc0b880a100d100a60a883f302d200a20fec13b137106260c481d283f343bc07b41ef85b6000a0e8c0a103a221f20f6c1d903aa0bb400441eb81ca169c0f2c1130151078e1bc86ac83c30fb40f041db89f222b20b2c58d0e3622ec4224019879e059200ac019002a066a0e6c2990383365426540b587ce09d415d82170ef60f3405a90a1008d02d61e6877b07ce09d47cc80b4836716bc38641a788d208e2097c7b3025d06660258b3e82bb159c2824099827e0262095c3ef025505161ef840e827322547b84135803e3e0a049c3c7012503ce303907c80ff0fac03f403387860f9401940bb89ee15a405d40338f6e00cc10d40458f661e5201ac1bd008a234a001c921000600be0d3815c800700bc49081d703b204d40018397077e0f2c3fe80348053) (q (ReplayFast.packedGroup 6 0x2560918ac515ce04642ae856515ea02ec27b843f04423b4c73f87130402218c54e87ed014602546ab411f822621f408a83a1031e06540448d2103dd036e06d8a2a823316b412840db816e036a079c73915cd036e55880bf858a2b12045c08b17860b7c5c9408b85a60b145d3407f837e0e8405f80a880cb0b946ef82db1731012e032804b087e16c408c90ef0f96096c37b86f90ca201fa032c387009616c405b80650232036c04587ca81b710fc3658f311e22036c32b86fd01e6290208cc0650b6202dc3e8808b81be402a032c1bb009610fc2d8827d020a135c25180470ad20982025c2810b62019404590ef001a1f2c1e481bb023e029c026804b050a06f2045c0650502046404586f9036e1ecc805801904ca1604267825d0ab506de03285b120d21f2a045c119023e019405b808b04d639ec833411980ca06ea045c0b70022112c1354065850216c40c7828300ca022c877800d0f9612e402782630a8a0be2045c2830232022c14181b7032a0a0405b85b10f960854365888703be1d243a2826b1e22006c32c8a408507065414085b1050643bc00687cb014e12e402683c9037e0a161cf8e46850716c414082830f96065405b828504d61bdc26c854d0946402c1e78f4e850b00447b786c709b50a0e36583f108de1ec2140c5b11b9206f42d887d104fa0464045c08b201509f646987ce84d70e1c1358a40807f36cc01f426b84ce09b402680a6842f09d410b422180221fa210cc00f1df60a5a10bc21707560bfc10c822084cb1dec2d08f8884c713dc174425b8ad2096a106c5d304190986248804f092d097e2bd8f1c84bb18cc384425b887e00342f2817080ff3c446de807e84b3374451441e184ea07820e6c0ed215a07320b8c43f02e2011c08c8d8c84af013c7114253899a0a8a125c49d09aa37ec056405785360a6402b803a84870b3c1728ace8277092c09d8242849f079c78b424386ee2b5207fc0ff0485092e09d8ae6849313ac2718bec84870bdc1b2423f9b6e069c2248ea6817f15f405f41e984ea0f2c0f4406187da06fc0de818f00c108a61bc864b055102de11480b70796047c02d40b79dba02da114cf611ba208a480583bf07c606f478d83fb03060d9c12181c514fe2a0c54083d905e608fc5498313048f0b4c5474243943e289c5148a2505e60f6411f8a39006628dc179877707b20ed40ce8f25118a20441ca82a1067d08fe39c8343106508a68058dd107c606f40c1822906260a2c5108a25059a28d2114c3bf047e0fec1b38a39145228845128739045220ca11fc1c51a5629fc5498a830e7208fc4194229840208a2120ceff00d101be24e8fb500dd08fe10083730453407c46b41298efa076c0944091812228c40b481c3151608a455b815b059e2b2a114c2c5045108ce3bf8f9882b716740ad40e1893a1664000823301c206c46cd80e9023e371a013c02721a101461e5805082d33d8457c8091047e28c456583e302d20b1455b423f96322b2c1698a30847b140c456423b8cfe12c211cc7bd147508d61e28e8903ce2dca119c49d007a3a1a118c2610e0508be1f5822d8f723eea113c607030d024658b82271462072457c408387960fc4048406d84ea0f2c1f68e4b1e96416c02a82bf00da047408b8fb30afe020a115c0eb03dd08a67b08aca844f2c5c51881c503b22a2a065c0cb1ae101462ce80c303620144111c3e90ce203f2110c05900a5087e79d8832827f16c480d40d587d61d3410a4027804e03540e38937043e009c06a81c507c604fc43e8912827f04fc06a840d0816009c6eb88d5106624c46e88946827f009c06a858f0ac204fa10fd0db004e03540e288de80471684011850c8437044c86c4207818a06fa097c6bf025d04a6216842f015a07fc86c4027804e0352055c4f7025212747b180ab1f61009e013891681d30364075800a804f081c4aa80270aca086c2ae893d01d2362210dc561128d06262d18195008e00b40c44207804e101c205858d0b461474496821b0aca15844228d81036224f44a388cd01820f2c7d388291246081c4a0421b8aba15942b0893d01d2251a01ac3f1006903a627b817502f602dc6f180470016111c38540b789ee168c0dd81bf0152011c1d18e44803b046400e4027804e245c05b80d50436251c07488df0392076449b40e981d2087c49183cb0d75087e07481af128216342d68779080e1034204840b11b61a1c43088c5119a13742bc8829127a12cc21f80c119aa32f4089848b029d03a62d1817502f603140dd80e90151086e013894712aa02dc06a8917043641d42d68779080e1034205821f1282162c2db8889111615e440f84af0cea006429085191985087e4a084e302da237a10dcd89122d0846733849d0efe00047be80310ad2108c22240b7804e245c05b8955122e06144ad416d8b52044c0dd80a91bc203a60688046816f02dc07481d913dd03a650b821121b6241205bc0d5016e03a448981c903b22802074c41d1396432c5008237058626ba05bc0d50436436c2c68407081641a4469821f018202dc02380eb01d223fc0b688ea843f36041f8889511a613dc6f1802c8437084449b83f10782024210ac7910f621b2c3e8412b82561f4206ac0d51295084e27f818f02e63eb2086c1bb018b0434084800a804f245c06a894b004e16344aa858b1282365c06a894b004e) (ReplayFast.packedGroup 6 0x37c26d411b883a14bc168811d065e08645698ac30c9240b473285af0ede13ec0fa410186ce0dc41bd813b0a362a6a06fc11f1ded036e001801311a641a40c983f110fa036c51a81c3151d036e1f8887d01973d8407f40bf9522070c51b4013802601b603680b985063d8456740999562021605f8a2a80333d8456240138006004c86d87830f922cc2009c01315fa2c940428a3503860064547408595fa107410a8ace8027004c036c1ad14563d841698ac48033166c3bd8099079e037c7a381bb07d23d3c09a80b920a6404a009c01315ee0b7455a401380da2bfc5588683083a363c580859b1562437408a8113003216ec04280f30026152c065406d80da19d40ac8683083a2aac6c78abf0b36437443e8115022600642dd80db155e0e5c2ae8ab314ea0dc4080864911ae1c5c146406d883a01b455e82c315a101b620e811b00da2aaa08dc41d0b36437408a81130032363c2dd8085058e2b4c56180cb0e72152c00940cb84e2007c00a801301f23ee413b813b070e032a06dc137050902160cb8db909b2136c251854900ba121400a80f9029d00662cd85bb0226045420e8d8f02da36246d8808509ae136c2508db30d4e146400c406d80da085457e406d85a20b1c55840538a3a2a42001cb0f04f2000c0298b2100da0c4c59190cb146618b41f183bf07f60d9c2c883dd01b62bb41568adf1e360b2c55240db9ba207dc58b909915bd01b655c806d02c228ca036d0cb0005014e00183e31d1609e2001c2790006036c5a88a3300a6058455c808316462bec57687cb0db21ce416782e1159a2a9403681e9070e0184752405394662bec0b08ab900a6046a0b0c2c50c59036e5878003164216440b090dd21b62c8c5768b2115f6072c1d882c901b62a9446a880b118e42fc80088450cea1c5c56f8e891fba08dc0b580c103462a3206dc487162e0454089818f032a036a0b0cab902c2072e20e8acc82c30b0c57d400395f609e4140869b00062d445198d89003207b40b081e102370b3c566400395f610841438acd04ea0fb4088841303960aec00186c902360552143c7b316461a6c1fa82c9154a4374576828715be0c7c127428785e60454089821f0306036c851818f162d0a1600f804885033d8455c8afb05862b3210fc10f043d09e614090cb1ec209e2140d0c7146509e657d8b1f05a22b3213bca830e862a2a11ac3831b7508ce39b8aca842f1cdc54541f18a3a2a4a0bec17d046901fe4048700807701fc01d41e3876a16ca0d6c2dd05ca288a0c5d0dd15cd05ce549814d838628e208ecaf505a22b1a08cc1e3084903fe07f8ac50486289207fc2d105a628aa071c51d155902fe7b080be818b107456540898e7a059203ec58d217d016e08981150a9a136c00f8f0b010a01f2016c20f106a042402d81ef005a0e6406e808900f2414201dc3cb01c600ec08c81ad02e603140a6405387d20f2c13a805280cb019453240d7877e01541bf818a80b30efc02a837f201901560f3877d078a3cac13b83eb05ee09e40f981f100be01e479880ff097500ee07183cb207e3c540d6820f0afe05cc01d8f2a80a7014c119869700b2015480c405384ea0fa41e58f330902035c10b83ab0576047402941e587960792120c77b0b5237841208d88829b06ec732814c84cb044c86e887d022a0e5c0aa8fe7205909467b08b2e81ef288c0e48ab080973d84025404982a6055402480f8809703dc025825103b2099405b823b058e088682c828081ef03dc0258251145e0714110426b86ce074207bc0f704d50a0e51a82c5157503de02581d901ee094405b823b058e0a0654781c5146909f61dd90d481ef03dc135c04b04a20764132cfcf1449098e6958a2084c32a040e28a2681ef012c20880f684bb2a4c0e28a388477288c0e28a7c81ef012c11d8dd12196076412d80f7157e0b1451c425b9522071451b40f781ee07141628a7c81ef28a407b8a2284a3432c02542498b5a09343cd423b8096432c05b422183b22a2210fc09702a9076e31e8fa482e33e0429541598cfe1a0c55e411f9b662062045c4e109c628d2025c08b009607240e38a2f023e2a22055c569015502562c8823a8117129404a40658116048c032403f8bbe00fa07ec3e901f9040e3bf81da81ab01d408140438086056204ac04b038e025427184dd01aa2a1c5168dd100fe436c0b68ae915b22c2c07a8b0881ab0254271804b04b605c204fc4dd15e9012e04a809f0096035207bc21f11b503566e88af715fe2c0406a8ae71066044c08a88d5031e065446380db11b62ac206acaf709c628aa025c09f012a436c02580b704922992025c5b101aa088402580f6813f2bdc6e88251012a1374271809f016e402c533804b06aa037c21f8d8c813f044c08a809f15e9096e08a8113013f10fc26b84a302aa027c023402f879200bc3364251812a2bdc2708afc84430fc408986cb08de3fe210ac2c31575084e11b8b4083af29fc5688151159d02560eb80950392047c0b841d7812a071c8058a7f022604540c7819501b606de1618a7c82f3011c0de4171816e364451240db8052054a03fc21300fe037406880c503ad01fe1098119021a011c062807e812b374406d809521b62c0208cc3c702f206b204ac0db012a163c2c58a5902da2cda04ac7990b6202543e78ae7023215742b28af5087e044c0b8810504c1)))) (q (q (ReplayFast.packedGroup 6 0x2ac05d4053833e07148058a3907c606f40c182110122410481888d71ea200c40d9802f88663e12012c025005e2b02012c053004900ee2b087370491009601780b9038e00ec0258adb15ca2a0456e802515c61b4c1618aac80b7044c8444053a1b602e2012c11321ba2b541c48487004a2ab201dc1eb150100be01781c70a3a29fa018c6c7093a040c0358031085a3d7a017c02f017100de2b08a8a805f436c1f985b10076406c01d910700a6071c025803b022a43740db85a900b6362436086c71cca0034017401182260f243bd85b10e4e03ec7dc868b0dea136c08384d9094609fc795827100223d9c01b904710e615bc1d2405380760f24037403b807601f40e381f1038e16b402983b10a3a036a03ec03b01be01e4870403b87e616c43e583d501be00ec07182130096071c5448a9115262a2c3ec85ad0592158446a88d914f6231c41d807d0b6e19d426e87030cb62a1a071c0e70d3a23dc2658fdd0e0618c48668ea081bf0f5406f804b038e14745448a91152629f40248a8a81bf06d40e381b680df169483b811300dd03762d2806f20ed036e54790d5151103461648a7a8183044c09340b9818202e2063c4eb09c62c42060c51d0e7502fe1678d908173072451340ad81ce1a740e0816e815303940a940999aa23ce42308d44808b039c350809880471a643d9812f008a008c1cb86c50f5618cc37d40a5a102021a047c3e9041e06e40478152813316943ab409586fe0bdc697865f1c4218cc0a2408f831a021a03cc113007f436401f86a880bf000c43e8113072e0332003c49d2102001a02bc10b021e002c043842f0989001e86c86a9007e112c00340478b4a1dec24e90d90d52420422580871bf602b427e8ddc8053060446740278d221a7c02f4007810e1d5a002c3eb1f26295c0ed87b08007000c0028007100202940138b11145e3d841698ac8804f2da40488027146a2c942c88163164e023454780c701721cdc861818301920f8c1dd8f61159e40c446a88d71016231c41e81a31e4a10c40b58ae10e2e3c6c173808f154e09ac57740278b2e2da4023808d004e024401482d32186060c2d78f6114fe075c11980c7118a233443b8829012a15dc29e855d0b7500a62d78f610051009e7b08026808f058c51c8f6100870b4c5694029943e09f45124027946e0b4c5684013876e0eec5404007a19600160018005000e004c400817f1602026435b8aff01221cdc57b85910b5e28ac7b08ac52062235446b880b118e3d444228ad70a3a2a1406383bb034610c471b816b0e2e19d40214013800620040038003000a2bdc0098a8501422bfc0918af9039e203c02b841d158a164c57c817f16020f741dd89330fb21cdc46a880b118e38dc79284310cea1a1433c8ad70e2e1c640238029004e3a2457382710716186c1018a9d043a0c8a02bc41d158a2bdc0bf8b0107ba2ac4024c0250fb1010e2e281f30b2e16ec0d4855d008613d42c084f90a7201ac7124047878a05ac0bb81a30182055c6c38056808714ac00785c480272bdc0788b0101422bfc4008af9083a2b141ee879715620ee43ec88d5118e004a003c0050006011c0038a2f03862a2416782db1592056c55a40078092001c0bf817300862004048404387ae16443ec88d5118e236c4229001217e1c5c33a80790152095413a8319008502a605481c314fe2a04164817d14f502a65128a27059205f4510407994fa070c5114049800e05fc024851d0b22165c7b085bb1002157404887370162289c1678ac0809328e41678f6115a5001e00380a1017d001e0038a37059e0b6c568815b1579011e002800300f2028458985971002420c5868b150f5215742cb90831002045408990dd008e060c00f80490ae2036a03cc003000a02a435b8597210603442c880da80530fa410781bf037a04240c68079005229340ab40db8f5215740d488010b2e1e5c43e811502264374197839707420f4403b8e651e3e08640b3852b0e2e400446288d101b61f645458aeb06e228f206dcb1d15e6101454940d1900210745688b1b16520f5416487370fb22aa446b87e10f5215740d488010b2e21f408a811321ba0cbc10f83970742399478f8af10432059c1b881708153000c0238115022643744008284808f167443e8115022643741cb80a903620374068815f008e40b419740cb8e722baa009c59111b61e1438d80e2800b00145888af700262bdc1728a2e80272c4420e82d115910016002801301962bf2009c0050006004c3cb8a8521b62bf4580841d158a21f408a811321ba0e8c0c18ae701e629d446a88c702a22bfc2cd8d2d0b76036c0d28db50a92152c57a84a109b6137c32486db0c623bda06dc55d15fa2c045628ae714ea235c7a880f315f209c40d9856d0866037c57a40058006004c00280cb146a070c547815b048503160e18a828087289c0e18a80800b036c0018013018a1e5c5478593164e00144008b18800b437457783710e7204540c1811307ae1e5c54783af083a2b3c29790a30fb20b2417982f511aa235c1978153154e2b8440587e1014603040f38b07034600142b180430ee1031606d8003022a044c06287c90b7e17042a682b30c7615240d4805c818b000c2cd85bb002634b443e83a1072e0e7c86e8113022a036c20e81a90202046c1688ad31586031456387390a92152c06fc4df0c92) (q (ReplayFast.packedGroup 6 0x1a747428153039a04240bc4007800a009401780332196001c011819f01ae374407a8ae68067016c012402f804a004c02940259ec2008c0e28a25033e0014009825d000e02e407a825902d1001e0118025083a001c01190cb0049001e0118025002e07140034025833e096c7b0819f20160f8c74581c5144a004c0cf825d146a1ac4017819f20160f0c009825d038a163c05b8a310076011c2d286a100220332011c033004a008c7b090cb000a004c5498a7f01ea02e40528a82804700941288033004a402c04a8b3300262cf402080231672374407a8b34808300cc01280951666004c59e85ad0b1a2cec2e38854804b3d840ec8045004a05245154025800a021401285ad0066163405b81fb012100ce01980550246010403e825b00660154020807d0b6210446b0407d80fa10646e5804b15ee048c04885ad0026162c271824107d2012446c883b017616da020c0550246010412d807d83b22bfa020c05500823d8454782d314fd01060ea80550082006202ac05500fa432c50f407d950a015602a807d015628da03ec055008a29aa02ac1d500aa28aa019c01300662a4a02cc11704f500c62cf803121b200464678011085e01f2003c00514562bfc02c8113000e2be203ec00103fd001e04f80068067004c01283e304822ca2012cb010027004c045401d81d60072009d0db004a004c8054025830a0094041801321b6402a012d0db0066163400985b1201603dc83488d3011207241bb82c3144a01f408b872d016200940c490408113004c042c08501ed00ce0098aff0392234c0898a3680273d840094025946e109c0b240138066432c0ec8013016e088404484eb004a02442d58005038a0372044c221000a004c51b80b701220efc8208089015228a485882628153361438d8228802707640098a7f038a02b2009d0cb000a032c00982c70475004e04a80130eee416455d8a8f04e606740e28a3500b62c646e88aef01523c92065d0cb04b502b68658a248157293c00b40a988fe2312052cdd10121027e2d2877b211a127406580a4811f0e641c9405b802e07ac02c809500b6432c56b405b80b202540e38a8080b3436c18190cb004614bc06840559b2e005a011c0232196005c00281110152025404f404583d6005a011d0cb0046005c0d780e50a5e05ec0ba802d03ba015408640238046016c00b40238046037c181852f002e16c43e5804501b602b402c8111011e02aa056c0e3038e2c041ee909c808b039c34e816f015a08c40ab4023802e365c011841d00b1008e00b8d97008a036c01185ab04e6038c0ce81c71602078c0c540e385862a1206fca91038e2bfa06ec1fb1521036e55881c714f9035e57c81c7151503462d890dd0f9e02ae1c3813b201e3a9200bcf61002d027e54081c715ad005e86d801680b329fc0e38ac4802f005c02c804b04c90166025811321ba0a1408a4017800a005c86582370226437408a90eb030601640e38b0101ae2b9c54e82f306d6428a02cca7f01a22a1200bc237002e432c02c81c7013e2bda02cca8909ba2a1a00bc237219601640258017038e2bd406b8bf1015616dc44488d121ba012200bc05900962a4c5458a87150a16b42af85b71112234486e801681af012c57c40d38dba03fa023c0470005032e0878d5e818f0bcc1b48146817341fc6c240898ac20db40444017838e02e400b8a928177158457c40b9838e09dc54940ab8abe2be204ac30301173d84002407d825615ca03bc0cb163901662c7858b1511015e22f8ed48093012458040478116031c51740258b1a163c548400d8b3e127402b40078ef616940238006800b0014865800c800b00145608a250a3a3f3a006c005004a2b12002c00d2196001202ad02d029d0016002802515ad004624e8f7c801b00141308025000a076456b4005801a436c00683f121da0ef40fc8011016e41a444a8f1b030601545189041144228d43258059000a28a202cc73d06e6074445f877280ab0fc478d851d0596098a002c37f00aa035c02c8005012a14640cc8301048900de1b98814802300340fc8011005f28d41638a2280231474162823a801b00940068011219614745424011801a0094008802f07c600dc1208a92806f00bc00885ad03aa287c03b804b15122a2c2c584e3206200dc12640778e46091a017c011150a28ac580802f1b9601061698afc805f16b4515804b15ee02442c584e30ac209348184011a1da07c4008806b009500461f1851d01220f742d68a1f1522085c3ec80370b1a235c46c8f51107616dc27184eb15122a3c0de81830a7e00c4017400d801a01041e490cb022604fc06e804b220e0042020c00d004a01f40204049890e2b9a020c05307ba16b4025858f0b62432c3e58aff15ee2be4089804907761f6439b85611562235446c88c710760cbc0a987870b6e21f486e8115205a034c33a84a7073e0e8413880771cca059c1278ec900823c0a03ec00d004a014c1ee85ad0b1e432c57f821b07761abc3d088d5118e1e1c33a90e100422ac40968afc80a7432c58040218062086a006c58f033e014c02581c5201628c451c8a2f0b56003451b90412062236441d85b7209a022a006c19f20160f8c0de83dd038a28c42d583bb21aa28d4024823b200a3c6c00681f70041014e0cf8053038a402c51a83e31e360b34131406f85ce04e2035ce670002) (ReplayFast.packedGroup 6 0x284002408596620012041c15d000901fe51d800480fb17240024073a1060012038ca79000901a60d4800480cf165c00240618f72001202fc7c50009016e3de800480b316ec00240538b720012026c59d0009012e2cc800480773a1c0024035800a0004743823d1eee00cc0a58f2321b100ce00285991eea052c3544031804a000411e402f89f622b2012c7a90009008601280211aaa02fc6ae40218042030477b40259d8a350c0498eb8803f02dc05d8d54802715b40024009808e1972003c07321f500160548025006209c4003801f000a00242b780bd1e0500260098009010600ca004c01f00763d8400482c900f90026012838b011600240258013006600bc0298f6100be016c01a800500fe016201acf61110e234c5228205009a052c01a8d6b0342374a02dc025002600cc7b0805f01160e2c18e90db00b3001473940318026029200fc01f002700b403080850026000c34e80308053011c0c34025804a00a2016c0a9002100a60308029006602540014029a19600b401440259ba2004200ec0471031002600480030b4e00740ec80ef03d606c442580c301b202cc520401d8006371c00e839700063e540128f7680730e3401c40258a160092004c00902660024736800280130764004803280ab166410540478006182c303906e8073011c01c80c1017e34e2023ce911a6e008474e40399a6a024c74a4029a1ba2d4200fd0cb0065005e1f88003093e005c00a9059045a1b2c030807d04360b3c01940178dba005c009802f0065005e00186dd07e21df42cc88ad21b61ea444a81a903be00dc08181290496089c53b802a8023005c02c801100061c8c023905900aa07646e18031009601f433a8124802f000c51d87c50023430c00a8011005e004400a8039006500460678003093a166400883e30271004600183df14762da42cc85bb154603240c68f6100d222b411e80371eee03b40388010802b000c0298015008608e400a8043002e2a3c7e490db1469005e00180ef00da005402181fd000500560148a35000600547e48a8f01de01b200ac00300a63a1c029801515de37440d4800100a62da45928b19011a2a3c0018599093a3d8401e8acf00b60f7484e8ae0802b014c0018141066a014c0468a8f00522da4592859507760f8c44a90c3019228d40018b19002a007c0cd80170136059c38b81a90002207425b8a528053432c029800314761e643e4877b1ec2044c04440278f6a166476380270052019a028c0d3146a090c57e4043813e000c02a804301c22a4a021c043160201440a6409f83520152044c49d115a00fc7438503205d01467b08ad300862c0404f82c3157d010e064812100aa000c0c88b272196010c51c400981aa048c7b080891482014400480dc81ab015c1c5813d0292036c6b780d501ad037654e82cb1589036e0a181491a6d035e0988dae8133350c04c8d4c81473ae476880a31aa90346388874e819b22b400140cb9ab63bd405c8ee080ef403c03b40bd817a0162056c0ad200d00862388020818f13a401040c188d6008205fc469004102f62b180208177119401040b988be008205bc45d0041028e22c80208133114c010409388ee0082037c64d0041018e3248020804b05ec01240058f9e00143e5400b813a025c00540579c9e0dec1b98ae6808b125c02b8020805712540158020800b1e0c00240398dba004a01bc50304bd008601b802115e900de02290cb01522da404883e300722a1c0018b0903223a1c583855d00c622e44628f25086238dc56c87170cea024c78d82e7153e2ba411c8099006d018e054809111a22cc43de8f61161640c4563405b87c61444037403983b2008402d80e10005008601083f30072028c010c0030042018a051c003145a03bc16d8ab28127166404985170991026639b873d17c100160028099008d021616d80848133000c39180610246025616d80950109001600280468107028c1974079817a00f202bc0790106015c04c8d468163000445640ad8bae139a055ca77149900160028032815301ac00140a5a1b600ca017c09f21963d84017409f8182000a04cc08308ba3562041c07900ae11cc22d8d4880af11dc23a805680f3026479c847908c63b32031c063160d00ae03c823f034e00aa03cc23f00f211ac2298d4880f3350422f8eaa80830adc0d9402f805e01041688082805f0b1c16e802e80c7011486d86dd0006107403c81a91d0e12747cb8f5f0002018a008c59703523e1402e80110ba60c3a04ac0ef16a101ce30586110e05017e017820100e50016002805e80070014001408b800a0dba044c00516ad02160028ab8810700145cb407d800a2b32039c00517ad01860028afa80b700145f54059800a2c5a02ac0051645014e0028b1e809700145464047800a2c82022c005160901060028ba4807700145524033800a28ca017c005178100960df8de30135006e3bf87810035008e03d844e802f40f43c24013800a431a003cbe3000b001c0e38025000a004c545841d14fe025400b83f30586036c1688023151d009602280048027016c002c00703920fcc80580050122012c0098a2500c20164424822a8027001c0028091016e02fa002cf61000e0fcc00280f7000e07241618a24800b001c1f9900b079600140e4801314723b747f381e500e6031c5144007800e1074012402381ce))) (q (ReplayFast.packedGroup 5 0xac0624007809a01cc0548077000d00c6005802b1452026c021800b01320234515800b1ba202441f481bd03060094034855d001e00be02088b0805701f4015800300e2010c39c80a9000f002c0018071008600ec2ae80690122001c45885af11ae3d4429c84f5016100ae00583350136000c021806900761ce4000855d0152024400380490b5e235c7a8853909ea22b200dc00b0035007e31f80d0803702ac053400d87be023c1fd400b80d2026400d8001001a002c27d80cc801b006c0428001004a014c006810b0946028c26c401b801a055404081570002000c025809f010d0036006801b014a02d200dc01f0031003600f80190132194c023801b0056055400680028057021437c801f020a052c2658002803f00c400140198056000c00c8033005500667e0803914ed003e0018007801e001c21986a900ea2074027802e801f10cc007801d0005003e21980450056140c00780550199003e21980450056140c00f8433008a00ac28180bb181a0064456800e80330114015851500ae0044137801904d1007e67380cc80331d6c00f8d5706a201841384007865e009400880ad0a06001c02386531dfa006c4564007804a02b40898007003201ec0a94019804a004404b86fd0c7a0282003c025015a145c28a8011013a10cc35484d704ae003c00384a304ce017c0a980b300320e1a056c4330066000a04dc06101090266008802480b30894025801100b1024e03f8f850e1e22b203dc013035501be009803a80cf004c02c40578196015c05d80b71aa5015e6a580931d9d007603f801d1f09015602a80b90126336202acc11016e302a011c023006a0832017c033005d00e603a86a8806b01ec01a802f94ee3f02002c0fd0446001200cc3e9013606f2008c0bd002600bc05780190056004c0ef801080330044009806700e6198a008c0a9002202a40178091017e015405e8013015e157401c801906ce046402b82f707d206f427980bd002600bc05780a9005602b404c40398c8e01bc54e81c30072147453d4019808616bc3b988b911a222bc8188018817f015401780a900261574518801100862884515837b116201bc862407d80ce01f202ac02f0152015404840bd8006140c00980b0805f000c05e86a90006004c000800d805e003205ec013022605540a9807b21e902ce28e85c501f1028e03d82531e4500d603d8034803f007c6a680931da102660518099018202e475640098c6a0022052c631001102863fb81be8073046401c409f89f6437a04dc3e9031a081a03ccd8100f207ba02ac7370085001602a8004804f009c0024095845e0012046c2350009022e0e980048113) (q (ReplayFast.packedGroup 4 0x14005800f001a2124350801b1aa1001e001801d000e0022008c0070029002e005800700a1003e005800700d900060638000801b050c0004005800e1f22000c0030076127402580010efa00148299068800b00041f8877d093a012c008801902710006009800b000e00141f98001011622b411e80371f8200fc0ff80ed00c90016037803b000e002c007800d003e01fc3e48a6d00d628c439b877b000a0c6a00fc00f003e1d34041800f003e3fec3be804b04a600ea00fc03b001e007c00cc00707d6004c014849d004e1df401e823d0a2228fc7af8019116a008c134826d07020c5a00fc00b001e003402c8a46801b009401d80130016010c0358a310e6e00441c18001000a007c00680010125007e1ef88b506b6007c1b04005800e001401580350012017431f80208057007400c4005885e140c1c78004804b016c03f400f801e430c1f1804b093a00ec0128069000100968298138801f002c515400780fa000c003800f004a00ac5738069000200c2007c00b000600ac0038ae70636060c012855d0152026c0448091013201a457f8a851602003c0d98879118e3c942188e3715ae1c5c33a838106660012003c0a90016000c01d855d00d2001c04a80430122003c017403187d2225418d81bf031a03a403c402f841200ba003c0070062) (ReplayFast.packedGroup 0 0x1804b00ce005c01680070022018c00080031df2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37410 : (runProg 6 (evenMask 217) (s37410,get4 s37410 0) p37410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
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
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h24 h60 h64 h76 h79 h80 h88 h103 h104 h106 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s37410 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3413,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z941,Z4551,Z941,Z941⟩,⟨(R (R Z1656 u80 80) u88 88),Z5968,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),Z7495,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z127 65),Z3733,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,(R (R Z4908 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1848,Z6368,Z1848,Z1848⟩,⟨Z2749,Z7612,Z2749,Z2749⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z4016,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1304,(R (R Z5011 u12 12) u76 76),Z1304,Z1304⟩,⟨(R u109 Z2128 109),Z6660,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7825,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z506 u76 76),Z4270,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1441,Z5381,Z1441,Z1441⟩,⟨(R u109 Z2322 109),(R (R Z7015 u64 64) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,(R (R Z4735 u12 12) u76 76),Z986,Z986⟩,⟨(R Z1737 u42 42),Z6048,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2578 49),Z7522,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z183,Z3800,Z183,Z183⟩,⟨(R u24 Z1149 24),(R (R Z4943 u12 12) u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6436,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2780,(R Z7710 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R Z4062 u12 12) u76 76),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1348,(R (R Z5049 u12 12) u76 76),Z1348,Z1348⟩,⟨(R u106 Z2182 106),Z6766,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u106 Z2982 106)⟩,⟨⟨(R u16 Z682 16),Z4330,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1490 93),Z5444,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z7090,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3581,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1003,Z4784,Z1003,Z1003⟩,⟨(R u103 Z1797 103),Z6132,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2616 113),(R Z7539 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨(R u24 Z1202 24),(R (R Z4966 u12 12) u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1970,(R Z6540 u104 104),Z1970,Z1970⟩,⟨(R u103 Z2816 103),Z7750,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4087 u12 12) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1382,Z5163,Z1382,Z1382⟩,⟨Z2215,Z6842,Z2215,Z2215⟩,Z3015⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4388,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u93 Z1529 93),Z5537,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u111 111),Z7154,(R (R (R Z2486 u80 80) u104 104) u111 111),(R (R (R Z2486 u80 80) u104 104) u111 111)⟩,Z3305⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1031,Z4815,Z1031,Z1031⟩,⟨Z1826,Z6216,Z1826,Z1826⟩,⟨(R Z2678 u124 124),Z7555,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z286,(R (R Z3976 u12 12) u76 76),Z286,Z286⟩,⟨(R u24 Z1218 24),(R (R Z4987 u12 12) u76 76),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2044,Z6596,Z2044,Z2044⟩,⟨Z2843,Z7784,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z440 65),Z4130,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,Z5346,Z1410,Z1410⟩,⟨(R u60 Z2248 60),(R Z6893 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u60 Z3060 60)⟩,⟨⟨Z905,Z4476,Z905,Z905⟩,⟨(R u93 Z1581 93),Z5671,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),Z7309,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3427,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z959,Z4566,Z959,Z959⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5992,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),Z7499,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z141,Z3758,Z141,Z141⟩,⟨Z1128,(R (R Z4912 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1858,Z6384,Z1858,Z1858⟩,⟨Z2757,Z7621,Z2757,Z2757⟩⟩,⟨⟨(R u79 Z328 79),Z4034,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1323,(R (R Z5019 u12 12) u76 76),Z1323,Z1323⟩,⟨(R u106 Z2170 106),Z6676,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2921 113),(R Z7841 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4280,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5389,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2329,Z7029,Z2329,Z2329⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z991,(R (R Z4739 u12 12) u76 76),Z991,Z991⟩,⟨(R u106 Z1753 106),Z6068,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2588 49),Z7526,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z190,Z3818,Z190,Z190⟩,⟨(R u24 Z1157 24),(R (R Z4950 u12 12) u76 76),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1937,Z6496,Z1937,Z1937⟩,⟨Z2784,Z7734,Z2784,Z2784⟩⟩,⟨⟨Z357,(R (R Z4067 u12 12) u76 76),Z357,Z357⟩,⟨Z1354,(R (R Z5056 u12 12) u76 76),Z1354,Z1354⟩,⟨(R u106 Z2186 106),Z6803,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u106 Z2992 106)⟩,⟨⟨Z716,Z4354,Z716,Z716⟩,⟨(R u93 Z1497 93),Z5464,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2365 109),(R Z7094 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1007 24),Z4789,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u103 Z1808 103),Z6148,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u60 Z2645 60),(R Z7543 u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z263,Z3875,Z263,Z263⟩,⟨(R u24 Z1206 24),(R (R Z4970 u12 12) u76 76),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1975,Z6552,Z1975,Z1975⟩,⟨Z2820,(R Z7768 u64 64),Z2820,Z2820⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),(R (R Z4102 u12 12) u76 76),(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1388,Z5317,Z1388,Z1388⟩,⟨Z2224,Z6850,Z2224,Z2224⟩,Z3042⟩,⟨⟨(R u16 Z797 16),Z4418,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1533 93),Z5555,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2494 49),Z7165,(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3675,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1038 u88 88),Z4855,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1830,(R Z6232 u64 64),Z1830,Z1830⟩,⟨(R u49 Z2682 49),(R Z7565 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z290,Z3990,Z290,Z290⟩,⟨(R u24 Z1223 24),(R (R Z4992 u12 12) u76 76),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2049,(R Z6612 u104 104),Z2049,Z2049⟩,⟨(R u24 Z2850 24),(R Z7797 u104 104),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z455 u77 77),Z4136,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1414,Z5353,Z1414,Z1414⟩,⟨(R u106 Z2270 106),Z6956,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u60 Z3067 60)⟩,⟨⟨Z921,Z4515,Z921,Z921⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5701,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2517 113),Z7314,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3472,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z969,Z4588,Z969,Z969⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6008,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7514 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3763,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1140,(R (R Z4919 u12 12) u76 76),Z1140,Z1140⟩,⟨(R Z1865 u104 104),(R Z6400 u64 64),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2768,(R Z7689 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z334 79),Z4046,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1335,(R (R Z5025 u12 12) u76 76),Z1335,Z1335⟩,⟨(R u106 Z2174 106),(R Z6688 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u113 Z2934 113)⟩,⟨⟨Z554,Z4306,Z554,Z554⟩,⟨(R u29 Z1475 29),Z5417,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2337 45),Z7054,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3547,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z995 24),(R (R Z4745 u12 12) u76 76),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1761,Z6084,Z1761,Z1761⟩,⟨(R u113 Z2602 113),(R Z7530 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z194,Z3824,Z194,Z194⟩,⟨Z1186,(R (R Z4955 u12 12) u76 76),Z1186,Z1186⟩,⟨Z1948,Z6512,Z1948,Z1948⟩,⟨Z2796,(R Z7741 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(R (R Z4075 u12 12) u76 76),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨Z1358,Z5114,Z1358,Z1358⟩,⟨Z2197,Z6812,Z2197,Z2197⟩,(R u60 Z3002 60)⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4368,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u29 Z1504 29),Z5477,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2435,Z7121,Z2435,Z2435⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1017,Z4795,Z1017,Z1017⟩,⟨Z1818,(R Z6168 u64 64),Z1818,Z1818⟩,⟨Z2660,Z7547,Z2660,Z2660⟩⟩,⟨⟨Z275,Z3880,Z275,Z275⟩,⟨(R u24 Z1210 24),(R (R Z4977 u12 12) u76 76),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u103 Z2019 103),(R Z6568 u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2827 103),(R Z7774 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4107 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1395,Z5329,Z1395,Z1395⟩,⟨Z2235,(R Z6857 u104 104),Z2235,Z2235⟩,(R Z3047 u124 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4426,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,Z5598,Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z7209,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3691,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1042,Z4864,Z1042,Z1042⟩,⟨Z1834,(R Z6264 u104 104),Z1834,Z1834⟩,⟨(R u113 Z2720 113),Z7586,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z294,Z4002,Z294,Z294⟩,⟨(R u24 Z1227 24),(R (R Z5000 u12 12) u76 76),(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R Z2055 u39 39),(R (R Z6628 u64 64) u104 104),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u24 Z2859 24),(R Z7801 u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4156,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u60 Z1420 60),Z5364,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2297 45),Z6987,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z926,Z4534,Z926,Z926⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5742,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨Z2522,(R Z7319 u64 64),Z2522,Z2522⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3493,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,Z4702,Z980,Z980⟩,⟨(R Z1733 u42 42),Z6024,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2558 113),Z7518,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z174,Z3793,Z174,Z174⟩,⟨(R Z1144 u88 88),(R (R Z4939 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1870 u104 104),(R Z6420 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2774,Z7698,Z2774,Z2774⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R (R Z4052 u12 12) u76 76),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1344,(R (R Z5043 u12 12) u76 76),Z1344,Z1344⟩,⟨(R u106 Z2178 106),Z6704,(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u60 Z2947 60)⟩,⟨⟨Z558,Z4318,Z558,Z558⟩,⟨(R u93 Z1485 93),Z5427,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),Z7086,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3568,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,(R (R Z4750 u12 12) u76 76),Z999,Z999⟩,⟨(R Z1788 u39 39),(R Z6100 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2612 113),Z7535,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3858,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1193,(R (R Z4961 u12 12) u76 76),Z1193,Z1193⟩,⟨Z1960,Z6528,Z1960,Z1960⟩,⟨(R Z2811 u39 39),(R Z7746 u104 104),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4080 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1369,Z5142,Z1369,Z1369⟩,⟨Z2210,Z6833,Z2210,Z2210⟩,(R u60 Z3006 60)⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4378,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1509 29),Z5522,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2473,(R Z7145 u104 104),Z2473,Z2473⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1024,Z4802,Z1024,Z1024⟩,⟨Z1822,Z6196,Z1822,Z1822⟩,⟨Z2667,(R Z7551 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z282,Z3885,Z282,Z282⟩,⟨(R u24 Z1214 24),(R (R Z4981 u12 12) u76 76),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z6580,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R u103 Z2833 103),Z7778,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z406,(R (R Z4118 u12 12) u76 76),Z406,Z406⟩,⟨Z1406,Z5336,Z1406,Z1406⟩,⟨(R Z2240 u111 111),Z6863,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3051⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4450,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),Z5661,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2509 113),Z7285,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),Z4890,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,(R Z6292 u64 64),Z1838,Z1838⟩,⟨Z2742,Z7598,Z2742,Z2742⟩⟩,⟨⟨Z298,Z4011,Z298,Z298⟩,⟨(R u93 Z1286 93),(R (R Z5006 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6644,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2877,(R (R Z7807 u64 64) u104 104),Z2877,Z2877⟩⟩,⟨⟨Z502,Z4184,Z502,Z502⟩,⟨(R u60 Z1428 60),Z5376,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2312 45),(R Z7011 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z932,Z4546,Z932,Z932⟩,⟨Z1645,Z5856,Z1645,Z1645⟩,⟨(R u49 Z2526 49),Z7491,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z954,Z4552,Z954,Z954⟩,⟨(R (R Z1657 u80 80) u88 88),Z5976,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z7496,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z128 65),Z3735,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1107 24),(R (R Z4909 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1852,(R Z6372 u104 104),Z1852,Z1852⟩,⟨Z2750,Z7614,Z2750,Z2750⟩⟩,⟨⟨(R Z323 u39 39),Z4026,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1307,(R (R Z5015 u12 12) u76 76),Z1307,Z1307⟩,⟨(R u106 Z2164 106),Z6664,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7832 u64 64),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z512,Z4274,Z512,Z512⟩,⟨Z1444,Z5384,Z1444,Z1444⟩,⟨(R u109 Z2323 109),Z7019,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3501,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,(R (R Z4736 u12 12) u76 76),Z988,Z988⟩,⟨(R u106 Z1749 106),Z6052,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2579 49),(R Z7523 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z186,Z3811,Z186,Z186⟩,⟨(R u24 Z1152 24),(R (R Z4946 u12 12) u76 76),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6440,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2781,Z7725,Z2781,Z2781⟩⟩,⟨⟨Z353,(R (R Z4063 u12 12) u76 76),Z353,Z353⟩,⟨Z1349,(R (R Z5050 u12 12) u76 76),Z1349,Z1349⟩,⟨(R u106 Z2183 106),Z6770,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u106 Z2989 106)⟩,⟨⟨Z696,Z4331,Z696,Z696⟩,⟨(R u93 Z1492 93),Z5455,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7091,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3585,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1004,Z4785,Z1004,Z1004⟩,⟨(R u103 Z1798 103),Z6136,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2617 113),(R Z7540 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z256,Z3868,Z256,Z256⟩,⟨(R u24 Z1203 24),(R (R Z4967 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z1971 u104 104),Z6541,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2817,(R Z7753 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R (R Z4088 u12 12) u76 76),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨Z1383,Z5313,Z1383,Z1383⟩,⟨Z2217,Z6846,Z2217,Z2217⟩,Z3018⟩,⟨⟨(R u16 Z791 16),Z4402,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1530 93),Z5538,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2490 49),Z7155,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1035,Z4816,Z1035,Z1035⟩,⟨Z1827,Z6220,Z1827,Z1827⟩,⟨(R Z2679 u124 124),(R Z7556 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z287,Z3978,Z287,Z287⟩,⟨(R u24 Z1219 24),(R (R Z4989 u12 12) u76 76),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2045,(R Z6600 u64 64),Z2045,Z2045⟩,⟨(R u24 Z2844 24),Z7785,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u65 Z441 65),Z4132,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,Z5347,Z1411,Z1411⟩,⟨(R u60 Z2250 60),Z6911,(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u60 Z3061 60)⟩,⟨⟨Z906,Z4492,Z906,Z906⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5693,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2514 113),Z7310,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3452,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z960,Z4568,Z960,Z960⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5996,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),(R Z7500 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3759,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1131,(R (R Z4915 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1859,Z6388,Z1859,Z1859⟩,⟨Z2762,Z7625,Z2762,Z2762⟩⟩,⟨⟨(R u103 Z330 103),Z4042,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1327,(R (R Z5020 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u106 Z2171 106),Z6680,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2927 113),Z7844,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4292,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5404,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2331 45),(R Z7030 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3198⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3512,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z992,(R (R Z4740 u12 12) u76 76),Z992,Z992⟩,⟨Z1754,(R Z6072 u104 104),Z1754,Z1754⟩,⟨(R u49 Z2589 49),Z7527,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3820,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1158 24),(R (R Z4952 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1940,Z6500,Z1940,Z1940⟩,⟨Z2785,Z7735,Z2785,Z2785⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4070 u12 12) u76 76),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1355,Z5077,Z1355,Z1355⟩,⟨(R u106 Z2187 106),Z6807,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R Z2994 u124 124)⟩,⟨⟨Z717,Z4362,Z717,Z717⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5469,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2383 45),Z7100,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1008 24),Z4790,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 Z1809 103),Z6152,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u60 Z2646 60),(R Z7544 u104 104),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z267,Z3876,Z267,Z267⟩,⟨(R u24 Z1207 24),(R (R Z4973 u12 12) u76 76),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R Z1976 u104 104),Z6556,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2821 103),(R Z7769 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z380,(R (R Z4103 u12 12) u76 76),Z380,Z380⟩,⟨Z1389,Z5318,Z1389,Z1389⟩,⟨Z2225,Z6853,Z2225,Z2225⟩,Z3043⟩,⟨⟨(R u16 (R (R Z798 u12 12) u15 15) 16),Z4419,(R u16 (R (R Z798 u12 12) u15 15) 16),(R u16 (R (R Z798 u12 12) u15 15) 16)⟩,⟨(R u93 Z1534 93),Z5557,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2495 49),Z7204,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3677,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1039,Z4857,Z1039,Z1039⟩,⟨Z1831,Z6244,Z1831,Z1831⟩,⟨(R u113 Z2708 113),(R Z7566 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z291,Z3991,Z291,Z291⟩,⟨(R u24 Z1224 24),(R (R Z4996 u12 12) u76 76),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2050,(R Z6616 u104 104),Z2050,Z2050⟩,⟨Z2852,(R Z7798 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z459,Z4146,Z459,Z459⟩,⟨Z1415,Z5357,Z1415,Z1415⟩,⟨Z2273,Z6960,Z2273,Z2273⟩,(R u60 Z3068 60)⟩,⟨⟨Z922,Z4519,Z922,Z922⟩,⟨(R u93 Z1592 93),Z5712,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2518 113),Z7316,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,Z4608,Z970,Z970⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6012,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z7515,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3765,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1141,(R (R Z4920 u12 12) u76 76),Z1141,Z1141⟩,⟨(R Z1866 u104 104),Z6408,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2771,Z7690,Z2771,Z2771⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z4047,(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1336,(R (R Z5027 u12 12) u76 76),Z1336,Z1336⟩,⟨(R u106 Z2175 106),Z6692,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u79 Z555 79),Z4308,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1477 29),Z5420,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2338 45),Z7082,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3207⟩⟩,⟨⟨⟨Z35,Z3550,Z35,Z35⟩,⟨(R u24 Z996 24),(R (R Z4746 u12 12) u76 76),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1765,Z6088,Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R Z7531 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3825,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1187,(R (R Z4956 u12 12) u76 76),Z1187,Z1187⟩,⟨Z1949,Z6516,Z1949,Z1949⟩,⟨(R Z2808 u39 39),(R Z7742 u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u16 Z362 16),(R (R Z4077 u12 12) u76 76),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1359,Z5116,Z1359,Z1359⟩,⟨Z2198,Z6815,Z2198,Z2198⟩,(R u60 Z3003 60)⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4370,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u29 Z1505 29),Z5480,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u16 Z2444 16),Z7122,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1018,Z4798,Z1018,Z1018⟩,⟨Z1819,Z6180,Z1819,Z1819⟩,⟨Z2661,Z7548,Z2661,Z2661⟩⟩,⟨⟨Z276,Z3881,Z276,Z276⟩,⟨(R u24 Z1211 24),(R (R Z4978 u12 12) u76 76),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u103 Z2022 103),(R Z6572 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2828,(R (R Z7775 u64 64) u104 104),Z2828,Z2828⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4114 u12 12) u76 76),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1396,Z5330,Z1396,Z1396⟩,⟨(R Z2236 u111 111),(R Z6860 u104 104),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4434,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),Z5653,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),Z7216,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3694,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),Z4867,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1835,Z6272,Z1835,Z1835⟩,⟨Z2731,(R Z7587 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z295,Z4006,Z295,Z295⟩,⟨(R u29 Z1255 29),(R (R Z5001 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2056,Z6632,Z2056,Z2056⟩,⟨Z2867,(R (R Z7802 u64 64) u104 104),Z2867,Z2867⟩⟩,⟨⟨Z491,Z4167,Z491,Z491⟩,⟨(R u60 Z1422 60),Z5368,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u45 Z2298 45),(R Z6993 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z927,Z4536,Z927,Z927⟩,⟨Z1606,Z5757,Z1606,Z1606⟩,⟨(R u49 Z2523 49),Z7323,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,Z4706,Z983,Z983⟩,⟨(R Z1734 u42 42),(R Z6028 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2575,Z7519,Z2575,Z2575⟩⟩,⟨⟨Z177,Z3794,Z177,Z177⟩,⟨(R Z1145 u88 88),(R (R Z4940 u12 12) u76 76),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1880 45),Z6424,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2775,(R Z7705 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4058 u12 12) u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1345,(R (R Z5045 u12 12) u76 76),Z1345,Z1345⟩,⟨(R u106 Z2179 106),(R Z6708 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z562 u76 76),Z4322,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1486 93),Z5432,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),(R Z7087 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1000 24),Z4752,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1789,Z6116,Z1789,Z1789⟩,⟨(R u113 Z2613 113),Z7536,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1195 u88 88),(R (R Z4962 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1967,(R Z6532 u64 64),Z1967,Z1967⟩,⟨(R Z2812 u39 39),(R (R Z7747 u64 64) u104 104),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z366,(R (R Z4082 u12 12) u76 76),Z366,Z366⟩,⟨Z1370,Z5144,Z1370,Z1370⟩,⟨Z2211,Z6839,Z2211,Z2211⟩,(R u60 Z3007 60)⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4379,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u29 Z1510 29),Z5526,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),(R Z7146 u104 104),(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1025,Z4803,Z1025,Z1025⟩,⟨Z1823,Z6200,Z1823,Z1823⟩,⟨Z2673,Z7552,Z2673,Z2673⟩⟩,⟨⟨Z283,Z3886,Z283,Z283⟩,⟨(R u24 Z1215 24),(R (R Z4982 u12 12) u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z6584,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨Z2835,Z7779,Z2835,Z2835⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4119 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1407,Z5340,Z1407,Z1407⟩,⟨(R Z2241 u111 111),Z6871,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4454,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),Z5662,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2510 113),(R Z7286 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),(R (R Z4905 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1839,Z6352,Z1839,Z1839⟩,⟨Z2743,Z7599,Z2743,Z2743⟩⟩,⟨⟨Z299,Z4012,Z299,Z299⟩,⟨(R u93 Z1287 93),(R (R Z5007 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6648,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z2887 u104 104),(R Z7810 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u106 Z503 106),Z4188,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u60 Z1431 60),Z5377,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2314 109),(R Z7012 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z933,Z4547,Z933,Z933⟩,⟨(R (R Z1653 u80 80) u88 88),Z5956,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2527 49),Z7492,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3422,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z957,Z4553,Z957,Z957⟩,⟨(R (R Z1658 u80 80) u88 88),Z5980,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),Z7497,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z129 65),Z3737,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1108 24),(R (R Z4910 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1853,Z6376,Z1853,Z1853⟩,⟨Z2751,Z7616,Z2751,Z2751⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z4027,(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1321,(R (R Z5016 u12 12) u76 76),Z1321,Z1321⟩,⟨(R u106 Z2165 106),Z6668,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2893,Z7835,Z2893,Z2893⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4276,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨Z1450,Z5386,Z1450,Z1450⟩,⟨(R u109 Z2325 109),Z7020,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3503,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,(R (R Z4737 u12 12) u76 76),Z989,Z989⟩,⟨Z1750,Z6060,Z1750,Z1750⟩,⟨(R u49 Z2586 49),Z7524,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3813,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1154 24),(R (R Z4947 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1924,Z6444,Z1924,Z1924⟩,⟨Z2782,(R Z7732 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z354,(R (R Z4064 u12 12) u76 76),Z354,Z354⟩,⟨Z1352,(R (R Z5052 u12 12) u76 76),Z1352,Z1352⟩,⟨(R u106 Z2184 106),(R Z6798 u104 104),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z2990⟩,⟨⟨Z714,Z4334,Z714,Z714⟩,⟨(R u93 Z1493 93),Z5459,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),Z7092,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3244⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1005,Z4787,Z1005,Z1005⟩,⟨Z1799,(R Z6140 u104 104),Z1799,Z1799⟩,⟨Z2626,(R Z7541 u104 104),Z2626,Z2626⟩⟩,⟨⟨Z261,Z3873,Z261,Z261⟩,⟨(R u24 Z1204 24),(R (R Z4968 u12 12) u76 76),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z1972 u104 104),Z6544,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2818,Z7757,Z2818,Z2818⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4098 u12 12) u76 76),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1384,Z5314,Z1384,Z1384⟩,⟨Z2219,(R Z6848 u104 104),Z2219,Z2219⟩,Z3037⟩,⟨⟨(R u16 Z792 16),Z4406,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1531 93),Z5542,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2491 49),Z7156,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3652,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1036 u88 88),Z4822,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1828,Z6224,Z1828,Z1828⟩,⟨(R Z2680 u124 124),Z7559,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z288,Z3979,Z288,Z288⟩,⟨(R u24 Z1221 24),(R (R Z4990 u12 12) u76 76),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2046,(R Z6604 u104 104),Z2046,Z2046⟩,⟨Z2846,Z7789,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z446 65),Z4134,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,Z5351,Z1412,Z1412⟩,⟨(R u60 Z2259 60),(R Z6916 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u60 Z3062 60)⟩,⟨⟨Z907,Z4494,Z907,Z907⟩,⟨(R u93 Z1583 93),Z5694,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),(R Z7312 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3469,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z962,Z4576,Z962,Z962⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6000 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z7512,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3760,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1138,(R (R Z4916 u12 12) u76 76),Z1138,Z1138⟩,⟨Z1860,Z6392,Z1860,Z1860⟩,⟨Z2763,(R Z7631 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u79 Z331 79),Z4043,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1330,(R (R Z5023 u12 12) u76 76),Z1330,Z1330⟩,⟨(R u106 Z2172 106),Z6681,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2928 113),Z7846,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4294,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5407,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2332 45),Z7034,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3199⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3545,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z993,(R (R Z4741 u12 12) u76 76),Z993,Z993⟩,⟨(R u106 Z1755 106),Z6076,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2590 49),Z7528,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3821,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1161,(R (R Z4953 u12 12) u76 76),Z1161,Z1161⟩,⟨Z1943,(R Z6504 u104 104),Z1943,Z1943⟩,⟨Z2786,Z7739,Z2786,Z2786⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4071 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1356,Z5078,Z1356,Z1356⟩,⟨(R u106 Z2188 106),Z6809,(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z2999⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4366,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨Z1500,Z5471,Z1500,Z1500⟩,⟨(R u45 Z2385 45),Z7105,(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3260 u111 111)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1009,Z4793,Z1009,Z1009⟩,⟨Z1811,Z6160,Z1811,Z1811⟩,⟨(R u60 Z2648 60),(R (R Z7545 u64 64) u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z270,Z3877,Z270,Z270⟩,⟨(R u24 Z1208 24),(R (R Z4974 u12 12) u76 76),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u103 Z2015 103),Z6560,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2822,(R Z7770 u104 104),Z2822,Z2822⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4104 u12 12) u76 76),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1391,Z5323,Z1391,Z1391⟩,⟨Z2229,Z6854,Z2229,Z2229⟩,Z3044⟩,⟨⟨(R u16 (R (R Z800 u12 12) u15 15) 16),Z4420,(R u16 (R (R Z800 u12 12) u15 15) 16),(R u16 (R (R Z800 u12 12) u15 15) 16)⟩,⟨(R u93 Z1535 93),Z5588,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2497 49),Z7206,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3314⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3689,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1040 u88 88),Z4858,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1832,Z6252,Z1832,Z1832⟩,⟨(R u113 Z2713 113),Z7581,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,Z3994,Z292,Z292⟩,⟨(R u24 Z1225 24),(R (R Z4997 u12 12) u76 76),(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨(R Z2053 u39 39),(R Z6620 u104 104),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u24 Z2853 24),(R Z7799 u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z480 u12 12),Z4151,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u60 Z1417 60),Z5362,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u106 Z2279 106),(R Z6963 u104 104),(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R u60 Z3072 60)⟩,⟨⟨Z923,Z4520,Z923,Z923⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5721,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2519 113),Z7317,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z972,Z4616,Z972,Z972⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6016,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),Z7516,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3767,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1142 u88 88),(R (R Z4937 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1867 u104 104),Z6412,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2772,Z7691,Z2772,Z2772⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4050 u12 12) u76 76),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1337,(R (R Z5028 u12 12) u76 76),Z1337,Z1337⟩,⟨(R u106 Z2176 106),Z6696,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z2942⟩,⟨⟨(R u79 Z556 79),Z4312,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1483 29),Z5421,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2339 45),Z7084,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3551,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z997,(R (R Z4747 u12 12) u76 76),Z997,Z997⟩,⟨(R Z1786 u39 39),Z6092,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2604 113),Z7532,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z218,Z3830,Z218,Z218⟩,⟨Z1191,(R (R Z4957 u12 12) u76 76),Z1191,Z1191⟩,⟨Z1956,Z6520,Z1956,Z1956⟩,⟨Z2809,(R Z7743 u104 104),Z2809,Z2809⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4078 u12 12) u76 76),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1360,Z5127,Z1360,Z1360⟩,⟨Z2199,Z6829,Z2199,Z2199⟩,(R u60 Z3004 60)⟩,⟨⟨(R Z722 u77 77),Z4374,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u29 Z1506 29),Z5512,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u16 Z2453 16),Z7125,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1019,Z4799,Z1019,Z1019⟩,⟨Z1820,Z6184,Z1820,Z1820⟩,⟨Z2664,Z7549,Z2664,Z2664⟩⟩,⟨⟨Z277,Z3882,Z277,Z277⟩,⟨(R u24 Z1212 24),(R (R Z4979 u12 12) u76 76),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),Z6573,(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R u103 Z2830 103),Z7776,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4115 u12 12) u76 76),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1401,Z5331,Z1401,Z1401⟩,⟨(R Z2237 u111 111),(R Z6861 u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4436,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),Z5657,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),Z7275,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3696,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),Z4870,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,Z6280,Z1836,Z1836⟩,⟨Z2734,(R Z7589 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z296,Z4009,Z296,Z296⟩,⟨(R u29 Z1266 29),(R (R Z5002 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2083,Z6636,Z2083,Z2083⟩,⟨Z2868,(R Z7805 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u106 Z492 106),Z4174,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1424,Z5371,Z1424,Z1424⟩,⟨(R u45 Z2305 45),(R Z7009 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z930,Z4538,Z930,Z930⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5759,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u49 Z2524 49),Z7390,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z984,Z4714,Z984,Z984⟩,⟨Z1735,Z6032,Z1735,Z1735⟩,⟨(R u49 Z2576 49),Z7520,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z179,Z3795,Z179,Z179⟩,⟨(R Z1147 u88 88),(R (R Z4941 u12 12) u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6428,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2776,(R Z7706 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4059 u12 12) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1346,(R (R Z5046 u12 12) u76 76),Z1346,Z1346⟩,⟨(R u106 Z2180 106),(R Z6712 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u106 Z2978 106)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4326,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),Z5433,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),Z7088,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1001 24),Z4756,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1791 u39 39),Z6120,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2614 113),Z7537,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1196 u88 88),(R (R Z4964 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1968,Z6533,Z1968,Z1968⟩,⟨(R Z2813 u39 39),Z7748,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(R (R Z4083 u12 12) u76 76),(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1380,Z5147,Z1380,Z1380⟩,⟨Z2212,(R Z6840 u104 104),Z2212,Z2212⟩,(R u60 Z3009 60)⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4380,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1527 93),Z5531,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z7149 u104 104),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3300⟩⟩,⟨⟨⟨Z87,Z3645,Z87,Z87⟩,⟨Z1029,Z4804,Z1029,Z1029⟩,⟨Z1824,(R Z6204 u104 104),Z1824,Z1824⟩,⟨(R Z2675 u124 124),Z7553,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z284,(R (R Z3974 u12 12) u76 76),Z284,Z284⟩,⟨(R u24 Z1216 24),(R (R Z4985 u12 12) u76 76),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2041,Z6588,Z2041,Z2041⟩,⟨Z2840,Z7780,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4120 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1408,Z5341,Z1408,Z1408⟩,⟨Z2242,Z6872,Z2242,Z2242⟩,(R u60 Z3055 60)⟩,⟨⟨Z883,Z4466,Z883,Z883⟩,⟨(R u29 Z1568 29),Z5666,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2511 113),Z7290,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),(R (R Z4906 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1846,Z6360,Z1846,Z1846⟩,⟨Z2744,(R Z7605 u104 104),Z2744,Z2744⟩⟩,⟨⟨Z300,Z4014,Z300,Z300⟩,⟨(R u93 Z1292 93),(R (R Z5008 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R Z6652 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7815 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u106 Z504 106),Z4254,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1434 u12 12),Z5378,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u109 Z2315 109),(R Z7013 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z934,Z4548,Z934,Z934⟩,⟨(R Z1654 u88 88),Z5960,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2528 49),(R Z7493 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3425,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z958,Z4556,Z958,Z958⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5988,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),Z7498,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1111 24),(R (R Z4911 u12 12) u76 76),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1854,Z6380,Z1854,Z1854⟩,⟨Z2754,Z7620,Z2754,Z2754⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z4030,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1322,(R (R Z5017 u12 12) u76 76),Z1322,Z1322⟩,⟨(R u106 Z2166 106),(R Z6672 u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u49 Z2895 49),Z7840,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4277,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5388,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z7025,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z990 24),(R (R Z4738 u12 12) u76 76),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u106 Z1752 106),Z6064,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2587 49),Z7525,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3816,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 Z1155 24),(R (R Z4948 u12 12) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1936,(R Z6448 u64 64),Z1936,Z1936⟩,⟨Z2783,(R Z7733 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4066 u12 12) u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1353,(R (R Z5053 u12 12) u76 76),Z1353,Z1353⟩,⟨(R u106 Z2185 106),Z6799,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u106 Z2991 106)⟩,⟨⟨Z715,Z4350,Z715,Z715⟩,⟨(R u93 Z1495 93),Z5460,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2364 109),Z7093,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1006 24),Z4788,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1800,Z6144,Z1800,Z1800⟩,⟨Z2628,(R Z7542 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z262,Z3874,Z262,Z262⟩,⟨(R u24 Z1205 24),(R (R Z4969 u12 12) u76 76),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R Z1974 u104 104),Z6548,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2819 103),Z7761,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4099 u12 12) u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1385,Z5316,Z1385,Z1385⟩,⟨Z2223,Z6849,Z2223,Z2223⟩,Z3038⟩,⟨⟨(R u16 Z793 16),Z4414,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1532 93),Z5547,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2493 49),Z7160,(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1037 u88 88),Z4849,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1829,Z6228,Z1829,Z1829⟩,⟨Z2681,Z7564,Z2681,Z2681⟩⟩,⟨⟨Z289,Z3986,Z289,Z289⟩,⟨(R u24 Z1222 24),(R (R Z4991 u12 12) u76 76),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2048,(R Z6608 u104 104),Z2048,Z2048⟩,⟨(R u24 Z2847 24),Z7794,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u65 Z447 65),Z4135,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z5352,Z1413,Z1413⟩,⟨(R u106 Z2269 106),(R Z6951 u104 104),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u60 Z3066 60)⟩,⟨⟨Z920,Z4512,Z920,Z920⟩,⟨(R u93 Z1590 93),Z5697,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),Z7313,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3470,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z967,Z4586,Z967,Z967⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6004,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z7513,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z164,Z3762,Z164,Z164⟩,⟨Z1139,(R (R Z4917 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1864,Z6396,Z1864,Z1864⟩,⟨Z2764,Z7688,Z2764,Z2764⟩⟩,⟨⟨(R u103 Z333 103),Z4044,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1331,(R (R Z5024 u12 12) u76 76),Z1331,Z1331⟩,⟨(R u106 Z2173 106),Z6684,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u113 Z2933 113),(R Z7848 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4300,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1473 29),Z5414,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),Z7039,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z994 24),(R (R Z4742 u12 12) u76 76),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u106 Z1756 106),Z6080,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2591 49),Z7529,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3823,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1167,(R (R Z4954 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1945,Z6508,Z1945,Z1945⟩,⟨Z2787,(R Z7740 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z360,(R (R Z4074 u12 12) u76 76),Z360,Z360⟩,⟨Z1357,Z5104,Z1357,Z1357⟩,⟨Z2189,Z6811,Z2189,Z2189⟩,(R u60 Z3000 60)⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4367,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u29 Z1503 29),Z5472,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2394 45),(R Z7120 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3261 u111 111)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1013,Z4794,Z1013,Z1013⟩,⟨Z1815,Z6164,Z1815,Z1815⟩,⟨Z2651,Z7546,Z2651,Z2651⟩⟩,⟨⟨Z273,Z3878,Z273,Z273⟩,⟨(R u24 Z1209 24),(R (R Z4975 u12 12) u76 76),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u103 Z2016 103),Z6564,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2823 103),(R Z7773 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4106 u12 12) u76 76),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1394,Z5328,Z1394,Z1394⟩,⟨Z2230,(R Z6856 u104 104),Z2230,Z2230⟩,(R Z3046 u124 124)⟩,⟨⟨(R u16 (R (R Z802 u12 12) u15 15) 16),Z4422,(R u16 (R (R Z802 u12 12) u15 15) 16),(R u16 (R (R Z802 u12 12) u15 15) 16)⟩,⟨(R u93 Z1536 93),Z5594,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2501 49),(R Z7207 u104 104),(R u49 Z2501 49),(R u49 Z2501 49)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3690,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1041 u88 88),Z4862,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1833,Z6260,Z1833,Z1833⟩,⟨(R u113 Z2714 113),Z7582,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z293,Z3998,Z293,Z293⟩,⟨(R u24 Z1226 24),(R (R Z4998 u12 12) u76 76),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R Z2054 u39 39),(R Z6624 u104 104),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u24 Z2856 24),(R Z7800 u104 104),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4152,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1418,Z5363,Z1418,Z1418⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6984 u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z924,Z4531,Z924,Z924⟩,⟨(R u93 Z1594 93),Z5723,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),Z7318,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,Z4691,Z979,Z979⟩,⟨Z1712,Z6020,Z1712,Z1712⟩,⟨(R u113 Z2557 113),Z7517,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z173,Z3774,Z173,Z173⟩,⟨(R Z1143 u88 88),(R (R Z4938 u12 12) u76 76),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1869 u104 104),Z6416,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2773,(R Z7697 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4051 u12 12) u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1343,(R (R Z5042 u12 12) u76 76),Z1343,Z1343⟩,⟨(R u106 Z2177 106),(R Z6700 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z2946⟩,⟨⟨(R u79 Z557 79),Z4314,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1484 93),Z5426,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z7085,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3564,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z998,(R (R Z4749 u12 12) u76 76),Z998,Z998⟩,⟨(R Z1787 u39 39),Z6096,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2605 113),Z7533,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1192,(R (R Z4960 u12 12) u76 76),Z1192,Z1192⟩,⟨Z1957,Z6524,Z1957,Z1957⟩,⟨(R Z2810 u39 39),(R Z7744 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4079 u12 12) u76 76),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1368,Z5139,Z1368,Z1368⟩,⟨Z2209,(R Z6831 u104 104),Z2209,Z2209⟩,(R u60 Z3005 60)⟩,⟨⟨(R u79 Z767 79),Z4376,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u29 Z1507 29),Z5521,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2456 u64 64),Z7126,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,Z4801,Z1023,Z1023⟩,⟨Z1821,Z6192,Z1821,Z1821⟩,⟨Z2666,Z7550,Z2666,Z2666⟩⟩,⟨⟨Z281,Z3883,Z281,Z281⟩,⟨(R u24 Z1213 24),(R (R Z4980 u12 12) u76 76),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z6576,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R u103 Z2832 103),Z7777,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4116 u12 12) u76 76),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1404,Z5335,Z1404,Z1404⟩,⟨(R Z2238 u111 111),(R (R Z6862 u64 64) u104 104),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R Z3050 u124 124)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4446,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),Z5658,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),Z7281,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),Z4872,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z6288,Z1837,Z1837⟩,⟨Z2736,Z7590,Z2736,Z2736⟩⟩,⟨⟨Z297,Z4010,Z297,Z297⟩,⟨(R u93 Z1281 93),(R (R Z5003 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6640,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2871,(R Z7806 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u106 Z495 106),Z4182,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u60 Z1426 60),Z5373,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2306 45),(R Z7010 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z931,Z4539,Z931,Z931⟩,⟨Z1639,Z5788,Z1639,Z1639⟩,⟨(R u49 Z2525 49),Z7490,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,(R (R Z4733 u12 12) u76 76),Z985,Z985⟩,⟨(R Z1736 u42 42),Z6036,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2577 49),(R Z7521 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z180,Z3799,Z180,Z180⟩,⟨Z1148,(R (R Z4942 u12 12) u76 76),Z1148,Z1148⟩,⟨(R u109 Z1906 109),Z6432,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2777,(R Z7709 u104 104),Z2777,Z2777⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R (R Z4060 u12 12) u76 76),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1347,(R (R Z5047 u12 12) u76 76),Z1347,Z1347⟩,⟨(R u106 Z2181 106),(R Z6723 u104 104),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z2979⟩,⟨⟨Z671,Z4328,Z671,Z671⟩,⟨(R u93 Z1489 93),Z5434,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z7089,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1002 24),Z4767,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u103 Z1796 103),Z6128,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2615 113),(R Z7538 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3864,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1198 u88 88),(R (R Z4965 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1969,Z6536,Z1969,Z1969⟩,⟨Z2815,Z7749,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4084 u12 12) u76 76),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1381,Z5153,Z1381,Z1381⟩,⟨Z2214,Z6841,Z2214,Z2214⟩,Z3012⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4382,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 Z1528 93),Z5532,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),Z7152,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩,Z3304⟩⟩,⟨⟨⟨Z88,Z3647,Z88,Z88⟩,⟨Z1030,Z4809,Z1030,Z1030⟩,⟨Z1825,Z6212,Z1825,Z1825⟩,⟨(R Z2676 u124 124),Z7554,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z285,(R (R Z3975 u12 12) u76 76),Z285,Z285⟩,⟨(R u24 Z1217 24),(R (R Z4986 u12 12) u76 76),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2042,Z6592,Z2042,Z2042⟩,⟨Z2841,(R Z7781 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z434 65),Z4126,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,Z5342,Z1409,Z1409⟩,⟨Z2247,Z6876,Z2247,Z2247⟩,(R u60 Z3056 60)⟩,⟨⟨Z894,Z4470,Z894,Z894⟩,⟨(R u93 Z1580 93),Z5670,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z7307,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1091,(R (R Z4907 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1847,Z6364,Z1847,Z1847⟩,⟨Z2748,(R (R Z7611 u64 64) u104 104),Z2748,Z2748⟩⟩,⟨⟨(R Z321 u15 15),Z4015,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u93 Z1293 93),(R (R Z5010 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z6656,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z7817 u64 64) u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u106 Z505 106),Z4262,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1440,Z5380,Z1440,Z1440⟩,⟨(R u109 Z2316 109),(R Z7014 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z936,Z4550,Z936,Z936⟩,⟨(R Z1655 u80 80),Z5964,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2529 49),Z7494,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37410 ok37410)
