import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s16955 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85221278416904) (lf 57349) (lf 57349)) (lf 3557187603) (lf 6510338079) (lf 3391803)) (node (node (lf 1384585) (lf 936845489918836784) (lf 1384585) (lf 1384585)) (lf 1466539) (lf 1621361843598295112) (lf 918841537910636588)) (node (node (lf 10256777044238822162438) (lf 9076861048134287851600) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 7047028745) (lf 9298276040563618513108) (lf 16643981342)) (node (lf 128104984289447) (lf 16309182611) (lf 8523620417) (lf 7527172400960118521908))) (node (node (node (lf 2483101701) (lf 936833944040112140) (lf 2483101701) (lf 2483101701)) (lf 93089501971846011145191444) (lf 1925351) (lf 3260743)) (node (node (lf 13758734477) (lf 1062963871671484496) (lf 13758734477) (lf 13758734477)) (lf 16980091053) (lf 59930162339885) (lf 918844288233209928)) (node (lf 10478020865789331144716) (lf 127556839309448) (lf 136905775308983) (lf 954875282463555660)) (node (lf 26941055131661) (lf 1761367) (lf 3227913) (lf 116554675683392))) (node (node (node (lf 13221798021) (lf 738675560972320788) (lf 13221798021) (lf 13221798021)) (lf 30239992635415) (lf 7852564517) (lf 3309929)) (node (node (lf 1171593) (lf 8560036922513145774088) (lf 1171593) (lf 1171593)) (lf 1614019) (lf 1957999) (lf 6442696732)) (node (lf 10773348923200854310916) (lf 130306155323589) (lf 8121032761) (lf 7896107278036934131756)) (node (lf 8707709974640019669132) (lf 6510256201) (lf 3473693) (lf 139651399532616))) (node (node (node (lf 747680011046158471) (lf 90170355810340) (lf 747680011046158471) (lf 747680011046158471)) (lf 66524816023607) (lf 7047274535) (lf 3391869)) (node (node (lf 10134659219) (lf 7674584207470803320854) (lf 10134659219) (lf 10134659219)) (lf 8412670170696942895236) (lf 66528305913909) (lf 17046683676)) (node (lf 100617059377319) (lf 130855844003982) (lf 1139548161054703836) (lf 11677466670)) (node (lf 131403384938639) (lf 1728715) (lf 3326247) (lf 139652339056726)))) (node (node (node (node (lf 1106053) (lf 1062934733338279944) (lf 1106053) (lf 1106053)) (lf 16308936883) (lf 17114587351) (lf 3350935)) (node (node (lf 1006739467) (lf 1098975076504469552) (lf 1006739467) (lf 1006739467)) (lf 9224227824150015983770) (lf 136904835670185) (lf 918841538044854318)) (node (lf 14429905047) (lf 57729259970569) (lf 2023543) (lf 900814494748966956)) (node (lf 792726454291169416) (lf 5704818709) (lf 8120967233) (lf 136351522422836))) (node (node (node (lf 4630618117) (lf 1098963530625744908) (lf 4630618117) (lf 4630618117)) (lf 134702322458773) (lf 1925283) (lf 3178833)) (node (node (lf 25840603750411) (lf 1099005862830047336) (lf 25840603750411) (lf 25840603750411)) (lf 8523358271) (lf 139104127639757) (lf 112163273048140)) (node (lf 10551816850382935736334) (lf 13758980235) (lf 140204310323383) (lf 1376352)) (node (lf 59926672416781) (lf 7986667543) (lf 3178765) (lf 14362001472))) (node (node (node (lf 73735) (lf 882790749048438804) (lf 73735) (lf 73735)) (lf 93696104703966975552176150) (lf 15638241477) (lf 3309933)) (node (node (lf 1712271) (lf 1062924286098341896) (lf 1712271) (lf 1712271)) (lf 46734412161093) (lf 17114718443) (lf 963865983540641820)) (node (lf 125905692598437) (lf 121509793800333) (lf 136905708437736) (lf 112161729380396)) (node (lf 26941189316623) (lf 1549304248956256328) (lf 3440927) (lf 136353133035596))) (node (node (node (lf 1188989884648439812) (lf 1071946881670430756) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 1405189058732695606) (lf 7986798631) (lf 107214061027356)) (node (node (lf 46731190509587) (lf 936838887815708708) (lf 46731190509587) (lf 46731190509587)) (lf 1468229559387750406) (lf 136905641320629) (lf 11677319198)) (node (lf 127005875314855) (lf 1712209) (lf 9335178535360133824700) (lf 7896125293534955274286)) (node (lf 1450033) (lf 1810525) (lf 3359023) (lf 138555109113976)))) (node (node (node (node (lf 1138823) (lf 698136016963354636) (lf 1138823) (lf 1138823)) (lf 1482805) (lf 876645) (lf 3178821)) (node (node (lf 24740957888523) (lf 130852286480440) (lf 24740957888523) (lf 24740957888523)) (lf 8389140541) (lf 7449976939) (lf 900827139937992756)) (node (lf 1237129) (lf 7047028745) (lf 140204444672243) (lf 954858789789138990)) (node (lf 1044931881915941000) (lf 121510330671253) (lf 3219847) (lf 117659958689846))) (node (node (node (lf 10000343173) (lf 792718756098211854) (lf 10000343173) (lf 10000343173)) (lf 1098977826827436180) (lf 1876069) (lf 3211609)) (node (node (lf 11745222795) (lf 1108015258624950299) (lf 11745222795) (lf 11745222795)) (lf 8523341871) (lf 139104127590573) (lf 14362894422)) (node (lf 319523) (lf 59928820162629) (lf 8121147497) (lf 7895990184446622285868)) (node (lf 90673421238059478307651596) (lf 135254360342678) (lf 3244303) (lf 139646433230912))) (node (node (node (lf 188423) (lf 1098963531162615828) (lf 188423) (lf 188423)) (lf 135801968320663) (lf 15906676901) (lf 3342703)) (node (node (lf 1450121) (lf 9076861008551869251592) (lf 1450121) (lf 1450121)) (lf 11953940565911115702276) (lf 140203773452463) (lf 918844280247222300)) (node (lf 125906229502117) (lf 8707854109071898132620) (lf 1040507) (lf 117659287601196)) (node (lf 34637770711055) (lf 1827037) (lf 3195173) (lf 1135023662652194900))) (node (node (node (lf 1122439) (lf 882796796832153638) (lf 1122439) (lf 1122439)) (lf 94905178124558540946620442) (lf 15638257831) (lf 107213927809068)) (node (node (lf 14295408787) (lf 9076734923155465437220) (lf 14295408787) (lf 14295408787)) (lf 598085) (lf 139104933028053) (lf 109955995140126)) (node (lf 8486322024707362447522) (lf 1712333) (lf 1148555360443678910) (lf 11677728814)) (node (lf 167130062790700) (lf 8389369885) (lf 3309873) (lf 130852286586990)))) (node (node (node (node (lf 7158066364012550996100) (lf 747682759690207244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 64324987412517) (lf 1892581) (lf 3342661)) (node (node (lf 11610988683) (lf 1071964473856475204) (lf 11610988683) (lf 11610988683)) (lf 8389107757) (lf 16040943819) (lf 1335360)) (node (lf 237595) (lf 128107132035209) (lf 140204444672215) (lf 11275075648)) (node (lf 15772000427) (lf 1098999269653364884) (lf 3350935) (lf 138550679928886))) (node (node (node (lf 11074117765) (lf 1062934733740933134) (lf 11074117765) (lf 11074117765)) (lf 31339772796967) (lf 7047258149) (lf 3162467)) (node (node (lf 1433743) (lf 1099009161364930670) (lf 1433743) (lf 1433743)) (lf 17114325167) (lf 1135037413930598572) (lf 16644333688)) (node (lf 1466531) (lf 100344827885064449117683724) (lf 66528306077753) (lf 7527091331768779194412)) (node (lf 6936768500368374268044) (lf 5839167561) (lf 3277079) (lf 116561655005256))) (node (node (node (lf 11208302727) (lf 1044920335768289302) (lf 11208302727) (lf 11208302727)) (lf 1107986125593821334) (lf 1892455) (lf 3449251)) (node (node (lf 936845489046913160) (lf 9076861011850404134926) (lf 936845489046913160) (lf 936845489046913160)) (lf 117111747289221) (lf 16577896691) (lf 786460)) (node (lf 8412526040113556504708) (lf 16040681615) (lf 2056427) (lf 139649520484396)) (node (lf 91277957943850287122169870) (lf 1810587) (lf 3162407) (lf 14362083414))) (node (node (node (lf 1122437) (lf 1071947981182058534) (lf 1122437) (lf 1122437)) (lf 1548443) (lf 1908841) (lf 783720904101576748)) (node (node (lf 954862087049461892) (lf 1062957271447273528) (lf 954862087049461892) (lf 954862087049461892)) (lf 7047094345) (lf 136905641074869) (lf 13690830878)) (node (lf 97318121824421) (lf 16309199059) (lf 8523849825) (lf 139649654702126)) (node (lf 11879686313) (lf 138553297895628) (lf 3424567) (lf 698140414741495816))))) (node (node (node (node (node (lf 90117) (lf 882790748243132424) (lf 90117) (lf 90117)) (lf 7717953587) (lf 6376054815) (lf 3440955)) (node (node (lf 1646729) (lf 1044931880975925296) (lf 1646729) (lf 1646729)) (lf 1466523) (lf 136904835915945) (lf 11544059948)) (node (node (lf 12282159251) (lf 9076861061328427384936) (lf 12282159251) (lf 12282159251)) (lf 57729796874309) (lf 9298276040563618513076) (lf 16912449566)) (node (lf 128104447402121) (lf 8929188018558074372242) (lf 8389599329) (lf 112162266251316))) (node (node (node (lf 4630585349) (lf 1044920335097200652) (lf 4630585349) (lf 4630585349)) (lf 93091568025198314593337364) (lf 1892547) (lf 3293511)) (node (node (lf 112711552835717) (lf 1071971070926241872) (lf 112711552835717) (lf 112711552835717)) (lf 4362592311) (lf 68726792233005) (lf 954873085252239432)) (node (lf 10478164998020038606868) (lf 127557309112456) (lf 140204310421719) (lf 13691584588)) (node (lf 24741897609229) (lf 712787) (lf 3260681) (lf 14227767360))) (node (node (node (lf 1105927) (lf 747682760227078164) (lf 1105927) (lf 1105927)) (lf 65424633159703) (lf 6778560549) (lf 3342697)) (node (node (lf 11879440521) (lf 792708304966385672) (lf 11879440521) (lf 11879440521)) (lf 1663171) (lf 69826438324271) (lf 1376284)) (node (lf 10773348927598900822020) (lf 114912724033677) (lf 136905775554793) (lf 900814489917128748)) (node (lf 8707709976289488437388) (lf 8120967253) (lf 3490077) (lf 116561923440716))) (node (node (node (lf 1122313) (lf 882795697320525860) (lf 1122313) (lf 1122313)) (lf 66524816023605) (lf 909415) (lf 3416479)) (node (node (lf 14161191059) (lf 9076861016248450646038) (lf 14161191059) (lf 14161191059)) (lf 8412670172895966150788) (lf 68727329169461) (lf 900814488306286622)) (node (lf 96218610196615) (lf 1071978771065159822) (lf 1139548161054703804) (lf 1135002771931004974)) (node (lf 7010555477762724118670) (lf 1728667) (lf 3375405) (lf 16643981408)))) (node (node (node (node (lf 1204357) (lf 1071941932593037320) (lf 1204357) (lf 1204357)) (lf 12282388627) (lf 2089183) (lf 3375425)) (node (node (lf 9597722763) (lf 1107982275759226928) (lf 9597722763) (lf 9597722763)) (lf 4362575925) (lf 1117020816129425608) (lf 11678277678)) (node (lf 963870385950048390) (lf 7047094345) (lf 66528440148023) (lf 918828893258481708)) (node (lf 8560081976655523119240) (lf 7852433429) (lf 3162371) (lf 139650057355316))) (node (node (node (lf 2483200005) (lf 1107970729880502284) (lf 2483200005) (lf 2483200005)) (lf 846776247694688404) (lf 1990851) (lf 3211601)) (node (node (lf 25840603750407) (lf 1108013062084804712) (lf 25840603750407) (lf 25840603750407)) (lf 4228309039) (lf 139104127639725) (lf 13691543628)) (node (lf 10551960982613777399830) (lf 1925323) (lf 140204310192311) (lf 16912810108)) (node (lf 59926403915789) (lf 135254830145746) (lf 3195149) (lf 1135024762163740736))) (node (node (node (lf 1543626759) (lf 1044920335634071572) (lf 1543626759) (lf 1543626759)) (lf 93696104730989123407757334) (lf 15638241445) (lf 3162479)) (node (node (lf 1155209) (lf 1098953083654176776) (lf 1155209) (lf 1155209)) (lf 11953868503918762827780) (lf 140203773485231) (lf 11677319196)) (node (lf 99517145063557) (lf 130305886822541) (lf 16712122600) (lf 9150503889449974857772)) (node (lf 61026184060967) (lf 761931) (lf 3473695) (lf 138552156323916))) (node (node (node (lf 1188989884648439812) (lf 1098968479434702884) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 1405189058732695604) (lf 843815) (lf 109964249595932)) (node (node (lf 46732801187861) (lf 7674728330355460833316) (lf 46732801187861) (lf 46732801187861)) (lf 179227241136134) (lf 139104664576213) (lf 12080021534)) (node (lf 127004935774343) (lf 1513262256791060552) (lf 2089087) (lf 112161863598126)) (node (lf 35737416622125) (lf 6510321693) (lf 3457327) (lf 139654620758136)))) (node (node (node (node (lf 1335431) (lf 698139315498287116) (lf 1335431) (lf 1335431)) (lf 31339638579237) (lf 942181) (lf 3195205)) (node (node (lf 42334217805837) (lf 936856485035114564) (lf 42334217805837) (lf 42334217805837)) (lf 4094074925) (lf 16040960235) (lf 12080930868)) (node (lf 1220745) (lf 128107132035269) (lf 136905775538391) (lf 12080971828)) (node (lf 3154485291) (lf 134704470204565) (lf 3260675) (lf 12214599734))) (node (node (node (lf 11074084997) (lf 85221681070094) (lf 11074084997) (lf 11074084997)) (lf 9002857884217955877012) (lf 7315726437) (lf 3277145)) (node (node (lf 1171595) (lf 1108015261108060268) (lf 1171595) (lf 1171595)) (lf 8523341855) (lf 130307497500845) (lf 786467)) (node (lf 1351843) (lf 44535388872717) (lf 8121147449) (lf 95669054717996)) (node (lf 97318390243469) (lf 135254830145686) (lf 3424531) (lf 16643981376))) (node (node (node (lf 319495) (lf 738675561106538518) (lf 319495) (lf 319495)) (lf 855784546461073558) (lf 16443547845) (lf 3482023)) (node (node (lf 1712265) (lf 7674584201973245181964) (lf 1712265) (lf 1712265)) (lf 117111747322053) (lf 17114718383) (lf 109957605818396)) (node (lf 8412526040113757855906) (lf 8707854107422429315212) (lf 2072827) (lf 11543511084)) (node (lf 61026049777679) (lf 1810643) (lf 3227941) (lf 136353669906516))) (node (node (node (lf 13490004103) (lf 936839992360697894) (lf 13490004103) (lf 13490004103)) (lf 1564861) (lf 16577847527) (lf 116561320149076)) (node (node (lf 12147925125) (lf 9076861023945032040484) (lf 12147925125) (lf 12147925125)) (lf 7047028805) (lf 139104933028021) (lf 6442975262)) (node (lf 8486285992611741450374) (lf 1712329) (lf 1148555360443547838) (lf 1135002771931267118)) (node (lf 97318524526761) (lf 14832804045) (lf 3391797) (lf 698134917183275016)))) (node (node (node (node (lf 1089541) (lf 792718755963994124) (lf 1089541) (lf 1089541)) (lf 31339638464533) (lf 1925349) (lf 3162439)) (node (node (lf 13758472331) (lf 1098986071620747332) (lf 13758472331) (lf 13758472331)) (lf 8389107741) (lf 16040943787) (lf 1597504)) (node (lf 253979) (lf 127557309112516) (lf 140204444672183) (lf 1376320)) (node (lf 15772016811) (lf 1098995421161226388) (lf 3514795) (lf 139650191573046))) (node (node (node (lf 13221601413) (lf 1071941932995690510) (lf 13221601413) (lf 13221601413)) (lf 31339772698647) (lf 7315693637) (lf 3309923)) (node (node (lf 11745222791) (lf 1108016360619688046) (lf 11745222791) (lf 11745222791)) (lf 139650796011694) (lf 1067481769849749676) (lf 16644595832)) (node (lf 1351717) (lf 100344827939109294114897932) (lf 8121131065) (lf 100067101294636)) (node (lf 8707709976289488486564) (lf 8120885333) (lf 3375389) (lf 13422559304))) (node (node (node (lf 10134610055) (lf 1062934734277804054) (lf 10134610055) (lf 10134610055)) (lf 1107989974220062870) (lf 7449944167) (lf 3187075)) (node (node (lf 1543675923) (lf 7674584206371291693076) (lf 1543675923) (lf 1543675923)) (lf 8412670172896167502018) (lf 16443662547) (lf 138546787385372)) (node (lf 1368103) (lf 16040845455) (lf 8389566573) (lf 98967723868206)) (node (lf 97318524477583) (lf 1827027) (lf 3227943) (lf 1135024762163822678))) (node (node (node (lf 11342520453) (lf 1107976778201088038) (lf 11342520453) (lf 11342520453)) (lf 1564851) (lf 1621353597059760200) (lf 878297596391964716)) (node (node (lf 1237015) (lf 1098986069003108408) (lf 1237015) (lf 1237015)) (lf 5436416009) (lf 139104664461525) (lf 14227767326)) (node (lf 92919941079177) (lf 14295916691) (lf 8523849793) (lf 100067638165556)) (node (lf 97318457409704) (lf 1826911) (lf 3277113) (lf 738675560167014408))))) (node (node (node (node (node (lf 90119) (lf 936833943771676680) (lf 90119) (lf 90119)) (lf 3691405331) (lf 8523603999) (lf 3473723)) (node (node (lf 13490266249) (lf 1062946279485440048) (lf 13490266249) (lf 13490266249)) (lf 1400987) (lf 136904835899593) (lf 13087637548)) (node (node (lf 14429642899) (lf 9076870070726705397868) (lf 14429642899) (lf 14429642899)) (lf 7047028805) (lf 9150688575524852891828) (lf 17046683678)) (node (lf 128104984289445) (lf 1744981) (lf 8389599297) (lf 117659824472116))) (node (node (node (lf 1409392645) (lf 1062934733606715404) (lf 1409392645) (lf 1409392645)) (lf 93091568025196665124454420) (lf 1892515) (lf 3342663)) (node (node (lf 918828891447050372) (lf 1062977065811017832) (lf 918828891447050372) (lf 918828891447050372)) (lf 4362592303) (lf 13429788191944845590572) (lf 13423370312)) (node (lf 10478164998020038606860) (lf 1679563) (lf 140204310421687) (lf 14228455508)) (node (lf 26941055082509) (lf 974935) (lf 3293449) (lf 1135023662652096576))) (node (node (node (lf 1006706695) (lf 792718756500865044) (lf 1006706695) (lf 1006706695)) (lf 93694038668630720082395158) (lf 15906709733) (lf 3178861)) (node (node (lf 14026924169) (lf 7231916385199915925512) (lf 14026924169) (lf 14026924169)) (lf 1728707) (lf 69826438291503) (lf 918828887084204060)) (node (lf 99517413531813) (lf 130306155323533) (lf 136905708437736) (lf 7822338316140471222316)) (node (lf 1433647) (lf 8120967241) (lf 3359007) (lf 117661435084876))) (node (node (node (lf 145136138895364) (lf 1044925283906158628) (lf 145136138895364) (lf 145136138895364)) (lf 1405158271937331252) (lf 7449927719) (lf 3359103)) (node (node (lf 14161207443) (lf 7674593222366639472676) (lf 14161207443) (lf 14161207443)) (lf 179226167279622) (lf 139104933028083) (lf 11543085086)) (node (lf 127005338443943) (lf 130856783577230) (lf 1139548161054572732) (lf 1144009971319963694)) (node (lf 8781505959783715651750) (lf 1663131) (lf 3391789) (lf 16912449632)))) (node (node (node (node (lf 1335429) (lf 1098963530357309448) (lf 1335429) (lf 1335429)) (lf 16308953267) (lf 794705) (lf 3408193)) (node (node (lf 7453250302387237781643) (lf 107762541953080) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4362575917) (lf 1117020816129425576) (lf 13087653934)) (node (lf 1237141) (lf 5436416009) (lf 69826975031351) (lf 11544100908)) (node (lf 1044928033423917192) (lf 64327135043605) (lf 3187075) (lf 12214337590))) (node (node (node (lf 4630683653) (lf 738675560569667598) (lf 4630683653) (lf 4630683653)) (lf 1098981675319574692) (lf 1990819) (lf 3244369)) (node (node (lf 1215988393071165446) (lf 1071986464089030764) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 4228309023) (lf 130307900154029) (lf 13691805772)) (node (lf 10551960982613777399822) (lf 1663115) (lf 9150697582724241866934) (lf 17047027838)) (node (lf 90671650296583557193433100) (lf 122060220809366) (lf 3244301) (lf 786496))) (node (node (node (lf 2617368583) (lf 1062934734143586324) (lf 2617368583) (lf 2617368583)) (lf 100617327796375) (lf 16443613413) (lf 3244399)) (node (node (lf 1450125) (lf 7674728314962298044424) (lf 1450125) (lf 1450125)) (lf 11953940561512800755716) (lf 16040943791) (lf 6442975260)) (node (lf 125906229469349) (lf 8117504253868195217548) (lf 16712106216) (lf 9298077842039919706156)) (node (lf 61026184060943) (lf 1007709) (lf 3490079) (lf 139651667968076))) (node (node (node (lf 145140366778374) (lf 1107975678689460260) (lf 145140366778374) (lf 145140366778374)) (lf 516147) (lf 16040927463) (lf 1335324)) (node (node (lf 10182981059645083369476) (lf 8560226089090658467876) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1646665) (lf 139104664576181) (lf 100062001020958)) (node (lf 127005338427527) (lf 184723389907016) (lf 115457101795695841518534718) (lf 116559910174766)) (node (lf 167129056133164) (lf 6241820701) (lf 3178801) (lf 139654889193596)))) (node (node (node (node (lf 1597575) (lf 698140415009931276) (lf 1597575) (lf 1597575)) (lf 31339638579221) (lf 843811) (lf 3227973)) (node (node (lf 9887797112474035109892) (lf 1044942876092203076) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 4094074909) (lf 15906726091) (lf 12215148598)) (node (lf 10067542152) (lf 114912455598217) (lf 136905775538359) (lf 12215189558)) (node (lf 11745468587) (lf 1098999269653364932) (lf 3285391) (lf 1135007169977778230))) (node (node (node (lf 13221568645) (lf 882790748645785614) (lf 13221568645) (lf 13221568645)) (lf 1098981675319459988) (lf 7852597349) (lf 3318163)) (node (node (lf 11745222791) (lf 1108015258960576620) (lf 11745222791) (lf 11745222791)) (lf 12819292335) (lf 139104127393965) (lf 1335392)) (node (lf 1368227) (lf 59928820162573) (lf 8121131113) (lf 7527082324569524437036)) (node (lf 130304812884133) (lf 1108007568553951382) (lf 3277077) (lf 16912449600))) (node (node (node (lf 9597689991) (lf 747682760361295894) (lf 9597689991) (lf 9597689991)) (lf 1107989974220161190) (lf 16443547813) (lf 3252619)) (node (node (lf 14027202697) (lf 9076861010750892507148) (lf 14027202697) (lf 14027202697)) (lf 112713432342661) (lf 1144045712696983726) (lf 14227767324)) (node (lf 8412490009117514285188) (lf 8707854109071898083468) (lf 2089211) (lf 136350985551916)) (node (lf 91276186993368266130636814) (lf 1810635) (lf 3309861) (lf 138552693194836))) (node (node (node (lf 11342520455) (lf 1044926383417786406) (lf 11342520455) (lf 11342520455)) (lf 1548467) (lf 16040911015) (lf 1376419)) (node (node (lf 14295408773) (lf 9076861025044543668262) (lf 14295408773) (lf 14295408773)) (lf 4899512329) (lf 136905641205973) (lf 524318)) (node (lf 8486322021408760414342) (lf 14027432137) (lf 1148555359906676926) (lf 136351119769646)) (node (lf 11879702701) (lf 16980353237) (lf 3424565) (lf 698136016694919176)))) (node (node (node (node (lf 872488965) (lf 85221546852364) (lf 872488965) (lf 872488965)) (lf 64325255864357) (lf 1876163) (lf 3211591)) (node (node (lf 11610988677) (lf 1107993270875504708) (lf 11610988677) (lf 11610988677)) (lf 12685058221) (lf 9224444023324234301610) (lf 136352529055808)) (node (lf 1269907) (lf 114362699776136) (lf 136905775440087) (lf 13423149128)) (node (lf 1417261) (lf 9003002017000365523092) (lf 3178761) (lf 13422362688))) (node (node (node (lf 11074183301) (lf 1130534357884059662) (lf 11074183301) (lf 11074183301)) (lf 65424767508519) (lf 7315693605) (lf 3178857)) (node (node (lf 1171597) (lf 666607515399782408) (lf 1171597) (lf 1171597)) (lf 4362543153) (lf 1135037413930401964) (lf 16912769148)) (node (lf 29140078338053) (lf 130305886871749) (lf 991337) (lf 11543248940)) (node (lf 8707655931444491223180) (lf 6510272585) (lf 3391773) (lf 136352864600136))) (node (node (node (lf 11208351879) (lf 747687708499165220) (lf 11208351879) (lf 11208351879)) (lf 35737953558581) (lf 7986815079) (lf 3219847)) (node (node (lf 3422740499) (lf 792714902036152340) (lf 3422740499) (lf 3422740499)) (lf 7822338331541218279556) (lf 9224480056519836713138) (lf 16643981340)) (node (lf 10847144907794593103878) (lf 130856783577290) (lf 114852565098911132447113276) (lf 100067235512366)) (node (lf 131403519221927) (lf 1827019) (lf 3260711) (lf 136353804124246))) (node (node (node (lf 13490004101) (lf 96767425577008) (lf 13490004101) (lf 13490004101)) (lf 1564843) (lf 13282196222757368004680) (lf 900827139401121836)) (node (node (lf 47830836371475) (lf 1108015258624950328) (lf 47830836371475) (lf 47830836371475)) (lf 860233) (lf 139104664461493) (lf 786462)) (node (lf 128104447402149) (lf 16309215443) (lf 8523817057) (lf 98962489475124)) (node (lf 1466419) (lf 6510338135) (lf 3309881) (lf 747682759421771784))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 1044920334828765192) (lf 9518673074317735018500) (lf 9518673074317735018500)) (lf 12282405043) (lf 1827031) (lf 3506491)) (node (node (lf 13490266249) (lf 1071953478740197424) (lf 13490266249) (lf 13490266249)) (lf 2056363) (lf 136904835899561) (lf 900827139535339566)) (node (node (lf 14429642887) (lf 9076897092324469669996) (lf 14429642887) (lf 14429642887)) (lf 4899512329) (lf 9298262528114529304756) (lf 783720904437121068)) (node (lf 128104447385737) (lf 7852433477) (lf 8389402689) (lf 12080382004))) (node (node (node (lf 2483134469) (lf 1071941932861472780) (lf 2483134469) (lf 2483134469)) (lf 93091568025198314593222676) (lf 1925315) (lf 3457357)) (node (node (lf 1171471) (lf 1071984265065775208) (lf 1171471) (lf 1171471)) (lf 4362592287) (lf 13429720636300764741676) (lf 1135017070347386952)) (node (lf 85837127663780156267462668) (lf 15772262603) (lf 140204310323415) (lf 14362673238)) (node (lf 59926672416805) (lf 712727) (lf 3326217) (lf 117654187327552))) (node (node (node (lf 2617319431) (lf 85222083723284) (lf 2617319431) (lf 2617319431)) (lf 93696104730989123407855638) (lf 16443580645) (lf 3244397)) (node (node (lf 1450127) (lf 882780298319167496) (lf 1450127) (lf 1450127)) (lf 1613893) (lf 1648378493627318318) (lf 94564442800156)) (node (lf 95119098552453) (lf 130306960629957) (lf 16712122612) (lf 918828888426643500)) (node (lf 26941189349415) (lf 1549304248285167688) (lf 3408159) (lf 13690994764))) (node (node (node (lf 1188989884648439812) (lf 1062939682415673380) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 1405189058262908980) (lf 974951) (lf 3383707)) (node (node (lf 1220629) (lf 7674638258362913259556) (lf 1220629) (lf 1220629)) (lf 179227241021446) (lf 136905641320661) (lf 900815587817930782)) (node (lf 100616656707719) (lf 130856783528078) (lf 1139548160517701820) (lf 7896107279136445759534)) (node (lf 8781505959783715651726) (lf 9224371956932425629850) (lf 3457325) (lf 17046683744)))) (node (node (node (node (lf 1597573) (lf 1107970729612066824) (lf 1597573) (lf 1597573)) (lf 16308920467) (lf 843877) (lf 3506497)) (node (node (lf 1155085) (lf 129752774836280) (lf 1155085) (lf 1155085)) (lf 4362575901) (lf 1049465172316979368) (lf 819754099167117364)) (node (lf 10134659209) (lf 57729796874249) (lf 113038991888536552793096246) (lf 900815594260594734)) (node (lf 1044931881915957384) (lf 117112149942421) (lf 3195139) (lf 116560447045686))) (node (node (node (lf 4630814725) (lf 747682759824424974) (lf 4630814725) (lf 4630814725)) (lf 1098981675319574676) (lf 8929278100447367282850) (lf 3178841)) (node (node (lf 1215997189164187654) (lf 1099008061853302892) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 4228243487) (lf 139104127590605) (lf 963886881576763476)) (node (lf 303139) (lf 1679437) (lf 2039929) (lf 7527055302971760164908)) (node (lf 90673421238059478307651620) (lf 1108007568553951382) (lf 3162383) (lf 138546787385408))) (node (node (node (lf 122887) (lf 1071941933398343700) (lf 122887) (lf 122887)) (lf 105015642742935) (lf 15906676933) (lf 3285391)) (node (node (lf 1712269) (lf 8560172030501967134728) (lf 1712269) (lf 1712269)) (lf 11953940565910847266820) (lf 17114718439) (lf 524316)) (node (lf 99517413499013) (lf 8707800064226900869260) (lf 1024123) (lf 116559775957036)) (node (lf 25841409253391) (lf 1007711) (lf 3178789) (lf 14227865684))) (node (node (node (lf 145140366778372) (lf 792724804284579878) (lf 145140366778372) (lf 145140366778372)) (lf 417835) (lf 16577798375) (lf 94569275613228)) (node (node (lf 12147925139) (lf 9002947946860493013028) (lf 12147925139) (lf 12147925139)) (lf 5436416069) (lf 139104933028069) (lf 12214255646)) (node (lf 6715398561535624495238) (lf 14027432137) (lf 1148555360443678942) (lf 117659421818926)) (node (lf 167130062790702) (lf 6241755165) (lf 3244337) (lf 129752774959212)))) (node (node (node (node (lf 1204363) (lf 738675560435449868) (lf 1204363) (lf 1204363)) (lf 29140480991253) (lf 13060808272824844976162) (lf 3293509)) (node (node (lf 9887797121270128132100) (lf 1062957274601717828) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 4094009373) (lf 15906726059) (lf 524323)) (node (lf 1269787) (lf 128106595131529) (lf 140204444672231) (lf 116559507521600)) (node (lf 11611234443) (lf 990909030104334484) (lf 3293443) (lf 136351656640566))) (node (node (node (lf 10000375941) (lf 1044920335231418382) (lf 10000375941) (lf 10000375941)) (lf 1499191) (lf 7047258181) (lf 3514795)) (node (node (lf 1171591) (lf 1130538762238869612) (lf 1171591) (lf 1171591)) (lf 17114325175) (lf 1135037413930598604) (lf 1597536)) (node (lf 1400995) (lf 59928551661581) (lf 8121131113) (lf 98967589650476)) (node (lf 130303739076749) (lf 6510272597) (lf 3211543) (lf 17046683712))) (node (node (node (lf 10134560903) (lf 792718756635082774) (lf 10134560903) (lf 10134560903)) (lf 1107989974220161174) (lf 15369543845) (lf 3309943)) (node (node (lf 1712305) (lf 7674584203072756809742) (lf 1712305) (lf 1712305)) (lf 117111478853765) (lf 1990771) (lf 14362001436)) (node (lf 8412526037914533249156) (lf 16040730767) (lf 2056435) (lf 138550008840236)) (node (lf 91277957943850287122169894) (lf 2056413) (lf 3326245) (lf 139652204838996))) (node (node (node (lf 13490004103) (lf 1062940781927301158) (lf 13490004103) (lf 13490004103)) (lf 1548459) (lf 16577781927) (lf 1597608)) (node (node (lf 14295670933) (lf 9076861030542101807152) (lf 14295670933) (lf 14295670933)) (lf 663625) (lf 136905641205941) (lf 139646432968734)) (node (lf 8486322024707295297670) (lf 14430150867) (lf 9408965512754617893054) (lf 138550143057966)) (node (lf 11879702697) (lf 16980353229) (lf 3359031) (lf 698139315229851656)))) (node (node (node (node (lf 1409359877) (lf 882790748511567884) (lf 1409359877) (lf 1409359877)) (lf 64325255864341) (lf 1876131) (lf 3227975)) (node (node (lf 13758472325) (lf 1044949473161969744) (lf 13758472325) (lf 13758472325)) (lf 16980091061) (lf 1941613) (lf 918844280247222307)) (node (lf 1269899) (lf 1044949476249731208) (lf 136905775440055) (lf 1117002670025932872)) (node (lf 26941055131685) (lf 1098999269653250196) (lf 3211529) (lf 13690830912))) (node (node (node (lf 13221666949) (lf 1098963530759962638) (lf 13221666949) (lf 13221666949)) (lf 65424767508503) (lf 7852564549) (lf 3211625)) (node (node (lf 14026924173) (lf 7674584199774221926408) (lf 14026924173) (lf 14026924173)) (lf 11806208975238779568176) (lf 1135037413527748780) (lf 17046986878)) (node (lf 10773132750418740527108) (lf 112713566560397) (lf 991289) (lf 7527172396562072010796)) (node (lf 8707709976289488486540) (lf 8120967255) (lf 3440925) (lf 138551887888456))) (node (node (node (lf 11208417415) (lf 792723704772952100) (lf 11208417415) (lf 11208417415)) (lf 66524279136309) (lf 860263) (lf 3375485)) (node (node (lf 82814444134824463330082835) (lf 9076861015148939018260) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8412634141899923931268) (lf 2007157) (lf 16912449564)) (node (lf 10847144912192639614982) (lf 122059750981774) (lf 139104664527069) (lf 95663954591790)) (node (lf 131403384971431) (lf 1826971) (lf 3309863) (lf 138552827412566))) (node (node (node (lf 11342520453) (lf 882802294390292528) (lf 11342520453) (lf 11342520453)) (lf 1564827) (lf 1621361843598311496) (lf 918828892922937388)) (node (node (lf 47832447049751) (lf 9076861041537218084932) (lf 47832447049751) (lf 47832447049751)) (lf 598025) (lf 139104664330421) (lf 138546787385374)) (node (lf 97318121824393) (lf 14430134419) (lf 8523817025) (lf 12080119860)) (node (lf 3691421747) (lf 8523620447) (lf 3359035) (lf 792718755695558664))))))
set_option maxRecDepth 524288 in
private def p16955 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8dc47788eb02ea114c1608035010e0b824c7c111117d261647083a7130925de249842e924300b44a6892112ed26264cd847a92ef10dc4c844db804601aa1c8c91d057d039626d83e701ca0e0a1c7c391071d057e098815e84a3017c09a825112ed169622f82e684d309a42d245fd82622662134c6350bfa09a2473c461075114d621a853512fd22fe45f804902020c0422f88e705cd25ee4bd85a691db134c2bb48e782020c0430d865b0b3a01b22f6c43308f50d9603281a90b4a07b431a85f0820323b408082ff117e23a41b284710bd90d9647488ed02020bc447582ed05fe22fc1b285ed8bda23921eec32507cd0d962248183091d0d861b083dd06c9235e05785af8cb616ba326c6550c9919460d4843b066e27622f6c5ed08d6014c1d38985132517fe26385e10c1219420bbc6670bfe09c2080c10102ed0ea609889b482030ea402c88e508d623a402b88e10476010c08048d3888a01ba2c7c40f05cd0ea645f80430b1e017c472810d11b6007c4e6423f875208fc4c7458f91c222fc1d3804300da26842d3439f847626e20bbc177117e23b4088858e87370e6c1e9839e8b6f014c473458f91c2163c47288e9047611ac0288101874e0ba4310864f0b72040406d89928b1f23842388183026a05d411b80510226032c06088db11a6235c1d380db004a04042db85b90cba193c2c786211312105417449dd85820b824ebc0af0b62187a4e8c3e107ba0eaa32bc13108d608ec4eb815e8bdb044447045d98bda1762287c2c100762742209c413081e0ea44c6823f0c46195c28748e791ce26b24edc32506c511a6098846891cf239c31149d98922129a4ebc5e10c1218944eac3a705d124f606d810083b7076c49e499f8846109400c4243848626344dc899f0c45274e024806a93a30d2c16f49cf880e0f9a4e6c95912d9272e24889c988c6131a4e3c46305cd26864d082e4938b14bc13449c38a2210ba4e0c049135909a615e8268937f103c4b846578c6a195a4d9c13502e926be2cf806692df005c052446988d225ba037c493097501b6036800100dd09ae15e826a82ef05dc4d748e7847a18d42ef89b882ef23b44748471026a012403685a70b4a182431a86250be226cc0ba88e702ed26ce4d689b311e126f6235897092c716f42e341ef8b4a18d42f881ee8c27258c30949bb80460eca4dcc13108d6057a4dbc46712e1239e0c081c511ce07be15e81ee92cf04c411d896700d926d60e4815c936709444d588e0936304c4235815f05d208dc1d0852c935f2394024806d0b4e1824312896c935b119c1d282e893570e9c17249a983ba24f24d3c53d08f92696321806a9347167403546438b4e1824321847a93431824312499f8c6a177a4cec43308f9266e17389530c7926660e5815c876710fc1c382ce87630ec41ed83b2932f0ddc1d7499589b2114c21749938226236a4c8c389059d263e4c6898f020124561608914931f08d4310498d88ce0ea4174498b80921904035825b8c6a169212cc25904f6096a4c4c04b0112001a015c12f0055261e2ed85b18caa16c24c2c13101b608ec0af81010bba08d632785b8846308d413a82309307101c1d5492b857224aa4c0c3130892122a1ebc3d707a20adc2b944bf864a0d7a25ec4bf083612f22f3c6530bcd25fe22f847c871f0e3c1f3497d856a094a4bdc6090c8525e632d861b05cd05060978027035605024bbc47702ed17e632c85f892eb04dc0cb801892e70b9c4ab806c92e301244ad496f847a057a4b6c46b05cd25ae13c8285037125a609a8475085d259e0af89658c7216722e8c0690ba2258e32e859e8bdf19542f7496188f605744afc6390c7917b632d85ec92bb254c314495b85ce256603489578c36196c2ce495588da12322c5c0070b9e196c2c549538cb6186a4a8c3d907ca0d324a7c12f0281136e2ab84da860710dc18182cc89b7136c1f3402b843610e40158142929b10dc182847c8a5713fc2b244eb8aaa10242958572879715542888572867713ec275842e86730ce41e5833a9297154c1fa84f10ad125263d687e70af61f922b3c3f70acd15d61958559081613242ba827d0939251e2a985650ace1364226842e85bb00fc16e4591800e16442c749458aaa14442b983db09b915de15c85769287112416d4941889605f4247493f8872050249ec13508e206040b9493b88b611fa319c3f306a116562ca8633078d15de2aa85768bf7193c2fd4939858204cc0208018926f0fcc1f3464b8cb6192a41ec83d10760f9a49ac5d70c7d24ce22b804105bd185e31a86168baf19742e845998b32175a046c11f011924c63278632925f15542ba492d826a05da07ac0f101ea0062495c5550816134c2ba49298c2a16b632a85ac8b6b193c2da46478caa191a493c5530acd249632e86128bcb198c2f24631878e184c32e8630924717d432c85be8ae315542b849218c26197431f4139826e04e4144491f832a06fa48ec60d0b7b198c2de491b828a0a740dc45f38cc617ca161c2c3058a0f9a48cc207032a0a74144491782320fc4091491588a60b8231cc65b0bb116362c68639082d17ae32985ea8bd3199c2f4491381c20062488c377073119863318660921f182c2e2c6670b89173631b85cc8ccb199c332490d853a06ea2cdc59b0b850fae08c83eb051e048a485c49d050a0f9a484c32b06b9) (q (ReplayFast.packedGroup 6 0x23dc0f782e111e907be4ba88ff120a118c02588d103de22dc459805d130e23cc4d0c02112e1261e020858a868700ec1a14975920a118c02588d112db008c4b848d791e600e42c5c17d0b1517f623285fc83df07bc46c471f80d20db430185a083df23f402588d105f223dc482871f11aa07bc00d80030042008c47988ff0896235c2ce806d05da0c341a1890091af012c46881cd008a235a48fc21d123d07be17c88f7120a073402588d1008a07bc49a471f8096234417c88f7120a0734022801d01121c7c49ac04b00ca234248fc441028523b622188ec8b73012c4ad88d085f31c3c02588d105f2235400e8935120a118c4ad432781ee08ba18dc32709390be602588d1123e0be400d8021063623ca17cc9350096234417c88f512da16742dc806a92db2414232893512a616e417342f9926a241402588d103b623642dc82f8926b012c4688047008a23d40ed88d8923f060447a804b11a2011c0c288f3004216e44e645db8bb616722dcc04b11a216e417a803b11fd23c622488fe91d3181c173471f91ae1672387c04b05fe23421aac01d06a919562318049003a256a2dcc04b11a20bb417d82f50b710d5602282f8863706cc38f42f992b2236a0bfc2f908f505be2ed88f481ab009c0d2894e80e700b410d8142809f00bc1798143126a25fa025c04b11e60c6c48182fd0196013c0bd88f506aa035432a88f6809f013c02588f3006601cc0ab829d02dd01ce18d890305fa01cc02588f308aa05fa0b7c04f01aa247c0df831b12060bf4039804b11e600cc47b816f11ea1c3c1aa416f84fa0a0402c816f02e6095c211810312e91c3e0e4870e863701cc02588f306360bc417b88ff12020dc430d431b86aa012c4798187089601cc06a80cb11ee2354044894311e22412027c073009623cc01980c101a6032c46c890111aa013c17b831b1206061c38fc44b02a90c6e22f82e70b1e187c47f860311d2186a0bfc903120e14dc2a4871e80e7261c0bf808500e60bb402588f30066035447b88b711660da418d858b11ea19541aac0c111b105fe17683171206117c06088d9009e0b9c303864106aa11fa025c0c1009625b206dc377139d012e06588d9009604bc06a88f711aa009c0d280890226237c06d817f11f9266601784431322086c30c85990285261e06989008b73240447f84490685162e238844b136605cc0ab85b902a905fe10d858b027d035606a898711ea030c0bf499588ae05524c3c11111c6044c46f898701862364026846b00a20e9c3108235127a08ec47e45958b2a18824c9c5d70c7e269a4c7c2f111fd261e17b80d51201261620389da92db044447143558a8223f21a7c34f07aa0d52170c46b00a6072c1704623805a188a326c1e10c99014602889d492c31394217495d865e12da2c7c0290666163a314c5e70b65163e1b6862b0c5224944a9858e9287013c46d81cd13ad2506103822a927f066c217417f80b205fc0ee836092670f7c1f2835e925310ec04480290352025c49482cc924311b4222848c8c470e2416545db92a6196a29cc4930c45131e4ae836c887f10d429c847c882310fc167417582ea176c20884c68caf072432b4919881e0b32240c325069911fe240840f08fd2456227823e92170e4c48a43c9881a0f22478c46d091d23be0c18471091d0ca6194808c91db0ccc166458f8b1e0b32475c445091d23a6197836c91cf013447348e588c20572470c43708f5199e2a684d90a950b86170865a8cc7113c16f465d84a2152a32cc3db07c20d7a32bc0af130e057232ac04f0c4b196c23581c905c31894170815c83bb0774326c47502e516d61e88654800f16d400344c78c9a131a32ac3d506bd194e02989b081cb0b0c072417588c205d2209c051082518ee02986568c6b1564485434385820d0a29ac2fd0a6918b602288e68c4f011c1d4462385822652121c05304850e7e029839e8c1304bc49f452b8aa614aa091c119024504a608d8128825b046c096455d8a9e157209fc12f027d050e0978142824b046409241278232049a090c119024104ae08d812a82bb04c40ae456d8aa215b22d3c6090b4d165e31a85968c0f18d431146058ca6189a06fc65901bd17d632c85f48b27198c2c945f78cce17da301c6550c5916ae32e85aa882f18ec20b42718c0e09c2300c60304e116ce30282708b27180413840df8b66037a003c593000d165e2cb800691b7013c4e348bf80a626e23c5c2ff1381050621e81408cb7014c4b645678aa6159a16ec2c105b9193e16089428c6f11c44a044dd8aae13722b7c5550add15ce2aa857282e704d40b94171826a05c20acc13302b1055e099815682a704cc0a94155826605520b7c13502dd0b8e16082e2893b156424e45658aa615922b1c5530ac515862a9856087070b141c145698aa615a216fc2c105bd0b6e16082da8c5f102c47641db80ba076a275c2b709d5186e160893286870d0c16f41c3860a2482080c8bf022223840288100837b06f413b81c28bc316043c545c3811202ba287c44f0a1d16e615a89188717170c13886370c0d0b8630485e0820322fc0898100847f0c941a841758262072c4b0410191b6040422f88e902ea23944c7898482eb0404474854105fa236c22f88bf026a01644c788e101b60e9c11f82e911e2186c31084770cb6193c31785b9078e24f41c2838b0712) (ReplayFast.packedGroup 6 0x23441ab890105f603c4034408b83de00440ef804b11a20d5c48082fb01e2038c070859f0b3a24942eb89530cb60b9c47a840f030205f447b88f311fa0354010891f129e050c46a8907033a086c04588df006e242c47f824d859a0cbc05241df81e2038c07080110096234417681df058209342cf859d0bae254c32d82e705ca23d420783a7026a01740c0817d11c623dc47988fd01aa00840a188d50436022c01d891311bd093617689b4847711ac0ae41df8096234447f802301c6038417680f1002207bc1ab890100d225c42cf840f08d624942eb82cd11ea0cbc199817d11aa23cc47e808b129e01cc0ce88df006e02920d9c5d101a903c6025804911a1038e02588d10092240c22f804b11a20c0411d801b004623fc00f88df003a2354173804b11a2240c180845f0c0e19040ef88f308ae240c070801103de012c45b88b311fa10fc483822902b206cc0c7805d01160b04099801901c603c44d38349067e0d6c1f3423b80962344481830108be16e20afc4390042167c2ce85d70c7218240a188e50526064c0af41df8096234448181d18602117c4d0416f804217444d4415f88c2011c472815f03fe0aac0ec85eb0b6503860e8804b11a20384479802102dd074602588d10602240c0f7846d11e103860f7804b11a203841768301120611b4225848e81c3012c46880e111be007c0b7c1ef002204344de88f482630e3420840e183de074402588d10022043447a8047026203840b7859d03be01aa0b7c1ef002204340b741df8046007447f88d5011624e20e8c01100b6012c46881d112060c04098c1ef0022043409888f483a307bc008810d11ea016c47180090896055c10888fd073e08ec2ee85fb04ce14bc4aa410d80ba193204ac4610a822532008c09503be004447a810d026323f431d88e2812b02544c740df8872008423080450b3e16742eb86390c12050c31688e502be07fc14981cf03a205dc2f181b0812b025446a813112060b8448082f701bd04c602588d10622037e4da801111ea012c46888d9008a167431c81311206118406f41318b3a254c04a88d5002223d4170890105ee196a04ac1df007e004447a88d90096234404a890308c204c44858907086a0c4429b834312f611f2098c01111ea012c46880951206118446c82ed0686167431c804501bf057c47e801111ea077c11d810d11c5025646c804b11a2007400888f5008a11ac17f809512b2093204ac1df0096234417f801111ea11ac22488d90112007401f80e70262011445888b505be0cbc1a1859f0b3a16ac2c8863912a6025c04a815d117e01441748297039e074410283a301be180224dc01f060e264209fc21b027d077e0ef88de8653115c4d8424f84b601920efc04b11a2007c46c804503be1c3c03541df8e1e16744a980110cb623d2008c9751206012c46888d909b623dc0f78475008a077c471801111fe23f412788f30c6e0bb449d806c849f012c4688449008a0084127821b126a087446f859d120e0e4c01f895313ba0bb44d540118096234446c80450046004448380650b3e249418383b28023012c468802303be25d448188d909b623dc0f78475008a0bc4033859f0bae23f424d817d11e6093c02588d10046236402284db11ee25d448182f100ce167c49281df0bae126c0be88f308860b3419788fd01aa23544a7819d0436237c19480370022029224dc04b03de11d422382c7091e04544dc88f30886035418e80cf11a910c60be8156865325d448188b711660ca422188d68653084402588d100462364022897512060bc4033859f0bae249445b88b3059e0b341c2832f1322237c01b858b11e6253c0ce896f01f1077e4ba890311b2136c47b81ef08ea017c47e81df136605f4479824f0436043446f424f80962344010804500ca167c2eb891f120e111c2d185fb0b3a254c0a1840f049a122c297826a849b012c46880450499077e02588d112ea240c47e805f11b207bc23a8045116e22cc11b81df049e23cc225858b02fa006c4aa80650a5e168c2fd8266849f012c4688045004201942cf859d0b46175c4a985fb0286099c20784310a5e122c126c2ed05cd077e126824f03de11d445b88b306520a240ef849b09aa261e20585728653040c11b804b11a2136c47b8975120623f446c804503de0ca447f802300ca168c2fd810d11be087c10d890711e6111c0be89c512a90ca613b821112ea240c47e805f026a22dc45982c10892261c479821d0436241c46f803f0726270400c832905c5270601b80f892eb012c468897500da096c320853d12ea11fa4dcc03d08aa08a40ab49b5809601b446849a9887203524d3c45700820b8a49dc59d12a626aa482c25b0c8211fa2d2c45f0602008421c89a489b707bc23a88d90b4a240c4d4818100be238c47884db0b3a254c02588d111b201144d548f18096234417682f511e2123a2d2c8d9009623442d2831109b7012c46880450686235426d88f3004201aa26dc04b11a205e40d9803902aa115c26d88fe8b4b012c46888d9008a16744a9804b11a20c042d24343803a011403441ef80962344024834303de240c48289a70c7a14f449d49b1808227724d3c953068624140f7890308b60b9a4c4c01d08b626924bac04b062223421a1c04b11a207bc188890285f3116c4c442e188920c4c1a141ef8096234417f890505f2))) (q (q (ReplayFast.packedGroup 6 0x12940f885df04f20a140df85870ea504be1848279050a06fc026808502e6177c1ec83df07ca0f8c31a801b102e1fcc21e894f0b9e18e40978819008e17f2097c491102e10f400d894f0bae18fc2e7812f001a003c13c8283094e208c238881d08c6163426b842f088e20a4116821d0e6d129e22d831108f5119613c8285037e1c32184c279050a06fc026808502e6177c1848817087a00d4248801b129e174c32384a70662031440881cd00fe1c1a184c3d907ca013401a835304f20a140df808502e612442ef8309087a05042e986470bde1944253833108ca031441a4465839a07b2184c03510c605ee19b807b0e1505ce2ef83e507b2209c434817302f6202c01a8353061222620bdc827003605042e985d50b5a05ea184c3370e1505ee12d817b0192011441d417b82f6209a0b9c43d104e006c0a085d504b6185c0b9803502fe202a0bdc8a3066a05ea0bfc04900c905ee04b800500c905ce413801b11320cdc16682f500fe202a042c04d04f20a140df83e5023a0f641f1811f127200f41a980851132209c427833703521b14385814b0e6a057607583970e8902161ec83e5023e047449c8353009a00cc13c8285037e12440ae817b103e1fcc21d8085103205cc238882305ea012417c417b83521c320aec03d0066047c08e89390036052c0bd81a902fe200c18488710396119402381ed0bb20572184c11f023a24e40be889508b60c444c585ec82ff06a419b843b0ca21cbc36287350c92072c30b82cd05a203ac42187f702fa0c24425417b892200cc08f811d1272207c3f9843b010a20640be882308b618b2042c1cb08ca011c2ff815c809b09e414281bf023a09fc08f804d02fe04cc09d89390cf2021400c862502f606a43268827103207940e5868c82f70f641f28353050a09fc41288ad112e05ec0f2887703961a24049866882f7118c014817b02fa202445282f5009201a44bd88e08c4b09e414281bf0c4905fe13c8285037e05fc2ef8625823a047c34045df8bbe18bc41245df834a06a443343a9875207340e4887887530f941ef83d907c620bc0e5883c82ff09e414281bf07ca0f64442817f1035013613c8285037e0f941ec804d110a206c042817f8bbe217c0d5811d023e0ea419a8337110221fc1608019026a107c16f83150626062c33740859036221413c8285037e0f9408e83d9023e04cc49c867900320d4c43f8337087600a40bf86a1059a021430c87ff0307169c4e9417f85e60bd444181870ffd013613c8285037e0f9408e827f07b2047c0c1817f0cfa078c34289390cf20d4c31888191022207c026862505e60bd441181870fe518c60d486f70c611a1613f8279050a06fc0c1867d03c605fc1f2811d07b2047c35681a90d0a18c400c82c106a61bde1d4833710e2072441a46ad9032204440b81c9034e18c2342c279050a06fc0bf81a90d051a06342867e8cf3047408f86788cfb05fc13c8285037e060c1f283d906ae0d441ab811d023e19f40d483a906620cd4160893910e60064080846b00a6107c0a082df0b9e0bb44bc467d86ae047408f867d102e069c1d48331058219fe34180188cfb0d5c08e811f026624e400c83310d5919ee4b280688cf30554099841d00310ea608e811f0cfe1a0400c433187520cd4198881e8753208419b889282ff09e414281bf0306047408f887702fe00641d4889708d620940998867034a19bc013841f0cf20b7c1768971010a202233cc3e507b2177e1b88350875309e414281bf10ee04cc4338825034a0f941ec82c700960d4c2e7867f0c720ccc450846b00a60ea20bfc279050a06fc0c18877104a0f941ec82c106a6225c014846b00a605fc43381a508861a044a783330b9e228431c83a987520d5c41c417f90ee11ac1608897005210740aa817f114a061c40482f512e105fe43b805308d60b0444b82f3086e19e4474846b0bbe1904473817f10720314450467988f2063a0c1c11d023e04d400c82c1083a19e441288970052060c433815502f605f44048671914a0c24331c45f12e1060e16088970052069433d88a50582225c22181a5005219c40c1880905ea198a33dc2c1112e0bcc304867d0ce21754042825b13a6202233cc64d034e1a12331c0490365193620e82c10c9a06a4342464d903e205c21d815502f605f43f9882300460c24024863b88be2692318c11d023e19ec33c80188c5f069c40b462d823e047449c881f003600cc3f98309131611ea300c25b13a514ae1fa829f0a5516561d285951359177604981248b730b141d645b3889e11341ca45598ab2126624c83e68b170ddc1cb41598452056222ac4ed09fa10ba1ffc3ff08021bda1d1c28d03d60e8a0acc45502b1136e0b1818888af146420485728823146431743a3832606c21cfc4e304450e3e0cf822086b713cc2b2408d865a02cc046425982b6142412c409d813a0d6a1c6c19503ea02e426982b903cd0d6e04c801886b307e40a281888693113c4ee433f8bf21722170c47502e1099e0a2822c83df0ddc1d641df850206ea0a1c1b9033212da078c37701c70e641ca803f0cc503860b081e28117011c17f846b00d6255c174404b88860352016c389005a18c41674045808a0192008c1df01c600440f7804b11a222dc459835b06b2022c00d80210046007c47988ff11be112c1c789dc8117022c0f780110096) (ReplayFast.packedGroup 6 0x4cc42f831310fe110c08586110599057609a886f0266217c13c8285037210a4222811d04fe0f6414184b9091615942a184f109e621f412a888b01f208f4422821b0d1d05062788564821704d4437805308d6047431c895300a20ba442b83a1021608dc45f413f823a047c4cf40c5860e167c2ce892512a626ec3c588890a86222a03dc36f091d0136026887f00360114222828504f201ec24980c50ffe00cc01881b910be211425d844307120cbc16886190b3201cc43e40c580f611b40228445001a003c249842f009a21fc00d830713a601f602483070b3e16744928953137626b444484d9111501ee026887f0036206c03d87ff060e01f44408333018a21140428622818b0c1c00d803d10be0214476407d809a21fc03d87ff060e221c40d80c906aa20c203dc04d10fe011422283d907c600c44228397071201f418c88ef110e0a1413f886f03ca031441881d300f61c4203ec04d10fe00c4422838907c60f641cb881b11022544199807b0e410136022881b050a09e402081b9006a1ffc00d807d009a11c4237886f11160e94045407d806a1ffc22282ed05aa19540378886809b00d43ff803f07b20f8c02683411302193c25e84f107310136440830d00da16843018881081a1b4c3a1809306d501160268045110a206c03e887f006a1ffc17f80350ffe010442f801b02e6050203ec04510362214026801b087601f40d5885f006600f43ff8845060e126c042c1830c3101f61ec83e5058e0d4c022881b110a0cdc0268279050a06fc03e803d108a0b1c0f8407d87b20f941638353008a206c4428337009a006c13c8285037e01f43ff885f066e10ec0a085d50c2e0c1c166407d90be00c4422807d043621f203ec27905060872022c04d04f20a140df83e507b20114412808506a6225c09f88090066177c03e815d10720314450833305de1cfa0aec0d3014e24ca09fc04504f20a140df804d010a225c412801b0ce2225c17a889701aa219c225817f0b3a168c4a985fb0cb621dc0be847102a626cc108888f025f08dc15e826481ab012c2ea825b05ea274a042c01b008200d401f85df10ce2024426817f0b3e175c09f888e808b013403c8279050a06fc0268085008a03540d48269025e093c19b81ed100610f401f81410bae18fc0ae880708be0bf423d415d865e0f641f1864f02ba0e62127c045010a013413c8285037e0354134812f0352006c12781ed0282069e2e985ad034e0bce0448096849f0f941ec82c705e20d4c39f412f809a011413c8285037e035413483e507b2093c163833706a604ba127c2ed03da200c21e8313100e117c4c98140825f0bb40268085008a09e414281bf01aa09a40d483570fea04bc1274269835209e414281bf07ca0f641a88805066a10343a3424f8d8a09e414181ed100604ec01f87f705ae1d14075821d84561cd20d3c3570fe9035600d83e507b21fcc01a803300620d4c40f85df102e035441181a70662204c40f81f187b20f8c1cb83890e89069e409881f07b20f8c18c839705e20e243dc40d5887618242eb863f05e6117c23d4045808a013417f801b009201a42cf89250bae069c40b843d01a9069e08e811f127200f40f840d58bbe253c40b4045810a013400d804501aa069c10e8357106d08760248433060218ea0d3c0490036069c10e8895008221940a0824f0ba9087617a812e834f10cc180845f0c860d0a0bdc965068505ce30085d481ab0f941ec8351008a06a40268279050a06fc3a48049066a0cc444f80410b4a0402022c045009a10f406a85d504b605ca0aec32f0c9e11b413c83df04fe26042a1894b0ae61d5c39e857b0eb101160d4804d003609e414281bf07ca04741ec83e3023e01140bd81a7127200f4225814b06a608740ae8337111a21c402380650b3a18e4234889d09b2150c1cb850482bb09e41ec89270d8a1cd41ec83e302ba1cd413f82831092211c134874b0a06097c26c82550e7109a624483070e7d08761ec83e506a609e41f18569073a087439a86c50e9a1d1410fc4e301d6214210ec337111a226c424821f0e6d069e031818882f706a42324045835209e414281bf0e1a021423681a900c6013400d800f07b20f8c0be81a7105a03640bd8089008a167c2d58097065e0cdc431803f08920c4c4c0864f12d2139c1cc41a782e616841ab860302020cd417d836c82f705ec042846d0352018c026801b105a036404480450b3e16ac04b833710c626040d384cd1259011600d8044834f14bc11b826902e505ee0bd817d10c105ee042811d023e043443089390c6e0bb4419888d025f0cdc4944085810a013400d812f02f607b40d3843d129e173c325821d101600d444c421d838a272a0bdc279050a06fc0e283e507b20b1c1a9821d061212440bd87f30ca2191432589c882f70f641f282c706a600cc2ef817b102d0c26405803310d1087621d801b034e253c2e7864b1396209c0bd880a83db07b402080350ff507b6401803310c504be04281c5009a04bc042804d007a047c08e8939038a006c02481ed06ca0bd440f41ed823e047449c80690b3e168449285ef03da06a40f8c81f102610ec24d412f8036177c0f685f104b605fa042c085061204bc3fd804d0bbe21840b985a10bde0af40f84173803605fa097c12f04f20a140df804d010a05cc24885df087a05042e986470bde)) (q (ReplayFast.packedGroup 6 0xf941ef80c106bd00160138005100a0124042802b104200cc01e83e507be0d741af8067137a21cc04b81ed0201019e013800505fe2012002c045005600cc013803d07ca0a1408e827907be047c002832f00ce02141ae835f11a606e449c82ff012e03a419989bd10e103a64de8818810b047408f817f1272060a033c005065e00ac0198027007a01141f28285023a09e41ef811f0fe60ccc40189390372019a002c045005600cc013803d07ca04741ec811f010a1fcc07487fb12720d34401809511a60674002409782fa0432002c2ef00520db42c7862b000a16ac04b40e9810a009c1f283df06ba09e4142813b03721fcc01581a5008a00cc013803d088a047408f849308da234c25c895101d20b040a782d50cfd053e0c4848e810b0bfc0428049023a047c0a788171272060c0a9881e829f0124010871e810b00ac042801d009207b2042c02b004e00cc01e8045050a09e404281b900920074222865500d221a42ce849311a6254c0a74085898e009c0158033007a012408f811d1272007404281f10cb60b9c48c887083e3047c08e8939063a18da0a7c4b912a203a432d885c81d30b04236811d04f20f6408f813512d2006416a81730915019e469835c807b0f9408e83d9023e208c403889f003a0bec02481f100ce0694432813312720d3418f88950da21a7c3508091003200f442589af124a164407482ca80cf208c403889f03e2012417d801d07ca04741ec811f043a21940998939069a0c7c44a86d10e7e1a8400c803d029e212c3c080eb00ce184c165421d80920bec00e81ec83e3012417d801d023a047c1998895127221940f6c9bf0365074e27284dc834f01a44b285fc82e713942b240278192009c0b94187903221e4020882e83070074011881e82e70f941ef836682af22e446d883e81ab118c4b840ad903a22344308049088606ca03dc82b113a012c436402780560114249807b009a0354222806f09720cbc0ab80ad02e61fcc3fd8803034a012c01381a682e70bfc0b9417f8042007440b4173808a1114037836f008a124c222806f0972055c09a846d04f20f64245856509721394352842e815b11b40be80ac82af11b413c83df04fe0f640ab836f091615942a1857281ab011403d804d006600ac4118807112a00740b980d510c905ce403817300921144037832f009a22540a9c0690b3e24944df82cc815b04cc13c83d90cf2054c00784550ac901ee019828504f206e40bf807b104605cc00e8183009202b403481c50b3a0d5c2d785c3106d060e4db88aa815b007402480690b3a16bc4a9859f06ae20dc4b882e50cb60224056841510ea164412880fd10b101ee2368045092609e414281b908a204cc1ef827f07b201ec0c1857302ae18dc1b784b70aca1394279842f001e10c20c1c3df08da1144249827f091a05f42b98157850a09fc26a835703c501ee236804504f20a140dc845100f60dcc245407b88da01142498279050a06e42288173023e047449c813307b20f8c2a183950aca12dc0c1801902ae246c03d4157823a055c07c84890d461a9c348821f0cd5060e236814700f505fe0158033008a09e414281b908a205cc08f811d127204cc1ec83e31006201c0bf8183003200f40a387f7072e0e2440082bd0e2d060e08f811d127211b422883df07c6060c2468187101e0eac1d286b0830f200c1ec83e30a860e5440683870ce5060e24488010a7e0af434e417f88da04cc142811d04fe047c2478637028e1ff41ab80190fea078c0e4868682e7047c08e893905fe0bc4401403385fa00ca032c59f00c90136227804c827f0744431410b83a2205a04ac3e507be0d72020c089128500ce015811d023e00cc02087f3100624e43fd89a90bae18fc29e847e808314f404a8041103d025608e811f1272010440b8021131611fa020c905008101361a0806e808300744e94033805614f40194035806a11d4239887a806b22ec23b8878806710dc08e845f08fa070c31f8641124a175c12d802d0fe61fdc014804b059e0ecc3fd8385101a00f411480f8805b008c4e9402b808a206c026888310fa150401687ff003a0c444e9859f04b624942eb864100560b0443f845f129900ae2a0802b10fe10dc1d98095129a0104444886f08b2116c445844d09b204d44bb88868057047408f89390056217c00c8439026a11f4230886e805b0134441887d0a82011409f802d026604d442f886f0872118423e810b0c7900b6026888310fa011409f80330a82047408f8019058221fc21b81130222211442b83a7005900ce01a8033006221fc42f8999108904fe182813f05da0c14185815d90fe2204029c44f00a504fe01a887e80831174298847c8057010401f885f00562112029c34105bd013640d83e5023a0f6408f804d02ba0064160887f00a622041a683331102103435440539036047c08e804d02ba0064160887f0052109c09f8045088a0a1413c82f100a606e442f84bb08860cbc16686190b4e034c4e987fe80a70b0443f82f1005210ac02983190ffe05cc024848d02fa21f4437806b0b6e1674445863912a6194a0b9c3190ffe0124160887f05e200a40b9405385e2123c2458637030e21bc3ff805302e70314035415d903604cc42f802704f20a140dc8429009a04fc022844502ba0bb425d832f02e6254418b87ff0092042c4d1417385da) (ReplayFast.packedGroup 6 0x16c02a82ff00ae018440c8855003a117c034859d12a60142030c005007a017402a82ff00ae016c021846100c2007440a896710390186230897080af00140218883104621d4453801d034d015601e8357000a00f402e805700aa208c04b887480ab00f402b80110926001402d805d0086004c00a827907b2117c4b882e70306007430f844f10420154301847300b3251c4ae836c80af0bec180889e80ab208c40a881910560c04121404b8926004c00a827907b201064a383df04fe15ca01ec005008600f422f830112e500f600280431106208c41b801d05fe01a42ce8639007a216402f887508d6189a01ec011110620dc411800505fe0104453849300860074034859d12a600f42288013002a018c13c83d901f6263403088ab08ea251c24983e507be12dc1b8835e807b00f40bf82ff0cc60014031818b02d6017c021817f00220bfc034859d12a6167c2eb801311062194411883710b2012c0d98041131a225422088a71156013e29c88a8809b20b446d8868808b0134441888708b625c201ec93312d600f438686c301260dc4391403f86de0d7a019c18710dd00be01c802e8063113c1608311026a047408f803f0032017c22f8853074e0144310893100620d241718341064500c61c28393078e14dc435402f88a206dc0aa402d819601c4002402784f20f6425e84bb089a1592008c03300ce228401388090632229402a88970022219c22182ed005a249431f897f0a82223a016c03300ce228401388090632229402a88970022219c221802f05da04741678991070a213401880f90422223c2a0804e804f012402a88970022219c017803305da01ac019806300aa0c8444b801110ce110c01782ed04f20f642cf859d124a254c4dd82cf0f1622bc1c288b3088e13642a180588023004400480390089004602a889700660bb403388a1004e229418c8809004601240168011137205f403585db10ed004601982ed004e229403388a106322024024802d109a015444b838900220f8c1ec8397089609e444780571166136402cc9270a01015e2998594802314bc2a18595002100b601388a50066019c450831910120bb402a8897115e26ec30c85a70059009e0998055112e00cc08e83df07b20f8c08f8057101201644578395070e02bc03b810f0032216c2dc8026815f0164457853700aa225c22f80ae80b300cc02b880908be015444b888f0a820164057c1c31099016604389b880af01540318479064200ca02ac06711420154067882480ab019c4508033062a202400e80490626229422f82ed12b500ce074803300ae20e402a80ae80af00cc074805910b6015c057405980ce228402c80d31011016602c80fb01d2029c031806080b300cc0748059015d00ce019889701d2002403388a1050a09e406188090192017402f883910b6035c0678885037e209400e83430112167c2ce895301fa058c07686e70dc607ac37840fd8e1226542ef40ed808603b42c8841512e103b607e82e48193019c45080ed019220e2076c8770186202423580671142035c0678885104a05ec31340c380ce034c450403381d200cc02c88090046030c44282f1008600241428279023e01a42cf89250bae03b4207845f059a2294197863710ce06ec4a780a50bbd03b6074803305e201644b688088067030c17880e901da2024011888510ee2024021846b0066216c02d88390cf6189a076c8770186221417880e9050a0f7c13f83e300aa015c41c81e310b60eb40e483a70ecd03a60228067019e2282061c06701ae2282022c0671142035c02240af85fe2022045c443005e17444a7406786d20f941ef835f00ce02f4412406786d2023c045883900ce030c057887700ba01140bc80ec80cf019c404801d01161fbc08b886701d222941878439021621dc023898900d205bc0af410b811620e4047805d018e0112076c05d03ba0252074c08b1072023c074887703b6017400240e9815e030e033830d101102be0338809012f011c00e89cc80cf022c41c808f00cd022e053836912650216202812c80cf01540618044809b0c04441403d8216208a014c005005202dc3fa4007800e03b2014c0a707ca0f7c1af8005007a1ff402f87f9074e0f7c1f183ad0fe61ffc142827900ce07140e6880b009a001402f87f30ffe010c1428279010a022c403817d03721fec0d280288117124c02f87f9074e010c00a82fd08be0b9430e86070bae19044d485350ff620342288969100213642a0880f082611f2042c4750926135402f87f9074e010c00a828307c60b8411b808505ca187431085d7046a24f43fb808b100e26a43fd8451137225a429284dc8117124c13f8283088a24844b4851504ad021617682fd0115019e002803d0ffa017c3fc83a707be0f8c1d687f30112010c033816302da021405785b10c3e0bac172845f05da022e4758806810b0e9c3f987ff050a09e4026c1bf101206a43a84029809a200c17887f9074e0f7c1f183ad0e8200a4469832080530cbc1a0880300520bc417985a90b5a254c30a891905d1019e002805f0ff20e9c1ef83e3075a019c40382fd06e61d9a033c3df07c6001402f83ad0ff20e9c36487f3050a09e41b983710c6e1da40dc80930e6100f600287ff08d61fcc04480430cad00ce1d3808a804f0e9c3574005800a034c013402b90ba239c4324027800a)))) (q (q (ReplayFast.packedGroup 6 0x1f628d898680f70824274822e80ef054427b823080e7102c497406d893e15d2035c3a300d3179c2e0405d850209dc142805c80cf082426e40638d6a1adc2174061841213a44a2405f83aa090409440538a52014a02ec139127e0a2202dc2a705461bb2004c33f0011016648782be80af16143f1405589a210ba029c525085d0146201812c809f132c18d404d81fe012e201812a808f03dc1cd4043829a0642020c207006900fe28a851f085d00ee0a281908073101c1b1402d864a00b201bc45b133900d614e826680670a5c0194029853e00a2011c29b00450086205802080670fbc2ee403187de0e442ee402f82c225f2016c9150699001e0448025000d00ae15a80e0805313cc2b14027853a077c116402387e20492010c4cf0a2e15ba00fc5190a8d007625a85668037132421740158a2e270a009c23903a9004619e834707cd0026125826d049100161f9832501b5000e1b784be800300040018932800300b400080cf0051000e000802d017a00a2000c2ff0012000c08e8005003a007c00a817f1026207403685a30bf6000407c8211045220a429d826a8003000400a8005003a007c4098183103a01b42d189310022000c0098821070a0e4c414853b0791005600880010006001402180138042008c08f801b0306218c1a28060800b00141f283df019e00ea002c00500220004001802b005e004c02d805d009201a42ce8953009226f417283a710a9004e002844508da124c1f2828507be09fc00981e309aa0d7c1b7804b096d004e0028013088a11b400a8493085e0a0c1f180311242009c26e84e909ca10c44b584b8804f004c222846d002a124c217827907b21444013894706de12da018c3e507be05f44b5803f11a500be02480690b4617ec2ce89530c720024001801100021114142827f005e079c018847112e2103c2318827036601340be843102e208440978890805700140008011005602540088001000a00ac02480690b3a18e40048003088a006c017803108e20124034859d12a618dc026859f0bae122c056891f02ae150c4db807a806300cc1d4823a805f001402e89bd008100ae0098015088a0a1413f849308da10bc247848b00561354013835702c6078a015c3df04fe0f2a013c3e507be00c426a4009800600040088009004e00ac0178039110e011c00280370069011e013804387ca0f7c01dc0bd06bd00e6008802f0006002406a403788de004c00a8881088a09e41ec8493085e122c4a38511081a2522017c01d005e206a01ac9b7111500ae01388810022000c004804900021114031827907b20c74160802b000a206c009801d0caa01a44db88870b42222c249846d0c060162018c0bb06bd00ae00880030012012408f802f069602940ce81b710be01a42cf85d7137e253a013c011000600240248001088a047c00d887f00560d14052819d036e009a015c02300920f7c1f1800500d226dc2ce80c500fa222c31c895308de194c246886f02ce017c1d6852c80370c4c029400985da0bd417d815c8007002400280390076006c00182ff0062012401a8037008601ac015859d12a60132021c0d5113100de0048005006e006c06a884e806b0354448402b8ba200aa018c009001f02f4002400385fe0044000803508e20f7c1f28009000a00c40f0800f088a0d7c1a2806f009206742608039006e00ec00d801100d225c42cf840f08ce24942eb894f10c6000c4204035806a0024002801100020a1413f804308da00c4022c0b903c5010e0048005007621c417a801b0083035443c403d87be09fc497403585fe006c4de4031801a003c222827907b2124c26a8041096e028c25c402b888601ca000c0010622000401e801105da143c17a88948003000401e8883005622540118011023e01240188865036e00e4052832f02a500c6024802b112a00c401b884b0886012401180690b3e24944c84031805622542218023023e01a4045859f033a2494126402b8022047408f82c100760d2c28780a5033a06dc4328021005621d409a80190086017402f8069106e21642cf859d0bae254c4a788db131a110445388ab006a013a015c02100c6011c034859f0b3a175c31c894f081e189c41b80bf0645009e045885e800704c4434886d10d6124c26c844d12d1000601e80630022000c24980270cc6000400d80230042007c22f802b06d200c41a5813f109206dc0ac889b111a266c21f4031823e02940db804510c500ae0318011023e014402b80a5036e218c420844f05c60e4c018886b0056257c29a40458646143a013c011009200bc034859f124a175c0228027065e0d141a58881060621fa022c011033a06dc304885e805f047c02a4003807a00bc02280030cc5015e028811f00ae029405f81b7020101461a2834b1125000e09a8011023a047c000801b0006008c010801f00ce250c02b805d00320b0409f8849036e0564028889a80cf047c44c806710d1015e08f883500ce20b2022c03d0022047c0228055803601da017c03d0022047c017846100aa015c4b880778046008443f885f00cf0d2c030c1b7014901560178461007a015402bc01b12e1015602a87f1008e023c0088117023e02541a280a5017e06dc41d88690042037c034405588c2011c0e581750bf900be01e80630022074442e818f005d014621a82f8807b0014021803d00ba) (q (ReplayFast.packedGroup 6 0x12ea035c09300d600ca143c429083e12041fb84b884fb1af42c3869884530ddc2038228843b0de410e4039898200e2022c2b5008909961fa826484170a7c105405d84fa01720aec29702b906e615881b883170a4c0c54127852e049a009c2ab002502562a98094808b07dc0224151888a0542029c2b700a50176143805c800b0dc44998004833710242bb819b04b100e6192837100710a5620482590ae5016615380590099070615081c0850b0974018426b84d61a62141c28f07de048a138c1eb057d09b60f5803084d7160435f42698b121ae209ac081026904c62868130829f07fc0a742678852107c0a0816d054212ea132c4f11221061e204818682d709740b541a78a4e094a0a3c25d034d01fe03f8147031108ee17f823a8007101c0014047808e186c05641bf8f1a161c3c9419b833606fa12dc371047d09662938523048d095628c84e504a2094e204856e84a3133c2648246849f19644c1424d8e521c6c2c3872a82e70a840b981a9124e12ac123424988e6249c2498248800f032c003802283ab102c19584c906c5021e04381d4836f021c0db417d810e05f20e1c0870385045e043811682e3021c0b84055810e015209fc087027d035604380d48037021c00d4053810e014a02ec08700b900560438014807f021c01f40f5810e03d2125c08708a90276043809c8493021c4a34247810e10ba00cc0870031091620485190add08ae0ce860c813f0a0413b822a8137021c04d809e810f1adc0438244801f031c00742458d36162435d424386d20ce2120c12b12c604e211bc3f701f9086e0ff825f0a1604c2088c1450461021e08880870ced011e27c804682231a9411b82c503c6044417f821a847b10241f3423b85e20bf44674237846e0ef43584237884e108c20e842b00c5086e17882c1046e231434d82bd043508de06b82ff05820bc417b88cc846b07e40a281bc810f0b042448087064108b620c84210975082e27f820a845314741d5421f8eaa1dd40f587b283670a9c14581ff057e06cc305421d864a24da089c487090a1c742258487090a111410f821d02261c6c1148727077208b2114c519045108b605687248227121c3898485090e1c7411b854308920e6c2428445090e087c10e871b046a08b438a825d0ab623e41838113119108b6243871b090a111410f822d043908d6243871b090a111410f821d046a09741168714846b11242a18234846f150c24284450892121c10f821d0e361c94271822d0e2a097411ac2f111f508b628d82298af61cb210fc16d0e3a1c941e08728843b121c395417f82fe0afa10dc2f1118d085606b80cd069d083e06589630255082e103832683e30ae42b841ed899e102c1ae41bf89520c6a057c581015d06a615081a8809f066c0274183841e060a000c2850002127c13c81be80630a5c01841e7852e04920f1c407075907461ed81d083c31e941db87aa83bf0f841ea839883bb0a7c2b441db851e04920ecc61b05b60b74229823083ab0a7c22a8568826b04cc09a409f813e006209ac135031105460a88447004d07461f0836682d302042418168839f0f4c26e41cb827207264b1804c83670abc08d81b2822f139c08b41c7864a02841b8863283870fd420585750ac2249c19d8273099e24ba0b6c3f502d905f6010840b02fa12a42ba41b9880a171433285e9025615b40eb80fb04b105f60b8817d04e615ca0aec11901d6057409c41b787ea0cec2b2412f89c204ba0d9c5c50bee05dc09481cf048901160b08044836307fc0ce416982d2063a0d4c4b109de158a0a5c14b00fe06220b5c1ff02630ab4098415f8232046c36041038206057a0acc4f9064d049e08c815902d6049a0d3c1ff025d0696289837d0755067e0e38244833b064c1498592831717942c98219035d04063f281010ea505ce150817280b3097402c412f852a04bc09c41878a32265a0a7c2950272248c0a741838702137200ec2a1003905fe48e813882830fd40a0412f81d604ba0bec01502eb0fdc0ba417b89e2151a0bac4af09de15820b8c3f70ace159425484af12c105be278854c82db13c42b0416b8436085431481ac82b30a4c0ac4167842e06b20b1c489031d00be0158281005d01f615b807c82bf082c017415d8b7616fc0bb85f5071d05662dd85c102ee179c13782130359055e0cf827082ab148408483b082a7127c1a740ed855e03b20a7c0eb073d04fe27a84e700a904e614a83ed01d6048a026c2ad009904c607f8403048e0cfc095412f9246088a08bc4f5085d043e14681ae80ab132c02a410d892a0d9a085c405056604aa042c2b30109040625187c6817f101c05f40fd853e0d6a07cc0570f5903de1bf83e681db17142f4812903aa03ec0ad825280d301a40d840e981be1eb2061c2af0b8a17a409681d907f6030a070c0690359004e2e385cb0b2617ac00940df815e1f9a06ac4c901a9014e205892f0ae6132402940d5899e1152067c29d09fa12c42b140cb8536245a064c37d0a2613a403340c5880e0d7200dc40b0042006c49740c3898224ba004c15b001102fe32c83ac80af015c3f240bd851e0a3436340bb87da048a057c57f0fc502b627c80f70461029649587e68147146c1eb8564812f13dc0a6823080bf017c1e7812c812b0b0c4a3408b89121532044c29d02a213dc116405f823617142f4805f02ed) (ReplayFast.packedGroup 6 0x74c031826b0332158c24e81bb09be130409d8227044a0af413781b882070a84141813901ce1f3c1fa84f112960e641bc826a816b0aa42a887530db21dc40c981eb00d6049c24f81ce80ff121c0a48190804f07e40408026805707d40b0810300fe00aa013c027007502c6038801880ff02d4058807f0031041e0f78106813b07d40ca809c839f00a43c3419d86e60c72039c135028205bc13988d300e501962c88064828703bc079801880bf171402f40a5805213cc255819d0a8d027603a809c81130ddc17f405780ae1eb202dc07d01f1015e02d80a50db20bc40af838d0dfa0bbc3b887e500ae1e4c0a187d9034e03e422b8519048a09ec13f84c913a206cc3e783f9047a0df40e0814f01121e1a0d9c51905b5050e3f2854f051e100c02680ff0b8e083c2de80e703b6023c39481430f0e01640ff825d033d061e147825d057e182c30685c50b7a061a02bc07d00ad061e09c87d10366061a052c7ad02021b64052875300d61dc202dc7ad0496094436c805b039e1f9a161c0c909e607bc161409f83f2027a0e7c407039e069c0cb87cf0fc61e4c06d8787019e03542b78523036e09ac2ba40d5899203540e081c3836e019a04fc145013d065e150820d095604fa046c1970119016e36c824b04a21f9c02d892b02e2070a0d9c0fb02560f3c0d9417188ae1464122817104e61514469856284a313ac3f3424b85ce1b64185830d0fce06a60d482a100420944125827b061e15d417a8562861f0f4c255826b0abe067426e430d8fb21f8c37e87930776086c3e7852b0f0d0c2e3ec87530dfa0a043c941c38ea61f8c3c981c30ee10b9e173807d0fcd0b9e3d686d90fb20b9c15087e30fce014c20c841b027e0eec3e742e781d224ac02987e30ea60bbc3b881eb00d600c424f826305ce1e1a140c1c9006504c60ff813081c3024c070803284570a9412e81ff045609c2093c3ef0126049c018423583d601620edc3ef03b508ce19583e682870a740fc8145123608d40a1828104650a5614a879e861301f43c843078eba01ac39d4271851a0a94138425984b21eaa168c2d10f3d0c1649582c686071b3c2c486dc86031cf42c4875485ff0fd42d9820c85fb1d642c0873c85f71bd42c0870485f31c042c486f485ef1e342c48796858f0b1c05785890fd501a6019809300d102fe1b980be85eb139403142f3816e24b210ec557043903e616780f885e30b344a441d38a2a074a015c195005506ce12e81b285a316243e4424f86c20b44239824e85df0a9415386e885db01ac370417189de05c2175c37306c10ba6295877e85cf0a7c27e856285cb03342b1409d813a246a170c37301890b7606484f700c50b46499840706c216d432c82d083c70b743ba4105820a078a16fc49308da1352119c44d04650b762c18776847b155411e409f813e246a06bc40701ad041e2b181070a8d0b6e08b85468287050c0de410d821a12da168c55909a9073e22b827b048a14640e742cf859e16242c387e8859b0b342c085870fd9069e26781a6859f1ecc2c187b4859b1edc2bc87b485970f043d142c78f6e15f43d942b183e60ac20e7c1a9039e092a162c7b307861e8a129c40701921464129857304f602240e042c384d600a2089c1130a990b060db8252810f0fdc04342b580aa066a158c1e307a605ca07bc11d01ed053e12e814e848f031418e824706450a562c387ca850f12cc2568062850b1db41e1877483e714741d841078a2609aa03ac1f3028a01d426d4105820e041213ec7d704f30f043e04105820a006201fc16d02f612a401f426d854205020cec1a90029059e2f2828b054a064c0b3819c84d712c4255806284d309a43d4404189e60102134c5810fc1099e3d485890fb9097e2cb841684b3161c3d44255893e01aa0cfc5c70b92164c2fc819e84a306a400dc40b0ae6144400d424b804205ca124c37d00c5091e22481c0842b094c0d3803c82fb05f41d5400d881209cc13c892f0ab20032106c40906ee0fd42a98561124e13ec1398279001a126449741cf82e2073c0e041d3841a074a0f7c51d0a8d04be28e851300c5047e047849f04b502561b889da80cf0df4033403d8aaa24bc01e8273012a0f9c24a892681b707fc12f812e81af0fcc19280db06ee047c08e80d7020e07ba06bc0d700320b641cb41c384c209b20a8c5191305028e14f84f3014500ae0f9802a804f120c0a2890d02a2009c0cc84e900c50436249810c801b003414a419b801a066a0e0c00d04a106de006825882fb00341244173801a05ca0b8c00d04a9026e006809a810f0034043413f801a06da09bc00d02f904d600681c2822f003408b4133801a05c202ac00d00a903d6006813e81ab003406a401b801a006a029c00d00a502560068094802b003400a403f801a00fa06bc00d01e90336006824a813b003404e4063801a091a00cc019001b003409a867480b30a2c02c400d84fa00342148425083e10b4031400d8816031c06b84bf019a107c00682e304ce09a2066c28704fa0854066813303d209aa099c13702660702135c26900521a641348429084a107c21686ab050a24ac031c26b00c50a1634586b5054a09ac03e86830cda1a4c142869484d31a6413482b084fb10a4212841f085a09f2143c0d7050e07e433a42b1883e10a4212842d00c509f613e8062850f0334214841f050e))) (q (q (ReplayFast.packedGroup 6 0x84264813d822e022c126413185e2016c0988107024a049c02685c70b7a00cc14a83bd076e04f43ea80fd0f7d04f62c3879d01fa1e8a098c73d0b0e1d5a093c1bf0f31049636785870dbd048609d832902a606ba08dc04d01fe046c145805904ba07fc090411192120d7408b81de820b02ec3bf40d18f460edc3d4400b81a2002c0824035811a00d2082c37f020901fe15083f500fd02ee05d82c6815302a416340e1852e0382074c2c701d102c61f980b0813b0a9c0884099816e0272016c2110059023604c808c82430aac0cf403d807a15ba08fc4010481033620481a5019901c6038819c823b00cc39e40c386e2030a088c2b3055e1d92081c32501ee034203ac0750dd103f604182d306ea0c72058c11d06f602c2021c487008503b61ed83d1073103560b28483031d030e1f98325016e02cc04d8103003102c62aa840b07b9029605287d3078a1ee2052c3c307821ef203cc079016100b6034802d018609a43d485870fbe08dc01487c5093e1b5c03580a50ea1030e06480c301aa03b415780c90aa60a7c27980fd00520b0c0aa801f0a9a0f641f4849f045a0aec17e844500c6064c24b828903fa04442c082ed0f99044608d879f0f6e1b3c0498551052e0e2c09240ed85f603b4083c6f50b0e1c0a061c0c3059903b6279801e81ab032405d80c3848a030c00f40d186e20342067c32506e20312066c15106e60f8406a402d80d2099c07c82c701da162436e802d05a2069c083849f00d60c0406784ab04d603340e14107853e15d417240ed81f214ac162402d81f200b416340df814206f206ec377080e0dcc041831d05ae041419680b306bd03460418003063a02dc05980dc813b101c04e40758dea07ac37240698eb601d403440a381020d6203ac5870ec101a606880a300ea01a206ec2d500310356041824680eb029403a87608147034437480690052127c14f84f30aca0fdc3b080750e661b2c3b580a3003e00cc18381c90edd01a6034876281a3078c2958284818713dc0e040bb859a0fdc05440b5876e1e8a054c0fd059902562c48788810f0edc3eb40758b021de2034c5870eed01062028551055e064c14980330b7617143328177021602140fe8203040203ec12b85090ada131426181cd0081019e0e3821d050d00ae3d6878700ce07dc00b80f905e207a401586ff0ee601a4153801700b21f6c0c386da8057005c07c82f100fa019c0fc81f70dfa046c2a7802a80d301f43ca4067802e0932023c01705e100be1b9824e802f00bc00e80168083064c149806901c20214250813d015602a412f402f8f5a1bf4017879300ce1f9c02387c707ee1d4c36c80c302360aa42a8828d04ba07fc09887d90afe1f8c0ba8041057e05743e784f102da151c254812e8083182c30681770b7a04e43e7826501ce04840d080b4805f019c02387c707ee021c37e80470f8e010403387e70f0e1b642bf87e3007e1f3c09c85bb0b8a021408580a701f600bc39440678082011c02b87c680831bf402087e70aa2019c02387c707ee046c043802a8083011c3e387530ee2010403387930dfa064c152828d026e1f8c13082710c16171402f804d014e02bc3ec40678dfa1d4c3b8819300820a9414680470f8e0fdc08d80750fce154436c8067057e037c043803f0f0e1f3c09c85bb0b8205dc2f3821301a9019e3a98041008e1f1c36c85510236064c152828d07ee182c30685c502ee16f42f280850216037406a80a9015604ec033829f0416250405d87ce80cf1d4c14680410326179406a85bd06e21acc3c3872900ce086410b813d042604e4040808f00ca1f3c24080950726232a061c0870f0d01d63a987710326010414680470f8e0fdc36c80c3053e082c3e783ed00ea16ec2f1812301ce2504493813b01a101d60618207008e1f1c15b87530ee2064c020807501d9030e02387c70ee201043a981370fc60a9414687870186098c15f40c3808e1f1c3a9877100820adc0c9860b018601d6053807482070b641a640d5821e047c0d640d1893e043a05dc0e7017502f60ba814109e205b413a8273128a12a400a80630ae211b42a2408781fa037a01fc175007d019e2de81e702420f340b3404f809e12a425782b5036e13b4033404f87ee0774027808709fa13440cd402d88120fdc2a9832506e202bc07b80b7013608fc01684a901aa0b0205ac5f30b7a048c090822104460f340d581a3031502be204809d86e212fa02bc40b0172015a04ac8dd01a222f203fc565124e1134029407586e2102c25f405789a60252023c32f002d01060f58752807709540144017802e1f1a017c1f7005d00d605b8018802f015c2b5801705e100ae3b887530f0e08ac3c940178f5a1ca402b8035007600ac37e86d90f2602bc00b81030f0d005e2798075013a044400b8142807707dc04082a902be154405e80af0ea61bf436c8093080a0fbc0f385bb0b821714302810b025a03ec053802f0f2603fc3ec811501ce00ec3c384f300521534469849f017e1eec02387cf0592090c1b0403b87de024c0f385bf0bea166c12e81ff0442055c01840358102015c05780b503f201fc37e86d90ee201043c981030f0e13cc013803b006a12ac241820900c5040e13687cf0542072c0a387d909be041a020c28f010207e403f82a102d201043c381030b7616fc2fa826d02e61f3c1e983d501d6) (ReplayFast.packedGroup 6 0x6000808100e500060058035005602841b8802901b202e40168407001e000401e80f880030284000837100ce0a1c008403d86e20c9420c82290a3a141c00881ed018a0b7c2a44011814200441a7400f805203e401a802d06fa101c28983aa801700d401580a106e20234041800b01b2005c0074035814200ac1b88035013e01ca01ac08d01e603bc03c803501b100ae0fc807280230ca406f400f8052003c06180b105e1003e05b800f018e00a405980a7013a00ac00882f08057025405c8069055e00a401e807505360fc40508371064a0d3c1a6849f096612b41e983d10082171c2de8089024606d4073802b05e203e403d8021050d0106053808500a204a4020809b01f606dc1da4011813a025402b8069055e01d40508029007a102c2aa807d037a127c22780110112171c028809b06fa0704067408985360fc42de8661024604e42ae80e70112137c118407d8652002c016814500f901de14e807700f60702015c07501ce022401680eb013a0fcc2c5400d801a00aa057c00d020102a600686b2814b00343f2409d801a1e8204dc00d0f4d026600687d8812b0034379408b801a1bf2044c00d0ef9021e006878680ff00343a9407d801a1c6203ac00d0d9901ce006872880df00343b84069801a1d7a02cc00d0f8d014e00686d8809f00343e74047801a1e4a022c00d0fc5010600687b0807f00343dd403d801a1eba01dc5430add00ce00687ac805b00343d68017801a005c3f2800d005e005c01686d90fb21e1c37e803300b61e4a019c00d08060a9c2a780ff029e046c0b5820f0f9e1dc428480e7057207c42b980f501d900be0068046805b03e4014c00d002d007628c854a801b00a40748029007603e400685890fba00bc00e802d008100760068029007616243ee84eb05ee097407c802f003a0c0414682a305f2015c0578775043e029c138819300be182a017c029007600bc006802901f20c0c01d85890fba0be427582f7054610240d3803307ea0ddc1068089032e01bc01e403388021f4c08f813901f616ec2e2812d014e02fc052402d809e00b2006c00d007600a4017c041060a00b2006c03b00521ea4275840901f200bc18182f701b61e8c1fa8377011200340be8214805f1ecc014c03f008a00bc2c080530066178405480bb0a5613cc01482c307aa1f5c2a688d307820b843e04033807e00cc1fb8053005e16040228553080e035c081827c8067014c0178581008a00fc17d82a700b201a401987d680d3100409c811f0b7603ec2e2812d014e02fc13c402f808a00fc01d802f00a604143bf802d0a5613cc01482c30f46153405c88d307820bac3ce402f80a6011401f8553005e05d41fb86cf064a026420380d705f60ffc07b87a3013604e412d85bb095217140978069075e07cc124402f808a014c01f86cf005e09b43d182fb07fe04e42dd85c5056201a607d810902560ab43c6402f808a00fc017803387ea13c40b6837701ba038a017c02f00a61e7c36782fd008a0bec05c80330b7617143db810b01f602fc034402f80a60bf43cf8045007e1b3c17d809d006616ec2e283ff025a029c017806907ea13c4078816c80a7011422b82730a3200fc1228053026611b42a54053808a00fc0d48170808b00ec13480450f0a24ac0164045807609a401f804500a604dc3e2405380a624ac3b740538dae014c0d4875080a70a940f5803104ba0c22022c03b0f5100fe178803b007e01142c382450042033426487bf078206cc3ea404585e200ec01f824500420334264879d078206cc3d1403f84b2161c3ef403b80a603a402982cd007600fc2958072807f17843bf403b80a60b3403982fb007603f401f80450b021e6c0b5850902f501161de879c8077014c01d8073059a0fd413684f102da01142c0872d011605bc07180b911a60742022c053007601cc166826d028209dc17d82fd00b21e7c01985bb0b8a01343c680450e3501ce02980b50b02021a034c2cb0f39016637085810d9d014e495803a808302543bf403b820e01042c0803b0ef2021c2c086e101d214ac136816d0bc20bf424f81eb00d61f3401f879b00b20bea01dc0410b12041c01d87750dba01a43cb8053076e1f4c09a807f093e12bc3aa806b05a101a6020858900761c04083840b076e1f4c29581350f1205ac02c8509043e15bc15084ab099e04fa01dc041020e04dc03e81a900e60344034803b00ea02f4014849f076e1d3c03587c2817b1e0c3bd82810e6d01d605e85bb0b8a01341db878e807701d437c803b0dc903461db86d480d31ba43ae806903961db205ec1390f1e08d43a74075851e0bbc37786fb00ea1bac12e817e8083041c1d086cf0ec202f43c681110dea01043bf852b01a101063db80e902321a5c05a826d028200fc39e827300821e7a088c0bd0f1a01f41df87b2817b1b3c08c8761020e0aac37a804d0b8e044405e87b70aa20edc3d1852b04da1dfc0d8873c817b171c2de80bd0f3e06a408e41118f660eec10d82e90f4502f605e82370f4604e43bf410785e2016c0988125059e041c093804d0b8e16f41de8111027a0fac3df80e7010609340fc8489022a19740b1413d82220ef416782f1074207843ce840b00420dcc09e84c9121104f609e82ce82230ef4083812701fe0ab409282cf05e20ff41d08587041e03443ce80e7081600841b9811105e2)) (q (ReplayFast.packedGroup 5 0x153c01481e9005e02a40018261008a005c00285bb0bc6032c01180250122005409d8185021e007404c804d0b8e172c00985930bd602ac102823903ae001c2c88065077218fc01b88c0802b00440238261008a003c14c82a3038a064c08c80050b76032c0738097031a120c00a401780fe0164057806a802b00440238261008a003c1f88119032607141518299000a16ec32f80cb01ce08c426f84e90aba01b40314005801e153c008804702ee08e400f40038326004402382a3001e0a642aa8031057e0164305860d06e2171402f85bd0bca013405380cb004602644c2800500060754073808f099e04842c2823105ba0112005c0090002071403f81930022011c01982a3001e0a640f4815b0116014c0058031057e016400f860a801700440e2802f0012003400081fb010205e4023808b0016013404c80530302056c03f819300660a8c007829903d2098401080450b7602b4066801f007e076411d400b802200bc004800d000207ec029804700660a8c007807f053207a42e685c70c1e16f401082be801300bc014800b010e03e400482b900e60204021801a801300cc029800900e6020401381890276002c04380a300fe01bc0c980e100b20dc4192802f081605340a58011008e005c1af835d04c202cc05b84c90382011400c801509d2060a013c03300a601cc040808b0016021c0088047005e005c1308045008600842dd85c5009a026412280c903810086008804704c2011400780cb0046039c047809f00fe024c02c840b064a0dc401082f306bd007e0378011008e17142f4805f009a075c05380390131005e019800f00a60024039808100de0464148854f0022011c15180a9057e230c30680490b7a032c0118001004a01fc048819300ca08142c94009805203e4039802f002e0ae400f808b0016021c008804700660a8c04080d500860184208805500ba02640f881e501fe012c2848008802f005c019401f857a00ca00bc06f03d6009a005c05300660044108800f005e005c20485850016011402785190ade007c27384f50381009e000807e802300a402d82f0801f00a4052400b829e06fa000c02901f200a4178800f00220a7400080290aaa102c0108253003609ec13f815907f2009c00580ef0cce0e0c119806280170a74008801b04f6056413f82530042102c2aa807b00ee08bc031856f00160cac08a83e701a6030432c4027853a004400d827b02b20084205802700ee00ec1174027811a050c07980b705c601c4247810d004d004627b81130a8d003e014802d014a014c01980870b0a0114178802109d6091400f80470992053c08b804e8017102c00a832b01c9) (ReplayFast.packedGroup 1 0x12000403781f700e5000604580530232002c0048001038a07ec040807f0326004402380330546003c14c800d0422)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16955 : (runProg 6 (evenMask 217) (s16955,get4 s16955 0) p16955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h35 h44 h56 h64 h72 h76 h80 h92 h99 h103 h108 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u78 := (R u80 (R u76 (R u72 Z814 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s16955 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5986 u92 92),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u29 Z1260 29),(R u45 Z2386 45),Z3591⟩,⟨⟨(R u76 (R u72 Z184 72) 76),Z6462,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,(R u93 Z1493 93),(R (R Z2654 u20 20) u56 56),Z4336⟩,⟨⟨(R Z536 u12 12),Z7810,(R Z536 u12 12),(R Z536 u12 12)⟩,(R u35 Z1828 35),Z2993,(R (R (R Z5307 u56 56) u79 79) u120 120)⟩,⟨Z1022,(R u109 Z2128 109),(R u64 Z3274 64),Z5608⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6070,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1328,(R u113 Z2511 113),Z3647⟩,⟨⟨(R u72 Z289 72),Z6610,(R u72 Z289 72),(R u72 Z289 72)⟩,(R u93 Z1535 93),Z2753,Z4556⟩,⟨(R Z692 u16 16),(R (R Z1868 u99 99) u108 108),Z3035,(R Z5383 u20 20)⟩,⟨Z1098,Z2189,Z3353,(R (R Z5733 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6178,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1374,(R u49 Z2531 49),Z3799⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z6812,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,(R u113 (R u65 Z1695 65) 113),Z2787,(R (R (R Z5068 u78 78) u79 79) u112 112)⟩,⟨(R Z906 u20 20),Z1962,(R u44 Z3072 44),Z5467⟩,⟨Z1146,(R u44 Z2253 44),Z3455,(R (R Z5785 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z139 u99 99),(R Z6358 u92 92),(R Z139 u99 99),(R Z139 u99 99)⟩,Z1420,(R u49 Z2579 49),Z3874⟩,⟨⟨(R u65 Z434 65),Z7312,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1762,Z2962,(R (R (R Z5189 u56 56) u78 78) u120 120)⟩,⟨Z967,(R u103 (R Z2026 u99 99) 103),(R Z3205 u128 128),(R (R (R Z5538 u56 56) u96 96) u120 120)⟩,⟨Z1193,(R u109 Z2322 109),Z3506,(R (R Z5859 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6010,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u93 Z1287 93),(R u109 Z2420 109),Z3613⟩,⟨⟨(R u1 Z195 1),Z6482,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u93 Z1499 93),Z2674,Z4388⟩,⟨(R u76 Z548 76),Z1834,Z2999,(R Z5317 u20 20)⟩,⟨(R Z1036 u92 92),(R u44 Z2151 44),(R u64 Z3283 64),(R (R Z5647 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6090,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1353,(R u113 Z2517 113),Z3689⟩,⟨⟨Z314,Z6662,Z314,Z314⟩,(R u29 Z1557 29),Z2768,(R Z4604 u112 112)⟩,⟨(R Z745 u16 16),(R u109 Z1906 109),Z3043,(R (R (R (R Z5408 u20 20) u56 56) u112 112) u120 120)⟩,⟨Z1111,(R u35 Z2209 35),Z3372,(R (R (R Z5739 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z6194,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,Z1384,(R u113 Z2551 113),Z3816⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z6834 u92 92),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,Z1723,(R u103 Z2827 103),(R Z5109 u78 78)⟩,⟨Z922,Z1968,(R (R Z3102 u92 92) u108 108),(R (R Z5477 u56 56) u120 120)⟩,⟨Z1154,(R u44 (R Z2268 u12 12) 44),Z3463,(R (R Z5811 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z6386,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,(R (R Z1438 u12 12) u20 20),(R u49 Z2590 49),(R Z4136 u78 78)⟩,⟨⟨Z466,(R Z7514 u92 92),Z466,Z466⟩,(R u35 (R Z1789 u33 33) 35),Z2976,(R (R (R Z5231 u56 56) u79 79) u120 120)⟩,⟨Z971,Z2030,Z3209,Z5553⟩,⟨Z1201,Z2329,Z3536,(R (R Z5869 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6030,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1307,(R u49 Z2491 49),Z3632⟩,⟨⟨Z255,(R Z6518 u92 92),Z255,Z255⟩,(R u29 Z1504 29),(R u49 Z2682 49),Z4432⟩,⟨(R u80 (R u76 Z596 76) 80),(R u44 Z1838 44),Z3026,(R Z5333 u20 20)⟩,⟨(R Z1041 u92 92),Z2180,Z3320,(R (R Z5694 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6122,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1357 u92 92),Z2522,Z3726⟩,⟨⟨(R u72 Z329 72),Z6681,(R u72 Z329 72),(R u72 Z329 72)⟩,(R u29 Z1568 29),Z2778,(R (R Z4680 u56 56) u120 120)⟩,⟨(R u49 (R u1 Z846 1) 49),Z1936,(R u44 Z3060 44),Z5425⟩,⟨Z1119,(R (R Z2239 u99 99) u108 108),Z3385,(R (R Z5746 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z6222,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,Z1406,(R u113 Z2555 113),Z3825⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z6876,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,(R Z1737 u33 33),Z2831,(R Z5148 u78 78)⟩,⟨Z927,Z1974,(R u45 (R u29 Z3121 29) 45),(R (R Z5495 u56 56) u120 120)⟩,⟨Z1165,(R u109 Z2313 109),Z3489,(R Z5845 u112 112)⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z6410,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,(R u29 Z1483 29),(R u113 Z2605 113),(R Z4256 u20 20)⟩,⟨⟨(R u76 Z489 76),Z7544,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u44 (R u35 Z1820 35) 44),Z2984,(R (R Z5258 u79 79) u96 96)⟩,⟨Z984,(R u103 (R u72 Z2060 72) 103),(R Z3259 u128 128),(R (R (R Z5577 u56 56) u112 112) u120 120)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R u45 Z2339 45),Z3550,Z5939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6050,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1316,(R u113 Z2506 113),Z3641⟩,⟨⟨(R u72 Z276 72),Z6554,(R u72 Z276 72),(R u72 Z276 72)⟩,(R u29 Z1509 29),(R u113 Z2719 113),(R (R (R Z4538 u56 56) u96 96) u120 120)⟩,⟨(R u45 (R u29 Z628 29) 45),Z1863,Z3031,(R (R (R Z5368 u20 20) u96 96) u112 112)⟩,⟨(R u93 Z1077 93),(R Z2185 u108 108),Z3328,(R (R Z5703 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6150,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1362,(R u49 Z2526 49),Z3765⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z6690,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,(R u93 Z1594 93),(R Z2782 u120 120),(R (R Z4710 u56 56) u120 120)⟩,⟨(R u113 (R u65 Z876 65) 113),Z1947,Z3067,Z5445⟩,⟨Z1142,(R u44 Z2244 44),Z3427,(R (R Z5770 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6270,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1410 u92 92),Z2575,Z3861⟩,⟨⟨(R u72 Z402 72),Z7165,(R u72 Z402 72),(R u72 Z402 72)⟩,Z1756,(R u113 Z2921 113),(R (R (R (R Z5183 u56 56) u78 78) u112 112) u120 120)⟩,⟨Z934,(R u103 Z2019 103),(R u109 (R u93 Z3151 93) 109),(R (R Z5505 u56 56) u120 120)⟩,⟨Z1172,(R u109 Z2317 109),Z3498,(R (R (R Z5853 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z6434,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,(R u93 Z1487 93),Z2628,Z4314⟩,⟨⟨(R Z510 u78 78),(R Z7692 u92 92),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u35 Z1824 35),Z2988,(R (R (R Z5281 u56 56) u79 79) u120 120)⟩,⟨Z1016,(R u109 Z2115 109),(R u64 Z3267 64),(R (R Z5583 u56 56) u120 120)⟩,⟨(R u72 Z1239 72),(R (R Z2381 u78 78) u112 112),Z3575,Z5966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5990,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u29 Z1261 29),(R u45 Z2395 45),Z3593⟩,⟨⟨(R u76 (R u72 Z185 72) 76),Z6470,(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,(R u93 Z1494 93),Z2663,(R (R Z4354 u56 56) u120 120)⟩,⟨⟨(R u76 Z541 76),Z7835,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1830,Z2994,(R (R (R Z5308 u56 56) u79 79) u120 120)⟩,⟨Z1025,Z2133,(R u64 Z3276 64),(R (R Z5621 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6078,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1330,(R u113 Z2513 113),Z3649⟩,⟨⟨Z292,Z6614,Z292,Z292⟩,(R u29 Z1554 29),Z2754,Z4564⟩,⟨(R Z694 u16 16),(R (R Z1869 u99 99) u108 108),Z3037,(R (R (R Z5386 u20 20) u56 56) u120 120)⟩,⟨Z1101,(R u44 (R u35 Z2191 35) 44),Z3355,(R (R (R Z5734 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨Z88,Z6182,Z88,Z88⟩,Z1380,(R u49 Z2532 49),Z3800⟩,⟨⟨(R u72 Z385 72),(R Z6818 u92 92),(R u72 Z385 72),(R u72 Z385 72)⟩,(R u113 (R u65 Z1704 65) 113),Z2802,(R (R (R (R Z5084 u20 20) u56 56) u78 78) u120 120)⟩,⟨(R Z907 u20 20),Z1963,Z3080,(R Z5468 u112 112)⟩,⟨Z1147,(R u44 Z2254 44),Z3456,(R (R Z5798 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z6362,Z141,Z141⟩,Z1426,(R u49 (R u35 Z2587 35) 49),Z3875⟩,⟨⟨(R u65 Z441 65),Z7390,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1763,Z2965,(R Z5212 u79 79)⟩,⟨Z968,(R u103 Z2027 103),(R Z3206 u128 128),(R Z5540 u96 96)⟩,⟨Z1195,(R u109 Z2324 109),Z3527,(R (R (R Z5863 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6014,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u93 Z1292 93),(R u109 (R u103 Z2422 103) 109),Z3614⟩,⟨⟨(R u65 Z221 65),Z6486,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u29 Z1501 29),(R Z2675 u120 120),(R (R Z4406 u56 56) u120 120)⟩,⟨(R Z564 u79 79),(R u44 Z1835 44),Z3009,(R Z5318 u20 20)⟩,⟨Z1038,(R u44 Z2152 44),Z3317,(R (R Z5649 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6094,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1354 u92 92),(R u113 Z2518 113),Z3690⟩,⟨⟨Z317,Z6666,Z317,Z317⟩,(R u29 Z1564 29),Z2769,(R (R Z4606 u56 56) u120 120)⟩,⟨(R Z747 u16 16),(R u109 (R u103 Z1911 103) 109),Z3044,(R (R (R Z5413 u20 20) u56 56) u120 120)⟩,⟨Z1114,(R (R Z2236 u99 99) u108 108),Z3373,(R Z5741 u96 96)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6210,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1385,(R u113 Z2552 113),Z3818⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z6836 u92 92),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,(R Z1734 u33 33),Z2828,(R (R (R Z5111 u56 56) u78 78) u120 120)⟩,⟨Z923,Z1969,(R (R (R Z3103 u92 92) u108 108) u128 128),Z5478⟩,⟨Z1155,(R u45 Z2299 45),Z3464,(R (R Z5812 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z6390,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R (R Z1439 u12 12) u20 20),(R u49 (R u35 Z2591 35) 49),(R Z4152 u78 78)⟩,⟨⟨Z478,Z7523,Z478,Z478⟩,(R (R u35 (R Z1791 u33 33) 35) u39 39),Z2978,(R (R (R Z5243 u56 56) u79 79) u120 120)⟩,⟨Z972,(R (R Z2052 u8 8) u39 39),Z3211,(R (R Z5555 u56 56) u120 120)⟩,⟨Z1203,(R u45 Z2333 45),Z3540,(R (R Z5870 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6034,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1309,(R u49 Z2492 49),Z3633⟩,⟨⟨Z267,Z6538,Z267,Z267⟩,(R u29 Z1505 29),(R u113 Z2708 113),(R (R Z4454 u56 56) u120 120)⟩,⟨(R u80 (R u76 Z602 76) 80),Z1856,Z3028,(R (R (R Z5348 u20 20) u56 56) u120 120)⟩,⟨(R u29 Z1044 29),Z2182,Z3323,(R (R (R Z5698 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6126 u92 92),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1358,(R u49 Z2523 49),Z3729⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z6682,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,(R u29 Z1569 29),Z2779,(R (R (R Z4693 u56 56) u112 112) u120 120)⟩,⟨(R u113 (R u65 Z866 65) 113),Z1937,(R u44 Z3062 44),(R (R Z5427 u56 56) u120 120)⟩,⟨Z1133,(R (R Z2240 u99 99) u108 108),Z3405,(R (R (R Z5747 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z6238,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,(R Z1407 u92 92),(R u113 Z2556 113),Z3830⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z6951,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,Z1749,(R u103 Z2833 103),(R (R Z5152 u78 78) u112 112)⟩,⟨Z931,Z1975,(R u109 (R u93 Z3141 93) 109),(R (R (R Z5499 u56 56) u112 112) u120 120)⟩,⟨Z1167,(R u109 Z2314 109),Z3491,(R (R Z5847 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z6418,(R u72 Z174 72),(R u72 Z174 72)⟩,(R u93 Z1484 93),(R u113 Z2612 113),(R Z4288 u20 20)⟩,⟨⟨(R u76 Z499 76),Z7559,(R u76 Z499 76),(R u76 Z499 76)⟩,(R u35 Z1821 35),Z2985,(R (R (R Z5263 u79 79) u96 96) u112 112)⟩,⟨Z985,(R u103 (R u72 Z2063 72) 103),(R Z3260 u128 128),(R Z5579 u112 112)⟩,⟨Z1228,(R u109 Z2360 109),Z3564,Z5954⟩⟩⟩,⟨⟨⟨⟨Z35,Z6054,Z35,Z35⟩,Z1321,(R u113 Z2507 113),Z3642⟩,⟨⟨(R u72 Z277 72),Z6558,(R u72 Z277 72),(R u72 Z277 72)⟩,(R u29 Z1510 29),(R u113 Z2720 113),(R (R (R Z4540 u56 56) u96 96) u120 120)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z1865 u99 99) u108 108),Z3032,(R (R (R (R Z5369 u20 20) u56 56) u96 96) u120 120)⟩,⟨(R u93 Z1083 93),(R Z2186 u108 108),Z3337,(R (R Z5704 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6154,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1368,(R u49 Z2528 49),Z3773⟩,⟨⟨(R u103 Z345 103),Z6694,(R u103 Z345 103),(R u103 Z345 103)⟩,(R (R Z1604 u79 79) u96 96),(R Z2783 u120 120),(R (R Z4712 u56 56) u120 120)⟩,⟨Z883,Z1950,(R u44 Z3068 44),(R (R Z5450 u56 56) u120 120)⟩,⟨Z1143,(R u44 Z2245 44),Z3451,(R (R (R Z5779 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6274,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1411 u92 92),(R u49 Z2576 49),Z3866⟩,⟨⟨(R u1 Z408 1),Z7207,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1759,(R u113 Z2927 113),(R (R Z5185 u78 78) u112 112)⟩,⟨Z936,(R u103 Z2023 103),(R u64 Z3169 64),(R (R Z5517 u56 56) u120 120)⟩,⟨Z1180,(R u109 Z2318 109),Z3501,(R Z5855 u112 112)⟩⟩,⟨⟨⟨(R u72 Z179 72),Z6442,(R u72 Z179 72),(R u72 Z179 72)⟩,(R u93 Z1489 93),(R (R Z2651 u20 20) u56 56),Z4316⟩,⟨⟨Z512,(R Z7694 u92 92),Z512,Z512⟩,(R u35 Z1825 35),Z2989,(R (R (R Z5294 u56 56) u79 79) u120 120)⟩,⟨Z1018,(R u109 Z2116 109),(R u64 Z3268 64),(R (R Z5594 u56 56) u120 120)⟩,⟨(R (R Z1249 u96 96) u120 120),Z2382,Z3585,Z5974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5998,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u29 Z1266 29),(R u45 Z2398 45),Z3594⟩,⟨⟨(R u72 Z186 72),Z6474,(R u72 Z186 72),(R u72 Z186 72)⟩,(R u93 Z1496 93),Z2668,(R (R Z4356 u56 56) u120 120)⟩,⟨⟨(R u76 Z542 76),Z7844,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u44 Z1832 44),Z2996,(R (R (R Z5309 u56 56) u79 79) u120 120)⟩,⟨Z1028,Z2136,(R u64 Z3277 64),(R (R Z5639 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6082,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1332,(R u113 Z2514 113),Z3651⟩,⟨⟨(R Z298 u78 78),Z6654,(R Z298 u78 78),(R Z298 u78 78)⟩,(R u29 Z1555 29),(R Z2756 u56 56),(R (R Z4576 u56 56) u120 120)⟩,⟨(R Z695 u16 16),(R u109 (R u103 Z1899 103) 109),Z3038,(R (R (R Z5399 u20 20) u56 56) u120 120)⟩,⟨Z1107,(R u44 (R u35 Z2197 35) 44),Z3357,(R Z5736 u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6186,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1381,(R u113 Z2549 113),Z3810⟩,⟨⟨(R u72 Z386 72),Z6819,(R u72 Z386 72),(R u72 Z386 72)⟩,(R u113 (R u65 Z1705 65) 113),Z2805,(R Z5093 u78 78)⟩,⟨Z920,Z1966,(R (R Z3099 u108 108) u128 128),Z5474⟩,⟨Z1148,(R u44 Z2259 44),Z3460,(R (R Z5803 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z6378,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,(R (R Z1434 u12 12) u20 20),(R u49 Z2588 49),Z3880⟩,⟨⟨(R u65 Z447 65),Z7493,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R u35 (R Z1787 u33 33) 35) u39 39),Z2973,(R (R (R Z5218 u56 56) u79 79) u120 120)⟩,⟨Z969,(R u103 (R Z2028 u99 99) 103),(R Z3207 u128 128),(R Z5541 u96 96)⟩,⟨Z1196,(R u109 Z2326 109),Z3528,(R (R (R Z5864 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6018,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u93 Z1293 93),(R u64 (R u44 Z2452 44) 64),Z3615⟩,⟨⟨Z244,(R Z6494 u92 92),Z244,Z244⟩,(R u29 Z1502 29),(R Z2676 u120 120),(R (R Z4408 u56 56) u120 120)⟩,⟨(R u80 (R u76 Z592 76) 80),(R u44 Z1836 44),Z3018,(R (R (R Z5323 u20 20) u56 56) u120 120)⟩,⟨(R Z1039 u92 92),Z2156,Z3318,(R (R (R Z5659 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6114,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1355 u92 92),(R u113 Z2519 113),Z3691⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z6674,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,(R u29 Z1565 29),Z2770,(R (R Z4608 u56 56) u120 120)⟩,⟨(R Z748 u16 16),(R u109 (R u103 Z1912 103) 109),Z3049,(R (R (R Z5414 u20 20) u56 56) u120 120)⟩,⟨Z1116,(R (R Z2237 u99 99) u108 108),Z3375,(R (R (R (R Z5743 u56 56) u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6214,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1400,(R u113 Z2553 113),Z3821⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z6840,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,(R Z1735 u33 33),(R u103 Z2829 103),(R (R (R Z5143 u78 78) u96 96) u112 112)⟩,⟨Z924,Z1972,(R (R (R Z3104 u92 92) u108 108) u128 128),Z5479⟩,⟨Z1158,(R u45 Z2300 45),Z3465,(R (R Z5813 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z6394,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,(R u29 Z1473 29),(R u113 Z2602 113),(R (R (R Z4174 u56 56) u78 78) u120 120)⟩,⟨⟨(R Z483 u12 12),Z7540,(R Z483 u12 12),(R Z483 u12 12)⟩,Z1818,Z2979,(R (R Z5253 u79 79) u112 112)⟩,⟨Z981,(R (R (R Z2053 u8 8) u39 39) u56 56),Z3237,(R (R Z5568 u56 56) u120 120)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R u45 Z2336 45),Z3545,(R (R Z5871 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6038,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1310,(R u49 Z2498 49),Z3635⟩,⟨⟨(R Z269 u8 8),Z6546,(R Z269 u8 8),(R Z269 u8 8)⟩,(R u29 Z1506 29),(R u113 Z2713 113),(R (R Z4498 u56 56) u120 120)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1857,Z3029,(R (R (R Z5359 u20 20) u56 56) u120 120)⟩,⟨(R u93 Z1070 93),(R Z2183 u108 108),Z3324,(R Z5700 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6130,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1359 u92 92),(R u49 Z2524 49),Z3756⟩,⟨⟨(R u72 Z332 72),Z6683,(R u72 Z332 72),(R u72 Z332 72)⟩,(R u93 Z1590 93),Z2780,(R (R (R Z4694 u56 56) u112 112) u120 120)⟩,⟨(R u113 (R u65 Z872 65) 113),Z1940,(R u64 Z3063 64),Z5434⟩,⟨Z1139,(R Z2241 u99 99),Z3417,(R (R (R Z5748 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6242,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1408 u92 92),(R u113 Z2557 113),Z3854⟩,⟨⟨(R u72 Z398 72),Z7029,(R u72 Z398 72),(R u72 Z398 72)⟩,Z1751,(R Z2835 u120 120),(R (R (R Z5174 u56 56) u78 78) u120 120)⟩,⟨Z932,Z1976,(R u109 (R u93 Z3147 93) 109),(R (R Z5503 u56 56) u120 120)⟩,⟨Z1169,(R u109 Z2315 109),Z3495,(R (R Z5848 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z6426,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u93 Z1485 93),(R u113 Z2614 113),(R (R (R Z4298 u20 20) u56 56) u120 120)⟩,⟨⟨(R u76 Z500 76),Z7625,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u35 Z1822 35),Z2986,(R (R (R (R Z5264 u56 56) u79 79) u96 96) u120 120)⟩,⟨Z986,(R u72 Z2069 72),(R Z3261 u128 128),(R (R Z5581 u56 56) u120 120)⟩,⟨(R u72 Z1230 72),(R u109 Z2361 109),Z3566,Z5958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6058 u92 92),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1322,(R u113 Z2509 113),Z3644⟩,⟨⟨(R u72 Z285 72),Z6562,(R u72 Z285 72),(R u72 Z285 72)⟩,(R u93 Z1531 93),Z2731,(R Z4544 u96 96)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z1866 u99 99) u108 108),Z3033,(R (R (R Z5378 u20 20) u56 56) u120 120)⟩,⟨Z1095,Z2187,Z3351,(R (R (R Z5713 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6156,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1369,(R u49 Z2529 49),Z3793⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z6753 u92 92),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,(R u64 Z1624 64),(R Z2784 u120 120),(R (R Z4714 u56 56) u120 120)⟩,⟨Z900,Z1956,(R u64 (R u44 Z3069 44) 64),(R (R (R Z5460 u56 56) u96 96) u120 120)⟩,⟨Z1144,(R u44 Z2247 44),Z3452,(R (R Z5783 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6350,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1414,(R u49 Z2577 49),Z3868⟩,⟨⟨(R u1 Z420 1),(R Z7227 u92 92),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1760,Z2942,(R (R (R Z5187 u56 56) u78 78) u120 120)⟩,⟨(R Z959 u20 20),(R u103 (R Z2024 u99 99) 103),Z3183,(R (R Z5528 u56 56) u120 120)⟩,⟨Z1181,(R u109 Z2319 109),Z3503,(R (R Z5857 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z6450 u92 92),(R u72 Z180 72),(R u72 Z180 72)⟩,(R u93 Z1490 93),(R Z2652 u20 20),Z4332⟩,⟨⟨Z525,(R Z7725 u92 92),Z525,Z525⟩,(R u44 (R u35 Z1826 35) 44),Z2990,(R (R (R (R Z5303 u56 56) u79 79) u112 112) u120 120)⟩,⟨Z1019,(R u109 Z2121 109),(R u64 Z3270 64),(R (R Z5603 u96 96) u112 112)⟩,⟨Z1254,(R u45 Z2383 45),Z3586,Z5978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z6006,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,(R u93 Z1281 93),(R u109 (R u103 Z2419 103) 109),Z3595⟩,⟨⟨(R u76 Z187 76),Z6478,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u93 Z1497 93),Z2669,Z4384⟩,⟨⟨(R u76 Z547 76),Z7846,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u44 Z1833 44),Z2997,(R Z5313 u20 20)⟩,⟨Z1031,(R u44 Z2150 44),(R u64 Z3280 64),(R (R (R Z5643 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6086,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1333,(R u113 Z2516 113),Z3675⟩,⟨⟨Z300,Z6658,Z300,Z300⟩,(R u29 Z1556 29),(R Z2757 u56 56),Z4584⟩,⟨Z696,(R u109 Z1905 109),Z3042,(R (R (R Z5404 u20 20) u56 56) u120 120)⟩,⟨Z1108,(R u44 (R u35 Z2198 35) 44),Z3359,(R (R Z5738 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6190 u92 92),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1383,(R u113 Z2550 113),Z3813⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z6829 u92 92),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,Z1712,(R (R Z2810 u39 39) u56 56),(R (R Z5097 u78 78) u112 112)⟩,⟨Z921,Z1967,(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z5476 u112 112)⟩,⟨Z1149,(R u44 (R Z2266 u12 12) 44),Z3462,(R (R (R Z5807 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z6382,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,(R (R Z1437 u12 12) u20 20),(R u49 (R u35 Z2589 35) 49),Z3881⟩,⟨⟨Z459,Z7504,Z459,Z459⟩,(R (R u35 (R Z1788 u33 33) 35) u39 39),Z2975,(R Z5225 u79 79)⟩,⟨Z970,(R u103 (R Z2029 u99 99) 103),(R Z3208 u128 128),Z5545⟩,⟨Z1198,(R u109 Z2328 109),Z3531,(R (R (R Z5865 u56 56) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6022,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u93 Z1299 93),(R u49 Z2490 49),Z3618⟩,⟨⟨Z247,(R Z6514 u92 92),Z247,Z247⟩,(R u29 Z1503 29),(R Z2677 u120 120),Z4422⟩,⟨(R u76 Z593 76),Z1837,Z3023,(R Z5330 u20 20)⟩,⟨(R Z1040 u92 92),Z2171,Z3319,(R (R Z5689 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6118,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1356 u92 92),(R u113 Z2521 113),Z3725⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z6678,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,(R u29 Z1567 29),Z2777,Z4652⟩,⟨(R u49 (R u1 Z840 1) 49),Z1924,Z3052,Z5422⟩,⟨Z1117,(R Z2238 u108 108),Z3382,(R (R Z5745 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z6218,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,Z1403,(R u113 Z2554 113),Z3823⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z6842,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,(R Z1736 u33 33),(R u103 Z2830 103),(R (R (R (R Z5144 u56 56) u78 78) u96 96) u120 120)⟩,⟨Z926,Z1973,(R u45 (R u29 Z3115 29) 45),(R (R Z5490 u56 56) u120 120)⟩,⟨Z1160,(R u45 Z2304 45),Z3488,(R (R (R Z5843 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z6402,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,(R u29 Z1477 29),(R u113 Z2603 113),(R Z4254 u20 20)⟩,⟨⟨(R u76 Z488 76),Z7543,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u35 Z1819 35),Z2983,(R (R (R Z5254 u56 56) u79 79) u120 120)⟩,⟨Z983,(R u103 Z2057 103),(R Z3258 u128 128),(R (R Z5573 u56 56) u120 120)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R u45 Z2338 45),Z3547,Z5935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6046,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1315,(R u49 (R Z2505 u33 33) 49),Z3639⟩,⟨⟨(R Z270 u8 8),Z6550,(R Z270 u8 8),(R Z270 u8 8)⟩,(R u29 Z1508 29),(R u113 Z2714 113),(R (R (R Z4537 u56 56) u96 96) u120 120)⟩,⟨Z618,Z1860,Z3030,(R (R Z5366 u20 20) u96 96)⟩,⟨(R u93 Z1076 93),(R Z2184 u108 108),Z3325,(R (R Z5702 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6146,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1360,(R u49 Z2525 49),Z3763⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z6684,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,(R u93 Z1592 93),(R Z2781 u120 120),(R (R (R Z4696 u56 56) u112 112) u120 120)⟩,⟨(R u113 (R u65 Z875 65) 113),Z1943,(R u44 Z3066 44),(R (R Z5439 u56 56) u120 120)⟩,⟨Z1140,(R u44 Z2243 44),Z3424,(R (R (R Z5749 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6246,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1409 u92 92),(R u113 Z2558 113),Z3856⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z7087,(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,Z1753,Z2893,(R (R (R Z5179 u56 56) u78 78) u120 120)⟩,⟨Z933,(R u103 Z2013 103),(R u109 (R u93 Z3150 93) 109),(R (R Z5504 u56 56) u120 120)⟩,⟨Z1170,(R u109 Z2316 109),Z3496,(R (R Z5849 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z6430,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u93 Z1486 93),(R u113 Z2616 113),(R (R (R Z4300 u20 20) u56 56) u120 120)⟩,⟨⟨(R u76 Z501 76),Z7680,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u44 (R u35 Z1823 35) 44),Z2987,(R (R Z5267 u79 79) u96 96)⟩,⟨Z988,(R u109 Z2110 109),Z3263,(R (R Z5582 u56 56) u120 120)⟩,⟨(R u72 Z1233 72),(R u109 Z2363 109),Z3572,Z5962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6062,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1323,(R u113 Z2510 113),Z3645⟩,⟨⟨(R u72 Z286 72),Z6606,(R u72 Z286 72),(R u72 Z286 72)⟩,(R u93 Z1533 93),Z2734,Z4553⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z1867 u99 99),Z3034,(R Z5379 u20 20)⟩,⟨Z1096,(R Z2188 u108 108),Z3352,(R (R (R Z5721 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6158,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1370,(R u49 Z2530 49),Z3794⟩,⟨⟨(R u72 Z383 72),Z6798,(R u72 Z383 72),(R u72 Z383 72)⟩,(R Z1627 u16 16),(R Z2786 u120 120),(R (R Z4718 u56 56) u120 120)⟩,⟨(R Z904 u20 20),Z1957,(R u64 (R u44 Z3071 44) 64),Z5464⟩,⟨Z1145,(R u44 Z2248 44),Z3454,(R (R Z5784 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6354,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1417,(R u49 (R u35 Z2578 35) 49),Z3873⟩,⟨⟨Z429,Z7285,Z429,Z429⟩,Z1761,Z2946,(R (R (R Z5188 u56 56) u78 78) u120 120)⟩,⟨(R Z960 u20 20),(R u103 (R Z2025 u99 99) 103),Z3201,(R (R Z5537 u96 96) u112 112)⟩,⟨Z1187,(R u109 Z2321 109),Z3505,(R (R Z5858 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z6454,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u93 Z1491 93),(R (R Z2653 u20 20) u56 56),Z4334⟩,⟨⟨Z531,Z7761,Z531,Z531⟩,(R u44 (R u35 Z1827 35) 44),Z2991,(R (R Z5305 u79 79) u112 112)⟩,⟨Z1021,(R u109 Z2122 109),(R u64 Z3271 64),(R (R (R Z5604 u56 56) u96 96) u120 120)⟩,⟨(R u29 Z1255 29),(R u45 Z2385 45),Z3589,Z5982⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16955 ok16955)
