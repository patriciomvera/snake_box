import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s20434 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 8855211861385427648542) (lf 548869) (lf 548869)) (node (lf 417835) (lf 139651399532616) (lf 417835) (lf 417835)) (lf 15906709733) (lf 3539291)) (node (node (lf 10537312389) (lf 8855220874082240544808) (lf 10537312389) (lf 10537312389)) (node (lf 614467) (lf 1130494776001740822) (lf 614467) (lf 614467)) (lf 139104396091565) (lf 1144003926019784732)) (node (node (lf 125905692598437) (lf 9372026947921477763116) (lf 125905692598437) (lf 125905692598437)) (node (lf 62128917192777) (lf 140754334613612) (lf 62128917192777) (lf 62128917192777)) (lf 13798700558169410289718) (lf 12215148598)) (node (node (lf 12953444521) (lf 8855401024664405458996) (lf 12953444521) (lf 12953444521)) (node (lf 8389369933) (lf 1153040261929697302) (lf 8389369933) (lf 8389369933)) (lf 3211529) (lf 7527046286976412385308))) (node (node (node (lf 1409392645) (lf 7896017198347805163550) (lf 1409392645) (lf 1409392645)) (node (lf 2056347) (lf 9298167937122211463254) (lf 2056347) (lf 2056347)) (lf 7986798631) (lf 3342697)) (node (node (lf 819742003734659206) (lf 109962437656616) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1646727) (lf 1130537657895387172) (lf 1646727) (lf 1646727)) (lf 16175194347) (lf 1144001175226966046)) (node (node (lf 8486285992611741450374) (lf 7379562416274619760686) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 990910679371776148) (lf 90165322481672) (lf 990910679371776148) (lf 990910679371776148)) (lf 2072701) (lf 12885450816)) (node (node (lf 12282405043) (lf 9298023804341949300790) (lf 12282405043) (lf 12282405043)) (node (lf 6376054815) (lf 1153049058962374692) (lf 6376054815) (lf 6376054815)) (lf 3490077) (lf 7527082315773431414812))) (node (node (node (lf 1237127) (lf 7896107270340352737310) (lf 1237127) (lf 1237127)) (node (lf 12685058205) (lf 16844439560) (lf 12685058205) (lf 12685058205)) (lf 13282160193960349040680) (lf 3187075)) (node (node (lf 1302683) (lf 8264925065921484406828) (lf 1302683) (lf 1302683)) (node (lf 57729796874249) (lf 1062957274601717828) (lf 57729796874249) (lf 57729796874249)) (lf 62129722695761) (lf 900814494413422636)) (node (node (lf 15637749925) (lf 9371909855430677545006) (lf 15637749925) (lf 15637749925)) (node (lf 9076798002144061571222) (lf 17180524552) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304358887615) (lf 1080981565829988419)) (node (node (lf 1098981675319574692) (lf 9372080996614564446262) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1585320401457315920) (lf 140750642348100) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391789) (lf 105563585773596))) (node (node (node (lf 1215997189164187654) (lf 9371954882630858309662) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12953575583) (lf 138004682096648) (lf 12953575583) (lf 12953575583)) (lf 1941613) (lf 774708756574732316)) (node (node (lf 1843357) (lf 7896071249239915102252) (lf 1843357) (lf 1843357)) (node (lf 59928820162573) (lf 1130534362850115672) (lf 59928820162573) (lf 59928820162573)) (lf 16443662547) (lf 1144009973803499566)) (node (node (lf 11068532865973856010252) (lf 7527136372163099492404) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 2056413) (lf 747687700647411726) (lf 2056413) (lf 2056413)) (lf 1157564759124213952) (lf 6641539521041959993372)) (node (node (lf 9076653868811560468630) (lf 9371954901322555981888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990887) (lf 9076870070726705397868) (lf 1990887) (lf 1990887)) (lf 3342661) (lf 9371954881531346681884)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6641611579735509680158) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1548459) (lf 9371909871923351961676) (lf 1548459) (lf 1548459)) (lf 16443613413) (lf 3440993)) (node (node (lf 1237015) (lf 98967321215016) (lf 1237015) (lf 1237015)) (node (lf 97926681079912863791333380) (lf 1062934734277804054) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 130307497500845) (lf 819744752982736926)) (node (node (lf 8412526037914533249156) (lf 7084360467899201519662) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1761491) (lf 140754334679156) (lf 1761491) (lf 1761491)) (lf 140204310323383) (lf 1144014369366499382)) (node (node (lf 16174817455) (lf 123157382692916) (lf 16174817455) (lf 16174817455)) (node (lf 15101305037) (lf 8560036937906308562980) (lf 15101305037) (lf 15101305037)) (lf 3178765) (lf 6641611578635998052380))) (node (node (node (lf 4630814725) (lf 9371756724247253647390) (lf 4630814725) (lf 4630814725)) (node (lf 4362575901) (lf 9372026971011221946454) (lf 4362575901) (lf 4362575901)) (lf 15638257831) (lf 3375473)) (node (node (lf 963870386419851398) (lf 8265105207707556298792) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1761415) (lf 1130522264866586662) (lf 1761415) (lf 1761415)) (lf 140203907735727) (lf 819747502097350696)) (node (node (lf 2751782949) (lf 8855301942174068244526) (lf 2751782949) (lf 2751782949)) (node (lf 1098999269854576788) (lf 140748494503944) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 141304224719085) (lf 1144019866924638272)) (node (node (lf 1482805) (lf 112162400469046) (lf 1482805) (lf 1482805)) (node (lf 17114603743) (lf 1044926379995037734) (lf 17114603743) (lf 17114603743)) (lf 3440927) (lf 9297969746852769595420))) (node (node (node (lf 1006739467) (lf 8265060166213724373022) (lf 1006739467) (lf 1006739467)) (node (lf 16980091037) (lf 90170355646472) (lf 16980091037) (lf 16980091037)) (lf 13282160193960214593576) (lf 3416479)) (node (node (lf 10478164998020038606868) (lf 7084360466799689891884) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15638143177) (lf 140754334285892) (lf 15638143177) (lf 15638143177)) (lf 1657386792527921232) (lf 1008900885470511148)) (node (node (lf 11745468587) (lf 9371954891426951331886) (lf 11745468587) (lf 11745468587)) (node (lf 6510288969) (lf 1071984262045827080) (lf 6510288969) (lf 6510288969)) (lf 9445881521099197104318) (lf 1144031961552699459)) (node (node (lf 1098981675319459988) (lf 7896125303430559924288) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 843877) (lf 9003074065242245660740) (lf 843877) (lf 843877)) (lf 3522875) (lf 7896125283639350624284))) (node (node (node (lf 5570224147) (lf 138549069316126) (lf 5570224147) (lf 5570224147)) (node (lf 17114325175) (lf 17181925384) (lf 17114325175) (lf 17114325175)) (lf 68727060930605) (lf 864776894858919964)) (node (node (lf 319523) (lf 9298023798844391161900) (lf 319523) (lf 319523)) (node (lf 130305886871749) (lf 140754334449752) (lf 130305886871749) (lf 130305886871749)) (lf 1675403390463279156) (lf 918833290969448500)) (node (node (lf 15906349229) (lf 105565196386356) (lf 15906349229) (lf 15906349229)) (node (lf 2056415) (lf 1044926379994693646) (lf 2056415) (lf 2056415)) (lf 3162371) (lf 8264852999531353325596)) (node (node (lf 450601) (lf 138551351017536) (lf 450601) (lf 450601)) (lf 1990819) (lf 3178833) (lf 9372080982320913285148)))) (node (node (node (node (lf 1204359) (lf 8264925058224903012382) (lf 1204359) (lf 1204359)) (node (lf 1564843) (lf 9371954907919625748556) (lf 1564843) (lf 1564843)) (lf 16443547813) (lf 3539297)) (node (node (lf 5838921751) (lf 100066832859176) (lf 5838921751) (lf 5838921751)) (node (lf 112713432342661) (lf 1130538756467507222) (lf 112713432342661) (lf 112713432342661)) (lf 8855504637150434525356) (lf 918821190502998046)) (node (node (lf 88859811084653856798556166) (lf 98967723868206) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564352197) (lf 90162369511432) (lf 14564352197) (lf 14564352197)) (lf 1112522164304265398) (lf 918839882200670272)) (node (node (lf 16174653609) (lf 138550545711156) (lf 16174653609) (lf 16174653609)) (node (lf 1810589) (lf 1153029267752779812) (lf 1810589) (lf 1810589)) (lf 3211535) (lf 7895990175650529263644))) (node (node (node (lf 1105927) (lf 7379562407478526738462) (lf 1105927) (lf 1105927)) (node (lf 8389107765) (lf 131956428636256) (lf 8389107765) (lf 8389107765)) (lf 2023655) (lf 3178869)) (node (node (lf 729111) (lf 131952670539816) (lf 729111) (lf 729111)) (node (lf 48933703852101) (lf 1130533259983028262) (lf 48933703852101) (lf 48933703852101)) (lf 17114718439) (lf 963862690173468712)) (node (node (lf 7046766631) (lf 109962840309806) (lf 7046766631) (lf 7046766631)) (node (lf 103367511432038939215151126) (lf 1062940778772611080) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445872513900345131196) (lf 1008918477656555596)) (node (node (lf 3557072917) (lf 9298122883533751631926) (lf 3557072917) (lf 3557072917)) (node (lf 2089183) (lf 1153040263003439142) (lf 2089183) (lf 2089183)) (lf 3227941) (lf 7896026204447548293148))) (node (node (node (lf 42333143932933) (lf 9371864810638310735902) (lf 42333143932933) (lf 42333143932933)) (node (lf 4362592287) (lf 138001863180296) (lf 4362592287) (lf 4362592287)) (lf 1080992019110232232) (lf 3359103)) (node (node (lf 10551960982613777399830) (lf 9297969755648862617644) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15772262603) (lf 138004547862608) (lf 15772262603) (lf 15772262603)) (lf 17248952559) (lf 1135001672419401772)) (node (node (lf 15772016811) (lf 9372080992216517935150) (lf 15772016811) (lf 15772016811)) (node (lf 123159866687688) (lf 140753461166088) (lf 123159866687688) (lf 123159866687688)) (lf 141304359002305) (lf 1135039058432458864)) (node (node (lf 7986405399) (lf 9298077853035035983936) (lf 7986405399) (lf 7986405399)) (node (lf 843843) (lf 140751984590928) (lf 843843) (lf 843843)) (lf 3473729) (lf 9298077833243826683932))) (node (node (node (lf 1946329107) (lf 7895981175048344272936) (lf 1946329107) (lf 1946329107)) (node (lf 1581121) (lf 138004547862540) (lf 1581121) (lf 1581121)) (lf 139104396091627) (lf 963856087936163868)) (node (node (lf 1368227) (lf 8265105209906579554348) (lf 1368227) (lf 1368227)) (node (lf 129757137707210) (lf 1130538761970434152) (lf 129757137707210) (lf 129757137707210)) (lf 16980549861) (lf 1135006070465912884)) (node (node (lf 11142328850567594852390) (lf 109963242962996) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1728667) (lf 1108015258624950286) (lf 1728667) (lf 1728667)) (lf 3227907) (lf 9371657643955939688476)) (node (node (lf 516157) (lf 9298077857433082495048) (lf 516157) (lf 516157)) (lf 7852597349) (lf 3359063) (lf 8855193846986918133790)))) (node (node (node (node (lf 872488965) (lf 9371729702649489375262) (lf 872488965) (lf 872488965)) (node (lf 1466523) (lf 139651667968076) (lf 1466523) (lf 1466523)) (lf 7986815079) (lf 3178857)) (node (node (lf 118208171532435) (lf 8855301938875533361192) (lf 118208171532435) (lf 118208171532435)) (node (lf 13758931077) (lf 1130522264732368932) (lf 13758931077) (lf 13758931077)) (lf 1957999) (lf 1008893184392585246)) (node (node (lf 127005875314855) (lf 7896026214343152943150) (lf 127005875314855) (lf 127005875314855)) (node (lf 16443449493) (lf 140747420631048) (lf 16443449493) (lf 16443449493)) (lf 2072827) (lf 1008911880586788928)) (node (node (lf 1974441) (lf 7896071254737473241142) (lf 1974441) (lf 1974441)) (node (lf 6510338135) (lf 1107975676206120996) (lf 6510338135) (lf 6510338135)) (lf 3424537) (lf 9297942725255005323292))) (node (node (node (lf 1543626759) (lf 8855301933377975222302) (lf 1543626759) (lf 1543626759)) (node (lf 12953559221) (lf 138554572243056) (lf 12953559221) (lf 12953559221)) (lf 62129454227529) (lf 3252619)) (node (node (lf 1261056275651919880) (lf 9372080988917983051816) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 48933166948361) (lf 138001863278660) (lf 48933166948361) (lf 48933166948361)) (lf 1974385) (lf 1134999476013858856)) (node (node (lf 57727112224777) (lf 8265105211006091182126) (lf 57727112224777) (lf 57727112224777)) (node (lf 135804250415255) (lf 1044942872669356040) (lf 135804250415255) (lf 135804250415255)) (lf 14093884496544902398014) (lf 1135019267223158860)) (node (node (lf 103915996881045) (lf 9298239977124063477814) (lf 103915996881045) (lf 103915996881045)) (node (lf 12986944728738600517712) (lf 1153051258119880742) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227943) (lf 7527136358968959959068))) (node (node (node (lf 9887797121270128132100) (lf 9298122870339612098590) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4228243487) (lf 127553751547912) (lf 4228243487) (lf 4228243487)) (lf 15906726091) (lf 3506559)) (node (node (lf 1302685) (lf 100067101294636) (lf 1302685) (lf 1302685)) (node (lf 1679437) (lf 1044953871208480856) (lf 1679437) (lf 1679437)) (lf 1153054011731837160) (lf 900815593925050414)) (node (node (lf 59926403915789) (lf 100067638165556) (lf 59926403915789) (lf 59926403915789)) (node (lf 104576584825608356753915930) (lf 17180524556) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304224686305) (lf 17046683715)) (node (node (lf 1107989974220161190) (lf 117660629778496) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1892581) (lf 1153049062452035672) (lf 1892581) (lf 1892581)) (lf 3178821) (lf 9298122869240100470812))) (node (node (node (lf 99516339626131) (lf 6715398561528040243240) (lf 99516339626131) (lf 99516339626131)) (node (lf 1581245) (lf 1130533258775068692) (lf 1581245) (lf 1581245)) (lf 130307900154029) (lf 1080949679992627228)) (node (node (lf 29140078370853) (lf 8855446056262632734764) (lf 29140078370853) (lf 29140078370853)) (node (lf 15973728458) (lf 1130534364192292972) (lf 15973728458) (lf 15973728458)) (lf 1135041812513980596) (lf 864791194952532022)) (node (node (lf 1071961176664260774) (lf 8855355988668131672116) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1810525) (lf 1153040261795479572) (lf 1810525) (lf 1810525)) (lf 3514795) (lf 92369446043676)) (node (node (lf 516147) (lf 123158724870216) (lf 516147) (lf 516147)) (lf 7315693605) (lf 3539287) (lf 7084324430306089467934))))) (node (node (node (node (node (lf 90119) (lf 94568603549726) (lf 90119) (lf 90119)) (node (lf 94905178124558540946620442) (lf 9372081006510169096264) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 16443580645) (lf 3318163)) (node (node (lf 12147990677) (lf 95668786282536) (lf 12147990677) (lf 12147990677)) (node (lf 680003) (lf 137998776270870) (lf 680003) (lf 680003)) (lf 132507057627309) (lf 1144000075715338268)) (node (node (lf 99517413499013) (lf 138550008840236) (lf 99517413499013) (lf 99517413499013)) (node (lf 1513262256791060552) (lf 1130537662861443182) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 140204310421719) (lf 12214362166)) (node (node (lf 1433769) (lf 117659824472116) (lf 1433769) (lf 1433769)) (node (lf 6241755165) (lf 9076861016248450646038) (lf 6241755165) (lf 6241755165)) (lf 3227913) (lf 7895981168451274506268))) (node (node (node (lf 2483134469) (lf 8855247890182446678046) (lf 2483134469) (lf 2483134469)) (node (lf 9224227824150015983770) (lf 9371954913417183887446) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16040927463) (lf 3195245)) (node (node (lf 963857191810515078) (lf 8855355982071061905448) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 15503909065) (lf 140754334023716) (lf 15503909065) (lf 15503909065)) (lf 140203907735783) (lf 774711505823563816)) (node (node (lf 8486322021408760414342) (lf 7527136368864564609070) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1098999269854691476) (lf 972867685371379720) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 14020088513050675347516) (lf 1135012670153392192)) (node (node (lf 12148170899) (lf 7896107283534492270646) (lf 12148170899) (lf 12148170899)) (node (lf 8523603999) (lf 9076861023945032040484) (lf 8523603999) (lf 8523603999)) (lf 3522845) (lf 7896017197248293535772))) (node (node (node (lf 1368199) (lf 8855337962174994251806) (lf 1368199) (lf 1368199)) (node (lf 16980091061) (lf 85222083428360) (lf 16980091061) (lf 16980091061)) (lf 108807456308923179341512744) (lf 3219847)) (node (node (lf 1269907) (lf 95669054717996) (lf 1269907) (lf 1269907)) (node (lf 57730333745161) (lf 1130533261996294212) (lf 57730333745161) (lf 57730333745161)) (lf 1657386792662171752) (lf 918828892922937388)) (node (node (lf 127554691580068) (lf 8855446057362144362542) (lf 127554691580068) (lf 127554691580068)) (node (lf 1777753) (lf 1044953867785797640) (lf 1777753) (lf 1777753)) (lf 9445881521099734106334) (lf 14362001475)) (node (node (lf 1098981675319574676) (lf 7896107289032050409536) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1585320401323098192) (lf 8560262135479863541828) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3457325) (lf 9298023790048298139676))) (node (node (node (lf 1215997190170861578) (lf 131951999451166) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 17114341567) (lf 138005084798984) (lf 17114341567) (lf 17114341567)) (lf 68726792478765) (lf 783715955829489692)) (node (node (lf 1843393) (lf 8265006130714777223212) (lf 1843393) (lf 1843393)) (node (lf 59928551661581) (lf 1130537661385048152) (lf 59928551661581) (lf 59928551661581)) (lf 16577880275) (lf 819754099167117364)) (node (node (lf 11611234469) (lf 7896071253637961613364) (lf 11611234469) (lf 11611234469)) (node (lf 1810587) (lf 90165322481678) (lf 1810587) (lf 1810587)) (lf 9482770506746634698944) (lf 7084261378811794538524)) (node (node (lf 4362526773) (lf 131954281152576) (lf 4362526773) (lf 4362526773)) (node (lf 1892515) (lf 9076897092324469669996) (lf 1892515) (lf 1892515)) (lf 3391821) (lf 131951865233436)))) (node (node (node (node (lf 1106053) (lf 7084333437505344225310) (lf 1106053) (lf 1106053)) (node (lf 1548443) (lf 8855446073854818779212) (lf 1548443) (lf 1548443)) (lf 15906676933) (lf 3473761)) (node (node (lf 2080563219) (lf 9297969753449839362088) (lf 2080563219) (lf 2080563219)) (node (lf 11953940559313576148996) (lf 1130533258909286422) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 139104127393965) (lf 864780749256523806)) (node (node (lf 8412526040113556504708) (lf 7527082325669036064814) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1990867) (lf 140754334695542) (lf 1990867) (lf 1990867)) (lf 140204310192311) (lf 900825489529700416)) (node (node (lf 1974447) (lf 131953475846196) (lf 1974447) (lf 1974447)) (node (lf 16980386013) (lf 8707610890496253411364) (lf 16980386013) (lf 16980386013)) (lf 3195149) (lf 6715398554930970476572))) (node (node (node (lf 11074183301) (lf 7084369466302363254814) (lf 11074183301) (lf 11074183301)) (node (lf 8389140541) (lf 138552827412566) (lf 8389140541) (lf 8389140541)) (lf 16577847527) (lf 3408241)) (node (node (lf 188437) (lf 117659019165736) (lf 188437) (lf 188437)) (node (lf 1892487) (lf 1044926383417786406) (lf 1892487) (lf 1892487)) (lf 16175194287) (lf 864783498371137576)) (node (node (lf 22542605918217) (lf 105564793733166) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761367) (lf 91264834125832) (lf 1761367) (lf 1761367)) (lf 141304224719037) (lf 1008916278633300040)) (node (node (lf 3557187621) (lf 8265105215404137693238) (lf 3557187621) (lf 3557187621)) (node (lf 1827031) (lf 140748629082150) (lf 1827031) (lf 1827031)) (lf 3490079) (lf 9371756723147742019612))) (node (node (node (lf 111062084173963) (lf 8855355976573503766558) (lf 111062084173963) (lf 111062084173963)) (node (lf 1564735) (lf 137999715434504) (lf 1564735) (lf 1564735)) (lf 1080992019110461640) (lf 3473789)) (node (node (lf 10478164998020038606860) (lf 7527082324569524437036) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 127557845983428) (lf 138003205521488) (lf 127557845983428) (lf 127557845983428)) (lf 132507192107241) (lf 1080958479508570156)) (node (node (lf 11611234443) (lf 9372026949020989390894) (lf 11611234443) (lf 11611234443)) (node (lf 15101272279) (lf 140753058463752) (lf 15101272279) (lf 15101272279)) (lf 9408965512754617893054) (lf 15033172035)) (node (node (lf 1499191) (lf 8265060184905422045248) (lf 1499191) (lf 1499191)) (node (lf 942181) (lf 9076861041537218084932) (lf 942181) (lf 942181)) (lf 3350935) (lf 8265060165114212745244))) (node (node (node (lf 10134659219) (lf 139648580960286) (lf 10134659219) (lf 10134659219)) (node (lf 12819226783) (lf 138001863180300) (lf 12819226783) (lf 12819226783)) (lf 62129722466349) (lf 900805692213452828)) (node (node (lf 352291) (lf 109962706092076) (lf 352291) (lf 352291)) (node (lf 130306960629957) (lf 1062977065811017832) (lf 130306960629957) (lf 130306960629957)) (lf 16980549875) (lf 918833285130903604)) (node (node (lf 1062952877763674276) (lf 9298023803242437673012) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1826971) (lf 140750642249742) (lf 1826971) (lf 1826971)) (lf 3187075) (lf 8855148809891132719132)) (node (node (lf 532533) (lf 139650862661696) (lf 532533) (lf 532533)) (lf 1089999768121016482) (lf 3244369) (lf 6420223629252828135454)))) (node (node (node (node (lf 1335431) (lf 8855220868584682405918) (lf 1335431) (lf 1335431)) (node (lf 1564827) (lf 131955086458956) (lf 1564827) (lf 1564827)) (lf 15369543845) (lf 3162467)) (node (node (lf 47832447049751) (lf 7527136365566029725736) (lf 47832447049751) (lf 47832447049751)) (node (lf 15369576645) (lf 140754333909014) (lf 15369576645) (lf 15369576645)) (lf 9298240007368015970476) (lf 963859941058854942)) (node (node (lf 88859811120682653817520134) (lf 9297969756748374245422) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161584277) (lf 91262015356936) (lf 14161584277) (lf 14161584277)) (lf 9372058511608756486326) (lf 963875879145439267)) (node (node (lf 1581229) (lf 139650057355316) (lf 1581229) (lf 1581229)) (node (lf 16980353229) (lf 972867685371740196) (lf 16980353229) (lf 16980353229)) (lf 3244303) (lf 8264925057125391384604))) (node (node (node (lf 1006706695) (lf 7527136360068471586846) (lf 1006706695) (lf 1006706695)) (node (lf 4094009373) (lf 9298240000213807661152) (lf 4094009373) (lf 4094009373)) (lf 16577781927) (lf 3228021)) (node (node (lf 172041) (lf 9298239969427482083368) (lf 172041) (lf 172041)) (node (lf 57729796874309) (lf 1130534359494672422) (lf 57729796874309) (lf 57729796874309)) (lf 16040911023) (lf 1008898686447255592)) (node (node (lf 57727112241161) (lf 8265060175009817395246) (lf 57727112241161) (lf 57727112241161)) (node (lf 12618104422856315822102) (lf 140748628738056) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 9445872513900345000124) (lf 1080976071694614604)) (node (node (lf 7852171301) (lf 9371909859828724056118) (lf 7852171301) (lf 7852171301)) (node (lf 1826975) (lf 8707908129171172032550) (lf 1826975) (lf 1826975)) (lf 3309861) (lf 100066027552796))) (node (node (node (lf 42334217674757) (lf 8265105202209998159902) (lf 42334217674757) (lf 42334217674757)) (node (lf 8523358271) (lf 16844980232) (lf 8523358271) (lf 8523358271)) (lf 1080992018976014504) (lf 3383707)) (node (node (lf 10551960982613777399822) (lf 9371756731943835041836) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13758980235) (lf 138004682096720) (lf 13758980235) (lf 13758980235)) (lf 16175177961) (lf 1144008874291871788)) (node (node (lf 8633859947400709554314) (lf 7084369478396991160372) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 778333) (lf 140748494503948) (lf 778333) (lf 778333)) (lf 141304358904033) (lf 1135039055815114819)) (node (node (lf 65424633159703) (lf 9371864829330008408128) (lf 65424633159703) (lf 65424633159703)) (node (lf 876611) (lf 140753058463824) (lf 876611) (lf 876611)) (lf 3506497) (lf 9371864809538799108124))) (node (node (node (lf 29139004465171) (lf 8855211866882985787432) (lf 29139004465171) (lf 29139004465171)) (node (lf 175926223028284) (lf 129752774836238) (lf 175926223028284) (lf 175926223028284)) (lf 132507057873101) (lf 1008895937198424092)) (node (node (lf 1400995) (lf 8855401020266358947884) (lf 1400995) (lf 1400995)) (node (lf 1062970472097464516) (lf 140753058881640) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 139104664461493) (lf 1144013269854748707)) (node (node (lf 11142328850567594852366) (lf 9298059832039456702516) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 2056395) (lf 140753326931982) (lf 2056395) (lf 2056395)) (lf 3416479) (lf 6420223628153316507676)) (node (node (lf 499755) (lf 8855401035659521736776) (lf 499755) (lf 499755)) (lf 7047258181) (lf 3408215) (lf 92369580261406)))) (node (node (node (node (lf 1409359877) (lf 6715425577628246376478) (lf 1409359877) (lf 1409359877)) (node (lf 2056371) (lf 9372081008709192351820) (lf 2056371) (lf 2056371)) (lf 7047274535) (lf 3211625)) (node (node (lf 100615985488007) (lf 105564391079976) (lf 100615985488007) (lf 100615985488007)) (node (lf 1026932878649892996) (lf 1044925283906158628) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 69826572574767) (lf 1080950779504255006)) (node (node (lf 100617059360903) (lf 8855256906177794457646) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832672917) (lf 82468740972552) (lf 14832672917) (lf 14832672917)) (lf 2089211) (lf 1008911876090257472)) (node (node (lf 1974465) (lf 8265006136212335362102) (lf 1974465) (lf 1974465)) (node (lf 8523620447) (lf 8560262117887677497380) (lf 8523620447) (lf 8523620447)) (lf 3375389) (lf 9371729701549977747484))) (node (node (node (lf 2617368583) (lf 105563719991326) (lf 2617368583) (lf 2617368583)) (node (lf 12953559213) (lf 139654889193596) (lf 12953559213) (lf 12953559213)) (lf 57731139051561) (lf 3277175)) (node (node (lf 237595) (lf 6641611587432091074604) (lf 237595) (lf 237595)) (node (lf 57729259970569) (lf 972885277557686299) (lf 57729259970569) (lf 57729259970569)) (lf 62129856946281) (lf 1144006675268616232)) (node (node (lf 7046766601) (lf 8855401021365870575662) (lf 7046766601) (lf 7046766601)) (node (lf 16577650899) (lf 140750642249736) (lf 16577650899) (lf 16577650899)) (lf 14093884496544365527102) (lf 1135019264605519939)) (node (node (lf 134702859460773) (lf 9372026953419035902006) (lf 134702859460773) (lf 134702859460773)) (node (lf 12986944728738600517712) (lf 1153052357631524902) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260711) (lf 7896071240443822080028))) (node (node (node (lf 25840603750411) (lf 9371909846634584522782) (lf 25840603750411) (lf 25840603750411)) (node (lf 8523341871) (lf 138004279394312) (lf 8523341871) (lf 8523341871)) (lf 16040943819) (lf 3539327)) (node (node (lf 1581215) (lf 9297978762848117375020) (lf 1581215) (lf 1581215)) (node (lf 59928820162629) (lf 1130531064315183192) (lf 59928820162629) (lf 59928820162629)) (lf 7986913395) (lf 918829992434565166)) (node (node (lf 11068532865973856059428) (lf 9297978767246163886132) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1827037) (lf 140751984590860) (lf 1827037) (lf 1827037)) (lf 141304224686273) (lf 1144052852273938499)) (node (node (lf 1107989974220161174) (lf 9298122889031309770816) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1925349) (lf 9076861052532334362712) (lf 1925349) (lf 1925349)) (lf 3195205) (lf 9371909845535072895004))) (node (node (node (lf 10537312403) (lf 7527055300772736909352) (lf 10537312403) (lf 10537312403)) (node (lf 17248559293) (lf 1130534358286712852) (lf 17248559293) (lf 17248559293)) (lf 139104396091621) (lf 10940022812)) (node (node (lf 88255274378863047984037892) (lf 123156845821996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 53331750395977) (lf 1099008061853302892) (lf 53331750395977) (lf 53331750395977)) (lf 2023543) (lf 864791188510081078)) (node (node (lf 11745468585) (lf 112162266251316) (lf 11745468585) (lf 11745468585)) (node (lf 6510321741) (lf 9076861015148939018260) (lf 6510321741) (lf 6510321741)) (lf 3547567) (lf 9297915703657241051164)) (node (node (lf 516139) (lf 131954818023496) (lf 516139) (lf 516139)) (lf 7852564549) (lf 3359067) (lf 7527046288075924013086))))) (node (node (node (node (node (lf 548871) (lf 9297933719155262193694) (lf 548871) (lf 548871)) (node (lf 1564861) (lf 8265105227498765598796) (lf 1564861) (lf 1564861)) (lf 15638241477) (lf 3375457)) (node (node (lf 12147925125) (lf 9297942731852075089960) (lf 12147925125) (lf 12147925125)) (node (lf 1613893) (lf 1130522263792844822) (lf 1613893) (lf 1613893)) (lf 139104127590605) (lf 756694358199435294)) (node (node (lf 125906229502117) (lf 139649520484396) (lf 125906229502117) (lf 125906229502117)) (node (lf 1513271052884082760) (lf 1130538762373087342) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 140204310421687) (lf 1135007169977540662)) (node (node (lf 16174669993) (lf 9298122882434240004148) (lf 16174669993) (lf 16174669993)) (node (lf 8389369885) (lf 747687703466000420) (lf 8389369885) (lf 8389369885)) (lf 3293449) (lf 94568469331996))) (node (node (node (lf 4630618117) (lf 98966650126366) (lf 4630618117) (lf 4630618117)) (node (lf 4362575925) (lf 131955757547606) (lf 4362575925) (lf 4362575925)) (lf 16577798375) (lf 3244397)) (node (node (lf 963870386419851410) (lf 112161460944936) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 14430052487) (lf 1130511269750145062) (lf 14430052487) (lf 14430052487)) (lf 16175194343) (lf 783718705078321192)) (node (node (lf 8486322024707295297670) (lf 7896071250339426730030) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1098997070428668052) (lf 1044925280483049480) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 14020088513050675216444) (lf 1135012667535679552)) (node (node (lf 16308936883) (lf 109963377180726) (lf 16308936883) (lf 16308936883)) (node (lf 15101321431) (lf 1153051257985663012) (lf 15101321431) (lf 15101321431)) (lf 3359007) (lf 8855247889082935050268))) (node (node (node (lf 4899282953) (lf 109961766567966) (lf 4899282953) (lf 4899282953)) (node (lf 12684992669) (lf 137998641561608) (lf 12684992669) (lf 12684992669)) (lf 13282128667113555558440) (lf 3375485)) (node (node (lf 1269899) (lf 9371729710346070769708) (lf 1269899) (lf 1269899)) (node (lf 14564270277) (lf 1130534361507938372) (lf 14564270277) (lf 14564270277)) (lf 1657386792662171728) (lf 918828887084392492)) (node (node (lf 1400875) (lf 123156980039726) (lf 1400875) (lf 1400875)) (node (lf 6510288983) (lf 140751984590856) (lf 6510288983) (lf 6510288983)) (lf 9445881521099734106302) (lf 1135024762163740739)) (node (node (lf 1098977826827436180) (lf 8265042170506912530496) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 17248821465) (lf 1153040265016705092) (lf 17248821465) (lf 17248821465)) (lf 3359023) (lf 9371810766343270563868))) (node (node (node (lf 1215997190170861574) (lf 9298239963929923944478) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12819292335) (lf 138005219033096) (lf 12819292335) (lf 12819292335)) (lf 62129722662957) (lf 819740898585133084)) (node (node (lf 123158188507292) (lf 8855301941074556616748) (lf 123158188507292) (lf 123158188507292)) (node (lf 100344827939109294114947140) (lf 1130538760896692312) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9224480056519836713138) (lf 864790095440904244)) (node (node (lf 12684992677) (lf 8265006135112823734324) (lf 12684992677) (lf 12684992677)) (node (lf 1827027) (lf 1044925280483049486) (lf 1827027) (lf 1827027)) (lf 1157564758318907584) (lf 7526983236581629083676)) (node (node (lf 450613) (lf 9298239982621621616704) (lf 450613) (lf 450613)) (node (lf 1990891) (lf 1153056760375722092) (lf 1990891) (lf 1990891)) (lf 3457357) (lf 138548935098396)))) (node (node (node (node (lf 1204357) (lf 7527055295275178770462) (lf 1204357) (lf 1204357)) (node (lf 2056381) (lf 123158993305676) (lf 2056381) (lf 2056381)) (lf 15906676901) (lf 3490145)) (node (node (lf 3691241495) (lf 7379517376979811090472) (lf 3691241495) (lf 3691241495)) (node (lf 11953940561512599404548) (lf 1130534358420930582) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 9298240007368016167116) (lf 864777994370547742)) (node (node (lf 1368103) (lf 7896017207143898185774) (lf 1368103) (lf 1368103)) (node (lf 1728659) (lf 127550328242184) (lf 1728659) (lf 1728659)) (lf 1144050111280365782) (lf 918839882200645667)) (node (node (lf 12953428137) (lf 9298239976024551850036) (lf 12953428137) (lf 12953428137)) (node (lf 1810637) (lf 1153012775078117412) (lf 1810637) (lf 1810637)) (lf 3244301) (lf 7084333436405832597532))) (node (node (node (lf 13221666949) (lf 8264961087021922041886) (lf 13221666949) (lf 13221666949)) (node (lf 4094074925) (lf 139652339056726) (lf 4094074925) (lf 4094074925)) (lf 1958119) (lf 3457393)) (node (node (lf 5972877333) (lf 9298122875837170237480) (lf 5972877333) (lf 5972877333)) (node (lf 126458200129670) (lf 1130531060959739942) (lf 126458200129670) (lf 126458200129670)) (lf 17114718443) (lf 900812295390167080)) (node (node (lf 57727112241189) (lf 9298023799943902789678) (lf 57727112241189) (lf 57727112241189)) (node (lf 65426915254295) (lf 972868784883023880) (lf 65426915254295) (lf 65426915254295)) (lf 141304224653501) (lf 13422362691)) (node (node (lf 7852171315) (lf 8855401025763917086774) (lf 7852171315) (lf 7852171315)) (node (lf 17114587351) (lf 8560262118987189125158) (lf 17114587351) (lf 17114587351)) (lf 3522847) (lf 7084369465202851627036))) (node (node (node (lf 24740957888523) (lf 112160789856286) (lf 24740957888523) (lf 24740957888523)) (node (lf 4362592311) (lf 91269867290632) (lf 4362592311) (lf 4362592311)) (lf 1080992019110461608) (lf 3506557)) (node (node (lf 990895282651873428) (lf 8855247897879028072492) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1663051) (lf 138004279394384) (lf 1663051) (lf 1663051)) (lf 16175194349) (lf 11543273516)) (node (node (lf 15772000427) (lf 138550143057966) (lf 15772000427) (lf 15772000427)) (node (lf 14564384969) (lf 1108015258624950280) (lf 14564384969) (lf 14564384969)) (lf 141304359002353) (lf 1135030262339436640)) (node (node (lf 3691307031) (lf 8855355995265201438784) (lf 3691307031) (lf 3691307031)) (node (lf 827459) (lf 1153051260133146692) (lf 827459) (lf 827459)) (lf 3375425) (lf 8855355975473992138780))) (node (node (node (lf 7748434236364146507923) (lf 7084324435803647606824) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325167) (lf 16844980236) (lf 17114325167) (lf 17114325167)) (lf 68726792233005) (lf 918823944650850332)) (node (node (lf 417827) (lf 8265060173910305767468) (lf 417827) (lf 417827)) (node (lf 1062970472097464516) (lf 1130533264412213352) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 139104664576181) (lf 963869282075697204)) (node (node (lf 1433647) (lf 9371810779537410097204) (lf 1433647) (lf 1433647)) (node (lf 1728715) (lf 17180524558) (lf 1728715) (lf 1728715)) (lf 3195139) (lf 86871887822876)) (node (node (lf 434217) (lf 9372081002112122585152) (lf 434217) (lf 434217)) (lf 1876069) (lf 3195219) (lf 6641584558137745408030)))) (node (node (node (node (lf 1335443) (lf 95668115193886) (lf 1335443) (lf 1335443)) (node (lf 2056383) (lf 9298239989218691383372) (lf 2056383) (lf 2056383)) (lf 1892455) (lf 3195235)) (node (node (lf 84023517546408279781031942) (lf 7896071247040891846696) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13490495621) (lf 747687708499165220) (lf 13490495621) (lf 13490495621)) (lf 9298226494919463764140) (lf 963857187447791646)) (node (node (lf 88859811120685952352403462) (lf 9371756733043346669614) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16443449541) (lf 127550328258568) (lf 16443449541) (lf 16443449541)) (lf 1024123) (lf 963875884313002048)) (node (node (lf 1974445) (lf 9372080995515052818484) (lf 1974445) (lf 1974445)) (node (lf 14832738461) (lf 1044925280483409956) (lf 14832738461) (lf 14832738461)) (lf 3326223) (lf 8855220867485170778140))) (node (node (node (lf 1543577607) (lf 7896071241543333707806) (lf 1543577607) (lf 1543577607)) (node (lf 8389107757) (lf 138553498501216) (lf 8389107757) (lf 8389107757)) (lf 1892519) (lf 3162487)) (node (node (lf 729109) (lf 138549740404776) (lf 729109) (lf 729109)) (node (lf 44535120437257) (lf 140748629696550) (lf 44535120437257) (lf 44535120437257)) (lf 17114718383) (lf 1080956280485314600)) (node (node (lf 2751766537) (lf 112161863598126) (lf 2751766537) (lf 2751766537)) (node (lf 16577667287) (lf 107757508788232) (lf 16577667287) (lf 16577667287)) (lf 9445872513899808129212) (lf 13690830883)) (node (node (lf 7852171285) (lf 123157516910646) (lf 7852171285) (lf 7852171285)) (node (lf 17114587295) (lf 1153049059096592422) (lf 17114587295) (lf 17114587295)) (lf 3162407) (lf 9371765730346996776988))) (node (node (node (lf 42334217805837) (lf 8855401012569777553438) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228309023) (lf 118757658394632) (lf 4228309023) (lf 4228309023)) (lf 7449976939) (lf 3408255)) (node (node (lf 14966579351) (lf 7084369473998944649260) (lf 14966579351) (lf 14966579351)) (node (lf 1925323) (lf 138005084799056) (lf 1925323) (lf 1925323)) (lf 17248952557) (lf 864786796906020910)) (node (node (lf 1417261) (lf 7527091336166825705524) (lf 1417261) (lf 1417261)) (node (lf 761939) (lf 140748628738060) (lf 761939) (lf 761939)) (lf 141304358904001) (lf 16912769148)) (node (node (lf 135801968320663) (lf 8265105220901695832128) (lf 135801968320663) (lf 135801968320663)) (node (lf 942147) (lf 1108015258624950352) (lf 942147) (lf 942147)) (lf 3522881) (lf 8855401011470265925660))) (node (node (node (lf 3557007381) (lf 94569274638376) (lf 3557007381) (lf 3557007381)) (node (lf 1581247) (lf 1130493676355878932) (lf 1581247) (lf 1581247)) (lf 139104127639757) (lf 1008892084880957468)) (node (node (lf 1466531) (lf 117659287601196) (lf 1466531) (lf 1466531)) (node (lf 129757137707204) (lf 140754334580840) (lf 129757137707204) (lf 129757137707204)) (lf 16980549813) (lf 1144013269854871604)) (node (node (lf 16040452263) (lf 9371846808334429126708) (lf 16040452263) (lf 16040452263)) (node (lf 1663131) (lf 738671708118220820) (lf 1663131) (lf 1663131)) (lf 3449251) (lf 7527028272577902870556)) (node (node (lf 499739) (lf 117661166649416) (lf 499739) (lf 499739)) (lf 7047258149) (lf 3424599) (lf 9297915704756752678942)))) (node (node (node (node (lf 2483101701) (lf 7084360459103108497438) (lf 2483101701) (lf 2483101701)) (node (lf 1400987) (lf 8855446079352376918102) (lf 1400987) (lf 1400987)) (lf 7986864231) (lf 3228009)) (node (node (lf 118208171532423) (lf 9371810772940340330536) (lf 118208171532423) (lf 118208171532423)) (node (lf 1761481) (lf 1130531060825522212) (lf 1761481) (lf 1761481)) (lf 69826438324271) (lf 10603749406)) (node (node (lf 127005875364007) (lf 100067235512366) (lf 127005875364007) (lf 127005875364007)) (node (lf 16443285653) (lf 1044917583901540360) (lf 16443285653) (lf 16443285653)) (lf 2056435) (lf 1080969474624847936)) (node (node (lf 1080969475363537064) (lf 8855301946572114755638) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 6510338079) (lf 1153040262869221412) (lf 6510338079) (lf 6510338079)) (lf 3391773) (lf 7084360458003596869660))) (node (node (node (lf 2617434119) (lf 9298023791147809767454) (lf 2617434119) (lf 2617434119)) (node (lf 16980123837) (lf 17181139067) (lf 16980123837) (lf 16980123837)) (lf 62129453998121) (lf 3342711)) (node (node (lf 253979) (lf 6715398563727063498796) (lf 253979) (lf 253979)) (node (lf 57730333810761) (lf 1130522266879852612) (lf 57730333810761) (lf 57730333810761)) (lf 62129856946257) (lf 783720904101576748)) (node (node (lf 11342766245) (lf 117659421818926) (lf 11342766245) (lf 11342766245)) (node (lf 14430134423) (lf 118753162035208) (lf 14430134423) (lf 14430134423)) (lf 141304358953199) (lf 1144026466477916236)) (node (node (lf 134702322458773) (lf 138550679928886) (lf 134702322458773) (lf 134702322458773)) (node (lf 1585320401457348696) (lf 972885277557784644) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326247) (lf 8265006121918684200988))) (node (node (node (lf 25840603750407) (lf 123155906297886) (lf 25840603750407) (lf 25840603750407)) (node (lf 8523341855) (lf 129752774836232) (lf 8523341855) (lf 8523341855)) (lf 16040943787) (lf 711654507528044572)) (node (node (lf 1843359) (lf 9371765739143089799212) (lf 1843359) (lf 1843359)) (node (lf 44535388872717) (lf 1062968269717995608) (lf 44535388872717) (lf 44535388872717)) (lf 7986896979) (lf 918829986596020270)) (node (node (lf 11068532857727317475340) (lf 9371765743541136310324) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1810643) (lf 1108015258624950284) (lf 1810643) (lf 1810643)) (lf 141304224555201) (lf 6346391615862070296604)) (node (node (lf 1107986125593821334) (lf 9371909865326282195008) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1876131) (lf 1153051261475323992) (lf 1876131) (lf 1876131)) (lf 3227973) (lf 123155772080156))) (node (node (node (lf 12147925139) (lf 7895990182247599030312) (lf 12147925139) (lf 12147925139)) (node (lf 2105537) (lf 1130537656821645332) (lf 2105537) (lf 2105537)) (lf 132507057823949) (lf 10469531676)) (node (node (lf 88255274414891845003001860) (lf 9298167914032467279916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 62127843418185) (lf 1130537662727225452) (lf 62127843418185) (lf 62127843418185)) (lf 69826975260759) (lf 918834384642531382)) (node (node (lf 12953444525) (lf 9298077846437966217268) (lf 12953444525) (lf 12953444525)) (node (lf 8389402717) (lf 738672807629848598) (lf 8389402717) (lf 8389402717)) (lf 3383707) (lf 6420241642551826022428)) (node (node (lf 516123) (lf 9372026963314640552008) (lf 516123) (lf 516123)) (lf 7852564517) (lf 3391835) (lf 7895981169550786134046))))) (node (node (node (node (node (lf 548883) (lf 9371720695450234617886) (lf 548883) (lf 548883)) (node (lf 1548467) (lf 117661435084876) (lf 1548467) (lf 1548467)) (lf 15638241445) (lf 3408225)) (node (node (lf 810733704834072708) (lf 7527082322370501181480) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11953940561512800755778) (lf 1130531059885998102) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 139104127590573) (lf 783715955963707422)) (node (node (lf 8412490009117514285188) (lf 9372080991117006307372) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12470512451469747699730) (lf 140754334629998) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 140204310323415) (lf 1144014371850010678)) (node (node (lf 1581231) (lf 9371909858729212428340) (lf 1581231) (lf 1581231)) (node (lf 1843421) (lf 7969741127546529169444) (lf 1843421) (lf 1843421)) (lf 3326217) (lf 9297933718055750565916))) (node (node (node (lf 2483200005) (lf 9297969747952281223198) (lf 2483200005) (lf 2483200005)) (node (lf 4362575917) (lf 9298239994716249522262) (lf 4362575917) (lf 4362575917)) (lf 1908967) (lf 3285391)) (node (node (lf 963870385950048390) (lf 9298077839840896450600) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1892567) (lf 137999850012710) (lf 1892567) (lf 1892567)) (lf 17114734831) (lf 810740302842593320)) (node (node (lf 1384489) (lf 8265006131814288850990) (lf 1384489) (lf 1384489)) (node (lf 1098999269451923604) (lf 1062939679260966920) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 14020088513050138345532) (lf 1144019869408149568)) (node (node (lf 16308953267) (lf 8265060179407863906358) (lf 16308953267) (lf 16308953267)) (node (lf 1843423) (lf 1153052357497307172) (lf 1843423) (lf 1843423)) (lf 3408159) (lf 98966515908636))) (node (node (node (lf 9740205152082650513412) (lf 7896125284738862252062) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16980091053) (lf 137998775795720) (lf 16980091053) (lf 16980091053)) (lf 13282160193960348811304) (lf 3391869)) (node (node (lf 1286173) (lf 6715425585324827770924) (lf 1286173) (lf 1286173)) (node (lf 15638012101) (lf 1130538759554515012) (lf 15638012101) (lf 15638012101)) (lf 1657386792662138960) (lf 1008900880973791267)) (node (node (lf 3154485291) (lf 9298167915131978907694) (lf 3154485291) (lf 3154485291)) (node (lf 5973401673) (lf 1062977062656868360) (lf 5973401673) (lf 5973401673)) (lf 9445881521099733975230) (lf 1144031961552699427)) (node (node (lf 9002857884217955877012) (lf 109964048269376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1153045214564942040) (lf 1153049061109858372) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3359035) (lf 109961632350236))) (node (node (node (lf 1543675923) (lf 9372026940224896368670) (lf 1543675923) (lf 1543675923)) (node (lf 12819292319) (lf 17181138952) (lf 12819292319) (lf 12819292319)) (lf 68727060930637) (lf 864780749122306076)) (node (node (lf 303139) (lf 105564659515436) (lf 303139) (lf 303139)) (node (lf 100344827939109294114947084) (lf 140751984877656) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2007157) (lf 900818892459933748)) (node (node (lf 15906218149) (lf 8855301945472603127860) (lf 15906218149) (lf 15906218149)) (node (lf 1827019) (lf 140748494503950) (lf 1827019) (lf 1827019)) (lf 1157563658807279808) (lf 7895918118056491204636)) (node (node (lf 532535) (lf 9372026958916594040896) (lf 532535) (lf 532535)) (lf 1925283) (lf 3490125) (lf 139648446742556)))) (node (node (node (node (lf 1335429) (lf 7895990176750040891422) (lf 1335429) (lf 1335429)) (node (lf 1564851) (lf 9298167931624653324364) (lf 1564851) (lf 1564851)) (lf 16443547845) (lf 3514795)) (node (node (lf 5838725143) (lf 7527091329569755938856) (lf 5838725143) (lf 5838725143)) (node (lf 13758963909) (lf 1130537656955863062) (lf 13758963909) (lf 13758963909)) (lf 9298240007368016167084) (lf 900806791725080606)) (node (node (lf 88858040197222780681601030) (lf 8855247898978539700270) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16309215443) (lf 17179967496) (lf 16309215443) (lf 16309215443)) (lf 1144050111280365750) (lf 918839888039215168)) (node (node (lf 1417385) (lf 9372026952319524274228) (lf 1417385) (lf 1417385)) (node (lf 2072797) (lf 882795692287361060) (lf 2072797) (lf 2072797)) (lf 3162383) (lf 7527055294175667142684))) (node (node (node (lf 13221798021) (lf 100066161770526) (lf 13221798021) (lf 13221798021)) (node (lf 4094074909) (lf 9372081014206750490710) (lf 4094074909) (lf 4094074909)) (lf 16040911015) (lf 3482023)) (node (node (lf 188425) (lf 123156577386536) (lf 188425) (lf 188425)) (node (lf 1646665) (lf 1062940781927301158) (lf 1646665) (lf 1646665)) (lf 16040943791) (lf 918826693899681832)) (node (node (lf 2751782921) (lf 9371810776238875213870) (lf 2751782921) (lf 2751782921)) (node (lf 12617996333166656897046) (lf 1044926379994693640) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 9445872513900345131228) (lf 963882476215304259)) (node (node (lf 29140480991253) (lf 117659958689846) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967038111) (lf 9002983976757023670310) (lf 14967038111) (lf 14967038111)) (lf 3195173) (lf 7527091322972686172188))) (node (node (node (lf 24740957888517) (lf 9298077834343338311710) (lf 24740957888517) (lf 24740957888517)) (node (lf 4362592303) (lf 137999849668616) (lf 4362592303) (lf 4362592303)) (lf 8855486620552901755048) (lf 3539325)) (node (node (lf 1302559) (lf 98967589650476) (lf 1302559) (lf 1302559)) (node (lf 1679563) (lf 129752774836304) (lf 1679563) (lf 1679563)) (lf 16175194345) (lf 1135001675037114412)) (node (node (lf 11745452171) (lf 139649654702126) (lf 11745452171) (lf 11745452171)) (node (lf 15101272265) (lf 140753326931976) (lf 15101272265) (lf 15101272265)) (lf 141304359002337) (lf 16107044931)) (node (node (lf 7986405415) (lf 112163071557696) (lf 7986405415) (lf 7986405415)) (node (lf 827427) (lf 1044953867785797712) (lf 827427) (lf 827427)) (lf 3408193) (lf 112160655638556))) (node (node (node (lf 1220629) (lf 7527046293573482151976) (lf 1220629) (lf 1220629)) (node (lf 17114325151) (lf 129752774836236) (lf 17114325151) (lf 17114325151)) (lf 110016382146554406048989228) (lf 918820090991370268)) (node (node (lf 1351843) (lf 112161729380396) (lf 1351843) (lf 1351843)) (node (lf 120960038027460) (lf 1130537662458789992) (lf 120960038027460) (lf 120960038027460)) (lf 16443662517) (lf 12080144436)) (node (node (lf 61026049777679) (lf 7896107282434980642868) (lf 61026049777679) (lf 61026049777679)) (node (lf 2056403) (lf 140751984590862) (lf 2056403) (lf 2056403)) (lf 3219847) (lf 9297870667660967264284)) (node (node (lf 532521) (lf 112163608428616) (lf 532521) (lf 532521)) (lf 7315726437) (lf 3342675) (lf 7084306415907579953182)))) (node (node (node (node (lf 729663413244969092) (lf 9297942726354516951070) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1466539) (lf 138552156323916) (lf 1466539) (lf 1466539)) (lf 7449944167) (lf 3342691)) (node (node (lf 100615985488019) (lf 8265006128515753967656) (lf 100615985488019) (lf 100615985488019)) (node (lf 15369609413) (lf 1130494776941264932) (lf 15369609413) (lf 15369609413)) (lf 9298240007367613317292) (lf 1008895937332641822)) (node (node (lf 100617059377319) (lf 7084369475098456277038) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564237461) (lf 17179983880) (lf 14564237461) (lf 14564237461)) (lf 1040507) (lf 963875879145463872)) (node (node (lf 1581225) (lf 7527136373262611120182) (lf 1581225) (lf 1581225)) (node (lf 16980353181) (lf 1098968476817162276) (lf 16980353181) (lf 16980353181)) (lf 3326231) (lf 95667980976156))) (node (node (node (lf 2617319431) (lf 8265006123018195828766) (lf 2617319431) (lf 2617319431)) (node (lf 8389107741) (lf 139653010145376) (lf 8389107741) (lf 8389107741)) (lf 1908841) (lf 3211639)) (node (node (lf 729097) (lf 139649252048936) (lf 729097) (lf 729097)) (node (lf 57730333745221) (lf 140754334040102) (lf 57730333745221) (lf 57730333745221)) (lf 9372026984762366017710) (lf 11275624488)) (node (node (lf 7046766629) (lf 9298077843139431333934) (lf 7046766629) (lf 7046766629)) (node (lf 14564384919) (lf 972885277557686280) (lf 14564384919) (lf 14564384919)) (lf 9335178535360133824700) (lf 13690830915)) (node (node (lf 64324987297813) (lf 131953610063926) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843297) (lf 9076861025044543668262) (lf 1843297) (lf 1843297)) (lf 3211559) (lf 7379562406379015110684))) (node (node (node (lf 9887797112474035109892) (lf 117658348077086) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8523341879) (lf 138003205521416) (lf 8523341879) (lf 8523341879)) (lf 16040960235) (lf 3473791)) (node (node (lf 999903581552459926) (lf 7896026213243641315372) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663115) (lf 17181139024) (lf 1663115) (lf 1663115)) (lf 17248952553) (lf 864786790463569966)) (node (node (lf 24741897609229) (lf 8855256909476329340980) (lf 24741897609229) (lf 24741897609229)) (node (lf 778315) (lf 140750642249740) (lf 778315) (lf 778315)) (lf 141304358772929) (lf 16912449603)) (node (node (lf 855784546461073558) (lf 8855401031261475225664) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 106994141370981130044981282) (lf 140753326932048) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567) (lf 117658213859356))) (node (node (node (lf 29139004465157) (lf 9297933724652820332584) (lf 29139004465157) (lf 29139004465157)) (node (lf 17248559295) (lf 1062934734143586324) (lf 17248559295) (lf 17248559295)) (lf 139104127639725) (lf 1080953531236483100)) (node (node (lf 1351717) (lf 9371909854331165917228) (lf 1351717) (lf 1351717)) (node (lf 1958091) (lf 1071986464089030764) (lf 1958091) (lf 1958091)) (lf 16443547829) (lf 864791188308672547)) (node (node (lf 16040583343) (lf 7896125296833490157620) (lf 16040583343) (lf 16040583343)) (node (lf 9224371956932425629850) (lf 140747421122580) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3482023) (lf 8855193845887406506012)) (node (node (lf 1007677) (lf 9371909869724328706120) (lf 1007677) (lf 1007677)) (lf 7315693637) (lf 3490135) (lf 6420241643651337650206)))) (node (node (node (node (lf 4630585349) (lf 7527082316872943042590) (lf 4630585349) (lf 4630585349)) (node (lf 2056363) (lf 123159664394326) (lf 2056363) (lf 2056363)) (lf 7449927719) (lf 3309929)) (node (node (lf 118209782210711) (lf 7527172394363048755240) (lf 118209782210711) (lf 118209782210711)) (node (lf 1892553) (lf 1062939682415673380) (lf 1892553) (lf 1892553)) (lf 140203907735787) (lf 1144003926154002462)) (node (node (lf 8486322024707362447522) (lf 9297978763947629002798) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1098999269854691524) (lf 747687700647411720) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 2056427) (lf 12886237248)) (node (node (lf 1466419) (lf 105565330604086) (lf 1466419) (lf 1466419)) (node (lf 8523604055) (lf 8707908128071660404772) (lf 8523604055) (lf 8523604055)) (lf 3473693) (lf 7379508363183486566428))) (node (node (node (lf 11208417415) (lf 9371810767442782191646) (lf 11208417415) (lf 11208417415)) (node (lf 12685058221) (lf 16844423176) (lf 12685058221) (lf 12685058221)) (lf 13282160193960349040712) (lf 3449251)) (node (node (lf 1286299) (lf 7895990184446622285868) (lf 1286299) (lf 1286299)) (node (lf 48933703852041) (lf 1130531062973005892) (lf 48933703852041) (lf 48933703852041)) (lf 62129856913489) (lf 864785697394393132)) (node (node (lf 15637749927) (lf 9298122879135705120814) (lf 15637749927) (lf 15637749927)) (node (lf 16577650839) (lf 127550328799240) (lf 16577650839) (lf 16577650839)) (lf 141304358953151) (lf 1144026463994478659)) (node (node (lf 846776247694688404) (lf 139650191573046) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1585320401457348688) (lf 1044942872669454404) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375405) (lf 8855301932278463594524))) (node (node (node (lf 1215988393071165446) (lf 9298167906335885885470) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12953575607) (lf 138004547862536) (lf 12953575607) (lf 12953575607)) (lf 9224444023324234301610) (lf 756694358065217564)) (node (node (lf 1581213) (lf 7527136367765052981292) (lf 1581213) (lf 1581213)) (node (lf 51132727140365) (lf 1130533263338471512) (lf 51132727140365) (lf 51132727140365)) (lf 16577896691) (lf 1008901984982138926)) (node (node (lf 11068532865973856059404) (lf 7379562419573154644020) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1810635) (lf 140753326931980) (lf 1810635) (lf 1810635)) (lf 1157564759124345024) (lf 6420178592157042720796)) (node (node (lf 1107989974220062870) (lf 123158187999296) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1925351) (lf 9076861061328427384936) (lf 1925351) (lf 1925351)) (lf 3293509) (lf 9298167905236374257692))) (node (node (node (lf 99516339626117) (lf 8264925063722461151272) (lf 99516339626117) (lf 99516339626117)) (node (lf 565315) (lf 1130493676490096662) (lf 565315) (lf 565315)) (lf 139104396091597) (lf 1134992876326379548)) (node (node (lf 99517413531813) (lf 131952938975276) (lf 99517413531813) (lf 99517413531813)) (node (lf 62128917192781) (lf 1108015261108060268) (lf 62128917192781) (lf 62128917192781)) (lf 69826975031351) (lf 1080963973643788342)) (node (node (lf 1433773) (lf 8265105214304626065460) (lf 1433773) (lf 1433773)) (node (lf 6510321693) (lf 972859988790345750) (lf 6510321693) (lf 6510321693)) (lf 3178761) (lf 7084324429206577840156)) (node (node (lf 1007679) (lf 138551887888456) (lf 1007679) (lf 1007679)) (lf 6778560549) (lf 3490139) (lf 8264916051025648255006))))))
set_option maxRecDepth 524288 in
private def p20434 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17aa2b8c6430ae1162e321858a8ad319042b443d78c2e0f5a1acc60106b117ee2fd83588bdf17fc1ac45ed8bfa0d62183c5ef060d15c62f68306801315c400445698ad200225ffc0ef18d92fe628e8c5e81f70fe407d4b998a36304a5cac519185d009e09b80269727146c61a406d818601b2272c51d09c9054e07981528a87146c2a145478a36151a2a4c51b0a9104860788120823f03c408f40cd817e0332085c0ef021504260778108820f03bc083445f8a3e117a299c5190a6514c628c85308a5f146429740d78182035a29bc5190a6d184e11b8612824700fc0914b8f876232825c2c431193d2df61348c4496eb146c6244125808604925b1c39317fd044e20d80e903aa044a590c35f05f129f625d843e8c43012403045df883207540e945db84ca2fe22dec5cb0b79171e16782f08b0b04c42a081d594fa1112091c0f103aa048a18dcb95164204ec5908b9506360aec5c782c317260c5c2e38b20863716145c980b716410c4e18d83128b0b2c846458b2116c62e542ed8b99083210dc64685df086a2e140a185410b7a172c31085851141177e02085db17322c8415680b3058a2dd45c7801f0bbd176e59085db16c700cc5b145db88622c845ca80b3015e2dd45be8041193e01ac16280a7171e072c0ea827f07e6007c5c280e90836176c0894b9781d2044a301c45906ed177e5ca8419058a2e3c13f82af172e177c301861f0b09328625a8c2a98f7010463d4c9f80820cfc1564c2d873630b2311c6430c45163e320858e8b8f02cc5ba42038ca6171c10142f5871a0bd2646cb7d015e2c825cacb95191a2c8264ac427192932761ef844c991f08fc0e34c0b874e0f1a2cbc5cb0b2d2e5e5cb8c8e972b2e54590432981e2302a192c32506ba0ca21e7c3cf079207340894b97862e0c645cb8b8e99370b3c17c454181d2150263dc427059231ea64ac405192932161d583768bb716dc32185db01663212145c27f05152e5e1fd8b9699330b1c22746158c8618541eb46358a0218c43208634990b323c5ba4b95990a2e5264bc0e9006e15062108540992b0b1c2254c9184fe007c1454c8599223212649c59d0b4d315e62b85da9923109c16482ad19170cdc6454c8f862e0a2c5c74c2982ea30a2640cc810b7932360208c8b815e2df21f2c3e5096d32261f78444990f09fc1fd828a990b02dc5c94c8389be103c1f541d383a60722640c5cb0c4211022c2c2af058a11141f98b8e83bf180c2c241dd83ba083c0ef402781ce009a0e4c0e9039131fe07481cf0262044c53e844698fb16e42c9c6390b2531ee19b82ac98f3002c05141c9883600f408941c58392081c0e24c0b8086302a609c3b1094e150a054c26d18250296052896b046a2322052c22b044a089c4684011815200440524c7784a20e7461d4c7583de25a224bc06b010d124e24b83db092531ce0af8c718c96170e31785c298df051c0b94c6d8826042a189c31306ed31ae03580a298d30f641ed84b698cf102c60140fb81ce008c0ac80fa98cb020c0e14c638a3614642b04c618cb6172610185d70b91317e18584e498bb03cc0a580168a83073c089417782ee150425b4c5b8342088a62cc5d50afd315e321858094fb175430c41b1836229f2323c3eb0a3a138c1bb4423884611322b9c6470ae6181c1de428984fe0a2262ac36306ea0bba629c1cf1119314607380fa8a47145429144e18a3a1382627c27f07e60acc14445b18b1a16c2270c4e106ed009e0d883f5004e03f2626c3f3056e1112625c4f50a6531261da826f0a9130ee61d83bc988f0e3414782ee988b146c1d6850b0a8d310e05e8255011a0342610c24f1841310627884eb07d530fe11a846d0a4d30f61df8c3b84e6183430785d28a6b146c13183a90aae151c215823d071614d461cc4570add30de1d48c368c570e04233862a986f146c2ab8c3584c61522619c331186315d42d44c2f872614d22b7c5190a6614d426f840907d515b6004856f0ad930b61df853b0c7f2fa430245998c7e1662615c26d0a9530a60788429027e0482613c403089930961c682f0984706840ec4c21845609ca2a5c51b0a95307e1c68376983b104c017829a8b5f190c2d7404b818a012a60dc2cf05dd169660d85a48afb16942be8605077d048e21981229837194c3024c19810201ec00b4c17871a0c8260ac5f7077d304e28d83b1096a1522092c0f1086a04922c6c6390b1930462a88a168c4b18e43124c0f8a3214d2606c6430bb5302e21a81228be3194c2f84c098b3a181a2e0c6490b8117de5f786068beb183c2fb45758aea17d22d9c5df0c0616ca2a2c51b0a89301e2228c058bb6190c30d4c0388ae123a328c6290989114e212844a88a311441ec84528c5b15e432646298ca2194c31445778aee18b25fdc23317f530065f4864483c3078410b81788bb303cc07a82228b6b16d432085d897ff1464123848b0a6d184e28a861297fb173c2cec6490b392fee1c284690a4d2fe60d08bf7829208fc1114bf581760e140644bf397de173a309c3850a49175632085b48af715ec2ea456b8ad6184c1eb45c58ca617125f8c309064518ae26285270c562fbe324864697db194c2d24beb8cb216ae30785aa97d3194c32845a184e6194432985cc8af315e42d04be781760dfc11480c8878702f41ce825101a10f061e183530781087622f821d06ed) (ReplayFast.packedGroup 6 0x16bc21681cd172e07241e88aeb0ada133c0338a7703ae0a2c54f814107f6223c16e8ac085170dd41b182f119860ff4560828b005a32b2050caaf003200cc66e8617006a16042bf8c0d079217545cb81cb01410f261e4841b08422bac57f8b85058e18ec560461785820afc5758c7b15b9028606180c10082028220fc16f083e185a66ec12f155d336e1d180d288870fbc099844299b30e1411b85268b13010c2c44cd7815e2a222d8c401089d01662d88058995f00ac6574cd588321112669c36306e20c82668c28918ae011a0f9c39d03e514d61c782430a6911f602a80ca88e711cc23e83ea999f102c204831e999b147c22dc45b06ed332e1bf85ca9993026404e8016998f0e6c28b80bb06fe17b2657c1bd195d11ee23d847107d513b627684f307d532f61cc839b13b932ee60483be997316941e04cb786da0d9c1a041f381a605862d283bc82bb05840f9815c84c309841378564978f0ad41598b4a96772f0459d82c1178d32d6124853297b70e5c5ed4cb3844e2f7a658cb27173e04cc5c54caf8822042a655c433023d326624d8c8784ba0e8c29d49f188d627c231cc40d020d0f96037863887c30f841f24c298702149a30ec1470c3916fe10185bf02b52f8e1d88b9297c31044206853697bf051c0af4bdb8492303a2ffc3810bfd2f5616b804a892f094c29c4331892e0cc25aec38b048e0ea42a78269181e151c2a4847716b92f2e24d853a979306840e14bb786ce0bc25d1c4fb011207725c1cbf30a4d2dee191836d05e1111e22382e496e310bc08f4b5d885615ba5a6cbe90a75194607f81c08c930a9c1f5463989ce070a30fc49b0ca214ea2facbeb01a5172e03a80c88b670d5c173458b89fe14e224bc5f50cb1111e2e5864c880b0a1417241db811213ec0ed43fb880a3262145c403080a2f220efc02907fa16cc643401b995e006a01ec41b1899006e00d861f169a2dc401981df1796007c02385810b16031c5ae804900ae0b745ea401b8c3e2d345b8803303be2f2c00f80470b02303465d801b005632aa00dc61f169a2dc401981df1796007c0238581181a32ec00d844717460a2c0de83fb17c5006e30f8b4d16e200cc0ef8bcb003e011c2bf85d50b02303465d801b176e125c5c1803d0515187e0ef8bcb196a2d320efc1df1975187610185bf02bd111e1ff8c8c821300ac20881bd0211077e18b861e8037077c00d8175085e049c223812083bf006c0ef8bdf1852111e01f8cb11705077e5b88b4d03be18745a68033088e2e8c00e8046888f006c0ba842f169a04f4090803f196d077e00d8175085e111c5d1813d03bd111e5a6801d0b0216bc1fe8be3004e2dec18c8cb283bf010c0904035803200cc023401b83be00d45c18cb916ba2f843248bdf082e32bc5a6801b006200dc5db8bd5097e18e45e584470c3f32f45ed4447866e0b14306401b9972006a01accb9169a2d7400c8caf006a011c0efccb917c219245ef8417195e077c30f8bd5097e111a662c019008d32e63248bdf169a18761608bd48037006c65780471699006e5ea864917be2d3400e8ba3003e2f2c00d8b7b063a2f8c1f88be1082e32bc25f84430c3a17ac18282d9183a0b146594cab97460ffc1454be5880a32b21fec1b307f919263248b4d17aa0ad415f8bcb17b60c5c63d8caa8223107c00c81108c932f84324813f176e2d345ae8019195e2f945b843fd87fa039a324ccb90c9132f605b8b4c997332f45d18bd5055e2d345ae8019197232bc0238581181a330c1638bca99870ffc31d4cbd884e32f4203819508993306168845e997f06840ed4cbd880e041c0158cbb96f602cc5a64cb9969a00cc5b8488d839a22325f2c41f006e04460b7804718b20442324c64917c932d615a8bd4995f32bc5ef8b4d196a32de0578b82996b2d3463d8cb3816e2f6a658c0af169932be09d8b4c995b0b1c14d4589886a04822b4c5690b120162655cb8301562dea64fcc9f0c3532a60d0826503b532161848c84994f0e342e34ca588260422651c413020d32861d58c9a993f16bc0734c8d80520a2a31cc6390b25322e06780e498ff0ef42f6860698fb06840df4c6d863a07021b2c1a717f101960a883ea80c70d941b682f880070194001806298bf0ecc06b4c4b868a2892624c0cf188b0edc0724c3f85b6313a61bc2cf05d930d61348222985f16745f3443f87de130421f4c138bf6166a2efc3f30bbd189e1678c468b2700943134287980a0a1a030c3b304ce035a004c00900c1043e2ea810e8013164c0044bfb86420db4177444988920f2422346538816171a324c4d708a1190e1da80d68c830b4c02541e184ca078231dc2dd051118e6602862f87e6110a315c42d0559189e16e8c4e8c2f018463e81108c1f05d421781208c1b10d41564601883631fa2c2c5150c550f3e20d8584843b147c10e403d807a0f3a0bbc4d102ed17fe28a8c3e8a6b146462540fd8a6a30da064c0bb0191034e05e80d281cf039c07e40cb8176032a143c27f050d0a3613f828c81a302f4068411581d20452087c0e9021d044607481108a73145c29c45d78a2a2fea292c5150a49149e28a85268a77145c29d45ad8bae16b22d1c5d70b4517be30785ee8bcf183c30645cb8c1e179a2cac5cb0b29161e2e585868bcb18bc2f245ed8c9217b22f1c6490bc517ee32985fa8bfb189c31d45eb8c72)) (q (ReplayFast.packedGroup 6 0x343a6bac42707d535ce1c9847f0b8d33f62a68a4288fb2f7c67e847c8b93045c0f0410d83b204340b845238b92193c2914d71897a149a6aecd5d06da311a6b7c1ed131106de0db86129adb0c2427d834099af095466b4ca58b3a0322017c02f194935ae20184f89ad3089c0ad4cf1848633c429b4d67874609740684d65848613d41c7853699b7097466d4c178532021460b4cf599ea277a6b1c1311665282e2368a0a9ac30b3c25a82f890a7024404688529abf0d341848d5d851e305a6adc409091d35660a78bd49aaf0b546424c7198e2148a6a8c3ad0a9517d6643825d074617d2083c1bf1aa2041a259c40d091d12be25784b307d50f7e1ef848e812f026c04b8016834b14740d24d55867e0baa6a9c22704e5319627a8c648c930be416a864883b70e8c12e8bed17d2076a6a8c1bf0822070a6a7c26703b134d602080a689430b3c17c84a11a6933760d08cdc99e307042068cf09a9b0e4c23f85369a9714642d84d498ab614d26a3ccfd02bd35162068c029a8711846534d4184a609ca69fc3af01ad2fce5f982729a7b0ecc64d4d3b8862143a69cc50b197d34de2bc86589a67098c6994b1f963e04dc5974d3585f212941f58473081e0bb2699c5551a0134c62cf85c302b929ce1d08a729a4f12b46934d0b9a16277a697c5510a6934b60f489b49a5710bc25b4d29876215242a384ad19bd349e25884ec9a4b08dc5fa4d23896a05e25f5c25d07462fac6434d218342075a675c23719d5190e11b83850c85347e5f4858a9a27344c5994423889a108c21285449a3b10942874093874209742c5809317d5346e599813517190e7e1cf8bca97ef09ac5fb4cfb847e03fc0d08cfa99870e446614d0d875609a42858d0c9a330e8c6214d1787020b842934d15872a171a689cb29025a2d2a675cbf50c2601bc6754b7b871a2dea688c22b0a49343e285854a9a1b129c2a54d0b83de22ba683c23f196a06fa659ccb3044e170468342ab8556005a684c4610a52056c07b81c09a03129c6804b958762326a254c47f17290cee254833a97d72fac06841db8a72076c06844ab876612ac64d4d078b9e09ca677c0f519dd2ede1ad8bb6824712d40914d058a3e05341114d0399e62fd2680c3b10a9133fe1c28237019218b43094cfd8b86167a67dc083037d33e601f812099ef01e403f8016867702fc1d882cf072a0cea67ac1e7136933ce5fe827299c70e346714c65848231924d5c24f04a2204210bc21704120702416c9ab011e20b2678c1c1038600ac08348ed8aee1742364c6c907d51f2e23488ec82930e041c287ca824709b46708149155e05ec091817899df068c00b4cd3871a0a3c669831e99db0e540664ceb89ce071a66fc50919bd30ae1c682ec89c710c4288433b8a3630ac1bb843109c60cec28840658bb2019411141a5834a088a674c3810e61339e65a81c699cb088c2ec814d07d5338e14782ec99c30ed4137854a99bf14141f54cdd84ce088a66bc09307420342669c36d05d9330e04180cc9853119c6144cb5842e05aa656c4a1094a0faa651c3ab05f1327612d861e985b145c61644438836110a088c03b02212f2e12d8bca8ca70b3c3294617882e185a62cc3f119a9172e11785ca807b04c401e4651847e1942619c023198515c61418570860f0a0c1834c15846611f229cc3a30a71162e12b858a97ff0e9c64d4a77874e29da447c237111d2bfe1c485c687f7109c1fd4aaf87662aba57dc02f19452bde1cb8cb48c1b010c3064aeb805e2ffa56ec25d17da2fa41d1853901a213ec044834095b30dec17f83be88fb0e0c23e4acf8c9e2b062bd8c208a73097429c43e5846e0e142ce8bef01920f94309458b873e162a557c26b01ad2aae1cd83bc8ca7194c1774a9f876209bc2a58b8505d52a6e2b380a8952b02341e14a8987320dfc1de4a7d813e018253bc389078d29ce61980d094df0be41af83c694bb0e8404780d094ab0ef431f8538949b094c30f4a49876a09bc2a34a43894e2dd2447c3850195190e06585a30c9e149a31dc34b078d18e62458b948afb15f406942eb84de190a174c2e905d60dda30bc3ef14f916c61c682cf190907360e68112883f00a41ff8c5086e30dac109821906e21394294854687930fcc144413f982a149a005c027027e049c20084d300160a2e214844c8017049c005863b00560a2a005c127001618ec164c02f0515002e0058cd2827f009c09f85b10c2e296209fc00b024e0a2c015813f148602d452a413f827602dc56c400b824e0dd41b182c9081a0a2c0b3802f05de0f24005813e8793134c64e83c8827f18e452c81311499002e1ba82c9024e0a2c005836b027d0b26093863b083e185c1648a58883f049c31d85b105930b2420f463b8c7629240948a4c8c7704d40978a948b6304ec2d84639827604bc5554617826e04ec52445b194b204d454d441f89a610a42d843c989a61004248428b82ce18e20e4c0570b1a160a013cacf004e29ba09fc60f05f1009e0138a72814304ac023402794ba0dd41b582f9014200640e4828b024e04f409f8035153e2bac2c08c0d0b5e330c1fe802715822bec18e8a768517183c01f8cd681432abc0978aaf0066012420f8af7039200d462c80a083930b0415a8aeb1582133c64a40a1809200cc557841f15ee028454480e900320dd41b182f10426086401a8581181a) (q (ReplayFast.packedGroup 6 0xc540e18aeb02ce074a1e5c127065a104c28f8373044208341b4821506c2086c077864703b20f2c18b831503862bac0c8818d1316278c0f189b687972de41b4841301de0d8428f83730442191c1f7841508320f2c05b8aa8883302dc57243cb9902325a196c4b90a1e2de4209851f06e608841b4836101de191c216832d160a12ec00d432d96f210b414283cb15f22acc1f78037079e0b0c1968317016629ea1e5c4bb016e2b7c18b81d3816629e20e6c2e3051105060a081cd03a637840e681d307962a042dd850f0832074c0938c970baa18646ed85de8b77074c09384b90b7617f422445bb8c32175464b8a80879707340e98127079616ec523cab309a22ada2ddc5bb006e18042fec2c1015e2a0a1e5c5bb0a1e0f2c1f785df815e2a2a1e5c419088218642ea85df0582325c1e58ab28bbf2a0401b83ce8b772a0425c850f083200dc2a085d50c3202bc5468a8b191213041e5c2bb0795143e28f85190bbd0f2e2168b7915710cb655e8ae1085a2de20e9c14114b6293c523850f03a62a442168a6083a7049c0e985d50c3216ec2fe81cf083611041e583f307e214045288a63065a0c5452b4a918a3e146425c84bb14be177e0b384b28a1f049c5bc8a510bbe0ace1598a52839b050410d821503ae049c28e851b039a34ec53241cd950207342188ddc839b00dc28f851d0a3603bc5bc83eb07da377c6f081cd0a260cd428741cd839a2a42287c51d06d2146c1b7850f068137860578a869bbf147428d8ddf15e22afc28982b9066a2b6a6efc51d0a360b0c15d8ac7157a0cd42894a81815e2a026eec0af1521376e1f784bb0881347628e851b1a39346e0f389e295ab0fc456a4c1f88620cfc2894b798a3e1474077841307d504fe17f8467027d111620d8444968b126c6164b1984a20e7461e45b9859e307a2c6c58d0b7116d62da8b45016a2c622dac0b701662de2094cd1b025e04a2050c01d01410a3614685b50229340e1158d029bb333cc5f34dd78b3a349231fc39d077e18fc29c412982522ca26eac36d06be0c7a5c5cb8b164e04a45984b8b826a04bc5c5487788d621da6e9c08d04aa05825f8c38706962fc2301cccf091a147c3014c939a4a324c0684dd18b96324c52e4dcf845611a45c18d529b9b15dc3054dcb847a156c2544cc188ea33026e4c48509e214da630c517028e31845e54dc784b60a820a4c37d0291332e1178cca827f0df409f4b4d87362d341de4dc5866e36ca0d1c65f0d5e1a8c35581a30d752cde59b82b31685370e1a288f49b8308cc0654dbf9a6e2f9a3bfc5ff0efd36f61cd839d0732216a6ddc315038536e631685fe9b6f094452e4c6b807e31aa6dac36906e60be26d9c041055916962d283be9b6310d41f54daf869228026d6cca305592ea609c812b175136ae27781c09b530db41af8322969b2d343024da18736125a107c20f040a07026a0c39b04a630f2677c3970a6d33761298c2c8347094c5fe407d801a068c03e8106977b0aec5de4c83818233725cdc4811ac92dfe11480ca94ab08ac6a0406d848233dc677806c8f0f17fc3cc4511815e2dfa1bac403080e0702162c24309da14da150c39b14a906f60e7889082a706640a941bb84b205820dcc0ef01e2050a0d2c29b001e0faa0a9ccc30a9a155425383b1076e326c67284d7031606540de8b9b094e0ec417c82d705aa0dd41af836d053e0d3415082c502a616241d884a70a9a15540728ce1034a06ec042807d0372005c58f86b68377129c1d88511064e1e1c27384f703760fac58f8da0837b129c1d88c9b031606545cd8ce5188a0a8414f83b105f20d7c1b681bd05aa0b5c2c48ce105962c7c14a8c83064601f435b80169907139c6418da18d4a1ae46d086aa9b4f068413481d69b4b09441394ce586fa0dfc1bd87d0986b0d141a489f4837b2bec19081bd063d2fe611f8ce4975b273c4738c150f812e6e54f8c449713167460a4b8784b2248a3c3c2690a0a2fe229fc229044e08ac3c341a5964a14fc19a81a48b4b16940684b2d84521dea0b0c39d02c20342592c51b034230d258fcb25027604c458f4b25964a04a409a8b1e964b2e240978b2496472e6c591812d02722cb2591cb2302662e1a5cdcb9b168604ac5d64da3869222826d0c24f17e5330e1208cc29b3f0df41bd884e9b3b0df468844e386fa0dec4e841a58a9606942714d9b8906329a5f9c22b17e634426ccc25904aa245a6cbc39d04a215f26cac25903e501b6066801706ba01b2288c351053e0be4288836d058a13bc1934d93868a27625fecc1517fa354a698c05508d634c460a486184a60944430447d80aa11ac23e4d9184b22972429c19710a5363e1c78c410a6530065e58c01185135be600852690a735bc457482d90a620b26c6c3970add300e2008c028847101c2114d8b875a15226c4c2050a651da605d80bd0ed1361e1228cec9b0b04b459f4523845a055c0d981ab0a4535e66bc89889b070eac56e4a33817e16c2505c09f155d23e611585268c8f10c432347cb8f96283c47e846b14651f2e47c84670f9523e650588f88c73091c31c4bf5848e088a0dbc1b717e9360613483b11af612b42a54d7f88ee121c66f4d7d818216c26bdc3b107d6337c258854a97f3069c0ec4b2186b62c82100c21917f10436100819f021935de5f48d77190d35e60f589de9aef12640bc4d0f84d2) (ReplayFast.packedGroup 6 0x7440a18ae90c462a4a0e7ca69039e02dc57441cf8c5e073c68e8b0a839f1894317801b041a086c26d81c112b2073c0e88ab7152610a46e2462f8c5e10d453480af016e2a4c6e28ae88c5f085410d81d9170a075a316c0af1525136e00d851d041a146410d84da8c4b006c551851d0a3206a40d98d6b1611136e26d8d6a8c4710d46e24619842a086c27d81d918a50c7e184834b063d0c4e1898c1a82bb098c6a840f981f2057230bc88903d6226a006c00d18f118560d081da8c1f2fb46db444384a60e6c1be84428c0330bc30345fd8752150a2f0c3b50b49177e12e8a5d068a32e22eec25f197d17561cd8bca8b7b096c5a245bb811a0f4a2d2c551172515ce12e8a5c8ad7344c09581391769144e09d81371651143e12d8c6089fb15cc29344db863206fa203c407199512766b78c86892b09446a9448384ba2d3223ecbc7167511be65d8c1488c708cc23e44558726123a229c22b1851110e1158c3a87770dfc1dd444186fe08a458c443f84e2039221dc345011e058221cc1531a0110ce5c4860687770eec210cc091995106612480cc882708e45e441c38486070a208c38f06410b8e5e082e316b1101e60483c08803096c5a643f784a60a821f9c38b0752153c1e343f187160e941e343d7875a0dda1e9c39d04aa16920e6c1cd1a490cfe6dc8c1485930e142238cd8851308e4143c1a107c9088611b81d38b3a2fbc68b888e839b18b466c418d89ce044e0378cfe82030abc2008452807b08d4234837d0a4d00be06380e48037006c5bc829f03a6006e01e801b00860a1a00dc01b02260734080802f031a2afc556801f07ee0b6c01b82890bc2161c0978046831b006c0e68101031a2a9409982c905c229aa0c6c1cd027600bc0e6801b0202130419f8c0d0c36110c16d8221007a228c3178417148d006e1f8810100362b0c16e8a708037088400d83d31585006e089822107ae073400f81130202101c1658c4f181a186c1f883f3082600bc00d84451561006e20981cd005e03bc18b841115fa316400d818d0bbd104e09d81cc880f044c0e68221005e00f41b9889f07a62bb40998ab1086a010c3078dac839b044c11081cd07a6297a1f8c22107a50fbe21683ea87af0f4c57642878c1e36d20e6c1cd020200bc01e8a5b14c229441f782db07ae0a1c21f43d794b6106c52780430c1d0736080802f14b6294451f85930bba17ac25e83d68203088408083d315a1040655c8113159a0fcc017810115a6101c30b410182262b3455c83f3005e147c28d842d07e2104c25c84b702ea29b455381010399104e0898acd07e22ae41f9802f0892101e30d8c0d039a29b21f8c13b14a50f5e170830487a7147c28c840d02ce12521e7c8a1069e22ba196c27d0abd073601281cc8593088401e88a48567147c28d81751a5508861b9836105dd00be1e782b302260abc0178abf03a7307401e837306c20b24178402f85660abc16082c3044204ec01e820d04362ae40178b79085a0cb40e98ae0865b2de420a80ef08260c5c1e9832d08810f4e60e82d9007a2bec0aa861b0c460f4c22a84bb08dd0f4e01e82c915a10886159851f06e608841b4836101de0fb421d83170c8e2a9c55c803d042a086c56a831503b206f457243cf8566044c157803d14b6294457d8c1d079e10ec1f7843914be120c45843cf856629445bc842d14c20abc60e82d9007a00bc0d48afb02aa044c52d83d707a60f5452982bd097e295c18a8a6309d218cc312846f079d0f5e07782b314a2104c18b8a4f16f210b4530836906c2147c1b982210c8e29940898a5b14a603a45bc8415007a00bc0d482bd14ae0c5453184db09d218c42b58455079f0b2452f42b38566044c52d82b515990ace15d82b2867f007c61f43178a3e14746d8403d827a00f20e9c3171b75063619c851d0a3610cc286414194a60af452b4101980a111201ec11303a600f40a081270a3e147428d80ef031a2de455f827f07d60fb4206841102022bb457783cf067e14321e7caad01d2085428c821b03b22bc421081cf192e136c2de89bd11b2118c1eb418d886206321e5c0b715b5063601e8113155a085410d81d915e2073c0cc850f15da146428d89b7137a11a446c8af5031a157a089c0ef0225074e01e80ef14b6044e203851f0a3a35d201ec14103a6044c5278a51007a00ec520403d8836049c28e851b007a18642ea8541172e29940e58c1e807b01041f9841b024e00f452b8337079629941e78441055e2a443158a608797147428d84310a19044e0e98141024e03bc1f88aa5006e044c64b85d50c320f2c1608ab88797106c3008c890972143c56141138a3a146c56383cb067e10c45c283ed0a260abc0e5811287e3049c1f982bb07e2303430d8449088a12e42878ab109822a9a1f8c3f3057632421e5c51f06e608841b483610c8e2b1a0e9cb79082a104c093851f06e608841b4821506c2146c10d80ef03a6293c0748647085a07645328a61039e2a441e58a5707e2106428789bb0dfe297c1f784551bb6186c30a84fd054e26b220cc191195e02d452243f194ca049c28d8a6307e2136c4db8703137e11040c2861b123a127430a43cb841a086c18b8a45062a298c0e181b515d606444ab41d387960cb4209851f06e608841b4836101de191c0e984190332143a20ccab100362b7c01b82c30c01074e106821b062e)))) (q (q (ReplayFast.packedGroup 6 0x2c3c0ac8b4e8caf0c6c5a982e11749134e07880ef09aa134c2b5c56b1a262e340998ba082f30b3c5ff817919461a5c344869309fe3682324c0f101e609b469146478a3609a42ec463b8a36091605f82450bb118ce07880ef1a262ccc58b84cf02de2d421b1c37d19d10d861b083630bb118965f48bed074618940684631847e2c92317c37d03a918b65f68be91ace18965d185388c470e946b645b9975e14a45d8400980720124004430b861616e230dc24919dd029e0538cca8c33166c2dbc0ab0191169604b8aae8af308a461d454388fe0bd22a0c0c117ed075e12381d688370e1c20d453b870e0f0a104c54d0411132e2658c028a47097c611431f870e0c7a286c3931b9107e60ac8522821b07e408641b7845e06da281c3ab0c9113f61278cb2855709a46bd429987c60aaa062c2691a51005e2d880c501860aa400b829918a913e61d682150a8d13961d684db847a098c10d41a7834e139210dc5510436169225ac519146512a62a684a882a32e3c25a815119bd06c62a781b0898703cc07a851b04c6088a25fc51917e901666e68ad88047008c02c8c508977089c114866088bf0ffc00f41d781e603bc0eb442b873632ea1e5c2291bb10c46129824f0dc1083e188837682f303c4079817883af122c0b541c1840a03cc07781c102d5073e35586b50d0a197c35981cf0d5d07061f181c108c205fc0c7827704960f7407880ef079609a40eb820f0793113458f426184520e0c064420f849603bc35a86a50d0a1aec1d18bcb0cb615ec1398a55044a1ae43538529041d076624d8bea83af1b54355871d0d161c9c1d1849b1796195c32c85770b56130c21e870b053a10aa0e7c2ff0881070606e8260814f1674303820c813f029c33d875503ae0f2407880f501de07041028d2103b2142c0e7824d04a60da404f87068893139c20b41d7814e0f74007801507d213e40438bf0839f0e141148273039e2fca053c0a701ba005400980a304e211240eb835e8893005400980a301e2369c1e4444581ea03bc64741cf89ce173c0e781c4838303d4077818d838206340df4157817617342e782030b3a055c6e040a787c60fa428683c901e2029c0ee443584e2322a1f7c0c107dd10ae52e8714883f01ac2e6441b874a18ea20cc37d0779105e0378bf087fb0e6c29d43f58cda332c37443ef8a3609bc2ec43ed872e10621e5c71f0793079c380435f86be1b8c0f586f887870d3c605436f86de1b3c36584670d850dce29d84bd077d0dbe1b7875108d61ce21b7c46d08d21cca053c0f10026005407a80a31a9e029a1b4c25104a61a7a1afc1e503ce1b921a0c0bf0a3209242ec41d787c603c41f480f503ae0774134850c8653159460742118a162e3a0bcc26502f1082623882110a920d6c1b38c0f0412117a108c2050422303c1af845e862f141c0da4117822e308a176c24f17f905460a88cc0856711b40ea421f868a0ef210dc1310a8d0856283850307d508361a28a8883bf35545c741d584562e0c139408184920e5c04080cc839f01bc6eb41c997da0f0a0dac3ad0a8506ce2a782430a6506c61d4838b0a8e04c42a44185896212b41f54143856a073a00fc01f056a00dc66841418092072401a4131885630e460740e788ae0fba035c3a304ba2fa429d849917fd00b61d882d5095a0be200ec41b006e0fd409a801d005a2e5c0f28c9f088900b620d83f5026a0752014c029005a0612021c37d073613f2016c3c504fa318a014c029026203c418b840f0282006c10d820d0382039c4b881b1005a010c1b7860d06d20d040358017043e2f52073c029026203c418b840f0036086c10681c101ce05044b88b8501e20c5c2078143016206cc547414380360ca2073c01b153200a40a0813101e2083410d8317081e070410a89708053050409880f1036a050c55e83170052186c0738b85150a02bc52b40e780362a6409b83f519aa2b92014c01b153200a409b83f5181a16bc073821508122b7c61f8aca8287050c00d80b71495050e09880f1062e05040da814309720acc0ef8ac5097e2ae20efc13707da00a40ef82ed083e16bc30d8c4d19aa105c5308b05015e2e1454642ed89720fb428c815505da10242498b0305b2105c60383c885db0dcc1b0851905da0f2c57c84bf15a10f2e23489f0828704dc224861b181a03c418b83ed191a02dc5284141828206d2098c1b5028206d409884370036050c450432d8c9a15e46654131803604dc0988a96865302c453f421583662b8a0e8c1d1042a232c23388cc842b11b4234897883a325f4468846b131906d60e8818509ae146428d832c8363006c0d88aa1036a29d20d8c1b30361074600d8a9d14b604d400e81d1155a00dc10a832915e215042db85af07fa2bbc56682bf056a2b6c18a8abe86532e146f0421583a22ab400d8143153a296c09a8215043618645788b85150e075c44641d194b6378452d860d066e0f2a0e7cc3318ae3312050c037014106f606e88448283050416082c3159506165348185170a18b20c2cb0b039e2bd43178a6909b606f407881d1062e0ca40928ae9081205d40c282c316022c1c25d89fa837b006c5518a69026a2adc0a181bc83a303c426d81cf15ea18bc5348435062e37142078a931592074415d89a489b7073c57a862f00362a8c5348135041a086c58481c1036625c44ac88890586) (ReplayFast.packedGroup 6 0x2e9200fc14708ca12f40b8802302b22ca400f8b9080472d4c587845f16ad006617a80ef0cae15ac00982e105b62d5a009cb73169e2d7c5e6803b0285003e011801d031e065c00a83c9099e0f9c1ee800f01de004c248829b0a76006432b856b006e0dbc5eb8b4f16be134c16f806516e600cc01a81d50afe0934127810e80cb1d4417f874c806f0f740098015099e00740c783e709220e3c297831d062a16d200cc00f07ba004c14d80150a76133c00e818f07ce12440c181970e661c3c36186db049e089c13981cf0b9e1ce42ce8bdb0a6a0fd2009cca7099e007416782d90046063c0cb801507920f9c1ee80f101de123c28c801317562d6456b831b16da2d0405080370032027c02481410afe163c02f8c470e1611043954013803a063c1ee83e7099e123c28c801507c6004c3138065055a299c2d84065803a063c1ee83e7099e123c28c8461059e0b640118183032e00541e483e300261b64360870b1b5a051c27e824f044e09cc29a8499003217342e786e70b8a17040b981711ad20ab40a08065147a16c2011c01d0306005426783e707c60f7400983e9055e00a401181a5059e0e346d685c7096e0ec415685b104262b5c5338547058204045794023803a063c00a83c9099e0f9c1ee802305ea03ce22a8c1a80470f9c1ee80ef092201640798bcd16d62e445ab83f902b20b84024802281e703bc15a8b29161e196c16e86c280b32d6418d8b6d17822f5c02483ff02b20b8c011401d802a0f2426783e307ba003c00e80590536113c35680b3967611f45e982bb168101661e48015099e1ad400e80b30d5e03c415780f30d660bfc5d58b5916da2d04050803b009204442c0857f0b5e163c07d805f098a0e7402c40f3802a14ea059c6af01de0c6c17e82ff0d5a14ec359401d8792133c00a83e307ba03bc167801d06362ca405982af0582113c5d040b3988e1ab204fc393059e0e9c1078a76803b0f2426780f3003a1acc07180e10d5606740eb809e803b0f2407986a5002a133c1f383dd01ea197c059801d0d723084355827504f2064c122401d81e60f2426786b5002a03c428c86390726067460d827504f2176455a8ad714ce3254180801d15e502ce1bf86a50d6a17342e78be90b3a175435d81570d7218e40ce86a304f208cc26180c90166299a0abcbef0b3a175c69281b70c261a8c03786a709ce111207ac3c9099e037c68a80d90d560674230868703ae18bc35c40f38792133c35a801502fe061c05486a30d561aec113825304e617342e78bed17de03d4359803d01e61ae40e0865e81eb0374035868481e70f2426786b5030e1aac0bf86a3044e005405486bb04a609cc2e785d30bce16741bf8d4117ce2aac180806f06863574356401584fa0052032c2730142160c2f583031bb20dfc0d78156802b00540d18393059e0f2426785c700ca1aac0c180f300ca0f2435581a3002a0e4c60d83e307ce05dc167801302f1019600a81a30726306c16783e707c6004c03280f502ee05e66d682c7037103d60328183034600541c985c7059e133c079c5190a5a17641b580c106820f9c1f182f9096e153c0724065834600541c985c70a5a075c28c83c9099e0f8c1ee80f101e60fa407a819d0d46192411386bb04a609cc2e6817900ca35dc060868482f30f2432486bb04a600540d181d70d46089c13985cd17d20f9c1f1817704d609940bc8ca10d52024c35841c18682036407082650d0a1acc54a86a8834700541e484cf04ee09ec0e0817f031e1aac352824f194e1184188863b03450c4635c86ab0cbe0e140ea427b802a0f741f384cf091e329a13bc015099e0f9c1ee819304f609dc122c48f06c2171a00ac27d0029068e0708562802b005426781a301c2159a0e7c3631b9d068e00a83c9099e068c1e4818f0d6d068e0d181cf013e158c324869e839f1aac36781830d91068e00a84cf010f0edc2b340158346153c32481cf099e0f24122819d01ca0bac1f782430a5606e4267800f002a021c64a8c7b0649073e0d180bf0492191c661835e8347133c0d180e10ac9068e26783c9048a073c0d180dd0d3e0da4188871d0cce1b5438784630d7d0c4625d831104e50da62e68be9097e0da4399873d0baa1b6a25fc6cb0da6175435e43698b9e16742e68be9182a19dc33186810baa037433941a38792060c0d141cf899e0f2412281cf03061aac35786a30cbe0da45fe41cf899e0f240e7824501ca0e2c1f383e3096e06740078015078a018c6b2808706422f940dc4245839e03cc077824702d5073e1f383dd01e603d424684910a32064c0e0817f031e12fc12286a50d6a1aac32f80c1049e08a40e786850a9e09cc35d85cd17d23262269c71d0e320bfc38743f587ea1cc21e4c4cf024e0f8c1ee80f101de0f22267c4cf0d2e1a2c0ca818b09a618cc35e86610db515ae078867a899f1a5c34580f101de134c2b585c7099e2c82319c6970d16062c07880ef09a615ac31984cf0cda04d43494687849e094434346cf8d7e199c02a870e8d931b5435f87230e1e051c11a846d18e617fa34fc3e707c60f741f487190d921cc436f82ed0ce51a5e26b80ef0d1603c458f469381e203bc5b38b8d0cae05bc36d468b83321ada344c38103a919ee5dc8bab16aa056417086c28cdb03c40778bbb174e04ac5a8466181e203bc32b865b02562ee40ac8b548cb7)) (q (ReplayFast.packedGroup 6 0xb94230861b063a0c6455d400180de0004003c36903d61baa002c0bf190a0aa416b805880030dec17d839b0a2e0b241ea8007000a00041e883bd07ee18240f381ef0b32140431e85870b2e011c04a80b886df0b8c155851702a20dcc1b7871086e714645198150862b054412482e30556145c18a836f19da1c421b7c37b03620d7a151c5b1059e14740148ce30546027a1b4c08307d90b8e0a882e306d21d5c3ac8151072e02fc1d6851906120ddc0d7872103ce1c0c17bc2f71a1d0dae06c815086d301843a14361872e0d8a171c2ab05c6036434e43038a8e152c2538566855709e43a541b185060a0405e839d18fd054613c867502a20df433f851906f619bc03080170ce1054613c867503620e6c28b828305020aac0a880db0cd10aae13c867503620e6c1b082ab0cb905460a8865c8363018433882790cea0a0c1408683075a0da432e80bd073a0dac334826303620c0c33f85510a8e31fc19a8ae686071a0c0308671075a0dac33481b104f219d41b4865d073a0c0a0d8c2790cea0de41be81b10cfd0dae13c86750d060da432e80610ce20dac33c82e30cfe153468084a7040a082418b815685c70e74171436b8d0609e433a836b078218442bd83690cba09e433a8251073a146c030867104e607dc164837b002e19ba1b5c0610ce209e433a8301053a19aa1b4c0db0cd20aae030867114fa0aaa1b0c51705910c0e28a82c885c702f414082830a2a0df42f6860708310b26141828102a302f463f406182a2023c164809101120182164c0d902a2037c04783150d1905461b082c902a20c5406c80df0d190b260a88303062a19a2126c38f036105461418399065e17e42d680bd049a034466b8d6703fe0b8c1bd837d02a21a0c334866f0cfe003e1d8800e82a3034412c815101be0b220a8c0df02a10d8e1d881b082a31c9437d86d70e220924286815086c309e433a827906c209e412680df0e350d8606c869886bf036434640618cba0184332427981c609e4390434185a2007a188cd25070a304a181c0db0cb90b8e1418302855b2fbc2ce8d250892184a13dc41f092909e613d82ad0e5a1cdc13c87590a36037434e801705c509e613d873701ba1a74070867d04f20c443ab42e38e860b8c12642c58052005a13cc3a3070a09e213dc27b0e9e0d0416285530752129c537434184f61d3c1a08387058a1564605434181ba1d643ab834107461a721a0c3810d3a09e628b8283050202f413c42e3868e1d0a162c34b058a0b8c3a48343049a037435042e386960d0c3a1824d05c60f14521869c85c709ec1a1834b0e820374126869a858b0b141a042dd881e14ba162c34b05b909ee1a0827b06860d2c126874284f70d0406782d901c209ea126c3a1049a30c46db42ab83ce199213dc27b05560b1433e42db870e302a162c75707e60b1416d85170eb10b6e1c1822904a202f414182810bf6186415d42ab84f61cec337822905560e8c1f9873e8557094413985cd17da2fa412880d101120fcc16d832b05c509ee156827b055608ac156827f05020d7c335866f1852119c17e844686bf0d7c128836108ce02f4115851505060a041b18c2086bf09446e7836108ce0d7a1b1cbf30b9a173c27385fb0b3a0e8406484170e5d0d8612881d486bf1b740bf86c484f709fc140868f0d22197417e827a855b0ab41a0c0dd0d390856147821509ce3754623431583d619f466186ee8607086c2f9832e85bf139c293846119a50ab6156834f07e61d6415683030aba1c8416f8737055a0c4603585cd092a1b342458ca686070ab41c583c285c7297439742df853a0b763a183a304ba145c04782bb01c20e0c33e42bb817a0a0c14083590b5a0342156c53b0eae0aec15682c587461d62156c2bb058a0ab216dc73f0e5e188c24b42c58a2a02f41418281070a08dc2fd85ed0b3619142d38d250b96149462184e7058a02ac164cd6701a2094439442c580de02ac6b386f508261c2215dc515017a0a0c14082ad070a0aec12882c50bf617b42cd85a71a4a02ac06842c587420a743a142bb8aae1c82156c0e10cf90aae1c283810cdd0a6e2338cd884f7119c164427986b209de2bd8a54849b0a0c047832e825f2d2c0978bb4838706840e14245890215345ed421b85020a0c2f64215871a33fc0378bfa8427131c3148c86841f07940f3896883af0e2c29b41cf871e06ba0e0ccf30195003e131823d0726003a0dcc5d30bce17345f4825307360df41b9862e836f119c344400f801e086a0d8c00f09b506be00784e4834b003c27c4151801e05420d1c00f0b49005e007801681cf003c0734185801e06120bcc00f042904c6007813082ef003c0d84159801e0b12036c00f00d9055e0078d8e82a7003c67b4143801e36320a0c00f1afd025e00780968223003c155410f801e3602080c00f095d03f60078d2681f7003c25040f5801e140a079c00f1959031600780c481e3003c66f40ef801e3322050c00f08f5027e007847280cb003c2764059801e306201bc00f16b900d60078c408067003c07e4023801e15ba00fc00f07d500760a98a42803332c400c8bb302562d1a00cc139025a2cc200ac37b07a5004e109836b0a91003e1f383dd099e0f2400a801d032e063c0c1800f002603cc248401381e203bc17a805900321ccc38786c30db6089c12782730b9a171400f8bb90026) (q (ReplayFast.packedGroup 6 0x350466e822509321e9c590806303ea0a9c0ac42958fce1f8c1e887ce850b0dfc11481eb050a35045cd8992850b0dfc0f583b70aca14d44c585bd1325012e02580ef94fa0f0c244404b891233f406080d914fa0bac025830908220b3416b80ef052a1e1423285cf0ba2174c3f187cf0bc615dc2f3846b06f60f0417284c906860d24142843705961f1a14ac38f03d6127c03784b50ba6179c1e0834306920c84191829509ea25c225ac465095f079c46c449f849e0f2a222c3970aca2f6c2228af689130364244849f095b0d24250c29d138d127e08283c0891329f410784891736125e1db848b8aca14d2244c92b19fa012c06c89cf0f82278c23188e688fb30542e588c8820b181c2ce8bac809729f4107826f00960214137804b020600b468381c5020a14a4524447b81b23392239c46d0c5d11961278d5288bf079c4db445b8efe1f0a22ac9e30b7a27aa227c24309e614c219cca4905d60ce45e8444988d613121f1c37d07c5111e5ed8af7072e11162048129092110ce5098a190372285a211c37d06f6285a085c3f51b2e3662015c10b00560fb2073cc6901cd100611b813e82bb126c20041298a3e355a04ecb7d02ba02742118128883f0d2449840af815e2d0220cc5131695104628c838f19090f5e28d83d681330c24208404b98be026406b82d70095105e1d68d0e882726f46e9886885870df41bd8936856f0b0c15b8b34881f34dc6d04405872605621fcc37d06fe1f0a1eac247071e0eac68784ad096200d429b836507a90fd61ce857c85ef0eb417b420f87ea083c4cf43f5841e07ac4ac43ef83ce26f21e1c1e7123904be2448479003d02761e1812e809702740778c5d00950fae218815682d716c43138028829b05340b543e983d6264a1f3c1eb10490f8e1158d4082bb2dc4655815c87bb116417c40fb859e138407d41c1845207021eac48708ee007a1e8c37b0b790f361bd8c3c819708bc065430b8faa00f43c141518a360ed4185815087930df41df85f70bfd0f0e09d8d628447058c0b2822286e707ac4c140098a3a0c2a000c00100110dbe000856c86d7079c4d7435f91ea0cfc5034359851e0d446d44357846204fa1a6c98119961f5216fc2df0a490c4604484fb0bba2432186c24702ed0c0e1a9835709ea3594192846108090bce11f80ff031b06840c642bb84a616845e542ab849e30f2141c03900b60a062ce8bef04a909e61cb848b16c60b3c6c3831d05e509560008237070a34940658c2900ce00842b4421b9a863362104cc5d17a907fe23f8d64837306e452a41f788662b62056c4fb01121772009c25f0c29001e1158584800302b4155800700260aac39080ad0e860e6400040ad80261c8405681e70e0502b653e80ac8003000411482ab06fe02ec141828118fe07fc61d41b1861a34d20d2c59b0c0a19144478d17077d04c6134850b026102b600082790027004c06d869c808f0d3410a401380020aac1bf839d0026011c05681b1077a14540ff86050c0e05845f6859d01120c44392808f0b96310c3a286f10e0a142c2ee40ad802602b428a8756815b004c00080bb05020a0c155837f073a17bc32681a5015a139c3098756834b0aac1ce801300de08243ab40ad80020aac1bf839d05020a0c05d83590b5a004c0568229045e08dc39286f10826310c38240ad815a000405d828105060aac1bf839d0bde19342308cd900261d5a056c00105560dfc1ce8281050602ec1ac85a3068636a410d86070bde19340098c25015a336439d8c1515b21b440ca8752815b0004155837f073a0a0414180bb06b2168c065821b0c0e0efc17081a50e2202b412a86fd0826332c37540ad80020aac1bf839d05020a0c05d83590b46032405682ba834b000405d828105060aac1bf839d06b215ec6d2404780260aac1ce804700020dfc05d828305021d6c28a823704120d642f7821b036201bc2d1864d0c0e0d0c06586130a4e0efc68b84e708c22dec39f401385560e74000837f002606c41de81ff03ee181c0b0859d0b6d004e1818309071e0d0c1af836b075a0dbc66781a50a6613ac07381b5062e004a0d2c3ad040a082c2a48ccd03490dbe1d68309071e14642978c0f09e2081410581a508b615221b5c0470eb10d7e188835e84f3031c13c80e486bf011c39085510eb10c561348d388623033c00080c704f210fa181c303000e0aaa181c74300020aac1bf81b103fe10ea05cc3430171011e155839b00020dfc1418281198e181c28b80bb18fe08341a480470e850b8e05a8be6859308f40ab427f871e00d4297421d8612360a104c00101760a0c1408310804715346c48d008027146c2a48013040a008c1bb8459181d0416123850702f20194243810519cd07f624f820883eb0b5423b821c82a30a5c0c28c9a82630ec4181400180020aaa06bc3af01de035a05cccb71945025629e813080c30a3c6ea82ee800300040038349008f0a743964007868a1d0a000c06102a20b8c155800101be145c1be81b106be0df414182810a2e0e6c63f81f5077a181c5f7852503fa0a841ea83d1079a07ac0f3863509d1000617182ab02a20184000874504920dac34a80070e5e037c6768717010607ac37640078a2e0dec0d840018002037c0a840018eae0b8c155815100c20c541b784b50736145c13f828305020004003837b0772181430385fb0bc6) (ReplayFast.packedGroup 6 0xf04303859d00d2001c1e880db06f6064c06f82c9015e0dec6e980ac80d3001c1e880db00c60dec5be81210782181c2ce819301be0b2403480af815e06ea034c3c10c0e2fbc2ce860504be0b240348615062d0b2619c83ae8553065c00342a7885e33e210ec2310ec104a641384070edd02b63c58c15117901a63cb840712260a6c4874063800e018c2ad823d071e303c23882a70591018e14e806306f6001c03480ad0243036c6d7834307360efc302821d083e16f41a4884280d30a7403480ad85f60bfc4fd4069800e037c1bd812907360ef43028bed000e036c03480ad04b6218c15382a9032e04843128d19136d01a61bd80db047a16f440a837b0b7a0e6c1de860517da145c19580bd090618fc6b38cdb054e00e417382cd05aa01a463f42e78932328a16ac38f06f60ef430385e3059a0b5463f803509ba14dc18384610b2a188417343cd8f6a305446e412980c60a741e6838f000e08f41e88ad7181e14cc0948409032612421e8c27d000d0f3617d82ff13f902b61e0860517d22fb43ca8813039e101c6b38539015a243a1d7c807182a1dc219cc37b07360efc303859d067216f43fb81f70ebd0ce64008c150ed50c5e4a58819118a1e6c1ce81f6839f204c6e9891a80c7073c003c29d062e018c003833906ae21341d783c386fa285a161c1eb05850ebe63b822b142d0d5e1a489ee815702ac3004061871a0182003c2d9000d039e1f080e682a303040a8411784ca045a0fcc51503f10ce60318007062e0a7442689ef06920ce400287ce86730dfc1148c76862f001c0318a7d00d90b960f587a080db079c4d4400786f6001c17d806305ca0c5c14e893100da27fc098819511d501b642283b700da280405c859d0672001417187c6867331dc00282290f8d0c8e127825110290c86127825304a2206218bc007062b0bfc17d829d13f50bde127825110250b9600382fb00c60a7453e81e713490b0e661897c83a708ac11487d081730e7432a85a70c0e14e46438d67077a13ec24c8089017106d641e8dd3134103be11b81d30c0d018e4e7800705f6128200ac2ff13c5001e00a81b501de001c03181eb1986244214ac46711f1018e1618815073a09441df86050c0e2fb42ce80d100c61e5a0dac0151255018e0558be6802b018c00a837d06f6285c1bd837f0f9e01fe1b4807983d625ea00ac063002a001c1db807f073633742de83bf0c2215ec23280ef0ac206d414a8d9702de01e214ac195100506d61f18a3880ff018c1278015000e0edc03f856110d60e741df86050c222fb42bd8c4301a211940f780b1015626fc1f48905116e2f445bb81a10632194203fc007002a018c03f886b073a0efc308857b08ca0654482407f876e159429a83e880c7018c00a83b700fe09641fa80ef0ac206d4616816f08aa01e603c8baa836b00544f540ef800e0edc00280e480f306642c44005872e146400283ec809702fc2234015802a03bc1ce8251009601e416183bf0c0a2fb40688089152a07ac48e8315122101e60258423002a03bc1ce83bf0c0a2fb40258a9500f234341ce83bf0c0a2fb454a86110af601e4232819511b101e61df86110af60edc2b38b7d184226f2025c04b01de00540f384410f9e26a405f82f70821012e0da80ef073a0dec1df860517da005454a825101a20224308857b00960a54285826903d6125403c42959aa622f20dac01501de0e741bd83bf0c2215ec232825103d618145f68a9501a2022402588d90a1609a403cccbf119d012e077801506f609441ce83bf03d618145f68a9501a2022403c84410f66012c4ac406780ce0002077c007109a001c40a8015000e03bc0858195100604c4434414386920a744224131849e11ca085c24f10c621a4233862e81df005400380ef02160edc036c4a703fa15340da806d1b15042e1d680871a1e1264431880308ca23b422440ef802a001c03c808783ce20ba00ac3ad000e005427180ef10160e741df860517da310c48b8b7d1a1e129c04340ef802a0edc098801509c601fc12c839d02160efc02e805b0c0a2fb40688143052a06540774295873a138c1df860517da050c3038bef188608264d085ff11a9050e621899681df0554271839d077e181c3028bed1886268437b899d05020d5c3d68cc312a501fe003883a802b005468689e300fe001c00a883b075a343c4e7839d09322b6430585770892239a03fc01500f3142c1ea406d862e08140a180e4802b001c41d899f139e023400a406386f6273a025c3ed00fe01e4154820900d9001e0778a7d078603bc031800700960364115837d1a820a5216bc1e70f690a563f38905067e2862025c00700c603bc02580d919ca14fc6a0890714360bb43f4406381de012c23d800700c608ac6a08a7d03eb079c4df4063832a001c025847b01de29f403181e71371018e2de81e71381001e02580ef03ea0edc031856716ea0ce424c8349053a27ec00389ee850b071c2308cb483eb0edc031856706720d240acc29d13fd03be077892a824b138c4e889ed0f8623a41cd846e81df012c27183b714fa03bc2b089eb04b630b45b6812502de2eaa077c04b076e018c2b384ad0671018e253829d153d012e07780d90912093c025806302b21f9c3c287cf0736089c1e6415986fe08a46a08a1905da2412031c3af01b2012c2448285052a12043f387cf06f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1814303892509322fb42e0817f1ace2384044808b08d6172444a8ca900a6258a11dc8390512275a0ddc0df019104961b78590819303bc0028125019232f43e289dd13ce08341a282ff0c0e0eec5f7896d0536125c4f640c9800a1f9c1bd80db1b7a06ec1a283bd0c0e1674064823b02fa0d5c1d7423b81b60dec12a40c986f636f40dd8345077a181c2ce8c1517de08ec0b682c905360f4c11e817f059a03241d742c982fa240211dc37b1b7a06ec1a283bd0c0e167418882ff04760c5c0e482c884770dec6de81bb068a0ef43038bef06220a6c2ce85cb182a08ec18a8819122a0f4c064c43b03e20324200c06f069b13d45e4431586f60724435431190ce07244a541bb9b7a0dec51487db03ee23dc0be8254824b03bc00281bb06221f041bd839b068a0ef43038bef0b3a0edc60a8315069a0bfc14d817f024a122c23e434d82fe239218ac37b07360d141de86070b3a172c5f783b713c60bfc2de829b1212122c496431187360dec4eb87bb05fe16f40fb892502fe23820ddc0db03760dec144876d06f60e6c144831506f60a2443182ff0b7a20520ddc37b03761f5417f85bd030e1e420ddc0db07360dec0dd842f18960bfc56c85bd03ee18145f6893d10ae05f462188d68377036c0c3839b06f606ec17f8ad90b7a1814303880f17da167431f8d670b960c420ddc37b10aa24ec625839b077a06ec6e38607011213ec2ce85dd06990f4e4a8817d120d02be0578c28834b0dec200808d18860f4c5f682ff144e06943ea442f90ae0dec6e989ad0f620bfc2de81f7123205f446b4401936226b420087b08857289c3ea833f11e5101e2c5882e81df03bc06c800501de037c4ec89eb06f60e421f1c00513b10e46144883a81df062c077428984ba10ea077c37b000a0a241bd800501de0e4406d8cbd1b260ef4303859d0b962eb45cd896887230dec12a8391041a18145f68573033620ea1c8c19b13b103be1bd800501de0a2620387970fae07243b640ef800a0a241c883e306f60e6c07783bf0c0a2fa420e858b01b6267a20ec0db13b10e461bd8dbd0722095612a886a87230e44106860517da2fa42c58573105d0e464d788571456310c5f681a485130dec00281950512101c1c8428986f60d7c10686070b3a305419c8bad0512240a1afc35f1455104606d87c4880f036c3e043e381b627aa077c37b01b6364c4f480ef07790e461c887db0f3607243b843918eda0b8e12e843b0fad09564a78a2d0393096421d406d8b9a354a034c3010781001e0f58390800b0724002806d05c6095400383b707c601a410343e380d2001412a81c9076e159c5be84328393095400289ce81570dfc1ce825103920ef405581608723079c4aa42fb86fe374a171c00504aa0b8c53e82d580da273a108c06d132d07ee3b285cb103d077e3e785cb12f5017602e878080c711ac031401588d62792002c015000a077c003401580d2001400380d901b629f400a82fb04220bfc22f401586f605fc00a81fa842312bc0fa837b07360efc303859d182a079c3d941fb93d610ac5d64063844e2ff40fd8062819b099462d400585aa00140668086800b0014066837b000e0f8c17f821107210f8e003818b10c50e461df839b10d500163038bef019a0b8c003800502fe073a16ac2551076033612a839d00d2033416a8ad91a3626da16ac06905c603341ce860517da310c4db86110af6181c5f7837b05aa0a5424a81eb05f6236c1b488c685ab0e743028bed188609544cf80cd80d20b541db800704aa0b8c03480cd040e05fc308857b0c0e2fbc1db856716fa0f8c1288a551aa6240a066c2e3019a0954034839080a703e402980008723001c1db8207817e08440bf8444819b01a41718255076e159c5be82d50c0a27ac0038bed1ace02245f48c87093214e427d81e1023609940668d5900b103361c8820701990f8e51d85ff12090b8e12a8c4483930b8c2cd80b103910f86303859d100630543b643d58c2e0f460f68c74879b172c60a88d086af18143038bed0b3a310c1e643398b963054467431582fe218c0fb8802860f21940fb880485f705fc00342d5873a0dec18a83be834b08dc1bd81a4859b172c60a88d284ab061c0034159867e08dc09f88fe80d3062c0034063982a01546a3405d8b96232a003c063126a018c0ac805d06f2001c034836305a901a61bf8069000d017602e8063000e036c426405d80c60b3403182fb1426374c02e800700c6056450c8c1116fa26a202ec39d077a181c0dd8d9500ba016c5f7859d007a001c031873504aa037c3e742fb80c624d40038d3300c628640acc00700c6056406f82e786fe1f3a16ac0df19c9056606d884d02b20b3614e835682b302e405e825b0736145c1958dd305422d340b0841d0932022c65182cd0bda13742b886370a01050e48585cb0f1d01a606f87d280c7018c18a806880c701a4031800705f605640a182fb1a660a74500414381be0b9c06d814305f60b541bd822101710b9e1cd82fb06f60ef4303822105ab0a743e342a9929a17fc461421d8692280a0e7c21d10d104861bd8121073a033c62181cf05361e2a034c29d00d1081e10381da843b17fc40141219ba6247a057c237043901a6003819b00d1027612e85890c4901a61bd800707a20aa403481211b46098c04e4069800e0f440348263075a151c19a8bd080d3) (ReplayFast.packedGroup 6 0x5ec0a581230192246a0a5c17f102504861cc822b027e07ac4c5410580a6001404180af02fe04140f78c21031e21f2082c37b0b9e174c5f785e7052a1f546258221078102be082812106f60e641a283bd0c0a2fb46db80af10d10486042801d023307ac4c24105823209c41db810502fe04840f587a682430dec1cc8345077a181c2ce85cb03ea244208cc271076e0dcc082c01d01c9032606086310206085a057c1eb132203241f7408b84e23112042c85901561f62041c08500a600140418121011602bc06c837b07320d1408283bc815f09bc1bd88e101b21eec60a80550b3e16742f2860708720692045c121011602bc41d837b000a364c1cc83bd0c0a2fb466b899e815f020c05781b50295022e002812100a602bc041814b0232022c0dac1a118c9052e0908c44815f04840418085000a014c057834506f60e641de860717de052c0a082090ff206d40f8843a84130edc2b3837b0bfe02a417641b591d204fc472414b86f606d2057c83511c2276c1ce85ff046a04fc057412181b6014c0418085024234bc06f805302960dec1a28399077a181c5f786050be2082404782a903a22e3a154c37b03920d141cc83bd0c0e2fbc154420984aa05641834121810602140298d2f00a6001406f8d3310ae10ac17f839d11ea0f240fb87d88107020c06c808301be0484104827787a2060c30b420986f60b320dac1b5041217fc6e987f883a313ec19941218106037c1f14119872e092441a837b0a9a2bdc6078409018a364c6e98998815f19342f3812081070214029837b000a02bc06d808307320d141de86070b3a11f4164879c810704641bd80830f7623842cf859d00aa17943038cfd034b275c17f8ad9025311ac2d940af876e02bc072411986f604641cc8345077a181c2ce8bef08fa116a08cc7bb11c20cfc4ed40af810a014c0d2837b000a014c6998119068a0e641de860717de1674057843b03e204a43f1813f0fc904a61e685cb03a2336208cc1a506f60464215839d15b2181c2ce8bef02520a6c18542558eba17fc3b74129879a1f62090c37b04aa0ef2064c10305d5021604280c90242063c4cf81e91135022e1bd808b05fe275a090c0df01b605fc0298d2f02520dec1a28399077a181c5f7814b0242104c3b6829b10c5052e69980528253036c02980051a6634bc0a58856815f0dec1a28399077a181c5f7859d04ee0bfc057812882430dec1a28399077a181c5f7860517da072409041a58762093208cc8550ece2084196811882970e740d24119815e2162042c0530a360edc06481a1010a05f42ed8541017e0392042c0c91986064c0648005010a2762088c1a104d20462042c053010a13d40888d64810b05041bd834507320ef43038bef047e146c1818c830206052c0d08085037d0c465f7859d19d50c0e1bd82ed06060a6c49481c910710bae28d823f1906052c13481a10182341404281c709de13dc5fc80f109463382042c08505d5040e28d823f1906052c08182eb812e0baa181c78d03921d8a176c92d039220f208cc65100ca142408c8c22828309a421c40c982fe001406480df06f6050406c82cd9256072441d414181be2762064c0c903260502164cccb0f8105061bd8399068a0ef4303859d0f82172c4b440c980a6001420e80c8821f0d940874111890e11dc0a08365022109de3b585cb104503260648277073a215a13bc37b077a2b6412acd931a66312a064c37b0c0e16740c980838f76172c4b140538192020c029837b000a28b41cc8345077a18145f68db701b221aa11ec0d91051032604187e70106014c00280c9145a0dec1cc8345077a181c2ce8083182a24120fac399068a05ee1de8ac10c21032606481f4822f0f041a1830281930fa4516837b07320d140f787e7077a181c2ce81a1047e2f9c03781bf01fe22da041c05301060dec1a28aab0c2215ec1298d5302f6014c11e808301920dec14480d9100503261bd83451556181c2ce83f709fe03242578c150f6503261bd8345155618442bd82531aa60324121837b068a2aac303859d0f0a10045f340c984a60dec1a28aab0c2215ec29f8272810708f4029800506d605ec0298005010609540298253000a0b22041c0c90482045c2e78bef11ea17fc51580830699045e13b81168593354c47a4117831624f2064c2cd022e17342e78be90b3a368406484fb03de0b2208bc117127a1f5c0f780b50592098427d840e822f094c1bd83f7155613ec303859d0192045c1768d530f050bb660a81ef10e10b361bd82770ba6179c55587d705da370a164c117115509de23288f4847b08f40bd8053173609c424b423d82f6014c0ca8005047a330c1bd8345155618442bd825304ee063c13981ef165909de1bd8345155609dc308423d847a09561cd837b0ba6179c12a423d83de08f212acaab15b2312a11ec18f14aa22b20bdc053000a07ac1b9823d06f60d1455586110af6094c1bd898b05fe16f46a981ef1222233c0bd8888847b0dec1a2828906f62aac303859d104a065419c823b81b21e9a0e1c4ff066106ee27a81c2819322fc60a879080a7032402980ef81be27aa029c0c901de00140dd805301b20e6c1bd823b05fe022c1a28289077220ac68f8604811720d42dd899880a706ec06480ef000a03641bd823b07220bfc1cd837b106a1c4c12e863f15b216f41fa8c2d09f6)) (q (ReplayFast.packedGroup 6 0x2fbc2bd803d18421fec2ed880c82070284056801d00f2008c00283b7140e2a6c0818bed0c0a014c1be82c309c502b606f801c814302440a080788123008c0488111000a008c03c809102b2023c0568355068a02845c784fb14e609444e740a1800a008c0488159011e02b41aa834507320284081cdb7170e2972056c02301220444002802301220564029860517da04a413b8091812200741b080788123007401180df015a0014011801d0206024406f80530c0a181c3088bed17de15ec098813f007a042c41987fb184205fc406410b80a618145f6807900460edc54d81288207008c002805d02b20194056c37d09c607ac4be406580a618145f68122803b01e40118005003a040c08587cf140e0834303859d00ca2f9c03781cb015901964e7851b0486320c2a885e11492117428480f100ca113c20682168217007403c8103076a008c002814302160dfc0a5815986e627220a1c24d00f1040e00e83b702060394090cd2f00f1040e00e80790046001408187c90eca1e840f587b902420de41b141218f4207ac3dc8551039202a43c74103804600141bf81030286014c302860717da16742e5812082872724055884682070dfc00e8079004600142a88a0700a6181c2ce81fb039202a40a1405d9a6601e200ec0230f9e3394002802300f2281c029805d02b2007450b86070206181c5f788ef0bae284a00ec15900ba007403c41038342040c11f831082b333940028023140e052e02986070b3a077a02ec05d188904fe4258db7139904c64278db713a104a66db81c91245048e4e78db7109904864b08db703f5017606d8ce5000a008c50380530c0e2fbc02e81a10242048c3e88765007a07243c0817d0f1d048e0d0823900a6181c01183e5142d048611c8ce500a6181c09083e50f9a1d940c481c90f1d048650a884f0312072449b405d99ca00140118a0700a6181c5f7859d03f607240a181890242048c2e5897d007a05f402e412380461f3a090cce50f9e172c4bc411786fe15e2041c3450736095c27f808306aa0a82042c5a906aa0212088c1111065042e17287b8820b0e3c27a8cf0815f0dfc14440a18b5202162ba832e80ff0e6c2cd859d0b462fa4303864f190e35c41df4079810a01e401180df00fe273a048c97703d6028203cc42300f1020e2c58091038501e6002802300f2282404280530c0a2fb404189d31b6e0364428408381be021203cc085020a008c057807901060d141fb84ff036a26a203cc0af004601e2082c023000a04140858a0900a618145f68db710a20364042410b820a008c002810a822307ac40f410b940e0d142218a16820b04140118a18820b0214057c023000a028414480d901be20ca050c0df1391021601182e700461f3c0028023010a028450380530c0e16745f3806f03ce077c056c1bb135102865038a1903a60d14043c253073630ea042c023010a036c4e7408580460b9c041802314320a244264083800a008c50340538732087a011c08501b20214041805306f60014056808700460e641a283bd0c0a18445f6857b1b6e200c23281ef102a022e0c187f28047008c1bd88f510ae289411382ff1631008e12483970a9a008c6078b9909be10c40504087817e0dec122808b07320d141de860517da36dc0f787f307ce021c1348104811705fc1bd8857144a24f41ce82ff0556079c11289af03de022a056c08300a60dec0578399068a0ef4302860717da2fbc6db81cf06f60d141cc83bd0c0a2fb46db8271076e02b42b380a902162052057c08304e2014c00283b70222045c2b380a9015e23d208bc00500a6020c08888f5015e09b421c8372822328ac42b822b073a04fc09040af945604c449e40ad868a0e641de81ef0c0a2fb46db81910fe5022e4558cfb1305021604280af0106014c1bd80050f0a1f5c1cc8345077a18143088bed0be215ec6db84650eda048c3cb408581060214057805306f600140888399068a083430286070c2217c42ce857b182a172c13081e700de045c04580ad02472abc5c7808903a102b605681bb1175045e130806f06f612d40dd833882230dec0888cfd11ea305402a859f0bca289417f812903ed04460558856810b02bc041827100a60dec00283b7010a1f5c1cc8345077a181c3088bef0af6045c088818b1535045e2328784810b0214137835f07320834303859d182a0dec481815908720ce2042c37b010a1f5c1cc8345077a18143038bed17de36dc12a4085815602141f0820c810b02ac042833f0ff904463c3877c815f020c0298005015e0dec08b839902960bfc04580c104de048c0bd879702460dec1a28399077a07bc303859d04c2079c03781a50222063c43c41a58b96048c488417b83de0aac0f581e704521ecc3d381050ef1052e08b837b068a0e641de860517da36dc0ca8863018209bc0f581ef03ce22c44c58105136d045e0bf8121127a0bfc1bd824f06e61f5c11483cb055609cc03785cf0ba6178c2f38116824306545124105848e0412088c24709ea068408181c6820b068468281108193128c00f40af8106014c00280af019204141cc8271076e159c054894d06f628e417f82ab04521f92082ca270fb205fc17f8229127e093c13983cb0ba6179c05a83c0819300140298083015e0dec115810507320d1409f83bd0c0a181c5f68bef1b6e36740f384e70242) (q (ReplayFast.packedGroup 6 0xea04fc38d0b3a2fbc692861319b201bc273846105e20db41c68359064d025e079807880cb17543f1403b807600741db80db0726090c06083b300ca062201dc03b00f1012e1c681788077030404f80c1076634f4216812f02b234f2003c04b000e013401d804b122a01e404b825302e5025e06c87888077012c003804d0076012c11d403b80f20ecc64d842d04520304097803a809700740258171009a03cc4a7893d0106247413383b3034a317c64d842d1b6612dc22e82f517aa0a4404b40f38182027e1d98d3d094a0b3c00480f3013e0a5c615404b809603ee00e804d871a0542025c04b009903a62ea89b70b161f52025c0e904e20edc025801c81d3090c00e83931a9a03041d980fa80cb0e4c07d8d4c809b013403280c10766056c64d404d81b2013400e8d3d0f0a126412784650b9a2fa41fe87e680770ecc12780cf01820b3c17c849901d20dfc127814708ca0f2c2e685cf0b8a01c42ce8c6f16fe0124010803a809b093c026890500ca05ce05a84991a7905c614e82c4816b0dfc5a683fd016a36fa074c2730b9a174c5f485e707fa08340b588f6809b0dfc12780cf028e11941e585cd0b9e17142ce8b7f00420134038803b093234f400e403b82e205cc074803a83230df41bf87a882bf020c4de413b845a096409d41378a12141404f8136826704cc5b0415b885a04be6538009025d0566167838d184a319c60d4061851e0184623414b84a230842e685cf17da034c14180d0828709440a0c3851b9d018616882f51ab6018209dc14708d2145409d81ab03f2187209dc5150b7e06b4638815a826f0bd46128297068103e608d80f8824b049409a8137168d04965cf813b164d046e08d82b70215046e15882bd057e2ce207ccb371679033602080a2805f033406d8d0b031e00ba066c02f03260394661805f90a635e201dc03b024a017a017c02f01f207fc066410f9b960392066c8fb01f200bc6a489df01f214d4066810f01b2094c0a18a0c821f00bc2a68a36819b33d406680f8820b090c684410188fe15340fe84a904fe08142518545084a136207cc02f033635e2017c02f146102b61d58100812706841ba844d05161094291404b87260622017c02f01b602b44ef402f91f6217402580f90a3200bc08289b50126005c50f410581be26d468c85a70b3a1f7460a8a0c805f00bc51b40f9809604140d080f8820b214c025c02f015a146441b89e1009604144cd8d190b4e16741b487bd182a272c049801713a9041602580cd836a0392025c0ad005e278406680e504920e5c28c804b023633b2066c83712ca27542b985ab0cb232640f689270306225a017c0ad005e033469788e2819b00bc6978cf5005e068406680f9832e0412066c0cd021e00ba066c0ad139611ac05680f90f7a03b41198c1508c6167c49385c30306033444b40f9836a00be07c8853005d03e642980ad01f20e4c28c87bd017e09240ac8cec81f302b407c885311c503e60a080ad01f2214c4b240f990a6031c4e5846b01da3054231859f124e170c0c180f9112d05063ee80ad01be277a056c0ad1461043e1218d6509ea14340a5810e815b050405681a3032206c40af4101859e32841bb830f020106c61c9851902fb09ac00b817c831306240d2c3b301ce326a0d1c0ad028228341c98191013729f41d98aaf059e0be404d862b1ab2306c14881a2832302b40a08a0d072606440bcc3b3059e05e417c4191815a0504506839302a102b6056843e8313090c194417d876603041678c5f03620dda0a8c151183505ee650817981ce171a04ac3ad07260b3c64d802d05e2194c0c28179061e0dc41eb40358a1a0ec41c98c9b005a12c404a8185006a08040044177876235820a9c2dd186d052e23a848501e102b647d814b02f6036442e8397049203644308d530b9a2fb4676851914ba02b408d882d1ace288a056c397049233b428c80ad02370eac0bb40ad849203644308d530b9a2fb452e8be919da089c51180ad0a72321c6b384fb093202246ac81e10b92046c454815303da25fa0bdc14102f60364424417b829605045088253044e09c41d1849503ce0aec2e689a712662fb452e8207140905de05f82cf0625057e0f389a68297052c1248ced072e02fc28c8159859e0ec4189414b828228320a2c4850809050e5fe87dc828328c447d814100c61f7406c885c828309c40a08cf4815b02b449c4141886a07ac0da8988805709241cb8be10055012e2b2804a815b288c0568a1c819b002c28c80f9019a057a09fc383038104360868202826309a46118cbf054e152a094c1c50a52341a076c8e300aa1ef2075c0eb01da080a066c965028a090c066412389361272090c24302ed02861c080a0822314cc60784090922115c1ee410b977e2f3c15c8b3e820708a4056c3a30575028612782b2803b0074048802303ce273a00ec091003a008c108409180ca048400340658046001404880a1140e03641e180648143037c048c01d00460b5406d8ce5000a008c00e8a07068a26a46e9884c800f007401180050122036406d81590142001c4b040a1814e1ebc0f187b88123024406f801d041d024600e80050046281c1a2884d012207944d4409192aa0bec3d0401d8122036400e4091812200740da80ad0122007405f80790a36008c00280a10206211c419884f1b3e212c02986070c22) (ReplayFast.packedGroup 6 0x5ac00e839501be275c2e3862708c2056c4e14053873a014c144409f9ae6276a042c0df017e003400e800f010a027c0f5816b130d027e00789ed1a962772042c39d0392014e6c8808f068a0212026c013001e029c3cd403580ea0012007c003001e00d401d804d03ce260c6868958801f01340078968806b027c02680070026035400e800d029e00d4413837d1842174c2f38053029620820a7c04d002603540068035001e0edc2b380ab003a093c02681e70f4e0e5468a865308c20314317895a81ab0134007800d12d101360268035803a0ec401a80d5193502a662382d302b9013602680d9029d01360a7804d02be053c0f580a882c3118468a40a986fa007400783b713b220ec0e480a91255057e007815082bb357c1528058820f094408340a981522e3c2b381370675053e0f5801d001e1f04053814b13b104f63dd8d7d0ec5003e007809f82ee007204ac0a7144902461bf81c8801f0244007801c8123024400680df012a001c0098191013e1d840e4814b0f4504061a18349042a25ba04fc09101be040404f814b1305027e1db832b041a027c30341018322209c0e4814b1309025604a81010122037c0a587d6812b02540488ccb0b46193c10d40958202037c04a87d90296024204ac09101b601d4117837f027a001404a829d145504f60a588568203036c09e80df020104f605380df0f32036c1a283990ede09640e4808f010a2972080c37d01cb029c0ae40cb8b3a032a01fc03f01c903264f281eb1319030e0f58006815f0e3404d403b827a030c00180af06fa040406f803b02be207201dc01d02020e5409e80c3068a0e64057837d077a181c5f7860517da00ec00181e71b6e344447c881b09ce118413482f5176e0bc414b836d05a204dc0d380c90a9504060a7813d018602bc1be803b000604040afc1c90316004a080cd33103902be01d8101027a000c4c8403b827a030c01d80af01be0d141cc837d077a18145f6800312d2000c6db8824815f04f41a2839900760df41de86070006007419583b7013e1e9a01dc03b003a04f40018145132100ee09e80c30006057c01d88270f5202bc4ca415f827a030c001814f103a25b4057879c829f04f406180030f4e02ac41240c3803a030c09ec13d029e0df406c80df03d620ec0e4818b125504f60cd813c82bb1db40e4879682af029c0ab80a705121db2080c1010039055e0f587c4829f029c0a7803b02b9053e09e814f02a307ac4f4414f803a051623f85430c360c741f6413d814e07ac3e041358c1a18b2049c2390125046e1a1811a81d30944074400d83520032002c39d000a0ef201cc7ab0de600e44c7401588da0052083c24f102d04161248bdb08ea055a074c25d04b224ba06bcacf0a4d000628b825d01d6000206ac20b0012061414b848505e9015602a8b58818712ac00340b58f9e17fc3c240019ace000466d40a3883204d42898ba0812b0d244ff40578b1a015a001ccc3076e000c0d4800d030e0392025c37f0ed901061ec83db0289004612980b4800b3294303400381b600740d4800d095600740258005035200340bf8011076e159c16c80cf018205b404a8b6f16b62ba45e88aaf01aa010469e803f000618ac1ae85910b1e0abc60685e9060a028c5ee82f509820b1c5ec40a395d20ba42658bc50b262f6204ac0611869004600283b70c4e0d42002c1a9001a09ac0028d3f0036035c19b80108097007428c81a9001a0e4c01fc09b02f9006e0a7864080230c2460b400d820a012c0098007068a08e4195809504b2023c0e4835514e613ec008825f034205442ee8523001a00fc05180c3037e006c111813d020d00461a2809504b2023c0e4835514e613ec1be801d06560edc00880e91b9605840af8a3a82c3098c2aa8b810a8e0d441b38c4681d307241bf837d02ba14d42a88cc304b229742d5865903920dfc19580e90fcd057606f87e4812b05740d0801d012a372c11c8cc30246014c434860707ca1db20aec32b003a02546e583b71a66037c091805310d21814303809f17d2101c3b840958326007419583b702ba330c091805310d2181c04f8bef0129057613e853482a3096419581c9011e0d5453984fb197e31ac61141058096066c02581930209008e16c8022820b001c009804b02a2215c00e8161020a05cc1bf839d077a181c5f7815d0436289a0aec37f02ba05643a38039145d05ce1a18c35042a28aa0acc2cf0762056417c410582c20dfc1c9810511e6370c0ae836311ed04161c9816106fe0e740828c4b077a374c30289ad04be06841b181db145904161c983630466051c1ce80bd145a17542878655033e170429a81051ac9058606f87d682b70c0464e4095812a1daa0a8c1710009052e28d8016809b0134002412f97de086a091c37d06fe1dba04ac75d007a1dba02dc469046a048a01cc37f04b20e740b081f3077a00e402d860717de025204bc143029502562eb828080bb0e4c04a817a8077372c02e40139222001c02580df102a1e5c1bf803b129e0a2449e8013053a107a009c39d1ba60ef448e80130c0900ee04880df0f2e025c20f803b071a06bc023894c812f037c3cb837f102a0e7411c8dd3077a34bc48e8607050e2532026c0bf02d5012e0038cc3188900ee1a2893c800f036c025803b000e013401189608097025c025807881f70b3c671403b81f6)))) (q (q (ReplayFast.packedGroup 6 0x20c4a9400f8026036c00280070026003c4b6800f003a079c057895c802700ac002800d00260e6c00e801b103a094c00884991942045c1a28820803700341bf801d000a02ac144817112c5004e007896d015620a2006c005001a1e9a002c0130036008c00e800506860d141a4821502e2332c117837f001e27dc4f981eb00fe270c06d88408037006c0028345003a05c4515401b8056006a011c01d000a00341a28030803700741c98519001a001c1db803e800b00141cd801b006900160118005014e079400e800f02e226ca002c005001a003c3b88411001a003c01182d6800b009401a839d017a001c0b6837f045e00141de807700e618143038001019500d6011800d03ca1eca012c023004a0dfc1178034804b003400781e50f69008e011839b00360092000cbed00010096012802b830e001a012c00d000e00940158a0b0ed90096012800d03d61eea012c01d071a00940118007001a00ec04d800d001e048c0ab403b83d60fe4144403182e21f5a012c025001a001c0c081ed0ef1009600e8393000e026c012402b801a3122012c00d1889008e00e800700460dfc1c68ccb0b3a181c1de8171003a003c04d8dbc8047003c00687e680370dfc21083bc801b003c03c8003001a006c1a280bf02d6260a00dc0d9002600c400d8023001a000c01288230372209a012c0230062094c00d800d0006003c03c802b004a0df46a985cd02e22fb46db8984805700ac018801b0046003400188cd03722342018c003001e0034011801b132a08ac1be8c77047900ae0bf80068037003c03c80df000e006c1db83ed028a020403d82990aca0412012c023044e021a011c0df001a000c0078079004a037c0068003004625ac1be800f12da0e6c00383bd0c0e2fbc0bf88c9007a062c4b3402381be0034001800f00f2008c012c3450692258c054895e8047000c003800f00f2051406f8023076e1594012820e8027062c003400d83d6037c015800d002608c4007807902c2010a009c00f00f202fc0098031008e00ec00940478546276a018c00f00f20514009c0310026003c03c80bf02d607944cc40318026008c0078079017e001c1db8565005600940b589da804b006c0e580c702da041457b8bdb07da105408e84e7063a0c6402c8031004900ae00780790692364c05489c6804b2f145ad85b916de012401280570229004e0f2899f03ca0d140018023001e01e4003816d076e15940a88af717b618e408282490056139c20a811d003633b402c8319063a00c45ad8b9d0b722f1401283ff0519003600780ee800f003406d8047001e01e4009800d000e03040b58053000e029c061878c8027004c007807901e60032009c00d01b6003c03c8013001a001c060804b014e332c0f5859b17d217540b589d68097011c006800f00f2004c12d8007019e34f40d28499085a0ff425b86590a3e179c0f587bf027a03ec1a280690f6d004e00680db001a001c023801303d6003c03c800d01820212009c007001e029c009404781b2003201ccd7300b9004e06187c4801b004c40a8013001a209400e8013007205c4025801310ae039401cc00d0026209401c804d0462007468a804708c20d14021404d8072004c0f5801d1a2a118431380df04b60e6c41e8831028a20e4180861e80730074009800d001e20a40b8885b014e1dc406f81eb107d004e0268039002601941bf80a71996167405c893c80cb00e43cb801d02e2013401c801301be189c0298013007607ac2ef892906022482029c1eb1249013601c800f003a014c02681711281014e007801301be07ac4974039801a014c01c806506fa0a2412c839d003a05c4046812f0c0e04041de408d86fa0a2411b839d199601d42cd85a319260014327808d06860d2416f81351345019601c8053001a019400e809102e20df4171409186fa0a24290801d017e037c68a80471b3605ac23080a501ae258a032c053007200341be8289073a019404887a50f4616f414e83010f3d024600e80bf01be34540b5862708c203544b1406586fa0a2400e8231008e05c43ea849b1a861272023c01d017e037c0b581eb13b100e6029800d0072019401d801d001e02440b889868073014c006806506fa0724063801d001e02444c38039008e0d244ba4091803a08dc1be800f199601d42d180050c9e0d0c1a482df0052005c4fb406580a60df412c800d03920074007806502e21f6a032c01d001e02fc06f8d1508c201940f5808582d62772032c37d001e07544b64053801a014c032809100760074042809502e2261204ac37f045e332c03a859b000a2fb40588d66812302441bf800d012a027c2e58985131a0a742de830112e5027e2cd859d17d202e464c8a26812b003400e805d1306332c2cd8be919320252032c053001e019451d80859ae60072032c37f001a003c0488065132a28bc1178075000a0a7410e4065803a01740078a2c80a7014c00e80650076032400e83b7021d01960428053003a019404f80c982e21f6204fc519003a005c3eb40659b2216ac32c8064810b014c00787e680a7003402980bf003a051406f803b010a05ac08c40858546027a029c08500a60034064801d072a02fc1ce85c702d6189c23081eb01ab26044b783011499032606f800d003a07ac6c8808f17da2fac2e6849b08ca032413c88cc80a702fc1ce801d00a6) (ReplayFast.packedGroup 6 0x64c01b89e9004e004c004817f02aa0004074802113d5000602781930012273c027819302fe24ac0278193006e27a4009846701860ea40138237000200240ca818f02fe09641c38051078a30a40e6864500de01d45f68a5d1136002c016806508a2049430180690612258a032c067052603042468589003101461c383a9078e0d3c44d845101450086010870d00e2248a010c237014a008201bc0c3009e004c000800901ba063c0bf8193113624ac41d8065048e273c028803713d601cc21e89c7053a032a039cbeb0426023c17e84a113b100de01b808c80a3126424d89eb0a9e0fac2fe404f804e030c06e818f02fe013c0f787f300a201cc03c8037116d01ce1148273001e01e2028c24b061a0c82027c0270026000400480c301ba03840ca818f02fe07bc114804f00a222143fa80b903d600b444582730fea229c2e685cf17da16746db8261115a01bc1a580691a0d01461c281eb036e221c0288d02809f093c0394027818603840c78779018603840c981ef0f81004e06180e1032a063c0c980270026091c2908009032a284c06180dd02fe064c04188391252013c12c8383071614cc27a841b131637444eb40838012065450980010026030c06e817f03d6262c29a82f703d6262c11482730b9e1674130806f0251004e0ca80c301ba063c0c98013010620e2028c06f0131004e0c9818f032a030c0708013004f1ddc0f787be8027064c0c781950002004c44c89e903da07a44c5899d047e0632009c009032a284c0c9817f031e030c0138001002609641c181eb131608a413985cd0b9e2fb42ce8d9104c201bc04c8050802706540c9817f031e030c004802704b2284c1c181eb131608a400082730b9a173c5f6859d1b22098403780990026289a04cc23f17e60754273828480272fc427b84ef0025009e49481ef110100060c9818f032a000401381ef1161020e0f787f080a3106c513402781522262000c16502ce002406180dd01c2063c0bf819301060f14000802700a2273a038c49b19322fac2fa82830ca9014602881ef0ee90146426824f045209cc2e785cd17d22fb46c88c9900a2281c15681ef114d01460eb83f30212282414e8c1d0131009e49181ef10f50006061808302ce0374070818f02fe009c05980010a9e205412881b700a1000619081b7000201460f78884800300040f7877280030c8405d8229027e07ac13980510b9a173c2ce826100e203240008d65122903266b2880880430e8c28b80208167064c013817f1255009e0618083078a058c0b3800901ba03840ca818f02fe064c06480cf13d2119c013855f07aa18c405080b2819f35941ea40cb97d6023c4ec40c98192032c0f781eb1aca1fb2065c3f303de1de408188b6819307bc05940b98ef6040c45c40b3914a226c45a846707020c8c0ea408381060b6c0614083818600240418193032a063c1a78451019202cc05c40c9816607bc4e340a983de278a00bc017162a2da40958b64802f005c589812d1621005e09c813280230c6c5d48d85165500260618389032a063c0bf819317fe0e9c57f86530b1210b4073816702d211e40c280110c4e002400b82191b6602a46d5820e8187064c01840af80f2226a054c0f103b902961d18c00814307bc046c1e9133d020e1a78c1c80f307bc0f3889080e709443f54069891a13dc205832480cf0c9414f8c27059501961238477029901761c581b2809f00ac4f1855d147100fe06e803f04e200c2026c0db006100fe06d8072804302ec2338020807700bc02e401f830e065c13a827d0326026c027801f01be066c02f802f007a00ec02680f715f634c401f82f51a8a12cc2a4845906b60bba026c03b013600bc0488469009a01940928b8b0852024c08f4065805e01942658be280cb028c026404f809e066c01d8469005e0242027c04f033600ea027c0df032600bc06d803d0136024404a80af0466175c32181cd0c8a013c038800080a70b3c1d380e705f1011e1ec83de806302940cc802b00d207ac03280a5015200bc046806700a600c403c81431986011a033c02f011a0684328823f01fe33ec2738c7d0226011a018c02b03d60194061806f00ce060c0184067805e023412780a11b9e020c1c28067008d030e017808d0056063c0298469039a03640234067848233b2010c23705360734321864500422fb407580d100ce034a060c29f0899000e00189aa80bf000c02f402f800600ba05fc00301d902e600183ce815f000c3b440ab80061f2a054c00319e9029e0018d2c814b000c685409f80061b1a04dc0031181025600188108123000c4a3408d800628d2043c003141d021600187de8107000c5064081800623c203fc003144101ee001883680f3000c42e40778006272a039c003138901a600189de80cb000c4c4405d800623f202cc0030ffd015e00188e280a7000c47d404d800621fa025c0030f79012600187e0808f000c3ee4043800622ba01fc003126500f600187928077000c4a140358006249a018c003128900ae0018a30804b000c42f40238006278200fc0031291007600189f88037154c5be401381ea13440c2855e8023147428f801e801f02742e6400d817a04ea003c0f90236001c08582b51785001e1608bbc800b11a423388de8007000c00980db001a003c009801d000a001c69e849900220e340b8809b12c6)) (q (ReplayFast.packedGroup 6 0x340c1800b002a003c00281ef0041003e00681830002002c00a8493001e002400e803f07f62d1a00ac00300020e24167803305dd002e0178013001600ac00987c10026000c021854f005627ac00983090006006c1d2803d0056005460a859b15ba20ea00ac01300560004473400b8016003a009c1ef0011003e01580a90011002e00584b9001b00ac00981270011002e25c802b053a00a4001818308a2002401f801d14b2273c1c486530159002600f803d00560004004800b030601141ea87f310ea22ac13281a1092a17340ed88b70a16105c0ba8c22801700240f5800f003e00f4015800100060c8c00583731316083c46788251222051c05e8227092a17345f485c51932264c5be854f04d2142c20b899109321454086400b801e00240f3801f007a0004001800b127a215c51288f5135e089c0068da50b9a2fa464c8a2d0a9e28ac0a180e10fad003601e801f10ae000447a8a250056000c07087d700ce118c0a180c5140e0104515400b800600f4191802b00260004012800d01c2002c00183a700020e2c1218110801b00ac009802500060e9c01e8323000203841e28035053a09cc2e685d117d215dc00583f3002a008c0068065009e022419e802d15ba2052016c49b03b211244014023920a2ff43f34015909a24d45098c991431002e01a82730b9e2fbc005802317fa00545094023809623fa006c02311fd0026007802b0002000c44d89e311ce060c495800d001200960c18024801b00ac4f1802b125600b44b4803d10760004473801f13b2003401c89e8805b00ac001800111ce00264e78463001100960018001006200ec016401b8696000a007c01f007a00ac00080030332062c022800f112a1fbc436801b113a011c2ac89e9004a224c2ff809d0c89011e0cc802b003e2254021c41b0005003e0158199008a062c001801f007a00043f98875110622ac00d800f116d007e0008047005e007c0128199008636dc2d381ef00d216743bc8c1510e9010e01e801f0332010c023c01f008e023c01780490006062c0cc802b0002226c49589eb1b220ea42d3859d175a0f440508137026101266b385a70b3a00ac00080251759011e01e802b107500ce57f806f17fd00c60188002803f00ac01e801f1076000c01980011006218c0238183064620546a985cd17d20e7c435854f0a6a0f9a023c03d005620ec021c1ef0fe500ce01e801f10c621a401e8003006603843b64033805600f441d80011006050419181ef0115007e021802b006627a401787c1070a000c024801f0002239c234808f009a011c0c1892b00b600b44f5404d8002000c1a78060808f226c0368451007e00745a18b1d168e011c6e24049800200ac02188e7006627a400189cf01c20cfc3e040338086007c01580030012031c047802b0002000c01989eb0ae62fac2d384990b3a2ffc5d640338056000447380030716153c01983f300920d3c4e7806500a901262428152808736dc5f685cd0092010a025c8ef08a6240a021c0010006125402140499b6e2fb42e682291b49007e015800113c623fc6db822717da007a021c0e10f0900960128002802b23bc50b81410f9d0016015800113d200144728469002a284a01dc003006201745ff40358452089c3c24027804e2d1a016c38915fe194c016848e804b0e9c012403180a62bfa017c0e1000500ae0718002804f2cfc1708b0c804b326c2668afe80472ff43f1401f8b9a3692007c00f08c9000e013801f009a065c0c1805f005e0004661800313d20094083853f04e605c42e6860f00fd000e00f8183006a00040cb81990056009c02f8cc3006201340178003009601ec1c2805b02b2008a001c01f033200ac0268183000600040cb802700be330c01a8031046a0e3401782731b9e05042e6835317d22f2c2e38c1b009201bc5ca4031809a027c02b803b00b21e1404b83a102e20202013c01f033200ac02681970306017c01780010156330c01a802700ae00ec001814903a9009e017802713d202140318086804f013411a81490a4e192c2e18bdf004e000c6e7401f803e066c018401f8086007c018404382da01c4053804280e3017c0098239009a000412f807d00e201cc2c480cd1a4101ce009805f0126001c19a85890a4501c60d08afb18da31f2037c4cd18cd00ce2a780c50a9e00cc4cf81e50a6a25a200ec43d003901b61a3801c80d70af400e405d81fa0174017406983de2292033c857144a276447a8a2d04f61f5c47a8063140d013e02780b70a21001e00382cb0039019617e801c80a3109c225404f967a02c458d4045814202ba01fc045003900f606e804c803b007403289c7000223ac01f89ef009e27ec031803c809f007402789ff0ab2019402889c6809f0074027803c80cb038c00e405183d614d44b8404f800223ac01f833f13dd00fe00e803f01c6271a01fc01d037a013c3e3803f1402052c02787c7007e2804128801d13ea079c0f58a5d134a25c45f681ef04d2048445089ff00da0bcc475404f81c2007201fc03f108a094400e822900d61734139403d81c21f1a01ac02f0122017c00f80010332330c01a809b005600f40268143012900de2ac83f0804f02fc03b40218042009c43b88a6804f11a4233886e8043284c439846d1165004e000819c801702d43f2400981c21f02000c04f0326030c06e883b009e) (q (ReplayFast.packedGroup 2 0x2762000c0030036001401b8015053a010c00281990316006c26b85890002001c57d84d100161184004803f002e0044591806b165e009c5a4816f1269002e00d8003074a00140c581990002002c1e384d509ae001c57d858900320022005c3870005001600d8003000a0a74003805108060c7a002c29d0002) (ReplayFast.packedGroup 0 0x4c00f80010056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20434 : (runProg 6 (evenMask 217) (s20434,get4 s20434 0) p20434).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h60 h64 h72 h76 h80 h88 h99 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s20434 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z5218,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u29 Z1477 29),(R (R Z5787 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2549 113),Z3741⟩,⟨⟨(R u106 Z503 106),Z5336,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6244,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2775,Z4186⟩,⟨⟨Z922,Z5505,Z922,Z922⟩,⟨Z2047,(R Z6688 u64 64),Z2047,Z2047⟩,(R Z3023 u60 60),(R (R Z4502 u60 60) u124 124)⟩,⟨⟨(R u88 Z1232 88),Z5639,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u45 Z2337 45),(R Z7382 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3352,Z5093⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5241,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1498 93),Z5855,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2590 49),Z3800⟩,⟨⟨(R Z559 u76 76),(R (R Z5379 u60 60) u124 124),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6392,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,(R u103 Z2816 103),Z4251⟩,⟨⟨Z985,Z5532,Z985,Z985⟩,⟨(R u106 Z2184 106),(R (R Z6798 u68 68) u104 104),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3158,(R (R Z4543 u60 60) u124 124)⟩,⟨⟨(R u93 Z1281 93),Z5661,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2395 45),(R Z7556 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3456,Z5118⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z5271,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u93 Z1532 93),(R (R Z5960 u68 68) u71 71),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2650 u60 60),Z3866⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5426,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1837,Z6550,Z1837,Z1837⟩,Z2852,Z4330⟩,⟨⟨(R u88 Z1028 88),Z5576,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2238,(R (R (R Z6862 u64 64) u68 68) u104 104),Z2238,Z2238⟩,Z3246,Z4679⟩,⟨⟨(R Z1355 u92 92),Z5707,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7747 u64 64) u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3528,(R (R Z5145 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z5306,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1582 93),(R Z6016 u68 68),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2734,Z4130⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5458,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1940,Z6640,Z1940,Z1940⟩,(R u113 Z2927 113),Z4418⟩,⟨⟨(R Z1121 u24 24),Z5599,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z2316 109),(R Z7082 u71 71),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3313 u124 124),Z5060⟩,⟨⟨Z1412,Z5746,Z1412,Z1412⟩,⟨(R u113 Z2512 113),Z7844,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3641,Z5186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5222,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1486 93),Z5806,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2553 113),Z3760⟩,⟨⟨Z512,(R (R Z5349 u60 60) u124 124),Z512,Z512⟩,⟨Z1735,Z6274,Z1735,Z1735⟩,Z2779,Z4206⟩,⟨⟨Z933,Z5510,Z933,Z933⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z6708 u64 64),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3043,Z4511⟩,⟨⟨(R u88 Z1236 88),(R (R Z5644 u60 60) u124 124),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u109 Z2357 109),Z7495,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3372,Z5102⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5246,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1503 29),Z5859,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2605 113),Z3826⟩,⟨⟨(R Z563 u76 76),Z5403,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6424,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,Z2822,Z4266⟩,⟨⟨(R u28 Z991 28),Z5538,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u106 Z2188 106),(R (R Z6805 u64 64) u68 68),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3195,Z4551⟩,⟨⟨Z1307,(R (R Z5677 u60 60) u124 124),Z1307,Z1307⟩,⟨(R u109 Z2411 109),(R Z7606 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3463,Z5125⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5280,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1536 93),(R Z5974 u68 68),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R Z2654 u60 60),Z3875⟩,⟨⟨(R Z694 u16 16),Z5432,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u99 Z1852 99),(R Z6568 u64 64),(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R (R Z2866 u24 24) u64 64),Z4350⟩,⟨⟨(R u93 Z1070 93),Z5580,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u12 Z2260 12),(R Z6870 u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3261,Z4691⟩,⟨⟨(R Z1359 u92 92),Z5719,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u49 Z2490 49),Z7760,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3596,Z5159⟩⟩,⟨⟨⟨(R u1 Z421 1),(R (R Z5310 u60 60) u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1592 93),(R (R Z6028 u64 64) u68 68),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2749,Z4147⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5462,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1956,(R Z6652 u64 64),Z1956,Z1956⟩,(R (R Z2970 u42 42) u60 60),Z4434⟩,⟨⟨(R u88 Z1136 88),(R (R Z5605 u60 60) u124 124),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z2320 109),(R Z7101 u71 71),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3317,Z5068⟩,⟨⟨(R u28 (R u12 Z1421 12) 28),(R (R Z5750 u60 60) u124 124),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,(R u113 Z2519 113),Z3689,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5230,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1490 93),Z5810,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2557 113),Z3764⟩,⟨⟨(R u12 Z522 12),(R (R Z5360 u60 60) u124 124),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1751,Z6288,Z1751,Z1751⟩,Z2783,Z4219⟩,⟨⟨Z959,(R (R Z5518 u60 60) u124 124),Z959,Z959⟩,⟨(R u106 Z2164 106),(R (R Z6734 u68 68) u71 71),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z3049 u124 124),Z4519⟩,⟨⟨(R u88 Z1240 88),(R (R Z5650 u60 60) u124 124),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z7530 u64 64),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3384,Z5109⟩⟩,⟨⟨⟨Z88,Z5258,Z88,Z88⟩,⟨(R u29 Z1507 29),(R (R Z5863 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 (R u99 Z2615 99) 113),Z3842⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R (R Z5412 u60 60) u124 124),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1829,Z6432,Z1829,Z1829⟩,(R u103 Z2830 103),Z4290⟩,⟨⟨(R u28 Z998 28),(R (R Z5548 u60 60) u124 124),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z2212,(R Z6813 u68 68),Z2212,Z2212⟩,Z3206,Z4602⟩,⟨⟨(R u28 Z1321 28),Z5696,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7617 u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3491,Z5132⟩⟩,⟨⟨⟨Z265,Z5284,Z265,Z265⟩,⟨(R u29 Z1556 29),(R Z5992 u68 68),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R Z2679 u124 124),Z3880⟩,⟨⟨(R Z747 u16 16),Z5441,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u109 Z1905 109),(R Z6612 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u88 Z2875 88),Z4363⟩,⟨⟨(R u93 Z1083 93),Z5586,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z6880 u64 64) u68 68),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3294,Z4714⟩,⟨⟨(R u28 Z1370 28),Z5723,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u49 Z2497 49),(R (R Z7802 u64 64) u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3617,Z5163⟩⟩,⟨⟨⟨(R u12 Z460 12),Z5321,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1606,(R Z6084 u70 70),Z1606,Z1606⟩,Z2762,Z4167⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5494,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1974 u70 70) u104 104),Z6668,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,(R u106 Z2989 106),Z4463⟩,⟨⟨(R Z1170 u24 24),(R (R Z5614 u60 60) u124 124),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2324 109),(R Z7165 u71 71),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3321,Z5072⟩,⟨⟨(R u29 Z1468 29),Z5759,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2524 49),Z3716,Z5204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5234,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1494 93),(R (R Z5815 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2577 49),Z3793⟩,⟨⟨Z551,Z5369,Z551,Z551⟩,⟨(R u106 Z1756 106),Z6376,(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2787,Z4235⟩,⟨⟨Z971,Z5526,Z971,Z971⟩,⟨(R u106 Z2178 106),(R (R Z6763 u64 64) u68 68),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u109 (R u93 Z3141 93) 109),Z4534⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),Z5657,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨(R u45 Z2383 45),(R Z7544 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3434,Z5113⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5264,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1527 93),(R (R Z5869 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2640,Z3854⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5417,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1833,(R Z6540 u104 104),Z1833,Z1833⟩,Z2840,Z4306⟩,⟨⟨Z1005,Z5572,Z1005,Z1005⟩,⟨Z2225,(R Z6842 u68 68),Z2225,Z2225⟩,(R Z3234 u64 64),Z4614⟩,⟨⟨Z1350,Z5703,Z1350,Z1350⟩,⟨(R Z2456 u64 64),(R Z7626 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3501,Z5139⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5301,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1567 29),(R Z6006 u68 68),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2713 113),Z3885⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z5451 u60 60) u124 124),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1924,Z6630,Z1924,Z1924⟩,(R Z2887 u104 104),Z4382⟩,⟨⟨Z1114,(R (R Z5595 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u45 Z2312 45),(R (R (R Z7015 u64 64) u70 70) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3304,(R (R Z4727 u60 60) u124 124)⟩,⟨⟨(R Z1408 u92 92),(R (R Z5740 u60 60) u124 124),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2506 113),(R Z7822 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3632,Z5181⟩⟩,⟨⟨⟨Z491,Z5328,Z491,Z491⟩,⟨(R u88 (R u80 Z1646 80) 88),Z6216,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,Z2770,Z4175⟩,⟨⟨Z894,Z5499,Z894,Z894⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u104 104),Z6676,(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R u103 (R Z2027 u71 71) 103) u104 104)⟩,(R Z2994 u124 124),Z4470⟩,⟨⟨(R Z1200 u71 71),Z5621,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2329,(R Z7277 u64 64),Z2329,Z2329⟩,Z3337,(R (R Z5085 u60 60) u124 124)⟩,⟨⟨(R u29 Z1473 29),(R (R Z5780 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2529 49),Z3724,Z5211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5219 u60 60) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u29 Z1483 29),Z5788,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2550 113),Z3756⟩,⟨⟨(R u106 Z504 106),(R (R Z5337 u60 60) u124 124),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6264 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2776,Z4187⟩,⟨⟨Z926,(R (R Z5506 u60 60) u124 124),Z926,Z926⟩,⟨(R (R Z2052 u8 8) u39 39),Z6692,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,Z3037,(R (R Z4503 u60 60) u124 124)⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R (R Z5640 u60 60) u124 124),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u45 Z2338 45),Z7390,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3353,Z5096⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5243,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1499 93),Z5856,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2602 113),Z3811⟩,⟨⟨(R Z560 u76 76),Z5386,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u99 Z1799 99),(R Z6400 u64 64),(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2818,Z4254⟩,⟨⟨Z986,Z5533,Z986,Z986⟩,⟨(R u106 Z2185 106),(R Z6799 u68 68),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R Z3180 u64 64),Z4546⟩,⟨⟨(R u93 Z1286 93),Z5666,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2398 45),Z7559,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3458,Z5121⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z5273,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u93 Z1533 93),(R Z5962 u68 68),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2651,Z3868⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5428 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1838,Z6552,Z1838,Z1838⟩,(R (R Z2862 u24 24) u64 64),Z4334⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z5577,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z2242,(R Z6863 u68 68),Z2242,Z2242⟩,Z3258,(R (R Z4683 u60 60) u124 124)⟩,⟨⟨(R Z1356 u92 92),Z5711,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R Z2461 u16 16) u64 64),Z7748,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3531,Z5146⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u39 39),(R (R Z5307 u60 60) u124 124),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u93 Z1583 93),(R Z6020 u68 68),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2743,Z4134⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5459,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1943,Z6644,Z1943,Z1943⟩,(R u113 Z2933 113),Z4422⟩,⟨⟨(R u88 Z1122 88),Z5602,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z2317 109),(R (R Z7087 u71 71) u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3314,Z5062⟩,⟨⟨(R u28 Z1414 28),(R (R Z5747 u60 60) u124 124),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u113 Z2514 113),Z7846,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3672,(R (R Z5187 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5224,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1487 93),Z5807,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2554 113),Z3761⟩,⟨⟨(R u12 Z513 12),Z5350,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R Z1736 u42 42),Z6276,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2780,Z4210⟩,⟨⟨Z934,Z5512,Z934,Z934⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6712 u64 64),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3044,Z4514⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),(R (R Z5647 u60 60) u124 124),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u109 Z2358 109),Z7496,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3373,Z5103⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5247,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1504 29),(R (R Z5860 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2612 113),Z3827⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z5405 u60 60) u124 124),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u103 (R u99 Z1810 99) 103),Z6426,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,(R u103 Z2823 103),Z4270⟩,⟨⟨Z992,(R (R Z5539 u60 60) u124 124),Z992,Z992⟩,⟨Z2189,(R (R Z6810 u68 68) u104 104),Z2189,Z2189⟩,Z3197,Z4570⟩,⟨⟨(R u28 Z1309 28),Z5693,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7611 u64 64) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3465,Z5126⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z5281,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨Z1553,(R Z5976 u68 68),Z1553,Z1553⟩,(R Z2675 u124 124),Z3877⟩,⟨⟨(R Z695 u16 16),Z5434,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z6604 u104 104),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,Z2867,Z4354⟩,⟨⟨(R u93 Z1076 93),Z5583,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u106 Z2269 106),(R (R Z6873 u64 64) u68 68),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3263,(R (R Z4699 u60 60) u124 124)⟩,⟨⟨Z1360,Z5720,Z1360,Z1360⟩,⟨(R u49 Z2492 49),Z7761,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3613,Z5160⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z5311 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1593 93),(R Z6064 u70 70),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2750,Z4151⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5470 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1967,Z6654,Z1967,Z1967⟩,(R u106 Z2978 106),Z4435⟩,⟨⟨(R Z1146 u70 70),Z5606,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z2321 109),(R (R Z7136 u64 64) u71 71),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3318,Z5069⟩,⟨⟨(R u28 (R u12 Z1425 12) 28),(R (R Z5751 u60 60) u124 124),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,(R u113 (R Z2521 u97 97) 113),Z3691,Z5194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5231,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1491 93),(R (R Z5811 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2558 113),Z3765⟩,⟨⟨Z531,Z5364,Z531,Z531⟩,⟨(R u106 Z1752 106),(R Z6292 u64 64),(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2784,Z4230⟩,⟨⟨Z960,Z5519,Z960,Z960⟩,⟨(R u106 Z2171 106),(R (R Z6735 u68 68) u71 71),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3051,Z4529⟩,⟨⟨(R u88 (R u72 Z1241 72) 88),(R (R Z5651 u60 60) u124 124),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u109 Z2363 109),(R Z7539 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3385,Z5110⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5259,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1508 29),Z5864,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2616 113),Z3845⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5413,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1830,Z6436,Z1830,Z1830⟩,(R u103 Z2832 103),Z4294⟩,⟨⟨Z999,Z5554,Z999,Z999⟩,⟨(R Z2214 u35 35),(R (R Z6817 u64 64) u68 68),(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3207,Z4606⟩,⟨⟨(R u28 Z1322 28),Z5697,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7618,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3495,(R (R Z5135 u60 60) u124 124)⟩⟩,⟨⟨⟨Z266,Z5298,Z266,Z266⟩,⟨(R u29 Z1557 29),(R (R Z6000 u68 68) u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R Z2680 u124 124),Z3881⟩,⟨⟨(R Z748 u16 16),Z5442,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u109 Z1906 109),(R Z6616 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u88 Z2879 88),Z4366⟩,⟨⟨Z1091,Z5587,Z1091,Z1091⟩,⟨(R u45 Z2297 45),(R (R Z6958 u64 64) u70 70),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3298,Z4715⟩,⟨⟨Z1380,Z5724,Z1380,Z1380⟩,⟨(R u49 Z2500 49),(R (R Z7807 u64 64) u104 104),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3618,Z5164⟩⟩,⟨⟨⟨Z465,Z5323,Z465,Z465⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z6150 u71 71),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,Z2763,Z4170⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5495,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1975 u70 70),(R Z6670 u64 64),(R Z1975 u70 70),(R Z1975 u70 70)⟩,Z2990,Z4465⟩,⟨⟨(R Z1172 u24 24),Z5615,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2325 109),(R (R Z7166 u64 64) u71 71),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3331,Z5074⟩,⟨⟨(R u29 Z1470 29),Z5775,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2525 49),Z3718,(R (R Z5205 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5235,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1495 93),Z5816,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2579 49),Z3794⟩,⟨⟨Z555,(R (R Z5370 u60 60) u124 124),Z555,Z555⟩,⟨(R Z1761 u97 97),Z6378,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2796,Z4239⟩,⟨⟨Z979,Z5528,Z979,Z979⟩,⟨(R u106 Z2180 106),(R (R Z6771 u68 68) u104 104),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u109 (R u93 Z3147 93) 109),Z4535⟩,⟨⟨(R u88 (R u72 Z1247 72) 88),Z5658,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨(R u45 Z2385 45),Z7546,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3451,Z5114⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5265 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1528 93),(R (R Z5872 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,Z2644,Z3855⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5418,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1834,Z6541,Z1834,Z1834⟩,Z2841,Z4310⟩,⟨⟨(R u28 Z1009 28),Z5573,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u99 Z2229 99),(R (R Z6847 u64 64) u68 68),(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R Z3235 u64 64),Z4615⟩,⟨⟨Z1351,Z5704,Z1351,Z1351⟩,⟨(R Z2457 u16 16),(R Z7629 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3503,Z5142⟩⟩,⟨⟨⟨Z314,Z5302,Z314,Z314⟩,⟨(R u29 Z1568 29),(R Z6008 u68 68),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2719 113),Z3886⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5452,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1936,Z6632,Z1936,Z1936⟩,(R u49 Z2895 49),Z4386⟩,⟨⟨(R Z1117 u24 24),Z5596,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z2313 109),(R (R Z7021 u64 64) u70 70),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3305,Z4731⟩,⟨⟨(R Z1409 u92 92),Z5741,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2507 113),Z7825,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3633,Z5182⟩⟩,⟨⟨⟨(R u106 Z492 106),Z5331,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u88 Z1647 88),Z6220,(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z2771,(R (R Z4178 u60 60) u124 124)⟩,⟨⟨Z906,(R (R Z5500 u60 60) u124 124),Z906,Z906⟩,⟨Z2041,Z6678,Z2041,Z2041⟩,Z2999,Z4471⟩,⟨⟨(R u88 Z1228 88),(R (R Z5622 u60 60) u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u45 Z2331 45),Z7285,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3339,Z5086⟩,⟨⟨(R u29 Z1474 29),(R (R Z5783 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2530 49),Z3733,Z5213⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5220,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1484 93),Z5802,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2551 113),Z3758⟩,⟨⟨(R u106 Z505 106),Z5338,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1712,Z6268,Z1712,Z1712⟩,Z2777,Z4190⟩,⟨⟨Z927,(R (R Z5507 u60 60) u124 124),Z927,Z927⟩,⟨(R (R Z2053 u8 8) u39 39),Z6696,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z3038,Z4507⟩,⟨⟨(R u88 Z1234 88),Z5641,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u45 Z2339 45),(R Z7493 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3357,(R (R Z5099 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5244 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1501 29),(R (R Z5857 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2603 113),Z3813⟩,⟨⟨(R Z561 u76 76),(R (R Z5387 u60 60) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u99 Z1800 99),Z6412,(R u99 Z1800 99),(R u99 Z1800 99)⟩,(R u103 Z2819 103),Z4258⟩,⟨⟨Z988,Z5536,Z988,Z988⟩,⟨(R u106 Z2186 106),(R Z6800 u68 68),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R Z3181 u64 64),Z4547⟩,⟨⟨(R u93 Z1287 93),(R (R Z5669 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2409 109),(R Z7560 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3460,Z5123⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5274 u60 60) u124 124),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1534 93),(R Z5964 u68 68),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R Z2652 u60 60),Z3873⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5430,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u99 Z1846 99),Z6556,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R (R Z2864 u24 24) u64 64),Z4335⟩,⟨⟨Z1042,(R (R Z5578 u60 60) u124 124),Z1042,Z1042⟩,⟨(R u12 Z2249 12),(R (R Z6868 u64 64) u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3259,Z4687⟩,⟨⟨(R Z1357 u92 92),Z5712,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u80 Z2480 80),(R Z7753 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3536,Z5147⟩⟩,⟨⟨⟨(R (R Z325 u8 8) u39 39),Z5308,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1590 93),(R Z6024 u68 68),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2747,Z4143⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5460,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1945,Z6648,Z1945,Z1945⟩,Z2942,Z4426⟩,⟨⟨(R u88 Z1132 88),Z5603,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z2318 109),(R Z7089 u71 71),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3315 u124 124),Z5064⟩,⟨⟨(R u28 (R u12 Z1416 12) 28),Z5748,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u113 Z2515 113),(R Z7848 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3675,(R (R Z5190 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5226,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1488 93),(R (R Z5808 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2555 113),Z3762⟩,⟨⟨(R u12 Z518 12),Z5353,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z1737 u42 42),Z6280,(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2781,Z4211⟩,⟨⟨Z936,Z5515,Z936,Z936⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6725 u68 68) u70 70),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R Z3046 u124 124),Z4517⟩,⟨⟨(R u88 Z1238 88),Z5648,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z7500 u64 64),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3375,Z5104⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5253,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1505 29),(R (R Z5861 u60 60) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 (R u99 Z2613 99) 113),Z3829⟩,⟨⟨(R u12 Z569 12),Z5406,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6428,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R u103 Z2827 103),Z4274⟩,⟨⟨Z993,Z5540,Z993,Z993⟩,⟨Z2199,(R Z6811 u68 68),Z2199,Z2199⟩,Z3199,(R (R Z4579 u60 60) u124 124)⟩,⟨⟨(R u28 Z1311 28),Z5694,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u109 Z2420 109),Z7612,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3467,Z5127⟩⟩,⟨⟨⟨Z255,(R (R Z5282 u60 60) u124 124),Z255,Z255⟩,⟨(R u29 Z1554 29),(R Z5978 u68 68),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2676 u124 124),Z3878⟩,⟨⟨(R Z722 u70 70),Z5439,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1871,(R Z6608 u104 104),Z1871,Z1871⟩,(R u88 Z2870 88),(R (R Z4359 u60 60) u124 124)⟩,⟨⟨(R u93 Z1077 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u106 Z2270 106),(R Z6876 u68 68),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3292,Z4702⟩,⟨⟨(R u28 Z1368 28),Z5721,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u49 Z2493 49),(R Z7762 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3614,Z5161⟩⟩,⟨⟨⟨Z455,Z5316,Z455,Z455⟩,⟨(R u93 Z1594 93),(R (R Z6072 u70 70) u104 104),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2754,Z4154⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5476,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1971 u104 104),Z6656,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2979,Z4447⟩,⟨⟨Z1148,Z5607,Z1148,Z1148⟩,⟨(R u109 Z2322 109),(R (R (R Z7151 u64 64) u71 71) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3319,(R (R Z5070 u60 60) u124 124)⟩,⟨⟨(R u28 (R u12 Z1427 12) 28),Z5752,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,Z2522,Z3699,Z5195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5232 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1492 93),Z5812,(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2575,Z3767⟩,⟨⟨Z538,Z5367,Z538,Z538⟩,⟨(R u106 Z1753 106),Z6350,(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2785,Z4231⟩,⟨⟨Z962,Z5520,Z962,Z962⟩,⟨(R u106 Z2176 106),(R (R Z6742 u68 68) u71 71),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u45 (R u29 Z3115 29) 45),Z4530⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),Z5652,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u109 Z2364 109),(R Z7540 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3390,Z5111⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5262,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1509 29),(R (R Z5866 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 (R u99 Z2617 99) 113),Z3850⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R (R Z5415 u60 60) u124 124),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1831,(R Z6446 u64 64),Z1831,Z1831⟩,(R u103 Z2833 103),Z4298⟩,⟨⟨(R u28 Z1003 28),(R (R Z5556 u60 60) u124 124),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u99 Z2223 99),(R (R Z6840 u68 68) u104 104),(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3208,(R (R Z4609 u60 60) u124 124)⟩,⟨⟨(R u28 Z1323 28),(R (R Z5699 u60 60) u124 124),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2424 109),(R Z7622 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3498,Z5137⟩⟩,⟨⟨⟨Z267,Z5299,Z267,Z267⟩,⟨(R u29 Z1565 29),(R Z6002 u68 68),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2682 49),Z3882⟩,⟨⟨(R u80 Z757 80),Z5443,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6620 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u88 Z2881 88),Z4378⟩,⟨⟨Z1095,Z5589,Z1095,Z1095⟩,⟨(R u45 Z2298 45),(R (R Z6970 u64 64) u70 70),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3299,(R (R Z4722 u60 60) u124 124)⟩,⟨⟨Z1406,Z5738,Z1406,Z1406⟩,⟨(R u49 Z2502 49),(R Z7810 u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3619,Z5179⟩⟩,⟨⟨⟨(R u12 Z471 12),(R (R Z5324 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z6180,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,Z2768,Z4171⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5496 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z6672 u64 64),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,(R u106 Z2991 106),Z4467⟩,⟨⟨(R u88 Z1181 88),Z5616,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u109 Z2326 109),(R Z7207 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3333,Z5079⟩,⟨⟨(R u29 Z1471 29),(R (R Z5776 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u49 Z2526 49),Z3719,Z5206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5236,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1496 93),Z5853,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2586 49),Z3795⟩,⟨⟨Z556,Z5372,Z556,Z556⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6380,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,Z2802,(R (R Z4243 u60 60) u124 124)⟩,⟨⟨Z980,(R (R Z5529 u60 60) u124 124),Z980,Z980⟩,⟨(R u106 Z2182 106),(R Z6773 u68 68),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u109 (R u93 Z3150 93) 109),Z4538⟩,⟨⟨(R u88 Z1249 88),Z5659,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u45 Z2386 45),(R Z7551 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3452,Z5116⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5266,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1530 93),(R Z5951 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2647,Z3857⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5419,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1835,Z6544,Z1835,Z1835⟩,Z2843,Z4314⟩,⟨⟨(R u88 Z1016 88),(R (R Z5574 u60 60) u124 124),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u99 Z2230 99),(R (R Z6856 u68 68) u104 104),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3242,Z4618⟩,⟨⟨Z1353,(R (R Z5705 u60 60) u124 124),Z1353,Z1353⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7741 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3506,Z5143⟩⟩,⟨⟨⟨Z317,(R (R Z5304 u60 60) u124 124),Z317,Z317⟩,⟨(R u29 Z1569 29),(R Z6010 u68 68),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2720 113),Z4123⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5453,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1937,Z6634,Z1937,Z1937⟩,(R u49 Z2907 49),Z4387⟩,⟨⟨(R Z1118 u24 24),Z5597,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z2314 109),(R Z7029 u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3306,Z5058⟩,⟨⟨(R Z1410 u92 92),Z5742,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2510 113),(R Z7826 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3635,(R (R Z5184 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u106 Z495 106),Z5334,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u88 (R u80 Z1652 80) 88),Z6224,(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,Z2772,(R (R Z4179 u60 60) u124 124)⟩,⟨⟨Z907,Z5501,Z907,Z907⟩,⟨Z2042,Z6680,Z2042,Z2042⟩,Z3011,Z4479⟩,⟨⟨(R u88 Z1229 88),Z5623,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u45 Z2332 45),(R Z7312 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3341,Z5088⟩,⟨⟨(R u29 Z1475 29),Z5785,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2531 49),Z3735,Z5216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5221,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1485 93),(R (R Z5804 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2552 113),Z3759⟩,⟨⟨(R Z506 u76 76),Z5343,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1733 u42 42),Z6272,(R Z1733 u42 42),(R Z1733 u42 42)⟩,Z2778,Z4198⟩,⟨⟨Z932,Z5508,Z932,Z932⟩,⟨(R Z2107 u42 42),(R Z6700 u64 64),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3042,Z4510⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z5642,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z7494,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3359,Z5100⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5245,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1502 29),Z5858,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 (R u99 Z2604 99) 113),Z3823⟩,⟨⟨(R Z562 u76 76),Z5388,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z6420 u104 104),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,(R u103 Z2821 103),Z4262⟩,⟨⟨Z989,Z5537,Z989,Z989⟩,⟨(R u106 Z2187 106),(R Z6801 u68 68),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R Z3182 u64 64),Z4550⟩,⟨⟨(R u93 Z1293 93),Z5675,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7563 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3462,(R (R Z5124 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5279,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1535 93),(R Z5968 u68 68),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R Z2653 u60 60),Z3874⟩,⟨⟨Z671,Z5431,Z671,Z671⟩,⟨(R u99 Z1847 99),Z6564,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R (R Z2865 u24 24) u64 64),Z4349⟩,⟨⟨(R u29 Z1044 29),Z5579,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u12 Z2251 12),(R Z6869 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3260,Z4689⟩,⟨⟨Z1358,(R (R Z5714 u60 60) u124 124),Z1358,Z1358⟩,⟨(R Z2482 u104 104),(R Z7758 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3589,(R (R Z5154 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z408 1),Z5309,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1591 93),(R (R Z6026 u64 64) u68 68),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2748,Z4146⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5461 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1948,(R Z6651 u64 64),Z1948,Z1948⟩,Z2946,Z4430⟩,⟨⟨(R u88 Z1134 88),Z5604,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z2319 109),(R (R Z7094 u64 64) u71 71),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3316 u124 124),Z5067⟩,⟨⟨(R u28 (R u12 Z1419 12) 28),Z5749,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,(R u113 Z2517 113),Z3677,(R (R Z5191 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5229,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1489 93),Z5809,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2556 113),Z3763⟩,⟨⟨(R u12 Z519 12),Z5354,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u106 Z1749 106),Z6284,(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2782,Z4215⟩,⟨⟨Z957,Z5517,Z957,Z957⟩,⟨(R u109 Z2121 109),(R (R (R Z6730 u64 64) u68 68) u70 70),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3047 u124 124),Z4518⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),Z5649,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z7523 u104 104),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3382,Z5106⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5255 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1506 29),Z5862,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2614 113),Z3830⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z5409 u60 60) u124 124),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1818,Z6430,Z1818,Z1818⟩,(R u103 Z2829 103),Z4278⟩,⟨⟨(R u28 Z997 28),Z5541,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R Z2211 u35 35),(R Z6812 u68 68),(R Z2211 u35 35),(R Z2211 u35 35)⟩,Z3205,Z4599⟩,⟨⟨Z1315,(R (R Z5695 u60 60) u124 124),Z1315,Z1315⟩,⟨(R u109 Z2421 109),Z7615,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3489,Z5129⟩⟩,⟨⟨⟨Z264,Z5283,Z264,Z264⟩,⟨(R u29 Z1555 29),(R Z5980 u68 68),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2677,Z3879⟩,⟨⟨Z724,(R (R Z5440 u60 60) u124 124),Z724,Z724⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6610 u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u88 Z2873 88),Z4362⟩,⟨⟨(R u93 Z1082 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u106 Z2279 106),(R (R Z6877 u64 64) u68 68),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3293,(R (R Z4711 u60 60) u124 124)⟩,⟨⟨(R u28 Z1369 28),(R (R Z5722 u60 60) u124 124),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u49 Z2494 49),(R Z7797 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3615,(R (R Z5162 u60 60) u124 124)⟩⟩,⟨⟨⟨Z459,Z5318,Z459,Z459⟩,⟨(R u93 Z1595 93),(R Z6082 u70 70),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2757,Z4155⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5478 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1972 u70 70) u104 104),Z6664,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,(R u106 Z2982 106),(R (R Z4459 u60 60) u124 124)⟩,⟨⟨Z1167,Z5611,Z1167,Z1167⟩,⟨(R u109 Z2323 109),(R (R Z7157 u64 64) u71 71),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3320,Z5071⟩,⟨⟨(R u28 (R u12 Z1430 12) 28),(R (R Z5758 u60 60) u124 124),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,(R u49 Z2523 49),Z3706,Z5197⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z5233,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1493 93),(R (R Z5814 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2576 49),Z3774⟩,⟨⟨Z550,Z5368,Z550,Z550⟩,⟨(R u106 Z1755 106),Z6352,(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2786,Z4234⟩,⟨⟨Z967,Z5521,Z967,Z967⟩,⟨(R u106 Z2177 106),(R (R (R Z6747 u64 64) u68 68) u71 71),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u45 (R u29 Z3121 29) 45),Z4531⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z5654,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R u109 Z2365 109),(R Z7543 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3430,(R (R Z5112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5263,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1510 29),(R (R Z5867 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2628,Z3852⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R (R Z5416 u60 60) u124 124),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1832,(R Z6448 u64 64),Z1832,Z1832⟩,Z2835,(R (R Z4302 u60 60) u124 124)⟩,⟨⟨(R u28 Z1004 28),Z5557,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u99 Z2224 99),(R Z6841 u68 68),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3209,(R (R Z4611 u60 60) u124 124)⟩,⟨⟨Z1327,(R (R Z5702 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2435,Z7625,Z2435,Z2435⟩,Z3500,Z5138⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z5300 u60 60) u124 124),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1566 29),(R Z6004 u68 68),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2708 113),Z3884⟩,⟨⟨(R Z776 u71 71),Z5448,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6626 u64 64) u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u88 Z2884 88),Z4379⟩,⟨⟨Z1101,Z5594,Z1101,Z1101⟩,⟨(R u45 Z2303 45),(R (R Z7000 u64 64) u70 70),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3300,(R (R Z4723 u60 60) u124 124)⟩,⟨⟨(R Z1407 u92 92),Z5739,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2505 49),(R (R Z7811 u64 64) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3620,(R (R Z5180 u60 60) u124 124)⟩⟩,⟨⟨⟨Z476,Z5325,Z476,Z476⟩,⟨(R u88 Z1641 88),Z6214,(R u88 Z1641 88),(R u88 Z1641 88)⟩,Z2769,Z4174⟩,⟨⟨Z883,Z5498,Z883,Z883⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6674,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,(R u106 Z2992 106),Z4469⟩,⟨⟨(R u88 Z1183 88),Z5619,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u109 Z2328 109),(R (R Z7271 u64 64) u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3335,Z5084⟩,⟨⟨(R u29 Z1472 29),Z5778,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u49 Z2528 49),Z3722,Z5208⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5238,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1497 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2588 49),Z3799⟩,⟨⟨Z557,Z5373,Z557,Z557⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6382,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,Z2815,Z4250⟩,⟨⟨Z984,Z5530,Z984,Z984⟩,⟨(R u106 Z2183 106),(R Z6793 u68 68),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4542 u60 60) u124 124)⟩,⟨⟨Z1254,(R (R Z5660 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u45 Z2394 45),Z7552,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3455,Z5117⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5267,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1531 93),(R (R Z5956 u68 68) u70 70),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R Z2649 u60 60),Z3861⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5425,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1836,Z6548,Z1836,Z1836⟩,Z2846,Z4326⟩,⟨⟨(R u88 Z1022 88),Z5575,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u99 Z2235 99),(R (R Z6857 u68 68) u104 104),(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3244,Z4619⟩,⟨⟨(R Z1354 u92 92),(R (R Z5706 u60 60) u124 124),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7742 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3527,Z5144⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z5305,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1580 93),(R Z6012 u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2731,Z4126⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5455,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1939,Z6636,Z1939,Z1939⟩,(R u113 Z2921 113),Z4402⟩,⟨⟨(R Z1119 u24 24),Z5598,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2315 109),(R (R Z7030 u64 64) u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3312 u124 124),Z5059⟩,⟨⟨(R Z1411 u92 92),(R (R Z5744 u60 60) u124 124),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2511 113),Z7835,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3639,Z5185⟩⟩,⟨⟨⟨Z502,Z5335,Z502,Z502⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6240,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2774,Z4183⟩,⟨⟨Z920,(R (R Z5503 u60 60) u124 124),Z920,Z920⟩,⟨Z2044,Z6682,Z2044,Z2044⟩,Z3018,Z4499⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),Z5638,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u45 Z2333 45),(R Z7370 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3351,Z5091⟩,⟨⟨(R u29 Z1476 29),(R (R Z5786 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2532 49),Z3739,Z5217⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20434 ok20434)
