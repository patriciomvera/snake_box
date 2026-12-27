import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s28993 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424597) (lf 8707755023276515573828) (lf 90117)) (node (lf 15772016811) (lf 9371657637358869921808) (lf 15772016811) (lf 15772016811)) (node (lf 14027399365) (lf 9371846809433940754486) (lf 14027399365) (lf 14027399365)) (node (lf 16040943787) (lf 5534689829625983565832) (lf 16040943787) (lf 16040943787))) (node (node (lf 4899086345) (lf 3441023) (lf 4899086345) (lf 4899086345)) (node (lf 16308953267) (lf 7895981169550786134046) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556881) (lf 9298239987019668127816) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192107241) (lf 9076842994153359736840) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114908697059469) (lf 918841537910636588) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362543159) (lf 9372026940224896368670) (lf 4362543159) (lf 4362543159)) (node (lf 679963) (lf 1130517864806744072) (lf 679963) (lf 679963)) (node (lf 1908921) (lf 7305649324896429572116) (lf 1908921) (lf 1908921))) (node (node (lf 122606218043535) (lf 1135017070347386952) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819292319) (lf 8265042160611307880494) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 1130511269750145062) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 7305793448880598712356) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3408225) (lf 936857582734803014) (lf 1335435)) (node (lf 15906218149) (lf 95667175669776) (lf 15906218149) (lf 15906218149)) (node (lf 44535388872717) (lf 109964048269376) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873101) (lf 8781325793804024987656) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1155085) (lf 10939924496) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 7527082316872943042590) (lf 99517816152213) (lf 99517816152213)) (node (lf 8929188018558074372242) (lf 8855446073854818779212) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 7305649320498383061004) (lf 2007157) (lf 2007157))) (node (node (lf 945853788350218387) (lf 13087653934) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 516139) (lf 100067101294636) (lf 516139) (lf 516139)) (node (lf 8389402717) (lf 1130531059214909452) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054703836) (lf 6125057705276382412822) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 319523) (lf 14362001475) (lf 319523) (lf 319523)) (node (lf 614467) (lf 8855446057362144362542) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 1130538758749208632) (lf 15906709733) (lf 15906709733)) (node (lf 3375413) (lf 936838891037130788) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000375941) (lf 3260781) (lf 9076861061328427384936) (lf 10000375941)) (node (lf 12819226791) (lf 7527136352371890192400) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323589) (lf 131954281152576) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298226494919463764140) (lf 7674593206973476683784) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13758472325) (lf 783715955963707422) (lf 13758472325) (lf 13758472325)) (node (lf 65424767508519) (lf 105563719991326) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 139653010145376) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 6051198666989325418510) (lf 16980549845) (lf 16980549845))) (node (node (lf 84023517546408279781031942) (lf 963869287243235380) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575925) (lf 7822338316140471222316) (lf 4362575925) (lf 4362575925)) (node (lf 8523620447) (lf 1130517865612050452) (lf 8523620447) (lf 8523620447)) (node (lf 1148555359906676926) (lf 8781478923887937257494) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1368103) (lf 1135023662652096579) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 9371810779537410097204) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 1130537660177088582) (lf 7449927751) (lf 7449927751)) (node (lf 3506491) (lf 9076626837863919976486) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 16174817425) (lf 117657408552976) (lf 16174817425) (lf 16174817425)) (node (lf 53331750395921) (lf 9372081002112122585152) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144046262788374702) (lf 9076680864566774104072) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 711647915559436422) (lf 954870333990141982) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 135802102669479) (lf 117658348077086) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761493) (lf 9298240000213807661152) (lf 1761493) (lf 1761493)) (node (lf 17114783975) (lf 8560036925811680657422) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825393673) (lf 13087801408) (lf 3825393673) (lf 3825393673)) (node (lf 1564735) (lf 7527082325669036064814) (lf 1564735) (lf 1564735)) (node (lf 123709958095056) (lf 1130537656955863062) (lf 123709958095056) (lf 123709958095056)) (node (lf 3293443) (lf 6789149506826970382372) (lf 3293443) (lf 3293443))) (node (node (lf 7046750217) (lf 1144046255204073539) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874311) (lf 9371954894725486215220) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 1130538762238869612) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 8707746009480191049784) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548875) (lf 3359063) (lf 8707800059272789360708) (lf 548875)) (node (lf 59926403915789) (lf 7084324422609508073488) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 116560447045686) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478765) (lf 7674512142180183867400) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 900799099506311300) (lf 3309953) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325255864371) (lf 9371720695450234617886) (lf 64325255864371) (lf 64325255864371)) (node (lf 132506252353681) (lf 123158993305676) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194321) (lf 1062924287440945160) (lf 16175194321) (lf 16175194321))) (node (node (lf 9731940489) (lf 954857689941966892) (lf 9731940489) (lf 9731940489)) (node (lf 4362543157) (lf 95669054717996) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 1130537656016338952) (lf 1810635) (lf 1810635)) (node (lf 1040507) (lf 7305793440084505690132) (lf 1040507) (lf 1040507))) (node (node (lf 122058542669966) (lf 13691805772) (lf 122058542669966) (lf 122058542669966)) (node (lf 17114325151) (lf 9298077843139431333934) (lf 17114325151) (lf 17114325151)) (node (lf 1925283) (lf 1130533259983028262) (lf 1925283) (lf 1925283)) (node (lf 3408169) (lf 8781532974780047196196) (lf 3408169) (lf 3408169)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 9076861042636729712710) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 7084360451406527102992) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947140) (lf 9298059838636526469184) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091621) (lf 6789140484234552836104) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81000834017446539126980612) (lf 954842291477438480) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973625493) (lf 8855247890182446678046) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544200348022960848916) (lf 9372026965513663807564) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 68727329300533) (lf 9002749775282748817420) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5704687637) (lf 1144009971319988270) (lf 5704687637) (lf 5704687637)) (node (lf 1564861) (lf 7822284272944942678060) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 1130494775464869902) (lf 15101305045) (lf 15101305045)) (node (lf 9335178535360133824700) (lf 7674584207470803320854) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1368227) (lf 16107462768) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 9372026949020989390894) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 1130517868833275972) (lf 16443613413) (lf 16443613413)) (node (lf 3506485) (lf 9076843009546522525732) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221666949) (lf 3309935) (lf 1071986462277091436) (lf 13221666949)) (node (lf 131403384971407) (lf 9371810759746200797200) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886822541) (lf 8265096213702441074752) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856897071) (lf 747672313524437000) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 25840603766799) (lf 819741998096760862) (lf 25840603766799) (lf 25840603766799)) (node (lf 93694038668630720082395158) (lf 8855301933377975222302) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12618104422856248672278) (lf 8265105231896812109908) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443416757) (lf 6789140487533087719438) (lf 16443416757) (lf 16443416757))) (node (node (lf 118208171532423) (lf 918834384642531382) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107765) (lf 123156845821996) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 1130537656821645332) (lf 8523603999) (lf 8523603999)) (node (lf 70927023841345) (lf 8560172038198548529174) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 100617059360903) (lf 1135024762163740739) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736542807803314182) (lf 8265060178308352278580) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 1130533262801600592) (lf 6912794663) (lf 6912794663)) (node (lf 3473729) (lf 8707800042780114944038) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 1080969475363537040) (lf 139647641436176) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 62127843385361) (lf 9371864833728054919240) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946281) (lf 8707754990291166740488) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 783713206178758790) (lf 1134996726899245086) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015642742935) (lf 139648580960286) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843413) (lf 138002668584987) (lf 1843413) (lf 1843413)) (node (lf 16577781943) (lf 8781587005880947834894) (lf 16577781943) (lf 16577781943))) (node (node (lf 466953) (lf 1008911880586788928) (lf 466953) (lf 466953)) (node (lf 8523358271) (lf 9371756733043346669614) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 747687706351681572) (lf 942183) (lf 942183)) (node (lf 3482023) (lf 8560036937906308562980) (lf 3482023) (lf 3482023))) (node (node (lf 7046897673) (lf 1144052856904466556) (lf 7046897673) (lf 7046897673)) (node (lf 44535120437257) (lf 7379562420672666271798) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175145191) (lf 138004682244206) (lf 16175145191) (lf 16175145191)) (node (lf 3457353) (lf 8560226100085774745656) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 1044942874280263748) (lf 1204357)) (node (lf 11068532865973856059404) (lf 8855211853688846254096) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15638012041) (lf 139650191573046) (lf 15638012041) (lf 15638012041)) (node (lf 68726792429613) (lf 6051207670890045292552) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 109960827576452) (lf 878296495001272336) (lf 109960827576452) (lf 109960827576452)) (node (lf 64325255864341) (lf 95668115193886) (lf 64325255864341) (lf 64325255864341)) (node (lf 1080987069898621072) (lf 7896161338824648720460) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175145169) (lf 6051171644292049518604) (lf 16175145169) (lf 16175145169))) (node (node (lf 936828446616682632) (lf 1080958479508570156) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416639157) (lf 7084360466799689891884) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 1130484879725854732) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 8560181044298291658772) (lf 2056427) (lf 2056427))) (node (node (lf 794655) (lf 1008918477656555596) (lf 794655) (lf 794655)) (node (lf 8657575999) (lf 138550143057966) (lf 8657575999) (lf 8657575999)) (node (lf 1876069) (lf 137999850405926) (lf 1876069) (lf 1876069)) (node (lf 3391789) (lf 8707755005684329529380) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3309923) (lf 8781695128555888640080) (lf 1409392645)) (node (lf 61026049777679) (lf 9297969740255699828752) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939107644646129676) (lf 7896125303430559924288) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091565) (lf 8560027915313891016712) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11610988683) (lf 1134996725959720976) (lf 11610988683) (lf 11610988683)) (node (lf 134702322458773) (lf 7527091324072197799966) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916741) (lf 131955623329876) (lf 14295916741) (lf 14295916741)) (node (lf 13724936101522781667380) (lf 747674512547692556) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 14295408773) (lf 900818886352986164) (lf 14295408773) (lf 14295408773)) (node (lf 1564851) (lf 9371810775139363586092) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 1130517865209397262) (lf 14832804045) (lf 14832804045)) (node (lf 69826975227967) (lf 738672810851074070) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3557138469) (lf 16912449603) (lf 3557138469) (lf 3557138469)) (node (lf 97926681115943860034904130) (lf 100067638165556) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547813) (lf 1130537660042870852) (lf 16443547813) (lf 16443547813)) (node (lf 3424567) (lf 9076861023945032040484) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1543577607) (lf 1543577607)) (node (lf 11745468561) (lf 9298059812248247402512) (lf 11745468561) (lf 11745468561)) (node (lf 8707854109071898132620) (lf 8855401031261475225664) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735787) (lf 8560117987306438590472) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961448974183116652550) (lf 918823944785068062) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104730989123407757334) (lf 112160789856286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14967038151) (lf 9372026969911710318676) (lf 14967038151) (lf 14967038151)) (node (lf 69826975260759) (lf 8560027918612425900046) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 963870386419851410) (lf 1135007169977540662) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1581245) (lf 7896161321232462676012) (lf 1581245) (lf 1581245)) (node (lf 17114587351) (lf 747680004065943574) (lf 17114587351) (lf 17114587351)) (node (lf 70926889525345) (lf 8560226081394077073430) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1035923583015338118) (lf 1135030259721961539) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 963880284776317062) (lf 123157382692916) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257831) (lf 138002668978256) (lf 15638257831) (lf 15638257831)) (node (lf 3195205) (lf 9076843010646034153510) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (node (lf 3691421747) (lf 9298167898639304491024) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226405969936) (lf 138551887888456) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129856913489) (lf 8560226073697495678984) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361898509) (lf 1144001175226966046) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925142) (lf 8265105202209998159902) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778333) (lf 1130485978969063432) (lf 778333) (lf 778333)) (node (lf 2023669) (lf 1071934785230585870) (lf 2023669) (lf 2023669))) (node (node (lf 12684796045) (lf 1135014321366990912) (lf 12684796045) (lf 12684796045)) (node (lf 4228243487) (lf 8855256906177794457646) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 1130531060825522212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 7231952429390097743908) (lf 3244301) (lf 3244301))) (node (node (lf 1400875) (lf 6715326490739862650896) (lf 1400875) (lf 1400875)) (node (lf 12101532530700077006856) (lf 7896071254737473241142) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16175145161) (lf 6051162634893771505672) (lf 16175145161) (lf 16175145161)) (node (lf 3457357) (lf 8707908139066776682552) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 8560226107782356140102) (lf 1204359)) (node (lf 15906218155) (lf 6715398548333900709904) (lf 15906218155) (lf 15906218155)) (node (lf 1053954476615417994) (lf 8855446061760190873654) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110016382146554406048989228) (lf 7305586267904576503816) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624254603) (lf 900809545336029200) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 9297942726354516951070) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 8265105227498765598796) (lf 14295916691) (lf 14295916691)) (node (lf 16443662515) (lf 6789077436038792790028) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 1135014320024813612) (lf 12013707411) (lf 12013707411)) (node (lf 499763) (lf 9297969755648862617644) (lf 499763) (lf 499763)) (node (lf 1126021967398977738) (lf 1130504670935449612) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 114852675792889672658419772) (lf 8707908119275567382548) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 532497) (lf 1135019264605519939) (lf 532497) (lf 532497)) (node (lf 12953559225) (lf 9298113871936450363438) (lf 12953559225) (lf 12953559225)) (node (lf 7852630117) (lf 1130531062167699512) (lf 7852630117) (lf 7852630117)) (node (lf 3359023) (lf 8707800041680603316260) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9463472261) (lf 3228009) (lf 9076861048134287851600) (lf 9463472261)) (node (lf 11142328850567594852366) (lf 100065222246416) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724082829) (lf 9371864829330008408128) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298240007368016167116) (lf 738665114269679624) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112709673787525) (lf 1144021517400522768) (lf 112709673787525) (lf 112709673787525)) (node (lf 9002839869819446395028) (lf 9297978755151535980574) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295802005) (lf 138552827412566) (lf 14295802005) (lf 14295802005)) (node (lf 16443662549) (lf 8707908114877520871436) (lf 16443662549) (lf 16443662549))) (node (node (lf 3691241495) (lf 12080144436) (lf 3691241495) (lf 3691241495)) (node (lf 2056371) (lf 8265042159511796252716) (lf 2056371) (lf 2056371)) (node (lf 1810637) (lf 1130537656418992142) (lf 1810637) (lf 1810637)) (node (lf 115457101795695841518534718) (lf 8781397859094644441110) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1026919682631049378) (lf 17046683715) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111747322053) (lf 7896071253637961613364) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986815079) (lf 1130517868967493702) (lf 7986815079) (lf 7986815079)) (node (lf 3359035) (lf 1107975676877520932) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617368583) (lf 3277173) (lf 2617368583) (lf 2617368583)) (node (lf 16174669969) (lf 8855355968876922372112) (lf 16174669969) (lf 16174669969)) (node (lf 53331750395977) (lf 9298167925027583557696) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452463) (lf 7305793433487435923464) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96217938927759) (lf 10603749406) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802102669491) (lf 8855355976573503766558) (lf 135802102669491) (lf 135802102669491)) (node (lf 122609976533143) (lf 9371954913417183887446) (lf 122609976533143) (lf 122609976533143)) (node (lf 13798700558169410289718) (lf 9076536752677232869390) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1543675913) (lf 918839882200670272) (lf 1543675913) (lf 1543675913)) (node (lf 16980091061) (lf 9298167914032467279916) (lf 16980091061) (lf 16980091061)) (node (lf 8657838161) (lf 1130517865746268182) (lf 8657838161) (lf 8657838161)) (node (lf 14167680482238421401696) (lf 9076843001849941131286) (lf 14167680482238421401696) (lf 14167680482238421401696))) (node (node (lf 2617548809) (lf 1135039058432458864) (lf 2617548809) (lf 2617548809)) (node (lf 1646665) (lf 8265096207105371308084) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 1130538761970434152) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 1062940780115361830) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 6641602572536254922782) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556937) (lf 9298122893429356281928) (lf 123709085556937) (lf 123709085556937)) (node (lf 70926084186193) (lf 936823497874341896) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 44531361882121) (lf 864785690951942188) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515577) (lf 8855446048566051340318) (lf 1515577) (lf 1515577)) (node (lf 778323) (lf 882780298318929928) (lf 778323) (lf 778323)) (node (lf 2023609) (lf 8707538824106122330132) (lf 2023609) (lf 2023609))) (node (node (lf 14765490316) (lf 918844288233209928) (lf 14765490316) (lf 14765490316)) (node (lf 12953575599) (lf 7896071250339426730030) (lf 12953575599) (lf 12953575599)) (node (lf 1876163) (lf 1071946879522947108) (lf 1876163) (lf 1876163)) (node (lf 3375385) (lf 8707691955289546227748) (lf 3375385) (lf 3375385))) (node (node (lf 11745468587) (lf 86871082516496) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614601) (lf 7822320307239519846454) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960235) (lf 6124958618387998687240) (lf 16040960235) (lf 16040960235)) (node (lf 3244369) (lf 1062950675720011832) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 286725) (lf 3473749) (lf 9076689904751377694788) (lf 286725)) (node (lf 8633859947400709554314) (lf 6420241635954756255760) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455598217) (lf 7896125297933001785398) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224444023324234301610) (lf 6789068426640514777096) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 598025) (lf 3473791) (lf 598025) (lf 598025)) (node (lf 16308920467) (lf 8264916051025648255006) (lf 16308920467) (lf 16308920467)) (node (lf 132505178579089) (lf 9372026963314640552008) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194349) (lf 1044909888931430408) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956873) (lf 11544059948) (lf 9731956873) (lf 9731956873)) (node (lf 4362543159) (lf 9372080983420424912926) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608356753915930) (lf 1130531058946473992) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135256306679992) (lf 7674584206371291693076) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 104464276177038) (lf 1144024264971190339) (lf 104464276177038) (lf 104464276177038)) (node (lf 17114325175) (lf 112161863598126) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 1130512369261789222) (lf 1892515) (lf 1892515)) (node (lf 3211559) (lf 7674728330355460833316) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3440993) (lf 8707908146763358076998) (lf 1597579)) (node (lf 12684992653) (lf 8855220860888101011472) (lf 12684992653) (lf 12684992653)) (node (lf 59928820162573) (lf 7822320312737077985344) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873069) (lf 9076473698983914684424) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 42334217707533) (lf 9664225296) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573461) (lf 98966650126366) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 9298167931624653324364) (lf 1744981) (lf 1744981)) (node (lf 68727329415253) (lf 7674584201973245181964) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1220629) (lf 1080959579020197934) (lf 1220629) (lf 1220629)) (node (lf 417835) (lf 8264961094718503436332) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 1130533258238197772) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054703804) (lf 6789140491931134230550) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 352291) (lf 15033720928) (lf 352291) (lf 352291)) (node (lf 680003) (lf 9298167915131978907694) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 138001058365496) (lf 16443580645) (lf 16443580645)) (node (lf 3391797) (lf 8707908128071660404772) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 1062977063999078504) (lf 11074117765)) (node (lf 11745419407) (lf 105562780467216) (lf 11745419407) (lf 11745419407)) (node (lf 114912724033677) (lf 138551351017536) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007367613317292) (lf 8560036922513145774088) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13758734477) (lf 810737553727979550) (lf 13758734477) (lf 13758734477)) (node (lf 65424767508503) (lf 7822284265248361283614) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426780905495) (lf 138554572243056) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549813) (lf 6051207674188580175886) (lf 16980549813) (lf 16980549813))) (node (node (lf 100615985488019) (lf 1135006070465912884) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575917) (lf 8265060173910305767468) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 1130531059751780372) (lf 6510338079) (lf 6510338079)) (node (lf 9408965512754617893054) (lf 9076626829067826954262) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3691372583) (lf 1135023667417153620) (lf 3691372583) (lf 3691372583)) (node (lf 8412670170696942895236) (lf 109963242962996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 1130538759688732742) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 828753599491670054) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3277175) (lf 9597689991) (lf 9597689991)) (node (lf 105564794618000) (lf 123154966773776) (lf 105564794618000) (lf 105564794618000)) (node (lf 62127843418129) (lf 112163608428616) (lf 62127843418129) (lf 62127843418129)) (node (lf 1144046262788341934) (lf 882780302345797640) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 783705509597364358) (lf 963859941058854942) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135802102669463) (lf 123155906297886) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843415) (lf 9372026976508780085344) (lf 1843415) (lf 1843415)) (node (lf 17114783959) (lf 747675612059320334) (lf 17114783959) (lf 17114783959))) (node (node (lf 172041) (lf 954868679756505152) (lf 172041) (lf 172041)) (node (lf 4362592311) (lf 98967723868206) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 1130538756467507222) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 7231871364596804927524) (lf 3318163) (lf 3318163))) (node (node (lf 3825508361) (lf 1144046259834699888) (lf 3825508361) (lf 3825508361)) (node (lf 44535120453641) (lf 9298239976024551850036) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258185) (lf 138004548026476) (lf 7047258185) (lf 7047258185)) (node (lf 3342663) (lf 882806690624864312) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 936856483223175236) (lf 77978150488493595035746308)) (node (lf 11068316684945203691532) (lf 7527046280379342618640) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15638077641) (lf 123157516910646) (lf 15638077641) (lf 15638077641)) (node (lf 68727060930637) (lf 8559955857719852957704) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 900799099506311300) (lf 711647910458277904) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64324987412517) (lf 6715398556030482104350) (lf 64324987412517) (lf 64324987412517)) (node (lf 1080987069898653896) (lf 131955086458956) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057856721) (lf 1071931486695702536) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114908697043081) (lf 954857684640227372) (lf 114908697043081) (lf 114908697043081)) (node (lf 466997) (lf 8264925065921484406828) (lf 466997) (lf 466997)) (node (lf 2056413) (lf 1130538755527983112) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 7674728321559367811092) (lf 2072827) (lf 2072827))) (node (node (lf 999903581552427150) (lf 954875282128011340) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9371810785588483047582) (lf 116559910174766) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990851) (lf 1130534359494672422) (lf 1990851) (lf 1990851)) (node (lf 3424553) (lf 882795695508586532) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1089541) (lf 3195235) (lf 1071965571556163654) (lf 1089541)) (node (lf 130303739076749) (lf 7379508356586416799760) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 9371846814931498893376) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057823949) (lf 7231862342004387381256) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9731940491) (lf 963859940119330832) (lf 9731940491) (lf 9731940491)) (node (lf 134702591025317) (lf 9297969747952281223198) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879316) (lf 9372081008709192351820) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727329169461) (lf 9076536751577721241612) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12147925139) (lf 819754099167117364) (lf 12147925139) (lf 12147925139)) (node (lf 1548467) (lf 7896071249239915102252) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 1130504671069667342) (lf 15101305037) (lf 15101305037)) (node (lf 2089087) (lf 8560027923010472411158) (lf 2089087) (lf 2089087))) (node (node (lf 1400995) (lf 16107044931) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 9372080992216517935150) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 1130531062973005892) (lf 15906676933) (lf 15906676933)) (node (lf 3522869) (lf 1044925282094219300) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221798021) (lf 3375473) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 109960827043856) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 8855392024062220468288) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574767) (lf 7231952413996934955016) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 25840603750411) (lf 864777994370547742) (lf 25840603750411) (lf 25840603750411)) (node (lf 93696104730989123407855654) (lf 9298023791147809767454) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038389123694614) (lf 8855446078252865290324) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664461493) (lf 7231862345302922264590) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 118209782210711) (lf 12214362166) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107757) (lf 131952938975276) (lf 8389107757) (lf 8389107757)) (node (lf 15101321431) (lf 1130538756333289492) (lf 15101321431) (lf 15101321431)) (node (lf 70927023743073) (lf 8707745990788493377558) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 127005875364007) (lf 1080987066810892384) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 9371864822732938641460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 1130534362313244752) (lf 16040927463) (lf 16040927463)) (node (lf 3522881) (lf 936839990548758566) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (node (lf 131954281660560) (lf 8855391997673941401616) (lf 131954281660560) (lf 131954281660560)) (node (lf 62128917192721) (lf 117661166649416) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926084202605) (lf 9002902895471056437256) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1187857) (lf 1134993975838007326) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 7896161313535881281566) (lf 135801968320663) (lf 135801968320663)) (node (lf 1745097) (lf 1130480481410842632) (lf 1745097) (lf 1745097)) (node (lf 16577650871) (lf 8707908115977032499214) (lf 16577650871) (lf 16577650871))) (node (node (lf 1261038683465875464) (lf 1080969474624847936) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4228309039) (lf 7527091332868290822190) (lf 4228309039) (lf 4228309039)) (node (lf 942187) (lf 828752495148040219) (lf 942187) (lf 942187)) (node (lf 3547567) (lf 8707610890496253411364) (lf 3547567) (lf 3547567))) (node (node (lf 1333096278577676296) (lf 6346391609265000529936) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 57729259970569) (lf 7527136373262611120182) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 1130538762775740532) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375437) (lf 8707800052675719594040) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335429) (lf 3539287) (lf 9076861041537218084932) (lf 1335429)) (node (lf 11068532865973856010252) (lf 9297933711458680799248) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8560226109437932765320) (lf 8265096208204882935862) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792233005) (lf 6124994647185017716744) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1006739467) (lf 810737552788455440) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 7822203200455068467230) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 8265096220299510841420) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587536) (lf 639588121490604044) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1204243) (lf 1080958476085649452) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 7527082324569524437036) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 1130485979237498892) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 9076689878363098628116) (lf 2072701) (lf 2072701))) (node (node (lf 4362330129) (lf 1080976071694614604) (lf 4362330129) (lf 4362330129)) (node (lf 8657575993) (lf 139649654702126) (lf 8657575993) (lf 8657575993)) (node (lf 7315726437) (lf 1130511270958104632) (lf 7315726437) (lf 7315726437)) (node (lf 3440941) (lf 8781541981979301953572) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483134469) (lf 3342691) (lf 9076843033735778336848) (lf 2483134469)) (node (lf 11142112669538808283150) (lf 9371756716550672252944) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114897932) (lf 8265060184905422045248) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590605) (lf 8707601867903835865096) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758472331) (lf 1134986279256612880) (lf 13758472331) (lf 13758472331)) (node (lf 6936804533563976614036) (lf 100066161770526) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916693) (lf 139652204838996) (lf 14295916693) (lf 14295916693)) (node (lf 13724904574675183108148) (lf 8707691942095406694412) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14295670933) (lf 900827139937992756) (lf 14295670933) (lf 14295670933)) (node (lf 1564843) (lf 7527172396562072010796) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 1130531059349127182) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186634747966) (lf 6789149499130388987926) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6778363941) (lf 16913031292) (lf 6778363941) (lf 6778363941)) (node (lf 97926090784102505085681668) (lf 8264961099116549947444) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369543845) (lf 1130538759554515012) (lf 15369543845) (lf 15369543845)) (node (lf 3473719) (lf 1062939680603734052) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2617319431) (lf 3178869) (lf 2617319431) (lf 2617319431)) (node (lf 16174669997) (lf 9371846788543219826704) (lf 16174669997) (lf 16174669997)) (node (lf 8707854107422429315212) (lf 9298122889031309770816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735783) (lf 8707691939896383438856) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9961448981879765196806) (lf 918821190502998046) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 93696104730988573316399126) (lf 7822338308443889827870) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16577650887) (lf 9372081013107238862932) (lf 16577650887) (lf 16577650887)) (node (lf 69826975031351) (lf 8707601871202370748430) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963870385950048390) (lf 1144014371850010678) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980123837) (lf 8265096202707324796972) (lf 16980123837) (lf 16980123837)) (node (lf 14967038111) (lf 1130494776001740822) (lf 14967038111) (lf 14967038111)) (node (lf 70926889525313) (lf 8707800033984021921814) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1035927981061849222) (lf 1135030264486920288) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035937878814244998) (lf 131953475846196) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577847527) (lf 1130533264412213352) (lf 16577847527) (lf 16577847527)) (node (lf 3227973) (lf 1044926381605847078) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355901063) (lf 3441021) (lf 13355901063) (lf 13355901063)) (node (lf 7717953587) (lf 9298239956233342550032) (lf 7717953587) (lf 7717953587)) (node (lf 12396716473473078755344) (lf 139651399532616) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 70926084202577) (lf 8707800026287440527368) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1140973577) (lf 1144021518340046878) (lf 1140973577) (lf 1140973577)) (node (lf 9076626847213796245654) (lf 8855401012569777553438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761939) (lf 747672307484549128) (lf 761939) (lf 761939)) (node (lf 16577896633) (lf 6051207677487115059220) (lf 16577896633) (lf 16577896633))) (node (node (lf 12617678988) (lf 1144019869408149568) (lf 12617678988) (lf 12617678988)) (node (lf 8523341871) (lf 9371765740242601426990) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 1062939679260966939) (lf 1892581) (lf 1892581)) (node (lf 3162383) (lf 7305739405685070168100) (lf 3162383) (lf 3162383))) (node (node (lf 3154485291) (lf 7084261372214724771856) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614661) (lf 8265006136212335362102) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461640) (lf 6789032397843495747592) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490125) (lf 1044936277210497080) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 8707800060372300988486) (lf 1335431)) (node (lf 130303739125901) (lf 7084333429808762830864) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 9298167919530025418806) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623630434348) (lf 7674521149379438624776) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 11476787339) (lf 900827137522073616) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593222676) (lf 9371729702649489375262) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309215443) (lf 8855401037858544992332) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 6125057699778824273932) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 1144008871808360492) (lf 14161191059) (lf 14161191059)) (node (lf 499755) (lf 7084369473998944649260) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 1130511268005314572) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 9076843000750429503508) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 794641) (lf 1135019269370642508) (lf 794641) (lf 794641)) (node (lf 106115624304824) (lf 9371900848231422787630) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 1130533261190987832) (lf 7315693637) (lf 7315693637)) (node (lf 3408175) (lf 8781587017975575740452) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 1062963869859545168) (lf 10000343173)) (node (lf 11142328850567594819598) (lf 9297978747454954586128) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 112713566560397) (lf 116561118134336) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368016167084) (lf 6789149491433807593480) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11611021453) (lf 774708756708950046) (lf 11611021453) (lf 11611021453)) (node (lf 9002857885867424645268) (lf 9371765731446508404766) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443416725) (lf 139652339056726) (lf 16443416725) (lf 16443416725)) (node (lf 16443662517) (lf 1044912087954685964) (lf 16443662517) (lf 16443662517))) (node (node (lf 5838725143) (lf 954862087988478004) (lf 5838725143) (lf 5838725143)) (node (lf 2056363) (lf 9298059827641410191404) (lf 2056363) (lf 2056363)) (node (lf 2072797) (lf 1130494775867523092) (lf 2072797) (lf 2072797)) (node (lf 1148555360443678942) (lf 7305739397988488773654) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1026915284114751620) (lf 17047249022) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 8265006135112823734324) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 1130531063107223622) (lf 7047274567) (lf 7047274567)) (node (lf 3391803) (lf 7674674288259443916838) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764852231) (lf 3309941) (lf 4764852231) (lf 4764852231)) (node (lf 12953428113) (lf 9298077826646756917264) (lf 12953428113) (lf 12953428113)) (node (lf 62127843418185) (lf 9371954901322555981888) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788374758) (lf 7674728314962298044424) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 96217938911371) (lf 13087522846) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015777091751) (lf 9298077834343338311710) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 9298239994716249522262) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783987) (lf 738668412804562958) (lf 17114783987) (lf 17114783987))) (node (node (lf 3825393685) (lf 918841539252813888) (lf 3825393685) (lf 3825393685)) (node (lf 1548461) (lf 9371954890327439704108) (lf 1548461) (lf 1548461)) (node (lf 12987084341976450695248) (lf 1130531059885998102) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3187075) (lf 1044917585512824854) (lf 3187075) (lf 3187075))) (node (node (lf 7046750245) (lf 1135039055815114819) (lf 7046750245) (lf 7046750245)) (node (lf 44535120453701) (lf 8265105214304626065460) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 138004279591016) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 1071947979370119206) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4899020805) (lf 3359103) (lf 4899020805) (lf 4899020805)) (node (lf 12148170899) (lf 7084324430306089467934) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579145) (lf 8855446071655795523656) (lf 132505178579145) (lf 132505178579145)) (node (lf 70926084153425) (lf 8707908112678497615880) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 5435957261) (lf 878307491996762156) (lf 5435957261) (lf 5435957261)) (node (lf 35737953558581) (lf 9298167906335885885470) (lf 35737953558581) (lf 35737953558581)) (node (lf 778315) (lf 1130511267736879112) (lf 778315) (lf 778315)) (node (lf 2007273) (lf 675621316556144660) (lf 2007273) (lf 2007273))) (node (node (lf 120958896734348) (lf 13422362691) (lf 120958896734348) (lf 120958896734348)) (node (lf 12953575583) (lf 8265006131814288850990) (lf 12953575583) (lf 12953575583)) (node (lf 1876131) (lf 137999716188196) (lf 1876131) (lf 1876131)) (node (lf 3408153) (lf 8781478931584518651940) (lf 3408153) (lf 3408153))) (node (node (lf 11611234443) (lf 7822131135164449013776) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 7896107283534492270646) (lf 15638012103) (lf 15638012103)) (node (lf 15906726091) (lf 6789041405042750504968) (lf 15906726091) (lf 15906726091)) (node (lf 3293521) (lf 1071957874974769208) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 286727) (lf 3490133) (lf 891820486949388356) (lf 286727)) (node (lf 1417261) (lf 6641602564839673528336) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 8265060179407863906358) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 7231790284410349322248) (lf 1941613) (lf 1941613))) (node (node (lf 110510650499205) (lf 3506559) (lf 110510650499205) (lf 110510650499205)) (node (lf 8929043885775664726162) (lf 8855211861385427648542) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132506252353737) (lf 9372081006510169096264) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 8781713103371979554824) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114908697059465) (lf 11543273516) (lf 114908697059465) (lf 114908697059465)) (node (lf 466999) (lf 6715398563727063498796) (lf 466999) (lf 466999)) (node (lf 1827037) (lf 1130533257969762312) (lf 1827037) (lf 1827037)) (node (lf 2056315) (lf 8560027921910960783380) (lf 2056315) (lf 2056315))) (node (node (lf 122056462221454) (lf 1144024269602144328) (lf 122056462221454) (lf 122056462221454)) (node (lf 12819226783) (lf 7822338317239982850094) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 1130517866820010022) (lf 1990891) (lf 1990891)) (node (lf 3260711) (lf 8560172045895129923620) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335443) (lf 3490145) (lf 9076843028238220197958) (lf 1335443)) (node (lf 15906349229) (lf 9297942718657935556624) (lf 15906349229) (lf 15906349229)) (node (lf 59929625468997) (lf 8265042170506912530496) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127639757) (lf 675614719486377992) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9887652990688889487364) (lf 13087408144) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103916265447589) (lf 7896017198347805163550) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 9371954907919625748556) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415221) (lf 8560027917512914272268) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3556941843) (lf 1135002774548742190) (lf 3556941843) (lf 3556941843)) (node (lf 417819) (lf 7527136367765052981292) (lf 417819) (lf 417819)) (node (lf 8389369941) (lf 1130534357749841932) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054572732) (lf 7231862349700968775702) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 417827) (lf 15033172035) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 9371954891426951331886) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 891820483057057819) (lf 15638241477) (lf 15638241477)) (node (lf 3424565) (lf 8781695104366632828964) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3244399) (lf 1071984263253835880) (lf 13221601413)) (node (lf 16040452263) (lf 7822284257551779889168) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323533) (lf 139650862661696) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 8707610875103090622472) (lf 1957999) (lf 1957999))) (node (node (lf 7527046280383705464964) (lf 810734798842003486) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65424633258023) (lf 7896071241543333707806) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856248672326) (lf 139654083887216) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443547861) (lf 6789077437138304417806) (lf 16443547861) (lf 16443547861))) (node (node (lf 118208171532435) (lf 1144013272338382900) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389140541) (lf 9371864818334892130348) (lf 8389140541) (lf 8389140541)) (node (lf 8523604055) (lf 1130533258775068692) (lf 8523604055) (lf 8523604055)) (node (lf 70927023841393) (lf 7305793441184017317910) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 6912598055) (lf 1144030864524427348) (lf 6912598055) (lf 6912598055)) (node (lf 8412670172895966150788) (lf 8265042163909842763828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986798663) (lf 138001997889606) (lf 7986798663) (lf 7986798663)) (node (lf 3375425) (lf 8560181054193896308774) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10134560903) (lf 3309943) (lf 10134560903) (lf 10134560903)) (node (lf 131954281660588) (lf 131951059927056) (lf 131954281660588) (lf 131954281660588)) (node (lf 62128917192777) (lf 8265060189303468556360) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144045712696983726) (lf 7674737322161552801800) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 783713206245908618) (lf 1080953531370700830) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 100617327796375) (lf 131951999451166) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761481) (lf 9372081019704308629600) (lf 1761481) (lf 1761481)) (node (lf 17114783927) (lf 8560117990604973473806) (lf 17114783927) (lf 17114783927))) (node (node (lf 466965) (lf 954870336271843392) (lf 466965) (lf 466965)) (node (lf 4362592303) (lf 8264952088618760306734) (lf 4362592303) (lf 4362592303)) (node (lf 876645) (lf 137998776664086) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 7305658340891777351716) (lf 3326211) (lf 3326211))) (node (node (lf 7046897701) (lf 1144052854756982908) (lf 7046897701) (lf 7046897701)) (node (lf 57729259986953) (lf 9372026952319524274228) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161865) (lf 1130537662861443182) (lf 7584161865) (lf 7584161865)) (node (lf 3408201) (lf 8560181064089500958776) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 8707908145663846449220) (lf 1106053)) (node (lf 11068532865973856059428) (lf 94567664025616) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14027399305) (lf 131953610063926) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930605) (lf 8707529810309797806088) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 109960357789828) (lf 878288798419763216) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339638464533) (lf 7084333437505344225310) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080978823225868432) (lf 138552156323916) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16175177961) (lf 9076897037348888281096) (lf 16175177961) (lf 16175177961))) (node (node (lf 14026940557) (lf 963864889196724268) (lf 14026940557) (lf 14026940557)) (node (lf 532537) (lf 8855220876281263800364) (lf 532537) (lf 532537)) (node (lf 1827027) (lf 137997837139976) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 8560172037099036901396) (lf 2089211) (lf 2089211))) (node (node (lf 253969) (lf 954875276826345539) (lf 253969) (lf 253969)) (node (lf 1581121) (lf 117659421818926) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 1130537658029604902) (lf 1990819) (lf 1990819)) (node (lf 3457321) (lf 7674737337554715590692) (lf 3457321) (lf 3457321)))) (node (node (node (lf 872488965) (lf 3228003) (lf 1107994368575193158) (lf 872488965)) (node (lf 8707709974640019669132) (lf 7527082309176361648144) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827885064449117683724) (lf 112163071557696) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057823917) (lf 7305649318299359805448) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95117487743115) (lf 1008895936393117712) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025301) (lf 9371756724247253647390) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308434414017740820) (lf 117661971955796) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 13724936101522781798484) (lf 738667313292935180) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14295408787) (lf 864790088998453300) (lf 14295408787) (lf 14295408787)) (node (lf 1548459) (lf 8265006130714777223212) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 1130511268139532302) (lf 16980386013) (lf 16980386013)) (node (lf 70927023792239) (lf 8707601875600417259542) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1466531) (lf 16107724912) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 7084369478396991160372) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 1130533261996294212) (lf 15906676901) (lf 15906676901)) (node (lf 3359031) (lf 8781713118765142343716) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3408241) (lf 1105927) (lf 1105927)) (node (lf 8781505959233624260750) (lf 7822320286348798918672) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117504253868195217548) (lf 9371900858127027437632) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110621361578709332567834670) (lf 7305739390291907379208) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 25840603750407) (lf 878307491057238046) (lf 25840603750407) (lf 25840603750407)) (node (lf 93696104730989123407855638) (lf 9371810767442782191646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134471) (lf 9298167936022699835476) (lf 14430134471) (lf 14430134471)) (node (lf 9298262528114529304756) (lf 7305649321597894688782) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 819742003734659206) (lf 954863187500105782) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559221) (lf 138550008840236) (lf 12953559221) (lf 12953559221)) (node (lf 17114603743) (lf 137998642446356) (lf 17114603743) (lf 17114603743)) (node (lf 70927023743041) (lf 7674737329858134196246) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 819750800901554310) (lf 1080987068958376032) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736550504384708614) (lf 116560312827956) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577798375) (lf 1130537660848177232) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 8707908129171172032550) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 11208351879) (lf 11208351879)) (node (lf 131954281644176) (lf 9298113855443775946768) (lf 131954281644176) (lf 131954281644176)) (node (lf 12396716473473078755400) (lf 123158724870216) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946257) (lf 9076689871766028861448) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9346855575561) (lf 1135014319085289502) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 8265096195010743402526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843401) (lf 1130481580922486792) (lf 1843401) (lf 1843401)) (node (lf 140204310192311) (lf 9076861011850404134926) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 253979) (lf 1135012670153392192) (lf 253979) (lf 253979)) (node (lf 4228309023) (lf 100067235512366) (lf 4228309023) (lf 4228309023)) (node (lf 876611) (lf 891802890870751259) (lf 876611) (lf 876611)) (node (lf 3178765) (lf 9002758795676143108132) (lf 3178765) (lf 3178765))) (node (node (lf 1333122668064718884) (lf 6420178585559972954128) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 57729796874249) (lf 105565330604086) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 138005084897396) (lf 15638257865) (lf 15638257865)) (node (lf 3391821) (lf 8781587028970692018232) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1062957272789778500) (lf 1597573)) (node (lf 11611234469) (lf 9371720687753653223440) (lf 11611234469) (lf 11611234469)) (node (lf 1663051) (lf 8265105215404137693238) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630988) (lf 6789077433839769534472) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9597722763) (lf 864770297789153296) (lf 9597722763) (lf 9597722763)) (node (lf 93089501971846011145191444) (lf 8264925058224903012382) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 9298113888429124780108) (lf 14430150867) (lf 14430150867)) (node (lf 7986913395) (lf 6051198665889813790732) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675923) (lf 1080971124496269356) (lf 1543675923) (lf 1543675923)) (node (lf 12953526453) (lf 98967589650476) (lf 12953526453) (lf 12953526453)) (node (lf 2056403) (lf 747674506507804684) (lf 2056403) (lf 2056403)) (node (lf 70926889558125) (lf 8560226080294565445652) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6509813777) (lf 1080976073842098252) (lf 6509813777) (lf 6509813777)) (node (lf 11806492703664705601592) (lf 8265096203806836424750) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852597349) (lf 1130512370469748792) (lf 7852597349) (lf 7852597349)) (node (lf 3457325) (lf 891802894763343908) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630618117) (lf 3178857) (lf 1044949471350030416) (lf 4630618117)) (node (lf 11142328850567594852390) (lf 7084369458605781860368) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 114912724082885) (lf 8855355995265201438784) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590573) (lf 9002749773083725561864) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731940485) (lf 1135014318145765392) (lf 9731940485) (lf 9731940485)) (node (lf 9002857885867424759972) (lf 8264961087021922041886) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 123159664394326) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936101521842143284) (lf 828739305840508940) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 954862087049461892) (lf 918833290969448500) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056383) (lf 109962706092076) (lf 2056383) (lf 2056383)) (node (lf 1810645) (lf 1130533258372415502) (lf 1810645) (lf 1810645)) (node (lf 115457138711704186634616894) (lf 7674593214670058078230) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125905692565637) (lf 17046683683) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 7527136372163099492404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 107760730013723) (lf 1892455) (lf 1892455)) (node (lf 3506487) (lf 1071946879858491428) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764803079) (lf 3195253) (lf 4764803079) (lf 4764803079)) (node (lf 12953444497) (lf 112159850332176) (lf 12953444497) (lf 12953444497)) (node (lf 8707854109071898083468) (lf 9371909865326282195008) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735727) (lf 8781478916191355863048) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 87420906365067) (lf 918841536971112478) (lf 87420906365067) (lf 87420906365067)) (node (lf 101717107957927) (lf 7896125284738862252062) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430036119) (lf 8855446079352376918102) (lf 14430036119) (lf 14430036119)) (node (lf 13798732086116386390102) (lf 8781388847497343172622) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 963870386419851398) (lf 900827140743299136) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12685058221) (lf 8265105209906579554348) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 1130504671606538262) (lf 17114587295) (lf 17114587295)) (node (lf 70926889394241) (lf 8781587010278994346006) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8486322024707295297670) (lf 1144037461594194016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 138550545711156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 1130534363923857512) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 8781713119864653971494) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13356032135) (lf 3473789) (lf 13356032135) (lf 13356032135)) (node (lf 3691405331) (lf 9372026932528314974224) (lf 3691405331) (lf 3691405331)) (node (lf 12396716473473078722576) (lf 8855392028460266979400) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 70926084186217) (lf 8781587002582412951560) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 44531361898505) (lf 810742501865848876) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651826838) (lf 9298122870339612098590) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 1130494775062216712) (lf 761931) (lf 761931)) (node (lf 2023657) (lf 6789077440436839301140) (lf 2023657) (lf 2023657))) (node (node (lf 14765162636) (lf 1144019866924638272) (lf 14765162636) (lf 14765162636)) (node (lf 8523341855) (lf 7527136368864564609070) (lf 8523341855) (lf 8523341855)) (node (lf 1925349) (lf 1062939680268189732) (lf 1925349) (lf 1925349)) (node (lf 3244303) (lf 7674674287159932289060) (lf 3244303) (lf 3244303))) (node (node (lf 3020251147) (lf 7379409277394614468624) (lf 3020251147) (lf 3020251147)) (node (lf 13490512069) (lf 8855301946572114755638) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 8559919828922833928200) (lf 1925227) (lf 1925227)) (node (lf 3178833) (lf 8781713129760258621496) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 8781587036667273412678) (lf 1597575)) (node (lf 12684992677) (lf 7379481334988652527632) (lf 12684992677) (lf 12684992677)) (node (lf 59928551710789) (lf 9371954895824997842998) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016824881924623227781164) (lf 8559964864919107715080) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 13624270987) (lf 918813493921603600) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740197) (lf 6715425577628246376478) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 9298122895628379537484) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 6789140486433576091660) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 11678277678) (lf 12013723795) (lf 12013723795)) (node (lf 499739) (lf 7379517379178834346028) (lf 499739) (lf 499739)) (node (lf 6510321749) (lf 1130512367516958732) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672121417788) (lf 9076861015148939018260) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 794689) (lf 1144026463994478659) (lf 794689) (lf 794689)) (node (lf 565315) (lf 8265105211006091182126) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 1130534360702631992) (lf 7852564549) (lf 7852564549)) (node (lf 3440943) (lf 9002947946860493013028) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11074084997) (lf 3195245) (lf 1071971069114302544) (lf 11074084997)) (node (lf 11745452199) (lf 9371765723749927010320) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871693) (lf 117660629778496) (lf 130305886871693) (lf 130305886871693)) (node (lf 8855504637150434525356) (lf 7231871349203642138632) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13758505101) (lf 774706001822973982) (lf 13758505101) (lf 13758505101)) (node (lf 1499191) (lf 7379562407478526738462) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 131956428636256) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576181) (lf 9076861010750892507148) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5838921751) (lf 954862082686738484) (lf 5838921751) (lf 5838921751)) (node (lf 1126004373065187498) (lf 9371846803936382615596) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1826911) (lf 1130511268542185492) (lf 1826911) (lf 1826911)) (node (lf 1148555360443678910) (lf 8560117995003019984918) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1026919682161262724) (lf 963886879429279828) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172896167502018) (lf 8855301945472603127860) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274535) (lf 1130533262130511942) (lf 7047274535) (lf 7047274535)) (node (lf 3440955) (lf 8560118003799113007142) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617434119) (lf 3162487) (lf 2617434119) (lf 2617434119)) (node (lf 16174817453) (lf 9371864802941729341456) (lf 16174817453) (lf 16174817453)) (node (lf 44535388905489) (lf 9298239982621621616704) (lf 44535388905489) (lf 44535388905489)) (node (lf 9372026984762366017710) (lf 8560172030501967134728) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 96217938911367) (lf 954852741804097566) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802505339063) (lf 9371864810638310735902) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798001593970114710) (lf 9372026971011221946454) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 6789149494732342476814) (lf 16577880279) (lf 16577880279))) (node (node (lf 188425) (lf 12886237248) (lf 188425) (lf 188425)) (node (lf 16980091053) (lf 9372026947921477763116) (lf 16980091053) (lf 16980091053)) (node (lf 15101321425) (lf 1130533258909286422) (lf 15101321425) (lf 15101321425)) (node (lf 3195139) (lf 9076861016248450646038) (lf 3195139) (lf 3195139))) (node (node (lf 3825524745) (lf 1135039060579942512) (lf 3825524745) (lf 3825524745)) (node (lf 57729259987013) (lf 8855446060660679245876) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 1130534364192292972) (lf 15503777959) (lf 15503777959)) (node (lf 3227975) (lf 7305793459875714990136) (lf 3227975) (lf 3227975)))) (node (node (node (lf 139273) (lf 3383707) (lf 139273) (lf 139273)) (node (lf 16308936883) (lf 7527046288075924013086) (lf 16308936883) (lf 16308936883)) (node (lf 114912724066449) (lf 9298167929425630068808) (lf 114912724066449) (lf 114912724066449)) (node (lf 13577380161132323242088) (lf 8781695088973470040072) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 79724190736521) (lf 900827139401121836) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655861) (lf 9371954882630858309662) (lf 3825655861) (lf 3825655861)) (node (lf 778267) (lf 891787497707888648) (lf 778267) (lf 778267)) (node (lf 16443580601) (lf 6789140490831622602772) (lf 16443580601) (lf 16443580601))) (node (node (lf 1302559) (lf 13423370312) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 9371810776238875213870) (lf 17114341567) (lf 17114341567)) (node (lf 1925351) (lf 1130504672680280102) (lf 1925351) (lf 1925351)) (node (lf 3424537) (lf 9076626836764408348708) (lf 3424537) (lf 3424537))) (node (node (lf 15772000427) (lf 8855148803294062952464) (lf 15772000427) (lf 15772000427)) (node (lf 13490512009) (lf 8265042165009354391606) (lf 13490512009) (lf 13490512009)) (node (lf 15906726059) (lf 8559928836122088685576) (lf 15906726059) (lf 15906726059)) (node (lf 3375445) (lf 7674737355146901635140) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155659) (lf 3539285) (lf 8560226106682844512324) (lf 155659)) (node (lf 59926403964941) (lf 6715389541134645952528) (lf 59926403964941) (lf 59926403964941)) (node (lf 13490495625) (lf 9371864823832450269238) (lf 13490495625) (lf 13490495625)) (node (lf 68726792478797) (lf 7305577260705321746440) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 79174032212100) (lf 3539327) (lf 79174032212100) (lf 79174032212100)) (node (lf 1482805) (lf 9297933719155262193694) (lf 1482805) (lf 1482805)) (node (lf 132505178546321) (lf 116561923440716) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194345) (lf 9076861008551869251592) (lf 16175194345) (lf 16175194345))) (node (node (lf 14026940559) (lf 13087637548) (lf 14026940559) (lf 14026940559)) (node (lf 4362543157) (lf 7527055302971760164908) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 1130534357481406472) (lf 1810643) (lf 1810643)) (node (lf 1024123) (lf 8707691946493453205524) (lf 1024123) (lf 1024123))) (node (node (lf 122058542669974) (lf 13690830915) (lf 122058542669974) (lf 122058542669974)) (node (lf 17114325167) (lf 8265060175009817395246) (lf 17114325167) (lf 17114325167)) (node (lf 1925315) (lf 1130531060959739942) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 8707745998485074772004) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3514795) (lf 1044943973791891526) (lf 1597587)) (node (lf 15906218125) (lf 9371729694952907980816) (lf 15906218125) (lf 15906218125)) (node (lf 59928551661581) (lf 8855337980866691924032) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 6125057697579801018376) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887797105876965343236) (lf 954852740864573456) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103916265447573) (lf 8264952079822667284510) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509879364) (lf 9298239989218691383372) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727329300565) (lf 8781388846397831544844) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3556941829) (lf 1144009973803499566) (lf 3556941829) (lf 3556941829)) (node (lf 94905178124558540946620442) (lf 105564659515436) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 137998105575436) (lf 8389369933) (lf 8389369933)) (node (lf 1139548160517701820) (lf 7305649325995941199894) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1351843) (lf 15033983072) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 9298239972726016966702) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 1130512371275055172) (lf 15638241445) (lf 15638241445)) (node (lf 3473717) (lf 9003056033251550101540) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 9076870070726705397868) (lf 11074183301)) (node (lf 16040452239) (lf 9298023783451228373008) (lf 16040452239) (lf 16040452239)) (node (lf 121509793800333) (lf 7896161332227578953792) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856929839) (lf 9002758780282980319240) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1171471) (lf 819744752982736926) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 8265006123018195828766) (lf 65424633159703) (lf 65424633159703)) (node (lf 12617996332616565440534) (lf 139654889193596) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16443547829) (lf 6125057700878335901710) (lf 16443547829) (lf 16443547829))) (node (node (lf 100615985488007) (lf 1144013269854871604) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074925) (lf 117659287601196) (lf 4094074925) (lf 4094074925)) (node (lf 6376054815) (lf 1130534358286712852) (lf 6376054815) (lf 6376054815)) (node (lf 70927023841377) (lf 7674728322658879438870) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 88859811120685952352403462) (lf 1144030862041055299) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 112162266251316) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 1130531063778312272) (lf 7986798631) (lf 7986798631)) (node (lf 3408193) (lf 8560226090190170095654) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 131953073684624) (lf 138548129792016) (lf 131953073684624) (lf 131953073684624)) (node (lf 53331750363153) (lf 9298077857433082495048) (lf 53331750363153) (lf 53331750363153)) (node (lf 1974385) (lf 8560181037701221892104) (lf 1974385) (lf 1974385))) (node (node (lf 783713206245908614) (lf 1080950779504255006) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135801968418967) (lf 138549069316126) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101239497) (lf 9372081028500401651824) (lf 15101239497) (lf 15101239497)) (node (lf 16577781975) (lf 8707691943194918322190) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825377289) (lf 963877535526600768) (lf 3825377289) (lf 3825377289)) (node (lf 4362592287) (lf 8855247898978539700270) (lf 4362592287) (lf 4362592287)) (node (lf 942181) (lf 747687700647411739) (lf 942181) (lf 942181)) (node (lf 3449251) (lf 7674593222366639472676) (lf 3449251) (lf 3449251))) (node (node (lf 7046733833) (lf 1144052852273938499) (lf 7046733833) (lf 7046733833)) (node (lf 57729796874309) (lf 9372080995515052818484) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960349040712) (lf 1130538762373087342) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424585) (lf 8707755016679445807160) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138821) (lf 3473751) (lf 9076843027138708570180) (lf 1138821)) (node (lf 11068532857727317475340) (lf 7822194185559232315408) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107132035209) (lf 138550679928886) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722466349) (lf 666607520231620616) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 109960827576454) (lf 774708755769425936) (lf 109960827576454) (lf 109960827576454)) (node (lf 64325255864357) (lf 7527055295275178770462) (lf 64325255864357) (lf 64325255864357)) (node (lf 1080987069898653840) (lf 139651667968076) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16175177937) (lf 1107960283714732040) (lf 16175177937) (lf 16175177937))) (node (node (lf 14026940553) (lf 1008900885470511148) (lf 14026940553) (lf 14026940553)) (node (lf 106115288719541) (lf 9371729710346070769708) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 1130481581190922252) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 7674737328758622568468) (lf 2056435) (lf 2056435))) (node (node (lf 532511) (lf 963882476215304259) (lf 532511) (lf 532511)) (node (lf 4362592313) (lf 123156980039726) (lf 4362592313) (lf 4362592313)) (node (lf 8929278100447367282850) (lf 1130538757541249062) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375405) (lf 8560181053094384680996) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630585349) (lf 3260771) (lf 8707908152260916215888) (lf 4630585349)) (node (lf 1433647) (lf 98965710602256) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 7822338327135587500096) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091597) (lf 7674584199774221926408) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112709673787531) (lf 1080953530431176720) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915996881045) (lf 7084369466302363254814) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308438262509764628) (lf 123159530176596) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13724936101522781798452) (lf 6789149493632830849036) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12147925125) (lf 900818892459933748) (lf 12147925125) (lf 12147925125)) (node (lf 2056381) (lf 8855301941074556616748) (lf 2056381) (lf 2056381)) (node (lf 1843421) (lf 1130512367651176462) (lf 1843421) (lf 1843421)) (node (lf 69826975227999) (lf 8781388851895389683734) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1351717) (lf 16912769148) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 7379517383576880857140) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 1130534361507938372) (lf 16443547845) (lf 16443547845)) (node (lf 3408183) (lf 9003074047650059616292) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1006706695) (lf 3457393) (lf 1006706695) (lf 1006706695)) (node (lf 12953444525) (lf 8265042144118633463824) (lf 12953444525) (lf 12953444525)) (node (lf 8707800064226900869260) (lf 8265105220901695832128) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503521126143666995246) (lf 7674674271766769500168) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9961376916589078724614) (lf 900806791725080606) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 93696104703966975552176150) (lf 109961766567966) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134423) (lf 9371954912317672259668) (lf 14430134423) (lf 14430134423)) (node (lf 2023543) (lf 7674584203072756809742) (lf 2023543) (lf 2023543))) (node (node (lf 963857191810515078) (lf 954863182198366262) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953559213) (lf 139649520484396) (lf 12953559213) (lf 12953559213)) (node (lf 15101321375) (lf 1130493676490096662) (lf 15101321375) (lf 15101321375)) (node (lf 70927023611969) (lf 8560181045397803286550) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1035927981531652258) (lf 1135030262339436640) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1035945575462789314) (lf 117659824472116) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257863) (lf 1130538760359821392) (lf 15638257863) (lf 15638257863)) (node (lf 3178821) (lf 9003056034351061729318) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 9371900831738748370960) (lf 1466419) (lf 1466419)) (node (lf 12396644407632368042000) (lf 131954818023496) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 70926084202601) (lf 891787501600555016) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1140973581) (lf 1144003926154002462) (lf 1140973581) (lf 1140973581)) (node (lf 9076653869361651925158) (lf 8855392005370522796062) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159665344712) (lf 1130484879457419272) (lf 123159665344712) (lf 123159665344712)) (node (lf 9372058511608756486326) (lf 1062927585975828494) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 221195) (lf 1135012667535679552) (lf 221195) (lf 221195)) (node (lf 8523341879) (lf 8264961095818015064110) (lf 8523341879) (lf 8523341879)) (node (lf 942147) (lf 1130517866685792292) (lf 942147) (lf 942147)) (node (lf 3195149) (lf 747687706687225892) (lf 3195149) (lf 3195149))) (node (node (lf 1333122668064702472) (lf 6641539514444890226704) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 12101424440460528091144) (lf 7822284278442500816950) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16175145189) (lf 138005219115126) (lf 16175145189) (lf 16175145189)) (node (lf 3440973) (lf 936849886153408568) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1071964472044535876) (lf 1138823)) (node (lf 11611234445) (lf 6641611572038928285712) (lf 11611234445) (lf 11611234445)) (node (lf 13758980235) (lf 9371909859828724056118) (lf 13758980235) (lf 13758980235)) (node (lf 110016824881924623630630956) (lf 7231799291609604079624) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476770955) (lf 878307490117713936) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593337380) (lf 8855220868584682405918) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309199059) (lf 9371900864724097204300) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 6051207673089068548108) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 1135001675037114412) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897460) (lf 8264952087519248678956) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056395) (lf 1130494775330652172) (lf 2056395) (lf 2056395)) (node (lf 68727329366077) (lf 8707800032884510294036) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6510092319) (lf 1135019267223158860) (lf 6510092319) (lf 6510092319)) (node (lf 12953575609) (lf 8855392014166615818286) (lf 12953575609) (lf 12953575609)) (node (lf 7047258181) (lf 1130517868027969592) (lf 7047258181) (lf 7047258181)) (node (lf 3506477) (lf 8560226089090658467876) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630683653) (lf 3211625) (lf 8781713142954398154832) (lf 4630683653)) (node (lf 11142328842320922066958) (lf 7527091316375616405520) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130306155323595) (lf 9298077853035035983936) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127393965) (lf 9076536749378697986056) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95117487743109) (lf 1143993478645571600) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857885867424759956) (lf 8855256897381701435422) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416773) (lf 131955757547606) (lf 16443416773) (lf 16443416773)) (node (lf 16980549875) (lf 8707800028486463782924) (lf 16980549875) (lf 16980549875))) (node (node (lf 1237015) (lf 12080930868) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 7896107278036934131756) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 1130534357884059662) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186097745982) (lf 8707610882799672016918) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 810742502000967812) (lf 17046986878) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115941660810297348) (lf 105565196386356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 138001863671876) (lf 7449944167) (lf 7449944167)) (node (lf 3522871) (lf 1098968477622763556) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1543626759) (lf 3228021) (lf 1543626759) (lf 1543626759)) (node (lf 16174817455) (lf 7822338300747308433424) (lf 16174817455) (lf 16174817455)) (node (lf 1712209) (lf 8855446067257749012544) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 828737106817253384) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 87420906365063) (lf 10940039198) (lf 87420906365063) (lf 87420906365063)) (node (lf 101717107957911) (lf 8265060166213724373022) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577650839) (lf 9298167937122211463254) (lf 16577650839) (lf 16577650839)) (node (lf 13798732086116386390070) (lf 9002749776382260445198) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 188437) (lf 918839888039215168) (lf 188437) (lf 188437)) (node (lf 1548469) (lf 8855446056262632734764) (lf 1548469) (lf 1548469)) (node (lf 1843297) (lf 1130511268676403222) (lf 1843297) (lf 1843297)) (node (lf 70926084087873) (lf 8707908120375079010326) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 3825524773) (lf 1144037463741677664) (lf 3825524773) (lf 3825524773)) (node (lf 1035945575395639430) (lf 139650057355316) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 1130537662458789992) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 9076861025044543668262) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7717969971) (lf 9372080975723843518480) (lf 7717969971) (lf 7717969971)) (node (lf 101553901350691461164236816) (lf 8855401035659521736776) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129722695761) (lf 9076734907762302648328) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5435957263) (lf 864785697394393132) (lf 5435957263) (lf 5435957263)) (node (lf 9076653868811560468630) (lf 9371909846634584522782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761883) (lf 1130504670667014152) (lf 761883) (lf 761883)) (node (lf 16577798329) (lf 7305586274501646270484) (lf 16577798329) (lf 16577798329))) (node (node (lf 14765490324) (lf 1144021520621748288) (lf 14765490324) (lf 14765490324)) (node (lf 12953575607) (lf 105564793733166) (lf 12953575607) (lf 12953575607)) (node (lf 1990885) (lf 1071946878649925659) (lf 1990885) (lf 1990885)) (node (lf 3277079) (lf 8560118002699601379364) (lf 3277079) (lf 3277079))) (node (node (lf 7181017131) (lf 7526983229984559317008) (lf 7181017131) (lf 7181017131)) (node (lf 14027399367) (lf 109963377180726) (lf 14027399367) (lf 14027399367)) (node (lf 7449976939) (lf 6051171642093026263048) (lf 7449976939) (lf 7449976939)) (node (lf 3211601) (lf 9076861034940148318264) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 9076734941847163109446) (lf 1204363)) (node (lf 11611185293) (lf 7527055287578597376016) (lf 11611185293) (lf 11611185293)) (node (lf 59928820162629) (lf 9298239977124063477814) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091627) (lf 8707538817509052563464) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 909820592747806859) (lf 918841536031588368) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 101716973740181) (lf 7084360459103108497438) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309182611) (lf 9371909871923351961676) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 7231862344203410636812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 11677491246) (lf 14161207443) (lf 14161207443)) (node (lf 516147) (lf 7527091331768779194412) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 1130517865075179532) (lf 6510321741) (lf 6510321741)) (node (lf 114852565098911132447113276) (lf 1062930884510711828) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6510092305) (lf 14227767363) (lf 6510092305) (lf 6510092305)) (node (lf 581699) (lf 8855401021365870575662) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1130537659237564472) (lf 6778560549) (lf 6778560549)) (node (lf 3457327) (lf 9076734923155465437220) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221568645) (lf 3244397) (lf 8781713156148537688168) (lf 13221568645)) (node (lf 11745452175) (lf 7379562399781945344016) (lf 11745452175) (lf 11745452175)) (node (lf 121510062301381) (lf 123158187999296) (lf 121510062301381) (lf 121510062301381)) (node (lf 9298240007368015970476) (lf 7305658325498614562824) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11610988677) (lf 878296495940796446) (lf 11610988677) (lf 11610988677)) (node (lf 31339772698647) (lf 7527136360068471586846) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 138553498501216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549861) (lf 1071933685718958092) (lf 16980549861) (lf 16980549861))) (node (node (lf 47832447049751) (lf 954870335466537012) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 112161729380396) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 1130512368053829652) (lf 6510338135) (lf 6510338135)) (node (lf 1148555360443547838) (lf 8707691947592964833302) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8412526040113556504708) (lf 1080980466318344259) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 9298023803242437673012) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986864231) (lf 1130534361642156102) (lf 7986864231) (lf 7986864231)) (node (lf 3473723) (lf 8707691956389057855526) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4764917767) (lf 3211639) (lf 4764917767) (lf 4764917767)) (node (lf 16174653585) (lf 116557896908816) (lf 16174653585) (lf 16174653585)) (node (lf 62128917192781) (lf 9372026958916594040896) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080995317913796782) (lf 8707745983091911983112) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 6420178585566483398790) (lf 954849988058832926) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101717107859607) (lf 116558836432926) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101255893) (lf 9372081014206750490710) (lf 15101255893) (lf 15101255893)) (node (lf 16577880247) (lf 7674593210272011567118) (lf 16577880247) (lf 16577880247))) (node (node (lf 466967) (lf 12885450816) (lf 466967) (lf 466967)) (node (lf 2072765) (lf 9372080991117006307372) (lf 2072765) (lf 2072765)) (node (lf 15101305041) (lf 1130534358420930582) (lf 15101305041) (lf 15101305041)) (node (lf 3219847) (lf 1062931984022339606) (lf 3219847) (lf 3219847))) (node (node (lf 7046897703) (lf 1144046257687216240) (lf 7046897703) (lf 7046897703)) (node (lf 40136939708425) (lf 9298167918430513791028) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 1130537662727225452) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260743) (lf 8560172056890246201400) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4899086345) (lf 3408255) (lf 4899086345) (lf 4899086345)) (node (lf 12282388627) (lf 94568603549726) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353741) (lf 9371954905720602493000) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577380161132323242064) (lf 9003056017858387312648) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9731956877) (lf 918828892922937388) (lf 9731956877) (lf 9731956877)) (node (lf 3825655861) (lf 9298239963929923944478) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 1130512367248523272) (lf 680011) (lf 680011)) (node (lf 2007225) (lf 7231862348601457147924) (lf 2007225) (lf 2007225))) (node (node (lf 2080563215) (lf 1080973874818842696) (lf 2080563215) (lf 2080563215)) (node (lf 12819292335) (lf 109962840309806) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 882796790993436699) (lf 1990887) (lf 1990887)) (node (lf 3490073) (lf 828752499980042276) (lf 3490073) (lf 3490073))) (node (node (lf 11745452171) (lf 9297870661063897497616) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147913) (lf 9298059833138968330294) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 639585922467348488) (lf 16040943819) (lf 16040943819)) (node (lf 3391829) (lf 8560181070686570725444) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p28993 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x55c78143c3874a0f0a8bec23121e245ee06891430fb945e629a817490cb15d432f4447874a011422347d78fc21f5c36c44bb897212ec4328f82a2ef0a9c14f833ca2eb1bd437d8fa11f3e3e7439686950dad45062fb8618a09f17dc82743fb8b9e0e9c1fd9140a2e7090c85c444788920f0221dc447087614628b8cf9b22df1704878516d847e086404d820290cb16747ce464f8db6163a1e4cf970c9e457c37a8f9f0b4207747b381a90ba2074c0e8868d057a090c2f98ecf009e45547cd85bf07f61bec7c68fa11f3a0e7c1e4872d0d2a1f843eb86d6905721ac41585708faf207443247638ec61f5a424c86910b9193e424864ea2d71cb432648498b9e0e9c1fd870107aa3dd426a81611e51193e7cc8f8d0c9e17447b381dd22bd193e02a839f0dea1c047d08f9f1eea17140ee8f67035207448aa822f1f360f242fb866b0fc2193c40e8848a2d3025407f80e2a2cf17e431e516585c2074a8b1c39d005e0eda8b0c5f90cbd457e3808f74880b0e94202515d84020cf2202c0490809456e2e890bca2b3128c25c83b71f05455e0d481d2880b10141e15155848a42e28a9c38922a315540c34223801a00742d784b70785085e11182170679453e84587daa29b003400c84bb055a04d28a4c7e12292179a8a5c50f0895452640e883aa13b01d484e46978d2e16bc2c751478b5e12dc8704663874a198a8a2c5c509860f2a17ac06501190bce179833105e9450e4308774a28313541ea513f802200340a6513d801a053a1e7c3a7079d1dde4238776857701bc1e942b985760cac15c508980ea422289dc4d3079d1b562b886d5105621ac42f513996322efc1a58b1096330d141a08343163144de285850507061cfa0aac039010e005c062415182aa00640a851358dca42ea899c5b90b2a1a542f3883510d2217436b5131834e010c0db4643803e02cc82e463f8c8615d431f512f90ea1e564288794a25b05d408b905ca25707cc11c51298b6606fa893c32905bb153c0c442d985ba0b6419e4eb781463ada892c18d03322b02891c37f05d9448608b814ea23f15cc2ba865ca23b066c88c511b88d6118c6445119831a2b8a82cc2390e1241623ecc83510d21f648785117822e04d288ac09501c5444e04a80c4a223066c887c199187d4436839833d0d3a0a12885c18d150541ae8358518a20704b48815109831a066c57c41d58bb607520fdc0e303f602541165107859a441644087b190ce1ec2881c53502ed44060c6819b03322b1a87fd0db079143f61bc865c892f125c34f50fb906e21564358854a1f306ac0fd8028a1ef006c2c750f58b9243c2879c5d70cbd43c61cf83c8a1df091432f50ed873e01841e550eb908e21627e2c1a90bae163a267c4cf1cce018472144cf80a601547e2411f823e133c25050e98bae019c0e847fb903a1fea873d0db0fe9038600c801f01c1439625390e390e620064338800a1c30e94203803f07851a6e2c7870f0d36146286fc36507291c661a28718a1bb0e741da50db90d21f6238cc7070e313bd60b1815d02d23bd286cc39d0b2e0f9c1da50d78aaa0e243a043b98a620ee422646ed8e1a1544376873e89eb0d2c309871c8867153486a442d885a13d421950538a4e182c82950d58e1a0df43a050d3a1a6316c62b874518b1434e8698ce30e923382869c74d0ea63392393c5370e4d434638587250e4e1a5c2d4858e8123069c01e85b1055606f2047c091001a023a867c065011d1d7e02483be8ebb002c3af875ca19b17fc20c50cb813210e406243d780e60f5a864c70d0db61cfc286869e8efb414440f44db90ce1df21ebc3a709b617641eb50c7870e1d0a862c5a50779430e2d385f2a18306a40e850bd835242f285fc1a90bba074285ec2df03a542ee1c19080a17306a42e881d0a16f09e417750b5809204d2859c11702a51d0e3868742a16306a40e650ab874e42aa42dc3a5034e012c014484390d2210a3b1c76310b542be69b8518a15b16cc02583c0a15713541fb83d0a153173c85050a782320cf2852c241047a0cf2851c3a707a142861d383d2a13b0e9c84e509f8e1a07542eb85db0e8542762ee83d2a137176c0e95099822e053284bc52f20954256098812d0051424e1d383d6a1230e9c2ee83d6a11f14e40bc477190c21dc241fc861107d1eae295844c8ed71dac3d5508d8e161c9a845c86b0fa142262ee81d2902320fc43087d2901321f4404479190e21e42406c82710211d9e3b3880ca10f204441387b4a10b14e4841c35102f1413629c904ca09f15c482787cea0fb14ec83e50818e1a1cf283fc7d110d620da83ec35f02f141ee2fc863a909f213c33f50798f4a219c439487b8ae615d432d484f90f621f442547698ed2213a83bd05110d941d60608178a0e706ac0d6833c8f030d8c3c05071a0c20e52837c34506862cea836c0dd031141ae08f81868f4721c43d1506987520eac28c506789261322832c60d0421418e13c81f906aa0cf2830c86f0f8d417e0cc8a4aa0bb05e40ba83570269416e11c832305991e0613882cc8cc716bc1e1466190d21e02073c6610afa198a072c0e5002e039a414c887072a1f2e3b587ca8eb71d6c4148570a0b31cdc441879f90a21e7a82bc23910961e6643e8798a0ab045c01450538cfe1c74426886f90e221ba828c87d10f5413e4348828a09b030c825c35b02f1) (ReplayFast.packedGroup 6 0x3e860d39128892f1c3c24b411f8756047a7cfc06121e93e761d490cc8e4f1c2c393475f874a1d7a7cdc07321553e361d290c49f0701c485e4f758ba2430a34fc70f0d3d080e0d582028e771c3439d473f8e1a1cfa3a0c70d0e81073e0d481ce88330ea420c41bf834e06fa0dec1a7037906e60d381b88377069c0dd43bf874a0efa1e2c3a50789180e38886028e4b1c2c39247238e161c8a390c70b0e410f561d383d4850b06b414244a1875612820dbc1a7036d1ca6385872887830e941e043bd874a0ef27b3c07121113ca6038915a905f06ac4174f0380da45ca376c3830dd93b3e38690d6888f0e9485643d180b60184763433788860f020e6c33706660bba028c05107a23e340e6805b1d9e040c7818051088e13948674f0387a23e340e6805b1d9e014408183d11f1a07340308f6700a2111c0328087002200ec0a98f0305be45520e8c0290b020742717c109010d0f4671783a700a2111c03284d507a13a8e06a80289c5f0ff402844479d46014422380671e52017c7178f8c9d4701442238067039a38be2ee881b87fa4282223cf29088e3d9a3e0c103010d1b5e33485e683a7140c19381d31035111e028805d039a01a41fe8051230245fa1dac103011d0a9e2ea90a08483453c87841cd9f1a014412083b5039a0f641ee8f83074a00fc0479175011a0424794801902ae3c0c25c90b5077e0a9c84743b78b56111a0e6c3b5228e09047c685bb073e014436b8f03039a3ca48ba8f83006e1bfc7ce84a5076e43fc3e746d7876a014401d918b039b0ed40e691891f1912ee1bf9062876b07347178f74839b09047c680511ece019c8b681cc83a7209c3e041cd9ece3e6c78183b5039a1f8440e883b04823e342dd84bb03a50ed67ba80511e0600ec03382411f1a16ec1cf84bb2302021c20380eb0212040c7c18ea31d9e00d4049815f0dae0ed47944f9b9ece09047c685bb22aa07343f0881d10763d9c120914703a7179c7d081a900a209043378f9b048a43a20e6c051225a3e7c03381a904823e342dd839f079645142608f2905be074c0e685d722ca3e6a8aac1651ee9451e02882410b2a165c7ce91471f0544b603383d28f0f1f0c3c34f99807645523e8c2d506790ed63ed87e110d620743e8876f107645641da85e7225a106c21386670a763e6405282050c7d462e7948065022e0bd427284eb21660c4409a47758fba21843ba80ce8977014412085910b2e12ea8c4c2410b760e7c37c86ff1f3e3e7434a84c3231245128bac03f080e0bd28b8c153003e038a8b6c3d907ba46328b2c22f00a205440a9817d0022021c07580d91d9e45bc3ee914301a5431e2a890c6a2bf0274071515580ce023289dc2432137021c00780e2a133042410b8154a11306a4175909a8daf06a436b916f03a2175c7cd4e2f83be0902028c2411c5e07a47ba908900aa01447c650899c5e09040f48f7503c23d9c84c85f5211142668af8f0304823e342dd839f1c5e0f9489d84c107961f74430877503c23d9c0d481e91eea459479482df00e242640e6817d045e090c8aa8ecea2cb0574717515f82c638ba89dc2411c5e3e341f281e11ece06a40f48f7522760b7c03881cd0dae1f744308775048238bc0f08f6700e206a40f48f7505be07341218ecf045e05440be915581e6034a89dce2f211305747944f9783520b842ed81ce90d306a40e981d105aa4292321c5390c850f4e0d483d290bb176489d47ff90e21ffa42cc075212120f61ce83b6905f17f48b647858b7643c20eac07103520bac0ea46d7848a45c22fac1a90be90146029805103523d9a028c05300a23d9c79485f585be42221fdc0990a310f4e2ed9164848309043808f96879301cc1fd42c1874e0f4a120c2411f2e173c1e483d9074e0b041e9c06907a50b06160918b1ecd0b067cb82410b9e0e9c1e483d900ea0f4a120cf970482457a15fc6870be5090612082c11c5e019c7b380651e520afc7c685c9009a0e7c7cb86f50df63e7c7ce84c30d2a1b6443188470fbe0f32160cf8d07923e5c1ef8f830e0210147ba81671e050a46435883c84833e5c3808f751f1a0f241ec8f970dea1bec7cf8f9d0b8a1a541208e2f23023c0c15c82911ade3e0c39e885310d221742fa85d10b963d9c7cd82c122e917d637d8f9d05223e3437a8f9f0b8a0e7c8aa8f6700c20b040d086f51f3e1bec7ce86950b3a1cf442c8853108e21a4417878510ba15c40e391750dae17d41178f9b0e561a1c32e51559f423e7c0d4915503a63e6c85d872d17ad46367c18d6f807e023239ec59d094a1aca120cf9d1eea0f247cb83df1f0616942028f0305720a440ee8f670ba23e847cf83c907b23e5c6b7915521723e6c12085f30e5a1cf412c808114651dce4348772908b218442244058b4a10128c3c54d0ac1101625c84048f7321f43dc832687933e5c1e491870e0201d47b38069231738bc0ee8f74a3130b1c3eb44bb897643847c151879f2e0f243809186a2f745ec8b75187a30e01947ba815f1e51461e7c68e2f1eea461c03881dd1ecd461e7ba839f009a3ca437a86fb1f3e3e742e284c30586451434a87d6a30700ec04443c9879238bc7cb9183074e173c1ff83d2a30b06a48445183879238bc7cb870108223e347ba839f0dea1bec7cf8f9d0d2a0234015803f00763e0c781859d052212941db87630d65460601d808ca2ff)) (q (ReplayFast.packedGroup 6 0x1c1ec8051080e00047b48f651ec6016c2dd859721e2436c41a85e70cf63dba000c3d91e4e090407b83d923320e7c7cf87db0fc61f748a190db106a00c43fc908b00b2044c6b88f851e5644a406980cf045e08c400080931f4a3a9401c8109104e056c00c84a302ae3eac7828559026a11bc23a829f0836199c84c839704d5044e1ec8f9f21b620d43ee91430fb6422c02c91991e02044c084886b01a6033c117823100023a542cb90d90bce106c33d8155044e3eca74acf871f12089c341826690d70f647cf90db106a3c043ee87f9021205fc0c88f2d08de089c20d815482273e7c86d88350fb6422c8cc915b22e61ddc08940318f0e01640d08065104e21ac7928031019e024c74f81138b2e179c33d8eac8063422c02c81a102fa053c0a8912102260af40e380cb0eba00c474f80371d2900c63bb80311dfd090679780f704823ddc0af8f2a84833e7c86d88350fba450c02c91991e02077c7b8824121ea3de42cb80d3044e179c11786670212099a797cf9f0fba450c3f1839f00b20684032882710d609040ef8f249e4f46641ec8f8f1f0203dc2cb919d1e5e20e43fc8f2708e93cbe2f38f278cf63e52792c065104e3a9404980cf02fa053c89081131e0a00c43b24f21865a05e2780c5930cee179a76bc3fd000d3b0616b81529d5717548494847880e3e023bac389076715540c4415b876620f420d841f0b223e8c113868322cd0176295844a800f001c0ad90cd00b9001e003806702b64334047808d007e00e4075885100a21dd48b742419eee3a741208f708eef00d484f4007a19a001c0ad805d8eea3b0a02bc59d1079001e0ad90cd000e1dd47904007a19a056c003884700ae016c028808f021203ac7cf87db0fba422c8a1805d0eeb31ac09e813b17ee463c567405d9d2e024c06882311e5e0afc2c885a51e4a00d487440579e4e057c3808f72800f001c7638ed10b7a4334761805d02b6014402b8ecd03be3b240ab8ec12302453476b8595079a1be42f38ed9106a436c41243cd8cf63b6a0a0c6f91db1015e034918102ae3b02003c08f021203ac8a3815b219a014485e80571e02001c7b490ff1d3616ec0498774800f0144866815b228e023c07590bd02123c0402b8f9f0fba1f7c8a18777079a41b406780d3000e024c0e1814109861be4755506d82b604ec63543cd80ae0f34067809302be3a72780c0571d4205fc04980cf02ae1dcc78087f5007641b48ce846ea17b023c08480eb228e056c86680511e4e3cac790915b1d2e016c7cf803f01261f748a187f9019e064423a846f0cee106c8328f2c879b44a487a81df21fd056e1e68051217a1c041e68051219a3b0c85e884721ae1014760815b1d9142f686190bd1adf01a46b743cda19a0f340338851218a0144033808d007e45b4380815f231543161e6806710a201446b790749de70ca417b43cd879a1c047794efd807e16941e04ef3879a451c86680511de63c8c8c5840502ae3bf2779c3cd228e43340af805122da10140b28ef2879b451c02890cd233643141e6912c9f53143c2b043cd811e03ac8cb919920ea00fc1e6810923290f360bf80570126033c3b991430fea1f748cf83e1079a130c7d4519f9f1e41b42f28473233b15647ca4fa98df23ea28cdc15f225946662de85c91f1d465e7b283e11ed1465675283e11d41464e1a88176a3230dec0c1518f8702060a8c6c27b0241462e7b983db1ee146265c6813f16d945fe033808aa2e7015c74f8f851f02024c2dd817f0eeb1dd4878516f9d2e3c9c7928093006a108402d80a70eda1dc486d87d30ac545b679383db1e49090601a909f0b7609028b2c06710c5456e74b8f2b1e4e3c942dd805b006a090484f51598ff21f4a8aac54f0309453e25e8662a28f01a4851484780d2211a8a2c5550315105e20b809ea25b3cac1f08f26a25305fc79550ff82fe3c8287ac17f1e4543a621090dc8ac743742b190f0a1af3b341ed8ecaa19b019417a801102a6053c1c08039007606242828174a0eb41d47c783e71f0143167bb83e11ee5430e76883e11d9942f676883e71d9542b68738474a13f108486c507587c20f6c7c2506d883610842118f811f2241962d583c0a0a702ac0144e2f984206741848c6d178621f6297835702f121c6297817490d703dc07d8e9090cf1534295856090c70914430c5d7218121462ee83d4908f173c1ea48338e0e414a418c1a9213d20b61a59064866f0e9419b4827807238ba3e0c0630f810afe2e582be8d2f0e9434b4825873e451227ac70709e9207629c90748e3f1c1c38f43b1873a0ec21d9c39d07651e0617d8780838f06840e343cb873e0f2a3e6c38520d91cce38487328e731c2439c47358e121cd238dc7070e350f361cf83cc8e3b1c1c38e47378e121cda3dbc7cd0f6d201641388248fe7209c40247c3904e1fca3bfc8270efd1d963e187648017207400547e1903a1f823f8c8510fe11fa642887e88f1b21443c647e790ce1f9a3d2c8670f491e2e433878a8f7b21c43de476190e21d823f6c8710fd91efe43e87be8f5b21f43d64819908e218a3fcc8610ff11dbe435876e8ae320cc2b84817906215c240ac82d0ae1140e40c85028f7f205428147bd902e140a193c7bd064d1eee3df83268ec31eec193400b8ec2002a3b2c765001542ae2c2863aa11317541e7506380b645ba15dc3a70575) (ReplayFast.packedGroup 6 0x16c40dc4f058b9617ca77fc701208202947eb80d103c23a1a434c5b310d10f2602383c89ddb154c0c446998d320a12158c0470b620ac40de4ed9808a0efa26cc4d921253b5e2d9804b07893b2e2ba8de184060cf2052c0a50bae03447438de1048a43040e78017001a3b2c343904103d2079c7fb8fb105b60b5476c833d042a3b5630082029d97029412285d710ca029412285d7218200340e780d11d0e3784765904103d2079c7fb8fb105b60b5476a4ecb81a23a1c0528de10e023fdc0f18fb1037606f410e821504f20cf41c180e69d7b146408d84a09d4f045c15481349d470aac0de486980960f0a268c4d1099a146242dc24322d11dbe25c875e897701248a74337808a0cda1e4c5a7055206f2114c27905e1029682380d11d0e0294114904109760f2475e804310d117d6086869104d912ee0068011001e034474385f520260fa425d8691207117d60688e8710b621a225dc3d901a23a1c1ef90290b9e1c042f98ff70b4e078c7d843c98452410400680d11d0e3b5c0688e871e0642e4776822f009e024c076917b2052034474383c91d4d08a600680d11d0e07840f481e71fae3fdc7d8804b008e010c8098f1d1d7a0fac114902900aa12ec7ae82df216208bc1218eed012603b48bd44bb81a20564743422981a23a1c0f48ff703c23f5c2fa81591eb9029682380d11d0e37841148ebd014a1dbc7d884bb208207840f483e51fae3fdc77f902889771dbc7d883d901a23a1c6f087011fee07747eb84bb1eea01d4348902907c640e23b7c0d11d463a1a052c0d11d0e0294820876f10d33ec40ec81e31fae3b2c7fb476f81a23a1c6f085a7037a1dbc7ae8ed700e212ea3b7c0d11d0e05840ac8ff705523c72052c0d11d0e01f40168de103c207a40f38fd71fee3ec4434807500e201b48148f5d1dda056404990631e3a1f6c154876f036e081405248699db221a42b981bd03760a7410a90a5067a0b6c8584eff80ea17744348ed9843a0a940db4ed79fae07743808ff69dab06f40dd82a51d9b085419e422981a23a1c1148fb11d4707647eb81e72082078c7518ff69d973ca4753c15d1eb93a8e7948f5d01a20574743422981a23a1c7538ff704523f5c0f08ea29d4f034474381e91d47410410f87d884533784114821f037644c42b98575053a21a48528017039e080c16d833c84530a941144503895620042814e918b6206f2423c27906fe0bc2413c57321411f662d381ba845308a40db44bb8ba2169c8ab90c1037a12ec0dd444f8b6606f2068c8470fb23f5c8b2904700ce113c7768e912052016c83187db0fba422c8a187f9104e3af40498ea1207203c4068822f2172430482085730ce21ddc2389013083600fc20383c09d43043c206808e9d3f1a442f94403807e100c0454e958b6606ea413c7d91fae019c4134e918fb23f5c2ee8067103535c610f81ba90c3019404347d9908e1f6478e8861080e0ff42068411202640a481c9041006e3e7c3ed908b21b21ddc20d8ebd0212055410f8d7090c31f6478e88612082055c7ae82f5007a35c60ed8fb09adf00f40db484787b2211c81c886b821e023a423c847208221863ec8f1d0e0205947fb484787b20f841f390291ade404a3ecc03b0fb240a43fbc06907fa02323ecc03b089e3bb402d87d901d6043c08490391d7a211c4308fd722ca1fdc831904690c31f640879039108e113c77681091d7a03ac02d803b0fee3e7a423c3e107b6410420290128fef024c3ed87dd2116450c067817f1eba0bd48ba841120261ddc82047d980761fdc7eb87d9011d1fde03380868fb3101c80984112082103481c844f1dda016c2dd83d921e21f6c84587771d7a00ec0ef8ff703b63ec410f82a9036d115633385e6889f040c0318087089e3f5c1da803d1f62076c2089040889f040c031913a8497113c284845482b7045c75191208063092c43040078b761f62000c00100ce00c400390911d99001e0ad80eb00620004033800707b20144043803f00723b2c74888631daa1fdc2088ed08fef170433887e38b2e09043bb45638d6e163a0adc031000e101c76584111da201440008ed71d9a056c761805f00ce0f648b28ed50ce212f44138e9082b700048b28031000e01440008ed71d9a104476884071d963d9c76c83d91daa19c42cb85c50bce20e43fc815b08e1086e19e8097843617f404b44bd806a108423887f70fea422c86d856288eb045c85a446f84f20aca1e8c5db21810806100858e822720dc2f3403180a203dc003841102260f4402880310002019c00383d910c63e947d590630ce642b21e8c0510ab23eaa089c03100b60144000800707b216ec87887db21b6422c41a83d10b2e1ddc2f3867102250f46028805b07b216ec87887dd0ff2019c1e884750ce2101c4318f8887a3101c02885591f150f3625e83c4853f15f431c411380ce218c4138ea6812f025c1014031800e014408980f70061044e1fe84111f1d00c600380310002019c1ec805107fa218c4138f931d4219c43bb84210225090683f85e682b7108474881090836107c0aa82271da5050620f90d882274564238403187fa211a000c0070822001c0288ed700023b1c7688ecd23320f442038ecb07b200c2069c383067900c62cb80d30eee3a44018883521b60f2c41380651d86077c26181411d91034e845883700630f342f340019dae))) (q (q (ReplayFast.packedGroup 6 0xd4c5fe4057806e015a26cc5d509b141b61a591a69f170d6c7c5485d8a6a41b2412c3a710b9017e02f88248d330dec16e42a385461a621e6c5af07993a560258e949dfb0d4c8e9440988123bf2428c07510a13e860258fa0a4ab05e490080c4a4a705dc0bc80952129486613c813324311cd62a28734a4a315341c1873ea49f142c0bd47338dca0bc227ec6551d9d0b1682887370e6613f416287b8a49b15541c4873ea4971b0c391524983120c6231bc6370e4d45161c386552101193e370864e85a30e248a242cf85a20c7c167464d8bee193234cc1190d310f3602483cc8daf164c36b524780ca42ca921c2312485491627583c4a4870b1c5b6438d871a489a87bc01d21ed49062cb90dc87e70fcc2208446a47f0c440a8422b808608aa91ec04b170148ee87586b28ec703a4088473d8ec61cf291cc68d0ba2488a115c5ad045606ea8c4c23123122a4291bc03d170148d634685a10c7948ce2e9865e970308845c04ea38b623a8a918c701056d3a7e2d38e9ea1e30f7c878522f821600e4045522d848e0392915c00d01d145668ac90dca453076c028522791ae25740cb89a2a2fb024c2e0805b22f942fe03a90bea44b1e543e452238b4217ca910c40d011947c609491f0a43f1adc392521d8d6e1a7a90dc5a10c7a15f42f9521986220ada90bd0db09820f2a90ac5cb0cb50f2e02a83caa42716ac2008441078148461188b82a41f1cb4634520d8afa1902905c68b0be548162d89204a413109c1f590dca27f0b7c89f520789a60bc2902c2ab037147a61af853b23d2423435b86caa40714d404e80950a320cbc0bc5201a0fa01048ed4149828a052401451ff874a0ea422546cb8c52187c2c746bd8d7a1b2c2c751fd8702154c0a58186a3f714fc2a08c54a3f30e040a38182842703040bd420f84260c6c1075007a00e39c41ef9018a3ef0fa41f38e82a3eb402c73183ed20212b3e29a86c123d10c66567818f063147ce2878451089a01248c751f18a4a1aac38f90e323df124c2554319863230828edc53b23b547b61a191a8a3d714ec8f4c35f0e49479e7198fa303c23daa8d2c53b234947961c391e38dc6154439f44f58a3e430c27a51e18caa477e1c38740a3bb02f483e51db86be05da8ecc35f20fa111439351d7817a05d28eac74922f5474e296908ca3a31a34202844aa39f176c0e751cd86f2099a8a1c3530a5a450c39251cb86a642328e4c06d2161471e0f981c30469448e8918872a38b192c8e1c3750a921cda8e0c7a5052d2ff61be839a978b182c22f884e970316b40dd4a4b8a4e1c7250ec69d1e5127d688287388f771ee43c7820c863327d459a8a4b18de2b3c0c8818d06a2426452589f50f762fdc1a88179170205dc09180a1060a04e48dd8319143a09545bf4a1d943a28ac527c37906db0c541cd431986da07cc0e18319149d2e06302860d0c1e423452880bd18cd293e11a86450c9631b42198c7286331e6c3ce87910f6246a418c82c88f7706440c68351213214e429d852f18ca18fc5278bfd18fa183c12a830502721c1c1a58b8103e6070c3dd8271178a0c548dfcf3f1f7e46f603890b0a3770d1c13882fd03620a548d08212a37316b40dc51b78dca1cfa8a6c1c30f770db40b683270f761ec43cf914c949746dc1308a4aa36f063456751b5838608ca8d9c351213113ee23f8866885f10bc27d855aa36306c41068323052d1da61a8839a8cfb07cc43688750f321e543b48235041a076c33e51af8b6216b439451ad817a42128d5c21323420a6a280c2990f421ea43dc87f30a0212aa8d4c1f30421469e30985270e3d46961af908ca347149c27a51a18f4a1e4a8cdc7910f46466a8cfc123095146762a58560a33708441918298a2cf16a48b35123900212aa316c1c92245188e31686230b1d45be2408f8e9f270d24355871a93eb27d45674abd9f261322426c84f0cfe13ec55e884c816f0d748b740ad816e02b28ccc64b0e6d02b60568028a32f143c2285195889a463e2d583c2a3170a643b5c76b100d45ee1ca90610e3945ce84382cca0f30d2483c871aa2df14b4866516d8bae073a8b4c52f02ed453e1ad914e89331264090515b900e1dac14d514f8a5e3e2a8a6c2c902fe08ca8a1c37d0a9a0e6c379c6f30e7d44ee1a7912da0fa14ec113908ca25302ec83e42cb83860b2a87fc0bb02e543d6325884e9f1315dc7c450e988c620ca86bc79f0f654336318908ca18721dc402855a93eb063c0c890c304b627d2862c2a9008e06f24fac9f50a5e3092427c84f0e6d430e0c68a4a957b1fb421749f586b63e2c4fa8abd031a28fa4fac18f033227d285ed12f0419429613881c30f76427e3cf8234a1330ddc189839aa0270e1480950918bb20f3a83fc6ff0e4941e683c8298a0db04cc0bb50558d861c92823c10d1f0141063608724a07314bc8c947358da61cd2814c0a11f01404e06c82dc9fef21ec7824fd78ba2073a7d8c03d01193e4e40688849f1f106428c4f8b817605e27c4c5850c713e1e02381b69f0b169c0dc4f818a5e420a7bac1b9036e15cc00690c09ee314bc0bc4f6580e6428a7b1c37f0fa209327aec5a7007a06ea797c06b20a9074e24981d29e5304641424f279daa0cf2792c493094d3bfe2a6873e9d0f13948494057894a015a018c06d0061034634285f2814b02947eb80d11d0e3bfc0ee8ff69e3b) (ReplayFast.packedGroup 6 0x7cc852535b86a614ca9acc341053109a61138268a6af0d1438e5355808a444a34dc5d90d354d4e8f88c48a6a304a48f7534f83e60d1c3b05183881a460a9a6c2ff05314326007801f0269328e8ed920102690a2e3c8876105160832650cca119462d643078ce09943328430590c8994332845ab463786ba18da90fc35d243d4d2e2d68638a693008400d80dea68f007c00c80e2a20f1b943a142cd85fe0b3224fc49f0d3d27d61b786bb0da604f488342d386de27d416953458b06162432d50798d56149409490788d77151435d5343a3fa313a993c34914954c3e9878cbea6134c244e75041a64e2f7a299c53320814cce191826f26654d06660933f971e192c65e533d8ae61972998c13d26614cee13f82f0a6730d8c1b48c1ca383470419346338a6e18ca393c605239518ce31986258d7e1c822b1c5370e4e1c9431286330ac54cde2e7858ea66b0cac1784ed5a5c62dbc1b78ba48493092476a533385de070411a533186de1b4c8838734837b169c0de449785021ae424b41cd847a0732997c74517c108ee3a2864b1ff508de11d8321046d4cb60f18ed0a6571a1c7675329a39e45b43a1532797761d245f0444f8096113a992c72d18b52ece9928bb3060e2fca992c2fd06022eea748c0110032021a362c6c50b1d1ad60218e908d630d641b645678d6a159c358532386860832930c65724c14ad698e92b501894c861a18210a63f0adc02382b4a63b005c00680c4a2ff00e48bf531ba63a1dd2298c3852635144e29884530a2612fa98ec2471d9d4c6e96780dd00ca060a944d289060a2fca88dd11b19794c6668686751a0939260ef8e48a62f342438a8d049943184c65053158e8a2d6a989c1ff0166105a988c5a1260a488a987d299187d4c363a48b5aa61704f409c8af08c5b051c31652df8bd24b7a984c9690e922752983c5510e851b1e2d6863a8d771b4c39c41cb84f21b1c35d81caa2bb1c448ae53058afa18ea981c147028600a2980c35920a94bfe00680e2855b0ab48f54ed581363b5297ec74915f9434629d91a521a217e476742138a720d5c109527ba4b20d5c29c881d0c8649ec92b52ad87024ab297dc54525f31b4c39a8493027a2af2953c6a1254d46de1c191b6a5ef0e0417752f586960844979d12f0e3d497613c925ca5e330cc977cca30e9232920f8c2b5067a06bc0f8820ca5db0c1476252eb856a16b494042c586e61e6416252e983e6082a973c749174908e61b9864b04714b961bd8188a5c70dac1b98c1c9c770dc41b98afc9c4f38ec71381e51c854b863299080855b0ab48ed52df8bb61c0a426c46306e6192c4264839907e20e2868c70b249a3b3c2aa85d321a14b762c085870cb54b6e1bd839aa5b3175c32e52d786620e6a711c6d3027a388a96ac50b24ad39961ee8e64a5a7061c0358188a5a30d5409780bf02e54b3e04392ab007605ca966c86d20a21cd2965d11503054aae01c8086a49f4aac724429d86aa0a7410f82a9249d030e29a80c29bf737dc6fd81e51bf94b266d18ddb03ca35ea963cda31bb607a468652c580c6021c00780de9097018c88a461d8c96182c231884f106619fc29e831b109606243cc861c85430a8419e41fba2c207ea84dc06321354b0e7e18e4903c63dba960c1c3060a38ea95fc2790dca0bba95ec60b18654aee0328152a57301c443152b7a2da473c84052b58022054a959c6e524994ac62a29198a55f181422852ad8dd6052c17852ab9c72076c74152a9827a1b4c16752a1a542306a82dc5551d9e49340c381890c8a1b3c09b80c720b5187606382388c371b0c8f545658c3a159430d50d1a0d24342953c1af05690ece1c4855507654a96386870b19c94a8e3178726a543070c5d1529f90ea41b294ec1ad24fd465e282919683fb1c440fe833ca5371f0c21642c5858a08d294cc74919814a5e031808aa52b18340f9820ca50f03749434213825e084a949c189012a48a2948c09b245120464088618a4fb04ac097802884fb0e0c13c85f104fa44d4372927d0dda1944329924d05de0bc487b8fc5004e053a947c36506ce2a52418c149030d0ece418806d076521962b98864a51b175c945c07121814a261808c0aa2e349343729170a50f036c0145285830e41ac0a95283982a04ec55a473d8e7a015a940c2b5056e011c0dd49cd939627342c750c98c1a2d0a13ec27d0d764322863c6e3218d49fe13d8028a4fb1b1c381485d8a720d5c42e881d02ee1f34321927b825600a293ac17724ea05e2100d07304020cf293cc36706c62ad293bc0430fb149c61b29270a4eb0104062527382f205dc0209112a4e30d8c5b7526f971e03245715229830e062403580e29d9b48a47e4429d86aa0a74766526d808a0f128b8c555071249340c381890dc601ac8b8526b803e054a934c0672161499e92692331d9d499614e833ca4c715541c48742a4c319642c7525f8ea632f2929c53524a549761c0833ca4b70e141264d71808635c292cc35710b9030e1aa8133018605ea525c60b1495072e2c786e903960bba351c6a310551ba636f86e90b1d495e1ab8176a3a31a448e850f586e643d225ec3db0979190e0078642a4331b2490c519986e64662925c53f20cd1b5e2db86d6a1e3015487851f1869247c2896c35d22593b0608e8ec08e6b0dbc39a51d386b2492a42dc06d10b53e4e2928f92a34f)) (q (ReplayFast.packedGroup 6 0x36da904c02d0b2648229d6c42721b94eae6c28d811b060fcc6c446c78e221c2c36353a98e221c2c33386691a0a1b1e11086c6a74f134c37753a587ca0fac6d353a39b6e0f7c68653a19a16370c1ef8db2a73f33d46c183df1b014e7626a8f64a7374e6c1f083e71b4d4e6e6dc83dd1b514e662ea8664a72f1c4438781a7074a16cc2c753958b7616f46c153939b7636ac1ef8d02a2b3165c2ca8db088ef107c2cd915908ed4e461a98724a71f016c3c24f6980ce3da252cd38f14e6184c52c538f8c1e183452d538d86a205ca9c5c2a922614e260c38318a0ab0d642969054a70f0df439f53858a9e0dec0c3522f881a48ba9c1c043043e06ec2b9928a8d6b0aac35a538180ca4602961d2c303ba075c71c537f817a092a93bc21f1d2943b610f92768b9317248764a7181e629c29bec389030d4d869b08bdca6f7075c7204b13884e082458953799c82075c72753779c721c5471a537586a23c9a9b9cbe50d5633429b8d3711c66394c0eb8e44a6e34dc40f181dd1ed54dc67bc81d91f7d4cc67fc8fb303ae3f628b5c3530e4516fe2df916a90630dec41852db84e24cc296ac3532545448e1c390808b9f173c1e74ec99f261aac8914dfb9bf63b2295fc311257d09f6188827c8c6b0d7431a517f821245fa90cc35125b5127e1ab921885070a0c24f44d980e61362852c36b2149466e1a3919aa3630d1c8d8415b80d6056a152c2a925aa0a929b7c191119912ee15a84bb05651c6e1a5871a83a306a40e8536d8a82150c29f8af6a6d716bc1e25369896e0ada9aec07307a94d362ee858ea4cb01141e04449889249927f2c1e703b23f1a726ce4b07ba39327efcfdf07be3f929a4c71d10de0da43e38394819f0cc419482b4809f013c067533f803e0044062532da4fa05da98dc51f0a3a30ba97fc5ad0c81443e88789ea8b47168c2d382b4a57b150427a527fa4fe0efa94ec5a507854a0e0c88a00a4ff0d5c097804502e549be1ab929d056e0ad40d3927ca4db02e4014520d8ae64832935c5ab077949962d5926c9f7b01a47b4c03d01153d8601e9296854b0a9493240d38e1a09e40694e279ed23ef47b081db03ce389a7decf6903d2077c7134f619c5207847b04f699ed23ef40eb81e31c4d3ef67de81d91ca13da67bb8f6903ba38c2916c57f094146ae290851f186d46861ab9167a0e649fc19e508f817a423a88dc86f2345446646a88bf234623b2887d1a313fd0b2e1b582caa203155c8808191033a27ca7bec01724d51b1629a8f8a8d731ae43624f7b9ef61cb47be510d86d20d9c57e510ba3d6459c8d251058f22083283bc36f068e1c249ae4f2b8c96471a76fc1f304693b0e74a91b91d2f44c41254bfda33241dc525423fa0ee1c7211dc271269d07ee0d88bba81e707ec880823b06a20df41b68bfd04760df41a881fb01d608fc079824f209a49bc95b911b091e3b7c9b481c326d903ce65e80eb047607ec1a8837d17fa08fc87480eb23c605448309371221606c47618f3101de03cc07b8e971c2201440478155088a103c79686751e5543a68988f8702e508fe38680e5245a08fc070910d21012ff61898bfca1a3468414a5061a6164a0a793c53502f12ff611d835117f9037e9a480df0b1d3b56035814e8d77315c95e8c5884ff007c13f8f268d3b0e24386835f20e643420fdc23b01d607ec76a42e787124acc8f18152853b0b9c34e41fb8476493476785d307121554075835125b61dd4969931b042e1aec14e81fa842f49341a892db071215540c382e325a61dd4767870d0d3a0cf4124821702e6478c8595057801e4bfa772ce912575037e87b802301bd37ee6fd81e926593b267648ee503ce37ea76ad31b04d5335e76e8ec903b63b924fac285067918d631a884d8d7e1c8a414c82916911a7608e869c905306c45e8469d8d3a0a1235dd31b04cd08ee6608199047519fe1b786d30d764414165461d8a66328a11dcc3f047644b411d867f05f247ac8d291db20fa0ab4350860502460284414884d221618749b8484d86a60de415691db23d61c2c18982a3067a14cc11f8ca3022e060a30ec1b10c3920a607582668cff0d4c1cd837b06ee0de49b6936923d6469489691db20fa1a84302910b0246028433f86c326e119fe138834723521e4c3d2934c8c3b0d1c8d5453190521cd211dc23b221d118e83090de847732f4298823b08c64dbc1278ba30c960be41bd831318364a8430e8c1b04e24daa30ec37313ea446466b4463847614c41278cbd0c3a4dcc76a904d0e8a4db499f864b08c6149c305884d21d219fc077831b20ad4dce3a2830f26da192c1b9904d267e118c30590e9109e0d242a48aa6a67f063456b461d997a08ec298824f0626413476a837b267e187418a8b648c3b0dec3a2861d062a2f2299fd04d0e8a0d249b98b87267e43a29b9d04d0e8a187464451198aa6061c0c48137018e0b2486b8236847714c41a78cbd07360dec9b7834f07360ddc1bd824f26da4da40e183050e8a08ec8b68fc28a6314c488c5371831a2a9a9b7c18d15f54db60c68a94a6d3063455a453186a24b6c2989368a6d70c545ef5369862a2f42298ccbd197e03ac1a882670a622d243a2860d050e01f40d88e89237238e2418c55310614d9e1838c3ea6cb076c738536386de1aea9b0c1b116ad144e78e91b922623e847c38512a6bf06c45a4535d8c96) (ReplayFast.packedGroup 6 0x1615f85b10b5a15e42c885c500120cbc28581a7000a374c6d68ddf0bce20dc41a908b21b64eec02f90631a8a357469a8047022e01ac014809502f1001615f85b10b2217141cf80090bee00146d58db10bce1a5441b88351056436c0d0805f20c636046ab8d2d04864a2a002c2bf0b621b3c22b83c70012144428a800509ba04dc367870b0e1a139427084e30e06320c6408c7518f60be47c1872f0e5a14942ad8d911bb637b441181e1094a136c0b540058b62164415f8009000a375c345872d1bb51a2e385870d19ce102e38a8dda800b17dc2e2839f0e1a179c41a90db1086017c83180050eb61a546b08d3900d6102c3688c830c9a10341178d092182178e0f08d8c881731dc1e5840d1a1100162e285e7106a436c0028784857f102c15f456d80fa294a15fc2bf0d22171c24642bf820e0afa202cc730c9631ba15fc0090a220cd49244105820a4922061c72d1a0d00261ec8009057e030c2d38405088e1bd49d0856d0eda03442f193a310a6341c3458d0510821bec684468b8e221c2c345863890831cb44204853857e0f6420284470ada030c004876d2746178c2d380d10dea4e84388870b07be36bc39688531b62215c31c8dad108319ac42048578cce1a2c4208dac90a71bec06148418e161c3438a85e919cd1db63b683e307be36a23b6cd0107b633ea2f1c3d91d3e030a2b6c2bf07b2101422380090186169c37a93a10e221c3c385870d034e33fc6d383e91b7203446df8dc50e5a15b42e8858f0df6482c4f48dc10e2a36f22b6c2bf07b210142238009018633fc9cf870103ba3652202c0c30bc6113c1ec8869080a15b22f1c5c7018503462e580d08b8f166428b850b0d8e43b422945998a2e142c226822b089515b619783390d9248c2061c0c3057e00241ec93931a0621a425c81631a850fce9d28cff07ba33ea19bc1df19ed030e15f83d9066e0f941ee80c319f50cde00482bf07b233fc1f58da701873a542278447018621a215fc33507e6018c28880650316019c00483d906760ce428a856d0b3216fc19b85a70dea0afc17b84dd049a171c1ed8d311b0a35648c48dca8b8f0cec19a824d0a22062c6c08d2d1aae46246d745bf805a111a19bd39b066d16662b680090b32169c2d9939b1b75166600492371b7a0fcc0338d8300c634bc2b68db9007a0f6428b850b0376081410f84511a3a111c21180f101264e6c6d38dbb006a1bd415f80a91b8636fc6e2876d046219b42fb88430b7d15b61ec886a87e700f41ec808c866f36ac1ed8dc680130f640048fb10ad900262e386d507b2178c6d5844710d248f40168dd30012166425b8dd6805b145c285923d24ee1142004c5e30daa171c6d585b307b20cdc690802d272e17546ea83f31ba617dc74a81a7269a361c0d08511074e142c38885170d36376443484a3088e106c2da844f050e081425b8dd70d2a1acc03f885310ae1d6c3b880090151178e2e383d907da178c2f281e903c2209c84e8d80904f0e9c1e387110a2e144428581a700963a542d9844f272e111c4348205269a1a6c14385d50836128c9d58d7d1b1e362c75191411b1a210434a923a8c3317dc33486188adf1b1c6d6456d8b8e1b541ec8d0319f6113c434856d0b2a1b24684456d8b8e33ec9cb85d51a0e0f6443484a3088e106c22782871d2a081436a8d03248615b42b788271a0219c425b8d090d66215c41f861910bd209e921856f0b8e33ec0d385b3269a33d41ec88690946113c14386d51a06209c42090eb03be1acc67b82ab1a11490e0d385c719f616cc9a68cf5272e17546838511074e142c38885170d36342c0d083d910d2128c9cb85b5089e0a1c25b8d090d2a1acc429875b0bee217e91e8d04904f4e5c2ea8d07088e106c74a82050daa340c1f98d05275245022e3c3a70e220cec28b870f0a220cd42858339034e171c1f58827269a1a6c2c785d510be01cc037806919e20bdc1268ced19ea342c9218d0690bf171c1f581a7104e4d341ec83e7266e33d40d0870f0e220e9c2c785d51a0e144428585170d36342c68085b50b2e0e747cd90a319e2130416381df19ee1bfc68486950db2217c41585f7274f1b1c6825337834e0e9c19d85170672145401e8fbd03760bd48c08121005202b4081809e904f171c1f383eb07b201347d88d008577365c0ef8d84809b16c42d685730b2e0e7419a83390576209c026807300ea01a46788cf51a0a342467685bd2796341c2fb8231266e342c37c82ed274d4cde0d08695058e15c43c381c68b8f1b542e38d0307b23ec60348fb08dab069c2d393368b8f0fa41ec8dc7278a1be46ec8f9b1ab64f1c8c28d8703420b1c2e393cb1baa4f2403790a309821bfc6eb859d073a041c36a84e309211b5634a868f1bb6374c39685f70da94f2e388870d0baa1a2432d53c99a66361c19d83351baa09341188b6ca78f1be419a8339213a0bda9e2c3d91f36366419a8339240e4f0e0ee8d86a74f1c3c38685d9274d481e8c2920710a14f060178140a69b1c4438783a726991a8e14886a30c294ef626b93bc8c0f181c001882aa77f1b4c622536990d212e49b453bd8e1e1c342ed82eb0ddd3a9e0238ea6a7770f7402b53b98b2e0fac8b153b78b2616546ef8dcd07e637029ccc7110e1a4e629dac6f91bb14cde388870f074e4cda9d9c043043e4ec607f91128d8f1a3c36353af8b2e)))) (q (q (q (ReplayFast.packedGroup 6 0x77c9c493bd006e33d2015c335001214446d09389277a00dc01541618b22001415f8d991bb215bc6818161277a4f0a0b0c56f1a0636640b08d5a8bc71a240b3459d800a0afc2ce8dd70de237622cec5910b3a164400285e30de236822f1c1e90ade1bc4685459d9b3e07a40ef8d090cc236322c8c0050dfe164437c8dea8b231bfc00282bf00121be46ec8db30b7645642b78d0b1bde16742f3883721164eec8b18d4b09463a9c2c8459d8cea1b1c05245918ade342c0ae8d62879719d46f740c38cea179a003d1590b764522002c3cb0186001433385c5057e0e7c00486ff081a19340038d031a12165c2f38837106a422c86d93bb00be33bc67890c51d4e128c2f14007800a030c1e5864d090a121c2e282bf0012001c86282a91f0e16442d6859d10ae20dc41a908b21b6458c02f84a31d4e3574904821f1a2516761548f870dfe171436783c70012144419a85151bae1a5430384dd1ab6017c26187df10321b640c3825d22024c2a003c00501860f2c32686ff057e00240038dd71a86167434a8057094a1f5487586ad1bb61c54368400780aa17140048597000e215a326c40d0dfe199c2e282bf001236ac67d91590bce20d486d884300be355c6db81e11b023e0c16f80710bae1b1c8588daf1b5a08bc396864c8c0f13ac75343cb8186001433385c5057e002428585150dfe0f2c6d58db122b2179c34a8837106a215486d805f1aae181c25184bf0d5a43142d68dad0e2a36da303c03719f63a9c0b18d3c87971bfc2e280090d1600dc1e585970c0e128c75388411a12215c41a90db1089215e33388538012179a422c5c521e121062cb86670b8a12942f3883521b643c467746078796165c333868b006e1bfc2e2839f0012142c28a85e3218a12fc3038d0919de090402b4607a2c6214c90b87ce8bc700242b985ad1f06181c2f18d088c0f165c34a85e7106e422c42a93b9107a0ec435686071a090f2e15f868b006e1bfc2e280090a1614546eb8d030b3a1a5442087cf0faa436c87583cb0982211442984bf218a16b46e98ddb0e2a1ab2429c4ef00fa12245264845894612947538d4290831674004805722c6350c2518ea68d170024161c511066a4e22061c68b000a030c33382bf0d12375415f8ddb1b32171439682c3006e340c0ee88411b0d0b0e6cc86cf078e144419a870d067214546ad84dd05e2130c1618c1690830afc3638dd30b3600bc00488410fb61f74845884521ba1934213822f27063482420c32f0a16418c699885b02f1030e34580050cce17140048597018621042f38837106a422c86d884300be355401b8cf7005e07843638689248235f46cd8d9d084e193468c822f2705210633385c500120cbc28581df03d2179c41a90db1086017c2b78cf119ea4e9c3448d070c9a08bc9c18178818721040f4856f0d12030c68648419b461cb43448d9c8adf00242888335081a15ba345c2bf1b56364c0f481df19f63604330c40d021e3da2015c02b1af915be01b938880c307a46ce402b83c233da002c005057e1c2c386802b00c236ac6ea86c71ba6059c6c3856f081a340c330868b0dfe375c38a8ce709da13946708cdb0e9e1b4c62e8313183d1a2e3458d868cc3103468186610e2a375c37f868b83ba3662330c40d1a061c2c386866103ba366437f8dd709da4a94275875719a6318403e84a5062a29dc6a1825b1f0d19863a6874b09da29c462c847d04b632822b7cdd300120cbc385870d0ade1984642874d0e9630a463e84e3213231e43698bfe8cc3002428b850b0e1a1d14306860b167a31a410f84528adf002419783350e161c346418c810e921c546138dd70dfe0e6a030c02b000a01846d7856f0d8e37722b7c5970b8a002419a86750bce20dc41a908b21b6017c6af80371a0e0f2c017920909824374692841b0086043410f826d018a44c43b4830f1ef9059e388870d048a4b62030c5c500121c4438680e710f6196c11785d700c220d40b38d810b2e179c33a86c71b11059e2e2800902ce179c33a81e11d424e9a030c06102cf165c2c9856e80c3002486d805f0cc217140b3806103be07840e385c90da63a8428b850b0e161c3467d8cf70d8e35c437f8d0508a633ac98b84271955059e0048d811aa600dc67a86c71ae2362468b86750482482201bc03d02cd00ae00282bf1bb637a46db86c71bc61c3443d8009005635c4693842724821f3c86d805f1aca00dc34592b91b211a2e0f08d0d02cf043c43040378e221c3c00a803d1f8a34340f08d90805700ac01a81bb043e349a002c167000a19a433786c71bc5001615f80050ae6059c2e286cf0012142c385870d0a2a00dc8ac87030bce20dc84590c5097e1a2c3968c8319ce33442768ce30eaa317c18a8be526e604a46a4468b9bda36dc9dd8d4c806f0f1c15f80050ae6059c36786450bbe171400487110e160ac437f868b1b6e35342cb80370bce20dc41a908b21b6437402f841b1aca18e40388de3084e349c91792c68d17002419783350e161c343968c8319ce13b467187550736317a26dcd9b03d234120b3c2bf1bb6059c6eb86d10e5a19ac34541679bb61cb4004870d05621bfc6a18d990d8e374c3358c83081a059c6814005800a069c38787110b1e005426d81ba8da31b1c6e944db865e142c10f8178800b0afc2d6800509b619a43358dda89b70afc6e9866f1bc5) (ReplayFast.packedGroup 6 0x2a42b981b502ce372c2fb86690dae20dc14886170e2a37420b3c6d51b8e165c004816701df20dc845810b01dd059e2de87110e1a179c33381e10cba34041288069010d02a636a8dc70b7a06842cb839d074e002438885170e1e144428581a70d3643142c78dcf1a82175434a8057209e372a048c0051b721b546e381a70b624d3437f82ba80ab00146dc86d51b8e166400480551a3e02a46e48da90b2e042c84588370122365c36b8dcb018707a40ef8d0122ca3612054c7110e164bfa048cda90b2e042c84588370df2373c6e885b9018501560028db90daa371c6d480090456010c8988dc903760a1c2d88dcd00aa0aa46a080070cea374202ac0051b721b546e385990821001e2cb80570e7a422c2b48112800b00142cc8055000e059c6e38597012237341e980a9057e347c0219131037610441548d4127761f3c84590db106e16ec004870d276634c48318dcb08aa21ea208cd9703d2058468042bf800a166402a800702ce371c04883d3015237242cb85bb00121c44386810b211620dc15f8f870552365c0ef8d850dae12f46e542bf8b2e042c8458837084e3734285870b0a2a350425f84a51682325430685e68153081402a8005000e059c6e38597001237240548dcb0bee19a410f8d1f084e0a96408810a8153001c00280a901df087c68f40a9800e00146e4820500aa059c6e3859700121c443868035084e042c3e984bd0ee236140f08d01057e34c404980ef015102462cb80090e221c342d883d31ae2372468f842702161f4c41f82a5040a18646e584bd1b0a07840ef8090854b16c40dd9205007a365c0f48d00812334040488d9682cf00142cc83d30b4e001c02a800500121c4438781a71b92059c6e585c10bee0a942c785cd0ba2373c6c2841121da347a208c1a10b360e7c08587cf0eb61a5437d8dcc854b001c0028dc900aa169c2cc8d711a3e109c4c441678d0e1c442e5870d0cb5001e00487110e1e1c340d38411000e169c2e5859d0b1d016e388870b0d0218e2003c41100aa016c20f842102ce199c002859900120f4c6e98d231ae24ecc2d88d35000e4e3a0b3c0050b321c343458d2310f635c202dc41100aa00142cc805b054a1a2c6e981671b0e166c004870d10f63e7c6b887db1a42422c08542a5800a016c2cc8c8b00b600142cc868b0cee19ec6f1405b800a16641e9805b0cce104402a80050b320024388870d097a11c42c882a52766345c0f082bf19d50a9619d83351a52343c0ef821f1a560a9489845918b2e16ec8a4938e88e31c2c6e98ddb1a4235c42d88dd70e2a323202dc667082201540028599078e0024388870b0e1a016c23884bd0b22374c6ed8d331b0e166c08582470f9e436c2e484c10cca174c6ec805f1ab616b437f82bf1bae104c38a8c668b5b361c19a83391b320bbc0ee8d0302063b922c8c0550012185225ec2450bae1992238c00501e316641e9405b80b603c425e441180aa00142cc80090e221c2c0d385910822199c2388ddd045616b43208d250842181c6ea86158b761f8a303c70f08ee17a431144778be225e2238c4110b220154004859b083e11c4683802f21ba422c41b86070b4e00bc33380091ae237a469280f90ab211da303cdd50b763c02238c055083e10443338591000a166400485170a22142c28a86071baa0afc857938f0fba1fe407b84708c0f199c00487110e1e069c2d386148823164400280550b32181c6ea85a70d16377420f859b00121c2c6b88d25006a042c3e987710822341c07c86611a6e3c0c6c581dd1b3a0f240b18d468cc3024c6458c8d0c1a02a2208c5a71ae2349428b85110a1614547ae8205082242bc07880930151104608184111ec1181e02a8591000a16643458ddd083e19dc6454591800a01542cc86070cc216443458dd30ce2322c002859900aa0f1c3038661001216443458dd30ce231bc209842102c2348a356c0fd25551a2e388870b26951986002859907a600142cc80550c0e1a4a326c4211311181e00487110e1e069c2d386070b1e25f44c4841f084217c4388870b0c7235c469146078b4e0024388870b0bd218e42c88d711a4610842f68c628b23107c3368c8a80ab00142cc80090e221c3c385870d034e01546d585a70c0e36b431c86811b5e36dc2c8858f0b9a17ac6d9872d18e5181e02a8dab000a36a4388870d0c0e199c33692151b5d181e02a8dab0b4e00146d4859900121c4438781a70c2a108c30346159916318c4c485eb0b1d181e6b88d1a8b3b196c2c8c5f112f901560028da90b3200242dd80551a5a4e3c3f0883b07a63c046d643d38e221c2c2d682210c81015602a8d9303d20afc67d40558b76178400283c700121c3415f8cfb082601540f087851b021f8403683d30062090c41d8db31b5e2dfc639864b0e5a4ebc2f342bf807a1f020b0c21f02120552085c035275900de20f84211a8a08ac688402b821605e2002c005081a16740b085950b76164415f8009258e1b1c26d87150cea179c41b88350522422c42a90db005633dc67d81df277633d46778047006e18542b2856b040a1abc14381b6806f002420d842719d6087c086885b263a33b443190631a0d00ae2ce81610b2a164400481e903c2364c6be802f2412437468c841b043e043442d931d1a56218c8318d9c800b16740b086a10b22001415f802b0e060024288833503d2)) (q (ReplayFast.packedGroup 6 0x1c6e38d430ade058c6814005800a000a003c00308ae00160168ed709d616fa001c0050006177403a8e872139000e00380050daa000c02684570b3200240d380371b56361c017859b083e068486e87cf007a07746cc86ff1bae016c6ea80570b86015202dc3a70e221c3c385870d0baa163c332887b04b2102c52d40579a66361c19d833500c2375202acdab0b360e7402a8dd50bee1d6c34a93b480ab091c9cc403d800a1b54001804d08ae166407a80f91a664ecc6904037800600dc0f08d80806f0134003800300124f04845883703c207a46be8f010b721be46c74007800a1b5400180371ba6001c01ac1e11b11001e01b8005000e030c6ee4007806e36b402680050daa374c33881a7007a36249a685b11bbe01d48c285dd217e00d42108d230086002410f81b721260a1c26a84d3108e0aa4003403d806e001436a8dd303c2000a01ac04d08ae166401a83d31b5900d600286d5009a115c2cc8055000600bc026859721b2422c41b80050006013422b8599001207a40f083d31b36362437c807510c602946ee85b90ce2179a002c04d08ae1664002803507a636f201ac0051b4e00d46dd804d00060024388870d2782422c0f088371b0612f436b8dbe806b000c0028da7005e013422b85990012069c2d380351b7a166c20f90dd0fa620fc02b820500b636fc01e86791b89016e336914080af00146d3804d006a36f420f8003005e00242cd90dd0f9e169c1ce87110e1e069c7c287d9002a163c2e880ed1b0637040ee82ab1b2900f6388870f0b96163c23b8994806b001436a8da70b4e013422b859900121c44387870d034e08ac345805b1a3a36fc2108dc508ee163c2e685eb241e370a001c003000a1b5467f8f5d040a369c2d3804d08ae166400487110e1a069c1e98d711b7a34742cd841f02161f4c41f80350cce19b407740358e221c3c8a08dbf0b961a1c4ca858e8007013400280031b4e33fc6dd803d006e36f40348d1d0eee1f4c3b88035000a00dc6de8067272a015a01acd1d006a107c07d8087020634bc04980a680d3013422b859902c1015e02680051b4e00240344037809a115c0784003809a115c2cc800300ae0f4c6824007800e00da02bc03d0012144419a83fd05ea4e2202ac3d31ba5000e001803d0fed000e02a83a7009a0024388870f034e340c6838cfb0b2619dc2ea839d083e163c2d88d09020a33ac0688f01106e20d484588490282015c1d8800319de1a8c2b5811319ea087c89882a9066d044e2ea918500ea0af484984c109a61b6468540d181a2340a082c6770b261ddc84588370bce03462de8cf5018701d44314055809a002402a8d0319f616dc0618ceb00d301a43bb40c3809a33ec20f864508ae1664004833b066a35c49d9857319da318c272909300ea33d4030c24d2421015602a806081230ff41604069a11601a2030c061007a06ec10f803d037608142c9804d0012024468d842301531b5c41c8618812300f40dd82050b6e164c0268009083e18641488069906e3c02030c03d009a19b42fb80091b56166c20f8055037635c410282a51a4101560348573103501360028055009a01840488dbb0152340a048c5a70daa33fc20780d1021e04146df4061809a0154061800500121c44387850b0e1614540d380611b4e36ec1ce859b0b4e02441e486ff1a7e12fc6e08057094a1f3c076858f13861c546e240ed8b6a172c2e685d11b7e370c6c185f70d2a06843ad4091800a02442f680051b2a030c0d3870f0e22169c2c780150fb2009c01190f7000a369c0ee8d830b8e3c0c6b881d11a5e3474128842701da227a048ce9f1b2a17440ee8d8280c301540048511066a0fdc7cd9388809b013402a8061000a02442b78cfe812302a49e58d0680c3013402a800500c236fc0f085e31b05018602680550186002403086ff2796379404886751bd102462c9809103c2362a048d185057a0b846f385b90d2a179c41a884907ee1b64260885080c3013402a93cb00c1013602a8091036a059c2db80c30cd20134089908b07ee07a406185930012144419a8d93005e042c9208d1908364ecc92441138b6e19a42c980090225013606185930012044c67d80c30b260024845810b19d601346b84091836a059c2db80c30cd2164c00481d3106e422c37f8091057633ec684810b00ae33ac1208cee85771bfc84580c30b2600240f08d811b1a042c02b8d171a76090610f938a83a7030c2c98852836b059c2db80c30cd2164c00280091b4e33fc0da82410012042c68e821f0d6a44c46e082a900ae34fa0dac1e91b29059e00280a9021e1034082c03d0c8a002419d83351ed24a5c6c18d2f049a08c45bf40a98012144419a80a8809b0fdc02640c3800a030c3638dbc81df48546df40c38daa1b4436380c31a0a002426d81e11b120fdc2ee8f830585030e1fc810f1f7902a61fc81051f7902461fb909c80ab166402a83d31b91015602a8da9000a36e436a8dc70b2e00240488dcb01de1b5a048c0911b2e00146dc86d50186371a048c0051b721b546e380911b9a01541028da919d2002438280a91b0a461403a82bd05c2373c0b388631b95059e2dc86950b2e0e742fb86690dae44cc41b88350e621cbc148908b1056212430c86170346000c0d286d9083a109438b81d3107902a60028db90daa371c0488dcd00aa08146d485970012) (ReplayFast.packedGroup 6 0x18615f81611f0203bc21983a7003a00541d280231dfa102c1bc824f0ed2031437f80610e0248842ae847920d205041f9897f13021d144c2440b9dfa0afc0b089ad01de10cc4dd801d0046038c34c840b0046007407180ef1366248445288db0e8a0324778440b8c96248215fc16106a23e0408685610a22426412a801d004e005401181d10af23e046b881090b0213b420885f3072e389a0b0c26104ba0584834855d1f02005401180c500c2161c12b8203003a0d440bb802707522e048e881d1057e0e5c00e8015010e389a15fc015004e1da48bb84e9026905867c080150046144412e8561021a11fc06240ef8b0e16042058455134e03e42528455134e14bc15f906908161584242816101dd12f62448560857f258422a89a701f226ec29e84bd0c8a1d241b4873710fe21bc22a89a70a9e157425e8713031e03ec446914f057e4462269c525092604a476444bd88aa269c01384e90ad626ca0b0c455134e102c1d3801d002a0e94342848901120fca0a0c161028111de081800088ab102c23b8569097a19140a684550aca066c2a0889f09a6225c28f84da87970d7c1e5456b8c36328a061c0c312a915962b285698816067413089608acf262422c897c8acb229423b851588c2262226ec3a7003a00541d285f1010e104a26dc369020a1cda25ec40b029a12f2269c8970e9e22e225fc9810e8e261225ec5870b02129612b866488ef102c160c2c108e3066c452444d9cc61134737406981b201a222ac40b029a26ea11fc23f23850afe1d483a5057d11361ee8e8281db03b44ee89190c1e266a205d2dd01f2102a223d00b20420f7481a4445a3ee47d21f9c3f327250afe29c82be8817269c1e3c027003a102c2aa83c6885b06744b0442581b21dd2205c40b033a4dba20ec3a9074a115c225804a881710040a6837d23c6009c00e814f08161c34208c587004e162c011835104aa0e6c12d8315081f080c4fa440b8b0e16043729135062643bc17944018322066c4464241874e0e94120900707ba0fe61f28e5a87a71bd49264241874e0e947fe8057203105360a68240878f0b9c9be4241804e00741e391b702a609049be88da8483065c12043c78aaa0f1a1e5c61b0c390f260d88000878f09040cb88da87630e248f1424192c209844528241032a236a120c02304810eb629c90688757469431892d50a760d7c011826124a90aae8479129055509062aa8240866f18c48d242ed8c5e4692161c53b06be469495182c285b70d7486642c38c6249520a6d1e307120532126c24d1fbe39420a6c3a7004e00741d586ed0aa21b8c0a684dc85830ea41d2853909060afe05e844c857718f48e542b78c62472a155c63d23490a961af817a836b0d340da42938a72475a148ca4b0c1621d43f8842c851f09e41c18732849b39341f283eb1fb9090627e83892451074e1a490711f2506d613c830f056d064e13c830f06ee0bb20b3c37b06d9058683483a51b6e000c1978339004e00540b084a3094a353409a82b5000635ec2c0801d02cd05861d280031af6007400a83ab02c212fc2758193005624cc1478da30e02376c0f3808d1a1900ae1d38dc5074a36dc197801d002a0f6c9d18dd1005602220c9c0031af60cbc19c82b50e0246046ed81e71a1905860018d7b065e0ce42c0801d02c224fc15a816786221c046ed915703b636420b0c0031af6009c00a8287052604d46a6414187520eac6f6851882271a24767410b87064afa082c77d0ab503ee0c68199119903e6297803c81eb1d244c040f1917225dc1d483ab032614642a788f281df12144be40ed81da2654309891481db182c306890081a30dec77640c392b60ebc4b240a98b0e16042bc858b015227344e9874513ad02a6054874b0e8e2772054c9e30ea227a2053c44520f901d62228227018901a61c2818880c314ac8ff405b803a0054046405787d6399202ac1a3034a1d82026c8010951012e4c4845f135900f6386854d20d100de2f8808a806b0b6c3e8402f8ae615f431e402d86961834290871c80130d4492940078bf24cf431c40058a5a4e42001c003089e0cbc19c8007000a10049b44007800e000c2d983a500121c4438780351f8a00bc01b8dcb005a1b5c91e8dc8805b00dc0038003089e0aac6e6802f272e00d42ed8dcf0b2a1a54143883710aa1acc251802d1dad00de0178003272e00d438883a50e1e16cc7e2844f055616d4143804b0012484c2008869094600dc6ee8de91bca164c38a86750bce43ec2b3403780061004223841b0096484c0179397006a176c2da8e95040a002401b80a50796164c30c88390bcd00de0048003089e0aac38883a50e1e16cc01a8fc5272e176c0259213080215bc01b8447083600bc74a82050e1a00f46f68de30b2a02a201ec66f0e5a320c241856c806f1c2c3868d0d1a16341c98b872d190900be0019397006a174401740358006113c155923d0e0200bc01b8401088e106c01a886b00064e5c2da8e95040a002468693a71a124c6438a85930bce20e42b240358006113c15586f90e0200bc01b8401247a0be40039397075a00d42ef83c7276e07846c48d8b1b2219ac413403580061c04017923d006a000c22782ab0e0200bc01b86890802002401e870b1b22363438a8675190100f638081e1005d00de00180071b0a16fc20381e11a0100be00185b3218a))) (q (q (ReplayFast.packedGroup 6 0x5dc7b8920105ba061c04a801486bb0d7490f8635211a189c0dd44a58dca4942248c06f214511e61258fa100a111d6249853f098d11c629584810ac1017e02f84c30fad11260228449078a11562d78728889717ec04c8418802b00547974009802a0022216c0151061107600a932c88230054937440d802a459a205c0152341101600a927c8807005435c4401802a4c0a1f9c0150ac5072e00a81ca878f005493043b5802a49ea1d6c01510b90eae00a92868403005410043a9802a494a1d3c0150c9d0e9600a86e8829300540a4433b802a47a215fc0150d950aee00a86bc851b005484a40ad802a02b20adc01502b5090600a90f883a300547e241bb802a163a014c015005105862a886e30e7505361f090ad271d050625c84748203463c22883be81fb124c2928ec881f7012425c813481f310145bf4067820203ec6e280f9000635ec288833503b6079c6c88d0d076a023c033810f011a37440c4913f07c24e2207dc0031af603f46ed81db01f504066ed80fd8e0203e207dd09d1b2103e66d180031af603e40f18d0c81f303e40878da3000635ec19d8517065e142c19c80fb2592075c6a682b31b220a348bf80672472349c2018de3045a114c5898db681f3000c96480fd1b46000c6bd810122fe48e407c40fd9b46000c6bd80fd0203075c6c840fd9ba20cd419c917f01fa376c1f083e71b8a36dc8ba920681fb349c6e880031af60cec28b832f0a1648e46f1822d08a208242118b3e81f7000c6bd80fd1b46078c0eb80fa81fb000c6bd80fd1a1a079c3808dda81fb0cbc285808f021205e207dcd0d1f32364207ccde31ba2000c6bd833b0a2e0cbc28584511a4e08b42118209166503d608d906b01e30ca40bb40ed86fa4c1a057d07500a102060d8820e807b0054057926c8057005405a9052804f3bd470181571c29008e008913c803b20043f74015837600ac00e83a7004e00541d280f50046157c2ae8081007a41a419c832f000613b427480ed07e61bec38082b50299008e00e802301f603c444b818d119903c601180fb0a5e00ac030801d01f203c407a8749057503ee030854f0a5e41a207ac027002a476c5679055026903b6011898501ea2552015c0ed134e14bc00e802301f6225c0c7888d0a9e41a4276802b113503ee07689a70a5e008c0cc80fb0a9e41a427680ed134e14bc011802b12a9007600e81ba8187154c034401d803a153c0b084e9004e0054297905d20d20cd416e810101fa050200ec023048205842718967119a04ec013801d029e13a41ec85870af200541d2852f229e417447d80bd12b6030c0e886411e96184c4b8424182c213a42c38579004e00541d2852f229e417405e81d10c820aec120818f11c2235445f83af0c264052120c4e903a20aec07c82408577063c47642418e9226ea114c54d0e750746013856a82c305840ddc0ed134d0586013801509da13a418c854f0a5e453c82e9069017a0cd49d882dc82830e9c1d2816081db008c21640618a1614442b040238046096c45280610336269a025c3770095038e18790b6815315048cc40a78e8e468a025c30f0451008e2c3857900460eac29d82bb004614ec8e5804b014e008e0768015003a46b4071804b08f6022429c80a906a215e401380230282095c0e881bb1c4e0c540a6c13502ed05060718691009503b6071826100c2269c0548015004603142008351004e00540b381352719038e076801501c602a401383510a7205dc527813481c703b48d68061015205041d6853906a2161c013801d002a008c10180e302ee04d40a68553232249740a9414d8802269a076c0ed00c2012c24785870af218ec054804b004e007400a8023021e095408681bb03a24e349b88315026902a602580a90a6a043484140a9815214d41a8802324e902a68d6804b00c202a4275849081df493c0ec81e71fa502a629a9083235a05048348061134e161c00e802304ae080c200835106f6154c90c92cb01173b0419e4081803a0054206808880b70df4840404b80c2269c23891ad00c2269c0258567009616042bc83a7003a00541d2805b015203bc80d90090be60984045808107be39ca077c0a90b0e48d2054c5870af202a432083ab0c7902a602d804b074e0e9480d9009205e0f740408579004e007400a802304aa07440dd8ecc810325e447e80150046031475b889a80b7020402580ef0c0a1a4c054805b0481020602585810af217cc3028411002a15e40dd8051003a009c011825703a2012c130808b00c2269c0a682bf075212fc040870126f102a647e89790c1e25fa025c5870af2102c31e91a50816012c03085870af218f44d380ed20760f1c05444118df645aa205c26109b90ea612b90b9058339e40ec8fca809701844d3804b0a2a2292025c061134e098402542bf913e22d430988908283144415f84570a161c2c3868061134e26ec4d989070a821d1c290855b104221bc38d86a102810afe38585870af2142c1d283a9057e112c31d80610582269a15fc70b0b0e15e400a83a50046190415f80c5081636b46e4864d1a45102e385840a857f01844d38261057d102e4d989890c26241a15fc5870e1615e4320850b083a03b46e440618a5e0182113c3e107da39620b0c76d1b7233fc1f48da680c3058415f806108163e0411382668817161c2bc8379049e1da431d86ff0009) (ReplayFast.packedGroup 6 0x23940cb91ad12d51a663068699235a25b2062c0c513951ca60d481a71fb23ecc0ec8e888d33273c0cb88e88c331a640ed90351d761864821469983521a62352c1d71fa51a8e7f98fc303b63dfa34dc6a511751a667ec8fcb1d621866104842311fd177e0d481a71fb63ed40ec8e8a8b830d2c8d18613217916c61048eb08ac7014475684231f650e5e0d481a70d1a03be077924f1ede07847d540df81be25ac3a8896c81bf1d543ab89d8819317049844087810e27943a589d8810f1d443a389de806f228404380c90ac6095c01b818d118100de2ef80c906a22284043856304ae426446381c30b6203241a880870b1a15ec2c482570b06037c0d481a71d8e34a401b9073072e3b722efc18d114100de0d48013003607940f181d71dc200dc6fc45638192021c12b837b004248a4288835120e50d3e29090c31f2503262ef88a08113153c30c9228810f26a40438089135d021e450819912ba021c1a7834d0732022406485890af618ec0d481a70d324cc2064c751004e158a043c6a30192021c83946998c1a240a064c6a30b1a15ec2c4837b0b060de406f837d06ee1a6c45080c9031a06a44638699118103260d4895311de249c06481c31dc51a8e45080890b12160c2bd81a90b1a1d143a880f30daa0e6c1bb837d06f60de44a988ef0d46037c06481c3060a3b7236ac315004d021e0d480130036364436a81d9010e3432391c54f0e3711fc2b0471786b608b22e0c5c112e61d1c4b642e98e9e29da172c2e905ca0cf2388d33f19451c3e2c2863c8b6716cc86246df8dbe0a041784705801a428a04cc09908723e72374c35f0e45136e0c281830a0a136a21fc43f086a12c428c42d5802200340a9412185be0b5409046d989064dfa0e5c3110395059e1a6816680af0f9c02b45b985fe4b6a054c74b015115e601d8860897f16e425f444b802215e2071c37701c50a3e188828e887b10f422546d78006353a36ac0031af500b63a8802c8da30dac82d428b868e0a2a365d2d325091b1e18f9332858b1c2416246bd9efa4ad20e5c37f039510761ab841c8d730dac79546b586964a52359d25924fd1abe140869e8d530df48f14587a2a2161c3ba468b835606b4386868a8d4b065c48746a3924a248c3a289268d3716242c1837d21f91a6632581c31fb51a2e1be833c833f0d4c0cf42ab8b720ca40cfc0890b1215ec155408991420224327819f13451a0617d827126b102264ae80eb00420224330d2d506a614ec15b92748113193c04485b90cc20de41be83610a76065447788c111ca1504325874b08d61c9c427466181d6158a2f3c6610bce25aa330c7570e9625ca32ed2352349196e2508f8e8cb312c408f464fa0aa009a044c70b011119362c4857b2252413431c46318d521a942b846278412240a311c6650d25187624491868c3315348f04617833a273a30ac27120f1181e2a087368bf71c240f9864b058917ae37c924c8bcf1d3c4ef45c18eaa1d3c4f242a58a760a922dfc745233116ee0e182c887ab059448b89110c1623fa148c917121e1d44488416582ca2764307899682cb184c3068992818b273c306890e81130dec1a99072804f004c00d84ed011a13a40098025026a138c04487010dea031477a802702be059470040898036160c044857b09d2004c012813509da0f0c27183d50352069c1488153270a0c640418e270df215b42dd85bf1256251471189408b7725344e28e2313790a4604481a9034e0c4c71340c58352006c01281ad029e4bdc0a940898bbe17042c48013004a1634010852f12ba063c27484e3026a12840bb832f011222c447482930c0d02262978013004a13a409a817706b60cfc82e80a109da138c14885eb0112224c2f388c2811314bc0bb835b0036160c1ea857b00260f0c012905d004217ec45788a701122264062812908fe16ea2fdc52f02ee0cbc2c680250942162401082930bf6181e2a78f8e8bf7237446888e30bdb184c8f845eb911e22ec2f3c54f0bcd0a463a9829111ea2424269890c8523183414882931126229c8f888aa852318343a98291061217ac7c98a4b131517ae43a88790f2a1f2c990832107290a4649d892f126a116c1d782908bcf14bc2718013004a16342748561026a12842e385e3865e05da2efc19912b917362c485830e7e173439d45c98bbe17244d745df92da25ac3a289728bb706c47d942cd8da60b322e6c3870cbd17263a4875313bd171e2c480210aba45ba2e0c4e9004a328a2dfc08302520c2c7038e051c060f743808e0a8b7716ec2df8f0f07d23c222dfc3df07c63c2a2ddce071c0a0f6c70445b98e160d7c83945b191ae032448e45ad846224722d3c013004a14e482e42cd84e20b322cec61f0b3a1d04282850f211a0cb4301459d86520ccc84685090c05166e52c8a0b1422182c509459988d62b92045c37b0a9e4b4c9c286990e160d4c77e839b105e022a2cbc7070a4a1ef227fc42b09fe12a22cac54f08e1164e1c282dc8b230e1406c81828b1f1b8432c91228b170e142b3458781aa00522b7c3510a5e3dc42b781768b03062496983a88af3007c00c84108adf4e1428a86988adb15349c345698aa21cea2b3c54f05ba00540c345658a9a039a2b1c0f31159145e39285050e7e41cc1d3446d87c211b487387848a2b0254020801489bb062426dc32902f112fe296854f06be)) (q (ReplayFast.packedGroup 6 0x1efc2a289c88b2f0e741d1839f0fce200425481230252058c92b83ef12611636297854f09d21c2c83e91db2402415409a858ba34a10f407a458989d21624291870907460e842c587fd11b205b42a487be8b1714bc291839d074612a40919257031e04a44624589831e237a2c3c489019115ae83e933f0ad515ee0c7857a8b0708a40b090908af715ec83e80a111b212fc1c283810712199c20d84ed0b06453c24680c88b070e742c189831252246c22d860f068646a494d87968b071d3448f894b120a07cc325860f068646a4162878e8af726c4276839d0742182c3a98527068a292c43a87f10af610a22c0c705077d15ee22d897a8943128440584c68adf21d43f884308ad3202c3ff84a88acf14ac39145518a8e05b41d183a10b2e1542265c3a3073e1b4c2654551901613ca28ac95f0d52268227dc95923ba2252279c3a3073e04ec26344afa6b622a2256c4ad09e612ba273c2e1048a1d0a25ecff31d0607747e944b3896640441ef902689670fac1f2900489430e841d187bc88db00ac790809e8883153c19d8186885b1104935441d8a5e187207ac0f50a310fce85d83f28807100c63f875119091016013813501623c9a0dec0470379100e3a5874518f9100689491dd005e46921f9d2630ad20542009c0130b0d0f1e009851486bb004c1ae43b58026162a1d6c0130acd0eae00985808753004c2b7402b802600aa01ec0130079005600980148013004c00443a7802610b21d2c01308390e5e0098404871b004c201433b8026100215fc01307e5072e00981ca8577004c1e342ab80260ed2148c01307590a3600983aa8377004c1d441ab80260e9a0d4c013074905260098148834f004c19d415b80260afa07dc013057503a6009828c815b004c05640878026056a01bc0130d2d00a600981ba804f004c01440258a0a061a010c37320b1006e2a7852d0979004e01b808704be16242bd801300360084012868f004e0aac320808d006e042408185a70a720ee428784dc804f021c012868f0042009c064c54f0e5d009e0d38087004a1a340d48e27072e00843418ecf006e098406486ff23d5009601080fb010e00dc013877502064cac0124027804e03ec0438037021e1a440124027804e03ec0d48fc901f6009c0d48037010e09844ae89b71fb215643a489a30c9e26ba013c0fb01d200dc063808704b216242c180210eea1994013829103ae076c7fa8701207d03a607d81a9034e03a49b88701004903a607d8037034e040c76981d703b63b9c3808eea804f06a40d38f6b1da60a447d640258352069c2084021804200dc0438261004e489a010c2ab006e021c12c801b004203a412f85890af61a3c3208025017a0442012c037021215ec2c482ab010e097c32080130036009429c829303560e348c084e720b910468f383d587aa3f340ec8e7a87ab079c0ed8e4485671a348d242ab810e47ac01b825f0b1206a40d3907d23ba042432e86ff1c4d03ee07d82398c0a46920d5c037010e09844ae40fb8356181401b808704c2097c15980fb04720aac1ea87550c2d0f564b6861312ad03ee0438037004a120c847937f05260d5c07d42b38c0a009e0438037091209642c485830a5e461c33286930026006c01080270df61c042084239939e08e448742ab806e021c130825f11ee1d5448b42398c2626420d5c605006e021c13082590cce16242c181a9034e06ac11c86650d121a1c077810302121dd415580511ede3eac76d856300b20acc7ca895d11ae065c23642b38b06006c40d42ab806e069c0d480ef02061dd4084808704c2097c30c84fb244d08e601b808704be069c7da85df0212189c75f41ab835600dc08182ab02121814043825f034e0acc749823912050ace01b808704be06a414885b112050aae0d481a71ede3b6c148c037010e09642d641ab834e06a4077870102c903161ab908e810f00dc2c485830af606a40d380870356095412d865f1352031415580ef0bbe18ec2f9872907aa19b423e819f85820142062c5890b0600dc0d582550cbe096c043857b0206067c31d80c50352412477785ad1fb1031601b81ab04b615ec2c4819f0c76042408783d505221144287856105660dec06242b3806e043c14881ab04b6067c1ea81090af6162431d84510a1e1584081818901890a4601b81ab04b6067c1ea81030a0a14ac97280c484733bbc1048eda835706ac4ae41ad884a09920d5c19d134606ac297854d0e1a00dc00980250ac204342e38871096641720d5d34512ba00dc0d6818f11ae06ac13241ad8c9a1a6a0d5c1a90356036492d40df83e608e2043c0df0b0615ec0d4801b035a069c14882ab010e13b401386d50be60d3415991811c4d0a462f3864f0b91037e15580370b12160c00d81a70042037c12a825b0cbe10cc86a8ecf05221544074868b069a0e64250810f000206c449b44a18af6162431d81a9034e1a6206fc0250b1a037c2a685cd0dc613a425087310e1a00dc2af85c68e631534397c52f0ac1179e2c485830af616342f3896913aa1d344e64087810e16242c1857b0b1a27544e787451399037e2c485830af6163406f8969139e1d4c4e647179d6a3fbc2118ff8888b47d4222903507d639e234dc1ab034e02ec38b4699818a4dc20b2d2c31f863dfc0ec8e56818b031448b89110d36182c47b91ad11fd031606281650d32) (ReplayFast.packedGroup 6 0x721cec35b21fd0c762a983ef030a131c26e40a793420c740c8819b114614841ce83a1235a0e8c9c680a1017602d405343a3a35a14841ce83a10746028402080bb014f02ac1d388d3117a184c2b780a68747420c46c85350a0a1d1c1bd80d125a603541cb84ae863b1d1c0c889a10e560e8c18e819d0336232c49688950aa60d5c24e908f12b20f340bc81730a1204bc27943cd8a42028405d844911f10e8e1d1819d12c50e8e27089a0803b00244d0808908ba146c4d884db03221504384819b111646b4469851f003a41f405091db073a0e8c1d091eb234a0f343028db50861007683e80a123b6048c2ac91eb003a1b0446f44f387de12840c481490666027a26dc55301a20dec83e91db09970f1c0c344c781560522044c00913721454044819d134912be49c831d133d118e23191a2893b12740a2812b2319129e329816088631efc3f5843089430fbc26d4469894e438c8364449873a0e8430984310fe221d48d180a70eaa25d21f7c0d701aa009a1cfc385051a060a18ec5250af5064e01283810a6a060c0c481430a1e00ac2368474804b035c8fc400988ba0c741f784f306a204ec09b800902ee14d42a888de801304ec46c813702760094004837b2322061c28280ff210500961a881310082237c0bc837b0049002609b813b027a00248c8819b111500260c98009133d064e09b801900de01b4031839f026a064c4a7439f82ba0e741cf84b91cb10c961bd8351234a44b4330882f04ce0cf408c828c863b117429f83ef07460e7c263880b032212bc28d88d906f6486417c831d23d6469489686b123b641f4350860502460284567893d2336242a18ec19111b2486417c84c5063a1d1c4e0846924b211244a1431d873e0e8c29f84c710161e8c4f389c70e0e14843a8853524b212844f09193128e0c74192825d02460a540d8891a895f0fbc22e8191073e0e8c29f84c70ece208c440880b10de1fb41ce83a1033606742b4907d014212bc27d851f0b9210c2257c4cb235a12ba265c39f074614fc26387671102169c4c688d3113a41f48ed80ab01d21a7406b91f90995169e83e80a10a760e7c1d1853f098e202c3f6839d0742147c39384308ad30e741d0856911be23ac465888b0a6a14848d686c52106234c45e80a10c2610c22b4c53f0ad2258c4b7889524b21484362892d0ab623e41a4845723461c744ac8605211e02f42038329232e06222b4c53f0b4e156c2b4899e8b4f147c29085b08ad30ff42aa853521060d4488188a30d8a46b401580d723f2132c22f82610b8d132e4ce8735129112b6203877488eb03a48bc44498a8a0dbc369813d09960bfc1389172880f035c2d343fd86a20dec1d543c586be14ec22482a500920f341e285ab0dd10fd619d924687df11741f784a3098202241ce839f095a0fd46d284ef07fa101c67c43f58946130404484ef07de12b41cf83f5080f14741ce83a3073e05740b1856908e90fd61fa840719f912b628e85450e120e741d185df09421ff425645c98c0a225405d91a511f2184c4b7455186f600948c943ef87de23644dc84c50a371174279c19d12bd13160b38216895b055c254445d81122692215c1c3059d0fbe2a384f30aa2202c3ff8089073a06444e891db024647ac35084ac81130fbc04489b8803b0e741d183a10039022604484298ada0df437c876887df10a429584c508ba02242e684ed073a0e8c1d49193235a048c21588cf111612a41f7880288570224214852b2326048c26285c90b9a0e741d1816d0bbe1ff42544429898a172422e80890b9a10a428d842b07521544469442b898a02242e6839d074610ac3f788010a5e467c8c9442b88ba02241ce83a1205210aa28dc089073a0e844cc8f8107520284475842b02da177c3f544298b92117404480050d423bf430285450b9a0e741d1839f0742129c3fe88031012177c3f884c702da10a409b938511a513162e685250a4602244d8898723ba0ea4451818d11b111a68d9895088bb173422e85251362022400286a106a6115c22e851b0ac2153c2e6852309e2138c276839d2326048c25687fd101211a44c784f311a511a68ee92a3114611a44d5445d89da25ec22b845d230e26e422b845d0b9215842a7853d011217341ce83a3073e464c1a88123213212a43fe88090bbe13140b686d31191117629589870112116c22e89ab04c2228a2efc3a307421c242a287be8b9b13a44cf45c989c626822e3c9db2346244a00ec5230856007425445b1933246b445940898112257a250c3a3073e12822d3c0d501d20a4a044c5a709d202242e385b1031e234a2d8c52f0b6213b405e829323e611c22e3c0c90b63022424089868b5b011433145a78332228a234c46912f50fbe3f483ee8b130f3c8518573001a0f021dac35b212e02c40bb80bf076915ee1ce83a31f261aac87240898b1202242bd818f11e115ee04485890a5e15ec4f0854f0ac2066424488b681130224297854d0e1a138c2bd841b236e063c4738ecf0712165e8a986cb1efa3e72044c54d09c646dc044818f083a06644454089883a0e248a98f7d01110fbe1ce839f00fe0fba2c4c4e30af613a42c48597137e06642c388a88b2f1624064858909d2163429785230a9e1c2420d84ed073a0e8c1cf83a108ae165c3f7842b014221c47b881230ebe0ca425481870ffa4e748028da50e92))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ce2a983fd23fa136c02384b286b3136c3e7854109b6066c1ac81f90b36299422f90f486b315042a983fd23fa136c28f80470c3a0d62326c64d0fad10be28f88050f8610ba3ebc19115d119360cd819102920d443df87d70c9a1d2c8d291eb23b641f432086050d86426409180a122522aa460691bb15091f5e2a0851f0c3a064457287bf82921f743eb81f90f7d1f763eb84c68fb7066c4fc47d784c20522230c45f08c2288a3eac7470e962e9a3e9c61319cd1f46654875119551f3e3a5874719851f06182842a84770dcc384823a8f7f0d441bd855325ca0ff482b911302ce061c88b81728f7b2c0c8d18a888f0b182c3078a868efb0cc4975472788c21c9a3b8c19115351a5e08380d08cbb1d5c3aa8ca68bb31d145fe459d8cba290a273c38709cd11ae3a98770855f11ac34b42a1855e0a8215dc59d05750dbe2be85d8859b0dbc16646c18d82434a2e2c3670b89132e1a684ca8d5b018c35646d187121b42166c13d059911661b2836906ce2a6a1accc0d19862f4c30a8cb082930674616814908b2139461040fb86b203ec39247779882117c61647718c164d5a0a4c19d02911db61a190de88c70d14231476b869620ca0a4c1490b15022629a8553011202d426e431d988630ec5f68615176d052618e83b10336052452183b1188a138402385410ecb310c61d834f176d052618e8624808f154c24e8047016a02ac1f7814903091d8638386ab05fe09c40948500808f154c24e875d094205241f78046863b0c742c5c19115810c7638585530a7641f490086270b160c72388d07d06be14ec3ad93010a6607e4388475d86ae04bc0b9475b8aa61c2c8d2853b20fa480421e80f506391d0e0c88abe8e7b30d43a58c388e672d743058b5e8e632994510864b14d10a963258c40837f06745208a4714924af4504409f94aa184c506404783120ccc04f84dc808706fc023804305491cbe388907c8e53294c3a38a508e4f29d422f8a5c8e4714148a5471983222b72111d1cf2162088c38144038aae100c640874719051a9602886a51c9e07647dd46a583c64dea351c747194d12f635186a503be07947b7421d897a087472b81e11f85075e028871903ca075c7e347199fd2076c7dd46a58d4a3eaa14fc573053d1c3e54d874715311c16533875514851ba661b8747187118963128c448dcf129c21880288dc71d543a78cc68dc3290c3ab8a648d831b043ab874f0eaa339a36dc75519851b56620874b18891b0636087470e963172360cc5f0ea2318235fcbef17d60ebc5f445c586d20d8c55d405f8b8a017a357d0350cd240ea34bca6508be29522ffc35b02ed02762ff809d0831180e3018028843b087425e446b88d6118464542a180060a821fcd00700ae0fe47fe44b38d2e2f5a226c4b308991a6e3258c8a813f142404f469989361a7a34bcc1119661854663468b86664b4c12046618aa60e140c48187028a0a3232ec461185903b68b691cf01d9195632a90c68c9f06444ff464d8e8e1d2c57f4641832227f231dc19113d907e60fc84c7833606444fc4497832227da129c19113dd08b622f8a6483f3154c8fe835b209a131c1c281f90312061c06d8497029202fc96881732096011c285822d067a094c7c48f28898f189c0cd84c68c6b18d453b875114e918d63a3874b14e5131e26386a914d1131e26d8a67209a09745108a5506e6299432584c68c6328dc30a8a2c8c4f066c0ce8a428c2b0bfc30a42e98c4e1d54174462794921d1c52346258e8e310a30ec0a908be041230cc2a31e521ba42bb870e8c2f006400681348bb306ac329805a857714ec15d4119803e04646f04325a40214ec8c9870b26b6186c1928ca3022e46422cec6550b3a478428291450dc21b6c2ec815b0c49179e31a81aa8bb306ac891456b959e15aa15fc5d918a21d2c62a42bb86ba0e1c1af870b0c360afc8f591a50d6e1afc01782bb040244d41518285267e0a9215fc35f23d618cc15f86b70bcd0d7631a835d243e179e15d86e12245177e3ab8cb68bb31d5c3a78cdc8b9b15dc85542c58c9607cc162886c8b93179463545c78a4a149c64843bb8776092a2d8caa50d562baa2c2d12f1059008632580208ad31614142400b801615a210ec1e91c91085610a821d0679169e28292728b0b15fc2c2865f24c515ee0478e268ae314949ab40098ae200221dac52f07690e7e1cf819914c1002600486308ae300243b2456f801220522b4c009102d1546004857080170024005451b80121d721cfc39f15c2063453045179db21d7c438451586ae11021cfc39f075230f227bc86f0e0e4d5c38c84f70515141e060847489f709c4165439f89f632d2059d085103a440c059833b073d13ee0cd8a6089e71d1c3aa8c5489970df41b644c78a821d445e244afa39242c40389190888314bc7b88177008202561c08441012a0b7224bd1db078e41f215bc53b056d0b462ec909307ae01bc16844958e0617bc3578028871b0e3438185ef092e00a222ec70b2602474c1ac86c30a0e1414314861f0a2e06ac198869f0e76194c0ad44498dce1b7401444318ca216721fdc37b0aa6132c06843cd8ed61a021d3c33b0305062e2a9814903150e8e713825f1d290e8605980c1004d029e015907c80270e2400940898aa6125429a8185031213740a4833507f500760f9802080130024044845d014e) (ReplayFast.packedGroup 6 0x2ec3b840e3a466197c2eb80e2875715541c492910ee90c7627e9170846f0c3c23740a78336029c11b869d046e10bc52180a7046e1dd406a8149075610bc2aa838925a6454c3868ecf013a09248db82d50d96102c29a831c885f131405342378756162c05384cb014e08dc04b856a846f0524053842f0a7e064422f863f09f208dc1a8853f032213d457f860f2132054455c813d1ebd13e628f8a8714f21ef4542445f84c227e2217ca6109960644540826115e6183c22f809715ea468c43988771002201428f855b085e13e4050938d26ea048c57585b109550486090802a8ecb04f409d89f086df469429d93910b520dbc0d3409784c20d441be870d234a476c83e8255234e10048b0809700b60cf416c8a1c87571f0c1d58a43014e4b441aa8191017605cc0098ac087571f0c0c880a702920d6c3b2839f145227cc1c485550d3a0eac52387d189a629123b2c1490d8a44a412f8777187a14fc3b247c3814e132c053825d0322052489d825b14c214fc262851f0806094c4ff87bd88be430c9934771a2a61dd416a808702e511861b584608ed744dc7c540a7833a029a236c0d900d200942c885050a1e050c23683a4848302ec1ad92d1209605cc012850b0256090492e422d868206c499183230529029e053822d0b3516ee88b933b026908b6053822d093f066c5344461860a16ea116c0a7033608b40c8856b20fa02c419289f8845b08b40a4839f093e059c0a4839f03361184388c351213228e2230c7350b7221fc502911b146108b60a4839f093e066c2a0851f04ba1184116855b049e1c42393c6d315791c4640f90510e6a1c44187921888c3066c12e85410a3e08b42ad824f103e41442308a25015229ca230c82110de207c828846114464c9c50b4711981a02a450c449f833606441a8854113fe127c88789eb10da21d427a861320a21e5422f873513fa27c41bb871104a60c3c1cd47118696066c26989fb04ae4dd425980a12351127e28f81910336150424f855b08be09744fe449f903e414412e824f13fa02a4259404b8096038c038814e88c302a4532410586a64262053c49f014e31140a4810523661f3c65d82550a7e3314388907d01422d3c3078b9308c20d1c30d8bd68e23117c5a784f5198d04160a4825526da147c3b5845f0ab6208443787910ee2064412d8105151241f430781f3014208441a3861b155904160c887bc814f127c28f81490a820414053872708be30f42ad881f20a21c42393cc0d18a21cd436985b9027a22045de876724b2419c62540a7820a150424f851f0b1600943bb8c410ab6207c410905110de02a45bb859104a2050c0538726820b150424f851f029246cc3e1845f020a156c40f905101521cd412a8b6c820b05248d9849f04aa1f0c22f85410a3e04140548b8c8f9f0dec05d8f8b271a141496990b3030d1f0e6068cb70e6a1b4c2dc813d11021d9c9258cb124b22f4a3b5c1911601127e1308c450292098461e87bf23f6096412f849f0f9e1f0a24fc3810ed6147c5bb8b2718861c9c0f98613069613d42e0887310ea06bc0d888010f2a2edc1088357093e0c4413c82b5084230ec3508f248f9f186c5f685b9176d1f0e39392cd17d91efe130858a8cab0d7c32a476b8e160d7c0d383cb23b615f408c47279886468c59347118e6a2fb232ac61b0a66445c8ed46358a7e32ea2cec36906ce2b7224bc02d167d06fe13083588293155c24b81bf0b3a052438883b10d81052624b84db0d5216740a484970aa601a40df819b0c69167639381f9037e052432a859d0c4f066c2b582e88b3b095c0a441bf837e1c9c35486268b37066c521448f8c1e31720dfc19d0e4e05240df82af04ae16720dfc497029219840cd872703f2155c0df848f240218fc2cd903a837f125c0a4866103361c9c0fc920104ae06fa397c54118891c9e24b855300d2052224dc49b24391a6e500874713fd1a5e50a874b1421193651e874714751906542861315fd125e24b84c68c774d6c358872e8c6306443184497833a064424b46318c621d3c3ab8b008c632b243a58acc8c3b1d3c3ab8cc4892f2b0412a814885171e8c3c8828b236108de22f8ae482930524354823688c3117c217879723510d3e1b591c6846f05241a78461046e06440cd8a8f143e136c02382610aa647f45c48b610faa0ff45b58615170911861a781490322066c56e8a5d09b6011c130855323fa32ac5e587d107fa301c30a8c96846f0d3c0a4823706b247f42a9819b09b60ff452d8a570e8e059c31843598336125a11bc359069e052411b87470e96136c1308ca6846f0d640a480d1018e47f41b98541069e098434d873711061e7c12d82372256070c58f4359869e0644568434f82921efc1ac834f175206440cd8a9b144e136c023855323fa2eac5b483fd16e61d4430a8b9a869f0d643df8149069e12cc23081f90a82066c5118a0309b61d2c27a8a248967066c31d434f86b21efc0a484b30c3a154c3a5845f0a820ff402384db17222e2c1a78b628c3b06441ac8a908967064454b855309b647f41fe80470faa2e9c5b88b970c2a2d9a201c557221219021acc1490f7e066c326837b0aa6136c969818701a20ff40a283590ab218d490c869702ce00ac081938d216a139426a870107f2100a1acc1490f7e19341ac84db033612cc0fc8a7714ea1c9c50a87310ed5)) (q (ReplayFast.packedGroup 6 0x7368a980250eea050c01581bf8eba0fba06fc0a701be038e0ce874281bf02a4099835701a6037c18786e5226a073430080e281bf037c099c0a9014e05240ce819106b22b545508abf012e098456d8ad909a62b4c362937514fa0284040c60d005a44bc04040df815205242ab827c8153029c64781bf014e05242a080a903fe0abc06f819d18622fac2dc827f23b62ed42498133185d037e05381bf03fe0abc0548541033a06440cd8c35157e290483e9201070244a407480ab0eee2c9498d833b0ab6060c2c8881f018e2dd43cc80de857f029c61642af8e9e1cf20ffc0a903fe0dec8ed907d24024d6c896861b0c76445c07f818283ff06fc053814903fe0abc15f874b03222b6215fc541014e064415f42af83222b520ffc105015315040df80a7029207fc0ce819103360abc61891ab157e30dc52080a917d61cd42dc813d0da622045da876724b2419c61740a9986a15040748c2f0eee134c2ad8bb5103e11b482880a916e90abe0538c8d05ae029c0df819b03fe150429082db066e0abc2ad882110de00b41278a0a866f14842a08a1f0b7e221440282af0ab50b6e12d825505b602a45c142db90fe21bc24b42d7814e06fc64542bf95621cd42dc813d0da62204550876724b2419c56942a18c9619f20ffc74b0d4506fe0ff81bf0a3a029c5678c8683ff06fc29081fe84ff1cd409e872683ff029c64641bf814e09fc0df80a702921d3c3a3819b05ae14ec1af872503fe0b6c35082a126022b3c15b856b176a30bc23a9351057e2faa150c0a7037e1d3c15042d78dd2098452d42bf859a1edc40341bf814e06fc13fc19d033630e41308a5c837f06fc30d8149014e06740ff827f066e15ac23a826117d616e45da427f83220674053827e856f0adc130856a837f067405381bf187232ac16b8bcb02ce0afa16bc149014e327c2698c9702920afc12e91b304c21f5215fc0a70e3106fe05382bf185a059c0df42bf814e05240cd81ff057e0b5c5da826114590b5e2dc82d717d6098451b42d7a36630dc52084d301d230ba15fc0a70543064413fc1bf157d07fe1cf8261186105ee15081ff004d029e0ce80a70a3e05240bd827f05ae11bc34e853b06be46948f582bf260214cc30286a10336476c83e92010246445c0508c410e962f046268a49092612ac894859110062cc45be8795068e46a2237c2d7014e13f40bd8c4105af09fc0bd837b08de1c2c1a99219225a46948f591db20fa48042d493b10c7a060c2fe833d05ae0a8a237c27f02f6029c262819284ff05ec28f814904fe11bc1af91a523d61a842d485ed032244048ed8ac52252048c53d863d0bf2186c2999135153e2b0c557834726a20bfc138918a8bdb0df424c913b0c7516be011911689330df4358809688df09fc0bd80a708de126427ec751188512660bd827f188211be053814906fa0d440c8819b073611bc18a831309fa1d444ff8aab1572096c12a813d0f0a2a1c24c8a9889fb0524053819106a20e6c1898151062a11bc57f84031552303412d813d0c7e2a14874861303623cb2147cac90ea22b2a085d13502164a34147446f95e61d4457a427f82f6029c23784fd0c6209fc05391a50c0a0d7c0c891db20fa2a2409180a10c36426455691bb0b5d13f6053817b0c62029c0a4827f09fa147c3a591eb0d420d7c0c8861b26b62aa457793510ffa1eb484c82cd0b5d13f60c884fc88df05ec13f80a70bda14ec7c5846e8bdb14ec3a58f8b080516be55b874b157513f6579874b15ed11861a6909884ff029c0c9c1930e961d44663419399861d1c662417b832605ec34e819302f609fc92686cf1d9e13f42aa83890e1a147c0a4877522a64b4c04e813725660c7417386cb1efa0b5408e842f0a6a0924205833d067e11842d787fd176e310c2d88c3a8b5f20249258c3a88c32de45958c5317722fc4623836b03e61d8213fc261063905ee3df91010f7e064c1b7819b0322155c12e89eb04ae27b40a48a6113fe132c0bd861304a627c409e849883a309c4230417b86a20df438686e5226a0c4c12e81d1226e1944329827f071a008c0a78135263a05ea0e8c37d0dca44d48db83130ca2194c34386890a1a0bcc36f838d092a42fc8b281d109de16bc209450186fa1b9484c8313266913d609e813b155d09f6372913504fa0c443288653071a13ba0c9c0a709ea1ef42f687c309ea1ef42f680a70326189a1b0c13d0da6419a0c9c19309ea1ef42f680a702921894385835f034e47ac56791db24020f2c2be86a1024619542c8811906c22edc62287090a3e1f743b8834717da30ec2808b768ee31dc4843877c8fbb2cac5f88c4716f20d1c280c2ff0a0112660f98271068e06c423091050f5d064e27a87bd032615ac23ac1a70afa0d7c385838104b2476c0ddc1190795064e3de84f50bda189405340e9804a064c06a81bb08ea03a419580b500560cec24c45ed814e05241a8826102ce42641cf856b0faa066c32685ed027a14fc3a386d3146229b416687d7a10e419a2f6ca3314ee28542f68a6e8fab0d441bd853526ea49cc35e81828f87186c31247bd89ea162c0538191033609842b5869a8a0309c40f985008efb2c6c59486d3027a492a3b8cb1b059a2c422ebc77d23a513d619b84f48b631aac9a844f989e6314a27ac0a704ba1892237c19b2505029e0ce80a688bf03fc83e442f86b6) (ReplayFast.packedGroup 6 0x3de21a1c0f5010e328401d809104320bde1a183c9063102460438091062e0fcc17b848a887b31640c78afa85ef1b941c391e3210244dc12284eb02f205d4195861722420bda1f9c09107e6040c8f28d6f086200021f9c3170dca0e1c1f94431864e10140c781b1165910160d88a8287e7420412381108793394c0b1815d1e0e3cfc27284eb0b5d0d0e7f88feb07da394a039c073029d0246132808781221a1c12f8f850d22021c12c803b0be217a489a816117660c640e783cf06861a949b882231692082475781d91be5088e71483e31ee50246043825904be02442438689021e088c7d081b9036e15cc00690a1226a2ecc126831885370f947b94223a26a2ecc18c8e27217e088c12641d795ae063c619409184b2097c1f9808700761014081825f0cce1a4c329916501d62f440488bb3060e1bb41e48b2c8123075c66b8b490362024414d440b85360142202c08700761a4c08880311c4d021e18b80870d1244d21ffcb7b18b207cc2e0408784b2097c04383f3836e35bc1ecc00f001a1d8a1b0cbdf162e2f245b284631775021e18b838304be1b9489a86ed226e021c1a1c10310520002043c111006205d40bc832b05ee008c04342cd814a3e8c8998fae854701448f384231d363a940f08df0853f003c91542258c2632fa110c6930dfa1bdc2f485ef21021cec19883330a1a143c34f8602807703d401d822104a2097c14f8317044a458428e4225844208942828178844303d401d863f0d0644d418b403b81ea03ac166825104be088414f82190076488c2d083d90c7217e489a8161039e41840a88f331e823a6479181d91c2a040c1ff8ec522fa3cea01dc0f5059a097c14f86c500750866185830d177500ee12882250076430430b81728077088410c82250e1a389c081810f064e05cc1858617007602342029117214e0e0c272800120c20a8c799433b868a0c2428f42cd81ea18fc906868304b21a348dc913502c24a240e7815120c23ccc79182a383b63cf214dcf77029a3dca14cc0ff0ee9092e0e182d281eb44a430d80f4843715141b040298a6e18bc39086b725460ca4319843103564b8401440cd9f423a5a065cd6f08ed002e06680cb001500de8cb824b006e1cfa07ac0f504c2086a11cc545059a1b4c09e87d6834f187c314815b0892126a07ac29b04360bb48f58acf0d4203d45968b1716462d0c5a98341061209c4094852305321ea43f9935116aa1d6c08cc18f150503d610d8259043647ac35091a50c0a0bb4567853b05361c2c08c869d0eb6476c83e83cb087a048c05080f50a7a069c5dd8b6517922f645ed91ed0a4611bc8f741a786be069c5f98c5b189e04f429941a7868e069c15186810f4208e43d682cd17390a8e5b78c13180a30548f6852308de4d420d3c347174a16fc60e4119864e086c8d2861f159e47ac021835f05361c2c0d3838b23b60a8c08c833d067604d20d3d1eb034e469430f85a90356129c32983f320c20c5c5d981b11e450c9e2058bba8537086c130821b04b230fc10d91eb08ea476c83e86a1024602840c78a9515062a9c18681b1068608e414d421b997a086c193831506a61ac436185d688bf117c0b4815f1c41117e72a815d1e81086e19391ad04350a2e145879a84370c9c12a8327020a0c9c22f837b06a6086a22fc627064e0d4c22f8a83154e2a5456b8afd068e07cc30781b1041a1e3c3cc86b921322ad222fc6270bce117c19391db24024d6c88b8617221642c460581390c323ce2313c499064d14ce36982cd0f6a203429990671891179e2f38cc08c33070c5c745fd974a070c60e421b8e16476c83e8619043646921d3c381074d17b629b93008bcf192c5c7445f820a0c9e1938c3e8817063c55343cd872a437c1b48ba4864f0d7c8478c89197a2d2422f83cd0c1e0d0c2058cc10e9a0c9c0618c0b0bce32d2193c74d20fa02846058b8f06060c9a2f3c3030a61117e205838101d2186c651814308be060a205c18f15c50f36205841b0c360d7c34e91eb221614cc3508161031e2bc455a8aa715da148c09483cd26a1102e20d910b22690c9e1a1840a80870d7c29d91af00850b2e1388709214a0c9c39687b1059516fe340823983e61e9c3ca82390421165e02884231ef115ae3c090d7225514d60d88bc885a715241b9813f0da64d8c16988830646427a298c3690a61147e293917a8a3b0e0c8834497860245ea0d2c38703490d768b09134834b0d7428291df0e7e195c2f341a3834606943dc446f8fe61e5a235d2cd234510be86f87c50f321eb436842d7894a0b5a205c40b235108fe325823e881748943b64359836202ba19dc00f04050cde1ab9257025600ac0bc408b89c6022a150c37305410b5e76783b10a5e0b5a16dc52708d50b5e2aa83890e1a165a0ffc65d1859037e3ce87b10f81025e04b80a7026607fa04bc09701be02a405381490266038c157c70d07121554217915325a61dd47be82d5081609247674133812e132c0544097812e029c09981ff833a066c5204133815213140994097815207fc34e81ff0152029c04b80e283ff037c054870d014e052415783890aaa1dd40ce84c503fe14d4365809d1d9d0abe06f80a7029205440ce819115aa2ac45508adb157e09f430a826115a62b64362863f14fa18347af427d827a04ec55840df81524acc06f41ff986230dc5da84d3185d))) (q (q (ReplayFast.packedGroup 6 0x47f4000414b836235cc1a381d516f6316c5f992e3029507560d88d751ae64ce409280871f2e45b4052872d1f5907067198fa308220f9485f8f90805706c407a866701d60144349864503d207d40ea8381036201441a380f525de184c2118ce517464ba41b9878f0f323b7c89581c1018e00941518183028600aa0facfa3082242fc0188f91029a3b4a0f4d16d08220754089c34703624ce497780790c26359c0898ce483bb03d412f8261015e0d1c0d882590c0a483409381bd18662dec62c81f3041a1e5443a906d0d5603a462441bd81ea32fc3a4814781d247f466791f119b1049e1a381b1039e04945bd8c5b17e64b8c0f981c31ace0b2a092c34703624ce403c8d691ace021c3a481139746052c60d4087868e2e940438c1c80f317f43a492a08013097c03c8f850d1a1a44004825904c203d40a3821906c23fe47bf8fef03622d0c38b841f0be217bc9328fe28123020c714407984c2097c0488079162e0c1c596407984c2024407a8259006a01e45e840918122097c6b781470012096413080f506c24d7c7bf409184c20864004825f04b2051c07a826106c24d7c7bf8f75043901e60d88347060e30cc5bd8c5b18b22b1c71d81f30e12184c0b687bb041a0a243ca929e80bf389c7bb8e29012242fc14d805a80b306f4612400984be2d2401a825f04c2096402f81090206043c0a380f505f20d840ef910d16320e543e4878d1ade01e40d881ef03d616f407a825f04c2096417c81b103be0e543e387a30f2200242b181d6801306840d88605045a083476d8127024a0c8c0fb81f5087a01640048296815f02bc596405f8e020964130825f006a07740a3811305be3dd47cb90bf038203d417c836103be0af402f41df965a06c40f4405f85f20d848868b19072a1f243c68b49036207ac04186ff1f2a3ee4798805f1f6d044e0a3825903ba42fc08981cf22da42c42b9800d0d26121c18c83c108990776089825904be00d40a381dd1f4206e40db85730aea00340ef862283d32cb41ff8c3283bf121c850844d06310776077814784c200d407a8c3f028e10f20eac2cd1865052e0f982ca82270964130825f006a03d4347920d022642fc860800d0296075420985ab2489075618c90650889052e8dc860501ea41040a581d503b9052e27584e5029507768328b2d06b230920eac0af037a06c404180511c620f8471641bd98fe1d2463e417186563bca0a5c327087a051c9a98c4e828f063c97e411384be03d4130803523724c3c07740afa61a2d6201ac0af006a0584089915301ea051c12d84250c7e32843ba814b1f0a3c0c9b8414b81da024494585730371051e01a83d3006a0584089817104a202bc8a981bd028e052c0ea886324c5052e01a915302c2044c0578171037a051c0a58219035a0e243868e27089e085414e92631d5609342098c6c837b09440b0915307121c341d98e27042a047414e8568835b041c3ba4171806a058408981ac82c3040c3ba4113806a4cac926811304be0a648a980af1ece0e8c7138f8722f20f5c20984d709dd04863418ece815f17ac01a405b967231f43098c64807700ec0ed81e71c8d00ee7e781d91cfd00d601d825b006a35bc081810f1052016a01ac03b04b602bc7c2803501ea098431f8ca104aa4dc42e881cf25161402076c47501da077c0f48e4481db3f340ee8e7a8123024407681e303ca39ea076ce5303ce3fc2057c03501ea00ec130825b194218fc12a8829012206e47c385730aea197c86a8505232502467bc8fa303d238ca01ac7010069016e3548000806b03d401d825b04aa09844148399194218fc01a8d6f0206043c00086ed01da1aa40a8906100023cdc0ed8f56806b0df43868091006a10440dc81b70ae615d4007865f04060b6402d40358e1a3e5c01a805b0c0243ca048c70d256e0f548f381b9036e15dc2ba800f0022103a01dc091007603d410c812121da02bc128863f19421c041f940af8076024405741218122086401d8109021a03d405782510c7e3284898816105ee0c5c07f870d047a09140e484e71ec614340b8812082c310c48f340af81760992048c1bd0076097c89882590212043407a80af0d1a1a1c2f885e9226a058418c8bb3039e0f3c1e486a5079e2d240488535044502be0de803b04be44c412c8109021a03d41e886930ca2194c20486e5071a1c0c71390bf10c600349b5841306322d241268445015e0e4c0fd4409a2da389a1e8c683241a44d40e78e26859b184c62c41bd8076097c89886670212043439580f5062e0af437291350d0e1a0c21e81d7086201440de86131506063c59641bd9f4638cc37f83ed059902461128b48810f07cc13887ba80770244043803b01ea147c21e81d70c1606f41288f85086208643808f78837b021c0eb851f01ea10f4305809100760f4410c82651d660d6c3628173037a185c85c9371021e10242108fea87a31bdc132876b062d0f267298feb07c63f9a048c08701220864128803b01ea11241ad86c502e6185c28f843d03ae182c7f88eb30bca0c6423b83c9010a0f4485883830b7511de10c8ff11f7e11dc0ed810f1ef23fac227842188423f8228fcc57031e2be223bc21908eb3fc472981e11f7d112604883170dca1daa1a1cbdf0c162f7202fc69500bd0246043821901ea328401d809108920d0c1e4848a889308646b783f38862) (ReplayFast.packedGroup 6 0x2d2430682930246017c1ca831f06d24ce483c805a80bf1f1c3c887a3045901661a08ce319aa0da429881d3183203a466540558056099201bc007209a00ac003803706820c8418f838f06ce2a0c57c84050c1a08343c987a5052a048c1494037860e04640038539006a0d041ca87c70f461e44015851f0c1a02f40ba8123045900d607a8cbf24be00ae5e88c3f04be2d2407a8cbf00aa00d40158036809f101c044403781ea097c58c817d04b2001c2418667083603ac18381b1079a1f143e387c90f321e443c6803706ca07cc974820d0142181423c8cc108e61fd43b9804f00be302a027c1f30362070c11d823303d605bc027403784b203d412f8b19060e0f343e3886f1f262e945ca803701d22dba01bc531006d01560188035000e120c02c805500bf0e0405e80e926fe0a4c8cb86430092061c00a818880ab001c241825f00b203343a4870701ea0964015805503e60d940d8830716323074138805f0e2a470418b8d6a80bf06c418381d51ef101663a480f504b200ac02a81f30362097c58c8035000e120c333860523720834028878f0f261e643c5814700b1016e0748cce80b31d2438380f500aa07cc1b281b1060e03ac03c8087024a08cc0f690bf029a35b202ad2e7174500d661f80f5197e097c5a483070056443401a870704b203d412f8b19079a1f243c687c70f221f143cc80070906199c20d80eb036201640f992e909ee028430286090c2211e402d8ae302da01549a7827308e61fe42b7405b838a08d42db81ec80b309645c7403789c22e7201ac0f5197e4a64015cbd1006a001c01b802b187d00de241825f22a60584926812126563d9c06680ee805700ac01a825f006e2d243768383000e120c12f80cd060e03d458c81b11efe032c02c876d0f8e1e4497480a1232e1cfc3a082e10d0e03ba02cc259031e2a5201bc02b060e097c01a935f000e120c12f80cd062e3dfa01ad367000e120c12f80350c0a033407a8059165a31640d8871500be0e248a9829902c249349958ecf1ece174c328803700b64dda02fc0f518b21c1c12c8b7b04be2cb40f983470362001c563816d06e24704138809117e5016607a805904be2d640d880350e56001c241825f0c0a03340288667083603ac3ac88890ff611ca02cc0070906097c01a8605019a1c5402c838922a60a640b0924d26563b3c7b385d30ca200dc01dc03b1c6a016e7d381e11ed9016601a87150e0e03d412f8b19000e120c30280cd04b2016c302848316162a540d8805900be2dba02dcb49000e016c048c48300bf46dc05e919680b707cc0d8836501ea097c58c80070906033412c805b156a070c13891c11ad6359c8b6822080b7097c0f9836501ea2c640b691c104e2302a02cc36702da181413891c1040e423c05e83291d3a465c3798ea8806b0864015803504be2d2201ac0070906097c066825901d606c40288f79006a1bb406582210cce1a1c0fa4035800e120c12f80cd062e3de2015c0070c421a0c31581ab21020026194908e800f00ac003825b1691001e02c8009006a03d410c800717be2f245dd8be1068a149c1a19348800f002410c802b00b200d407a800704a232845ac8b4316b62cb41a4805e800f00241328059006a016c10c80911ff2024410c80f5000e4d047fd4091843203d418b8091006232241a485270e3a21b443c90510f960f345bd8c5718b64ac49a14091887a075c1a485270e3a21b443c90510f960f345bd8c5718b64714563405b843203d435d8341079a1f1c43780311f26016c3628c9280b7182c7c986c5199500ae02c8009006a03d4102863f1942016c12a802b01222f7c5e48b6517ba2f841a582a12345024607a8205194218fc2ed402b8372447c9a0802a80b703d41028ca10c7e08647fc831700b63ecc0d88bdf17922eec5f0913900bf149c9a4405b9f0e3e146b78f1f20863a240ac81e11ebe0b7c7ec4059801200d407a86c104b6095431f8ca101ce4d040158fad26c201640d8931516b101669978bde80573e146b78f75207e3a140f08fd48013097c02d825f006a098412c800900563e14343868d0d2203d482080af0be217a49b381b100a203d402c92f100be040c048859702123a72081c1b1068e03d497885e10dee020c0f787890f22040c7d681bd264a0292081c61308464ba45d1405fa5e2049c0e7861302263162015c25f0056016e5a48bd104be098412c803519120d1c07a81df060e0f343e3886f01ea468c65f403181ea32fa015c261043203d401a826125e2410412f80af068e096401580311f4246e489881b91e3a06dc6b78f750ae615d4381800d01da184c6728ba303e60704375866521261a4c126848700b500c601580f5006a0984978904104be02bc1a381b1001209646b5814b0c0a184c6728ba306e607cc1658c1b0062040c08781e88063199c07a80eb1c4e017c85f848708161a4c0188dfa829700ac07a803504c2097c05790410362002412c8f79241a049c0de8c3e805703d401a826125e2410412f80af001209640158fa1237206e40db8d6f0ae615d40068225029507065d1837318364a841658d15084e35fa0a5c0f50cca1a4c24380592142020c7348e7b07ba397a015c0f504c24bc412f80af044a077407a825f04c202bc0d88259029600ac243810f03820162015c1dd01ea097c13080af03620964015810303d3)) (q (ReplayFast.packedGroup 6 0x65e4ff89f113da27ac1a481c3027a35440cb41d380120c740049100834f0bf427d40e3a2623e1c0ba4029a5aa02a2004c029001246b40544029801246b400486a901c6069c24c80a70051069e13080088053326c3a88c9c8013069c01480090c39069e01486d50013002407180290bbe08620a6c1d30eae0882014c029029a052417681aa829b038c0d3802905da05320d3c0290151053627984f90e9e337a014c0e3029a00a40d3819d014e30c20a6c14d0013052400491e2829b038c0a641a7894e478c198832903d6069c42686e68433038c61e42178692065a0a6c14d1879074e5de875517c5022604487510e962f9a0d2caab0ea22aa20cbc1b103e61c1c1b5827105fa1eec38a91c0825b095c016412585a24932071c12501c646b424c80a881c7049410e812523ba049456781a5005a038c894840123b6048c8d2907d014218148f586a10d3a0d740e98757181a065c54b8a85025a2aa20e9d31b16ee2edc61d8b27092607cc1a384ab08de0842071c261024a0bb4054812505da1a74071412d868241f48ed80a1024616fa092c55703a6085c8d686c1043212b4096812503a6085c8d68755044508660e98217235a155c36081a5005a130410c819102590496092818f18b908668a992b305260b5488b42178152074c0ff81a5005a085c10c80a703222b6a10cc7510322029c56c41ff814e07fa10ac7070d56140a0e9c1d3042a46b40d5421583a602a2100c6ab08d1074e100875503a6004c0c88ae68403074c00987be83a7098407181a504c2004476792b322a649343ba825f0c8a04dc36780c7057e1d541c88b91169a15ac60741a58432074c8ee8259234a47ac2d4835f070e1c3430d858f034a1adc100910b224644d450e91da83a708943aa821503a5089612a8259044713f46204221977e1d445de40e3814e038a10cc19d04aa087410c8747188908768ee80a88433085412a8206842b155c21280a9084a095412c91dd0d81084e0fd8213012e06440ce91ad018a2a7a109c1fb04b200420fdc1fb09a6025c2608191033a46b45608097235a120c61d8103a11e0ca414980bd0205081e0c8819d1595080e0c78ae683f7025c0ce91ad05da310a0fbd1dd012d07d62aa851c82f709c40bd41198e8a0462065c751019507c62a2827e80bf0d4402f41ef8a4a16c202dc35100b507ae36e849a80ab01545b2402d850e00b2053c41b014d07a61a4876083c314842ad41df8a7e150c56241dd8c26123a0ebc7ed0ffe13fa0eac60d1955074e0cb8ae6839b048454841b584e20bf48a6417b85fa19fa0b2c34105f614c20a5c36b0295044663080fd18a903760bd8111012e4964143802d22020a440da81650a7a155406e91f9073e06740cd8a49146a4be45224111818a025a042c0b908fa0214088418b8a7e032a0bdc287005a09542658287005a07341a6805f03160e7c92c817b033629a452f92f9147105ee18a8379069a09e48ae81cb089605ea0e6c287005a09542634003800607c20e2c19b13e1033e19880cf263e1f6207dc53b234a187c07d41c18e662d120cfc4b7033d051e34880ee824f049c0a341bd88fa0ee20dbc249081903860708ed4836b14e432183a48007000c15a41ab8dc618920cfce9509720ae20c5c5410c6905ee1a6838504f218b40da82b5263e05ea0c1c5a3250105961c2849d04260a34989818a805b00b40088183099602a41a6861b0336064429f9259235a05944fd869b0926426413f89f0830706740c89101018a029c55f416f8aee15cc377412d825a1d5c147402d805a00440c88ae0805b0644016412182de2ba2016c12100aa004401682610fb500b60a491ad029217b42ab81f90306067c0d59085014200b20d5c19b13d500b60f985850059067e88489fc8307066c4ff416f8c962b920b2c19b140105363aa8cb8829707cc8da41478db63102096c28f0eaa2bfa093c751024b1d5c6214121824200445708197187904860088149018a440208cc60d069608fa089c59913f1032e290802d08ca430a02acb630196015400881910c36132c38740cb8022015409980c5096501560ce8b768023032c0548055235a0042081c0e9080e04b40c192bb0221034e34882c0819b1e1c2a8405580aa06745db40118022032e02a819d098a2eda008c011209a02a2048c325003e328a044cbe50e8e2f8a008c01104cd021e1fa807990964642008c19d00aa2edc12e819d00aa2edc00892d5056d00460ce8055176e0dec03c8313095e021c0578313011200440774087a1363a448c880d1257500460db81b9001e00442bb8399050a021a044c5f11f0a023c0488691033d01e602a80af00aa06745db837b07360cac03c84af255a022403691f8815f2f5c3a38bd4812328bc2338bc2811301e442c90b9218215fc2b992df0d9a12dc275808f089a2f0a043c0031d9606e203cc0791ade023c2f884bc80f305947c2821c80ab01e4043804700a9021e03c855507121dd48a992d307564d1c043815306ae034a043c2ab029101e603c80c5015101e60ce81670b35017e0a4805b8a72464c1fd817880b32fb48fe8c3c80270a4c009804902421b6202ac1cd055d00f623e80d707de00f41dd402ba5e60832003c02b235a001a01bd1610ae641ea01ac1e11d8d00ae61f8bd10062001c8268037006a00ac00380550612030c212834100b2) (ReplayFast.packedGroup 6 0x3d600480f481e70024079427380123282134c0092671099e004928884a70024971424d801249e2124c00924e108fe0048b0a847b00245d1423b80123382119c009191108b60048cc8844b00245b7422380123012110c00917e508760048c1a8433002460e42138012324a103c00915d907fe0048c1283f7002462441f980122e520fbc009199907d60048cce83d700245aa41e1801232620efc009189d074e0048cd883a3002456341c5801230ca0d5c00918ad06960048be0833b0024591419b80122cb20cbc00916ad06560048b52832700245c3419180122e820c5c00916f505360048afa8293002462d41358012338a099c009194904b60048b5a824f002463f41139e163c541ee8f0e8223153c16e92030759040e5658745159103f636983051e8503a61868305146903761c38efe81b714bc92b40d9801232f2018c0090061029e5c1901315a1009e29c83a1004e029c0bc40b388863b62057c00918d902a63a48530812f00245e84091a2aa061c194927281130024657408580122d22040c0091815017e0048ae280b31d4c3a48b00809f18343058b248087002465f403d80122e3a01bc009161646ec5b7402d8012298a014c0091981004661f8009833a010c008802d04ae00a4004803d03360374517803701524214050904d0052017c1cf819b0012134c02785b900b2020453580b31819016650780b3140d013e01b8a15010229d201ec029006e002420180a90322066c826908513d60374050808113dd00b60088043006e00242c580a90336036c06e802d04b228a401e839f23fa154c33081270f9a141a01ec009006e02a482680dd0336004401682591452010c3e884eb020500b6008858b0b36030c61e800901ba2edc0218037015241342cd80bd0b16004406180690a1e0a4c091802d0b22045c06c800909a616e401e80e9037a03f201ec00901ba010c6258b29026a062c0428c22805b002406e8713006e317c0578b31031606f46154011801200b4014819b007a017c008839f009e16e40148710809f00b401b8029093d00f60cd8191005227e2016c0430012162c008859b012e00b41098483009e30ec30a8058805b00f42cd858b005a010c5bb8009012e423c1948293017a00441a4852106e60a94303887f10de1c74302808908ae4dfc8cb8141030d02260048373054a181c4428805006e1cbc0f040438336044402180910226095c014812d00be0e7c0048089002104b6014864e8227310c048c091003d010e0888043022600a453341139886010e01b8091025a010c10e80a880870244004813314c205240fc80dd008606444f791d903d6044c02841338122002406e8105032200244f785b9038904b60488a428223066c01b812d02220244096c03714ee29240548191043a2802088c02918c1036e06d9312820728fc5048513011e020c0d88e3881fb2fa45fa818b1635032e83f82f281670d4405940af806e00246268111178102262dc8710809f013c081403d988a00de00480dd006e00f40448425002102260ce80370112064454f403d833a00dc044819b145100de0ce8037076202242c54037801202bc04b8557019615541c4869d095a01a48a9877525a641340098293022e054c0fa8037007a13ba065c009015e025c04481df01fa2b3c0968207209a13ac18c81911592032c53d412d801202240fd8c3c81fb00240578097011202441498123040e064456280fd1585049e5228615146902be044859a814f0cb420b4091801207da044c009026646b426284c6805300248d6809680130224004861d0052022436a80098112002405380910eae02bc34e861b155102be04887550eae02246614091801200a405380910d3a186c54f40918112002401480a7029a0a3c0088555052207fa044c0910c3602bc0444091812202be057845d024d02be05787550012074c57340af83a600240148ac08013065400480290431024601481aa8013065400440898052029c5eb874f176d0026044802900120ba430d8029014e0024514874f146502260ca80090052065c22e87048053022401480910bda02a2014c02903260246265808983a200a4004808926b602bc04880a715521d2c55640af8112002415d81d1014e0044551408983a200a40538089098a0692014c221005204b411080a7015d0886096812683a306540cbc0a7001228ba093c1d3014e2a8c0ca81d3014e002412940a7824e1d2c3ab8197014e3112093c1d10e9e049c05381970da9074609380a71989065e1108197014e02a431b819b03a108861438197040a010c9ad80090362156483e8ca300a2476499f421da6b6190c19241d1824e029c0048696832f049c0538192824f029c0048127003e06aa093c19b0012049c00fc01f0585049e1a880a72132095c2ac82870012065c32680a903220c2c0e18539103a1a6c0bb805f095e048c1cf813d03a21ed43bf816b0106049c275847b222e3cd200fc01f0795065e0048a270e8e2892093c0090e51029e00481270576049c0538197001214ec1af91a504d205e210cc0090dc1049e0538197024d029e262819b001208643a8821d209a44ec0538a5a843b08643a881970012099c15d864e8433065c0048a64832f065c0e9c0090639065e0e9836f0336064400481d30d520e7c12e837d06a2095c84c8151256e065a0f5c1b113d5)))) (q (q (q (ReplayFast.packedGroup 6 0x11ac0a440398cce005401c80bb04c900e601c81f1010900fe00a80108073005400880690a1e109401c8031040a089c0de801501ea199c21286c1006208ec01f41bd8a4a149c0fa8133017a06f211dc46d000d089e034850f084a00e4018860d0696005407a86670d820da411388790f960c341ca422785b61c741198525017a06f404441d98176021201ac0351bfa3b840ec8ed0806b00d46fc81db1bed00d60f38034841701447f293651c8102ee8a7825b017607f600880d7831e017a05dc0bb0eea453c003835501ae0e248a9825f04a2499c173827b03f902ee8a7825b01ea097c36082510512039c6f4800706aa4b447c580bb073a04ac023824109421414345826701864aec7fd8fdb1d160aa40ec8fb4840321942768f0483574e7417a8056833f13a427690e107b20f0a09ac02305e9015e09a83f900ae089a0cbc5490bb106467a88f4f07b63d220c0ce3d1cba076c715417582be05a470f413984fa04e456a416580b22bfa09ac3f9026a0fa41ed8e66826b39741f18ffe823b41248228677207903e62848fa8818f14ac23891970a1e4652061c2e5237902360c7818d14ca02340d580f504aa11840c88c0d038604e418280f8811b0234061818d14ca063c82384e318a102360618cb7031e030c0638461181a04e40c68a6504aa023429d852f03220c140e180f9862a096c31f8273237d023664590831f1602848ce80f5011a0644139819706960c148d4878f0f2a1e643d68875069e10ac8d186a90e5a04d2063c1ab18a214bc8ce40c3831a2994061808d0a5e4c0466140c3831e310409d84c1031a29940be846102a21184606871319160c5412d8b4b0c7e184c1828f3e815b0f3c84885d50451023607a823a8073001c07a801d0cce00e4142825104aa1b040628667018d00fe096814903aa086201cc01501ea007433386c10072039c0628667091602b481e40398072094433380f50d8200740348591018614147b2902b007e3a2c084938102e900fe1f283df208a405c2778701033d00e6128859100d2136428785050cce21ec07a86c1003a41ec07c80651fee023401f803908a6122c056844681f3164403484d90cce03d4360801d1fee113474a824501dd031e139863f091640ec056c45b046502763258c10803b005461080af003a12945fb80af030200748a987750a9e0e24969870d2026199c18183b10b2a1d0493382e7013a180408e86cb067a14b419f842f0ea631c200ec0af0b1a02b410080210e9a02bc0c0864b003a0d9483780c7072a1f148288737256213c407c8bff0bf62cea07cd17b0c1a138c59b40c7815a080483780210e9a02bc0c0801d06060c245d78b1d17fe18342748bf90a4a1c74436804720a24ac45fd40ada29e02ba010c0af229e02bc2ca8b3d004200746008201015e31a42c68c850a4e0752010c0af04021d4c2c68c84803b02bc10081652026199c0a180f918e602bc1c082dd018e00948fe8181002a1d3463585452562008400e888706362cd43e590df015a38ba0b2c201015e153c0c280d7030e0e04639874d0a5e0cdc2718bc317ee05946354201802a30820f8c0690a0a3e2a0eac60d06960d8c24b4181802a029a0b9c7451721029e2748173014e138c8098b8c814f124c0c084ed0a9e0e24969901302fa2dfc0e080a70a460ebc297914f0d3a0cdc5848b9104022d8a0e0c48110cd06060c081c10ea6124c8098b9309a607c45b1851516d907060c090131726124c3a681f120262e445b68381097d06068098b7682e7404c5c540d589d22e2a069c74509a503462a5852b0e3500f601e80b5802a447201ec03d04aa00b2051cf7523723e146b780ec8137132c003409781da1f649b840878ae64c1203cc60d0c162c1a036c1c100da183c0ea406d8fa632a202dc78514fa183456d40558c822b6201bc13b027a2ada013c34703e606c4868820a802b00541d48027008e001a013c0d5004e005402d855307fa136c8fe83a900da03cc12b8193047a07e411f80a30c2600dc0b38054806f04a401b406d804e0ea4127803c804f08bc075801501a20dec2a9818707fa0d4482b92292526026c0b98179222e142c8bb839a802b00541d4802d00da0dec05a801523663df491481810a0a464c08b8297052a0d4493a802700e2420c04383a901e6486403c809700fa03bc6ff8e3901ee034a04bc2a901c501e603c807d24320be41a8837b002a46cc0368f7d052e02d4914850524ea0ea407992d50302464c08b8295004e01c484180870aaa09fc12980850102010c0f9834b038633cc1658167012d09fe05a83a9007901e600a91b300da3df405a837b075248a42aa802880db01b48d983a9010101b600a839f027a0a448c8837b016a061c2829083222a01b403c83a904fe01f4709429787520a4412e80f2852b46cc00a837b06a20b5440e91910b4e061a148c01501ab0ea401640b584ae00541d480f30059005605a80d5002a464206ac7cf235a0ea400a92e50eea14148c9811702a601c407a825504c2039c14482730c7e3f5413f8080802b03fc1bd835102e605e428292e5030e035416a8014816b0ea41a88025016a05cc0bc850525ca03541cb8006816b02d405580ff074d0a3e004828d868a45ea0d2c30d06160c140a481a508c20862004c009251d0a260049340850b00242f3427f80121862003c009000d) (ReplayFast.packedGroup 6 0x96404480130a4a076400180090062001c012830d051e184c11940038176021407a80430176022407a814304e600c4009852506961c7443a8795000e002413c8011007a062c1bf835722ba0c440e580028023050c06c80390022017c0e84011800e0d5c05d808901ea050c1398031002614941a5871d10ea1e5406c86b5035e21cc4008039001209e408c8011061e04cc15a812302561a848f78047036e00a2023c04b0dca074a004c00701020024054810b03a200e402380d88217042c0408266821702ec00480a90026149404480310216036412c8249051a04943098084824b0224119410b815203d401c805b049a0a32054c0f5029a096a004c0090151035e2ea935c801307640048081011200c400882670cce096c2318232801307640be80810112004c01880a90cce096412d818b0012064c11285250602184c14640a98102004404080bb011203d40098031008605f425180f504ce06ca040c05f0176021400980bb01ea00c4044826104e6010c01e81f301b214941a5871d10ea1e5441686b5006605b4383837110da1ee43cc81a300d219f432386490102002e0a5827504ee002a04dd0bf1fae49a402b4089818a001a009c01309c20222009c09b0026036401c81608137001c265803d000e004c06c80bb24b200e407a81f7032a081c0fa834b032e46b4109401384c2004c0039259004a035a009c25904c2199c01880070176096c054925903f606540fc81ff045a0c04298846303ea084c00980d680e3049c713403180e200c4085809b031206b40924189813609840b0c0d724b2001a06bc1fb031e081a038c031036e026c25180710312026c085803101ae04960db825902c24cac92683b3024a015c37c83a2806300c40c4412d814a1a349068703039e1a847e08fd103ca00aa085c09b04c2004404d800704b2042c018c12d0061062604d814384c20042012c381004a0cdc28281870312050c07f81be803b008400e815b0fc900761f8801c8447179400e422187d6007203dc07b003908761f4801c84330f9c00e420187ca00720fec3e3003907c61f0801c83d70f7c00e41e987ba00720f0c3db0039077e1f6801c81fb04f407e40af84f202ba02fc01500bd075e11d822683ab0fdc2c141c58d0e0802098c75303a904460988110837b1c340f84075821a01d2056c1b70159029e053803880570d2c01541bb8a4a07a20d9c0a9049a41c40d941b78d52138c1d881fc8367036416d809b04e615c410941ab81b200e406b41a984ca02ec135409b813603620d2c4e90abe157475e419d802a138c0cd41738c9605ca0cdd1b302a1064671186f91c2901fe03f801c82b7148c0eb405580b60152093c5dd0ba2015a079c45b0039026e079875301360042079c66701e6094204dc1270cce03cc04d802c824f199c079802d000e0c5412a80bb01ea118409391ad0c7e039c1428ff5060a06943a2821c824f199c079802d01ea02ec8d68272822706240c386cb078e178a066c5f7019902be18884ba8107020c00e4071890e13ba02bc41300ae0072010c3af003b007400a8318803b0074610401f84d60ed4136401d803e0c6482f801d18dd007e057831909d2159c00d819905ae0324271801f09120e7c5288a4d0e92134c97d8a2b0a2a2fda00fc319024e066452980210b0e320a00bc3cf0afe15f485180170032196a00dc01f0e26199c038825b20aa14b400d907f06a60c5a00dc7130cce01c412d84e909da1224271801b016e415429681b306be42349518725037a1bec378822904c209641c591b902b6054418c8113217e451c713415b8e26199c12d852d211a187c05b870b0375032e1828bac80e34694314861f0352094c29681b7019617a437d870102b61c94140832905de0bc4038823c8197469412984e90c5e13b4935801f0912138c0db80cb03360672065c01f04a6122412c91a509d218bc276926b036e14b4314861f0352032c85f81911f32015c18c4191803e4694129848904b218a430f81a90a5a032c85f84e90c5e13b4935819d022706440ab81ab0225067600f819d04a5032e0b880ca836f163412941b38d0646920cec4ed033906ae0d58f1107b63c320d5c3e1035506460c88f511e8e0f747a641ab87ce3c220cec01b0631066e01181aa82670d3411b406983661a9c308802a808f0d5c13e825f008e01a438691530eea0e2413d8ecf05aa3df40db406984fa097c05480c500d20884111819d043209a429386130e92099c8bd406984fa097c054826700d102a61a2834b033501a613e8047018a097c92c81df00d20714054813280d309f402380c504be49640ef8069002204b63a4802880d304b4034819a825b149c134917b0a62184c09641df83be07840f585c703a60d1418182690c26475213ed111005909ee8a9806b0ee9086e0e1821a84a30944021425b81b2010c129c0f5003d086e10d90872551094607a802c841b21bc3c8834b0e3e4a9c106424f82ba058c77b419183220f9c1f08f44848b04ec09e8ab2827304e413e8c0284830574706423f9ef63dfa11ec6990506053a0a6c039029907c6385806714ca07c43a9874d14ed08ee0b1815d1df5089e70781571c4908161028e850cde3a22102c6690cea3a2a0f8ca470e8a29220dec3bd24d6115208ec11d0d5e19b4338904281bf037c0a541498c1a1d14162871c80d3)) (q (ReplayFast.packedGroup 6 0xf3c08e80431cea40c4100901c80230054003800309da098412a80bb002612040e0847109c603e407384e9004a00a40178109017200cc39183c30b4a0474021802b02e619ac00840438ce619ec33c903e8067021c988918f008500be29584810f5611442d5819e80570144774817f1eaa054409a83131cea078c7f640298006120427484ed04aa0a7c07f80c68027004c823800280270984014825501ce004c00380bb0c7e002c01783130e0200aa017c003003a0984014801304aa039c271864b002a46cc0a883511ee2042422f402b823a1d1460740298852000a009c261000e02ec31f800309da0954036801101ce004c8239036802703cc6474011803a002c00184ed04aa02ec6088013169e1184189822317ae028c0d88fa28017000c271800b002a02ec53f8003000e00540058029057a13b400e81c3002203cc2748adf15ce0d2c292814915a2070457440298c1a2b9a008c00309da088c0088007000613b41308255017618fc04393110902073c7e34011844609540019047205e3f5c7e4400b80160af4003800309da0074130825501762d1c65c85c9069618340e184e9195a14940a48cbb03821534219837d265218fc0e28fcc8017007400581c3008e000c27484291965002e09f85470006007413082550176002c322849301ce15b426586cf0992203c409879f0f6e0d3c0d38b148017151c09f8003086600a400e81c3008e012c00e86490c8e0af401781f302da0dac00380bb198e00445eb89b500261c1c292834b00d20d3418a839b066200c410686a10f361c7c97a802b10da00cc00587b88097007400184330a8e04fc0148047005e07cc1b58007017608d43cd8cc700222f5c292834d062a4b5c10640478c960b4a017c0bb169d00a6249800309da00741b580bb04e2088c0e182fd05921ecc3da878d101a07b426481b100f1001e00184ed003a098412a80bb09d2450c0028efd0116186c271810501ce1a8478e8605005200bc023804b000e05b402f8547092604fc138836b03860bf416487af0f6a1e443d1880d2362132403cc6d3169d017e5a390771975001e090805f02f6001c540405f86d62a240f981b1069e0bf46bb8d790515012e5518bd7179e192c12540479e3a02745d88b21044606c437d8fa4805f02ec00191430116007456f8c0902da32cc5e6864b20ee05ec5a8402980060414271861b228613a41308bd3181a32c46628239196d0076130800304aa00a400e8ba709c613a48a1861b020a2e7c5cb8ba917a608e45b8401d8052000c276826104aa02ec8d683511ee240e427180a10212043409184e90ede00bc77e8b891732088c04180f3003900be017922300870f3c02b4029805200e62718002805309545c680290072000c12a80d4807300e412a80bb00062d8c8f880d3007a01e40e08b0e805300e400a800309da095405d834d08c20c54265802902a20e6c19880310d421b24021822315262e6c09d87451eb5010e26584610072095405d8043161e2c143a292fa806300c43814043800600e4306834b0a4a1c7c439880123de048c06d40398006098412a80bb161a138c2748b9f172e00f45e984cb007100f61a581b1061604a4355915b03dd00e65d48b9f069a118418a816702a22dc41cd80fd06621bc4018c16f250100a61a680bb0051004e05d8013069a00a618a839b0df6033a009c0bb04c2004c3258b4b000609540e28f8517a606c438086f5061608fa009c00304aa07142198261017633145a78015002607cc0e68f8517ae0d1c0d8802923660272014c2bd03863f5c6b481b48027000c12a81c50866192c2308c111fae070c05d80030cce13b430d8315262200441828fbe8023331c3068b4e801313a4276918e8003098400082571442002400882610002095c534802d0ada0df425292b71472023c04186f9258100268d98261000200a40b6803104ba283412b8a210026295404f834b03e600e43ca8875234600f4293878f20a21e641ba87090f720024396864520da1a8413787131472085c0e18a2f025a0d3497591cf030603b47508692807b0c4c18a8a39042e28ba004c54906ea1ce41a786cf14720c4c0044039805a40a410840318002098400d8a6680530984000801513f1004e0088261000200b412b852b0ace11fc2b089f9005a152c510808f14c204ec04191b302a228e418281c31c4638547cb8e128023098400084ed005900060c68013016a11fc2b38261000201f4068839f09da023c8d9819d048a03dc70d4001802602d42b3825d04ae0984214801101a20e7c000876906ee054401c802900622aea014c02914fd00e65458031827a4bb2014cab3027a1b4c06f4001802602d421480010ace00a418a8aac80530c4c05a80130ace000413080d1073e01f40a884ed0df20c540478e231539009674a805d04561eaa000c013016a159c00092d5031a2b9a000c18d005200040f98013016a159c8d98ab306d613a40dd8ade8003063400980b50ace138c23f91b302a200a4130839f04ba0a1c7618257151606c403e813d1c2200940004029802602d42b3825d031a29fa012c25704c24b12009c01504ae004c0c68a90802702d400a825d04ae09847c0933f263a05540c6807d09c60e7c0a791b3156642c412281c31c25004612b826101c900261bb86c6800f41dc0d88d76800703d402180030356) (ReplayFast.packedGroup 6 0x540648055009a016e02d91fd237a090c2c9405b8d7a0e0416e824304c50156297854f01820e8421c8095022e05140788112809b000c2468003007a001c021852f01c60054041857b04c61a3c344831705c608bc15e8f9b00ba1bfc2678e431d0238c473e8e7b1cfe06842e181c70d2a167c066402b807a000c021852f000e038c2a780151ee221c426e8329022e013402a826304da091c121868f0d2211fc0158f9b00b603bc04184110af60c5c171805d1bea3a047188e7d0412109c3968b4480bb07a471681db1c7d016e29780e30035015685a84b502210136064803c8087010c0328579255621c2021c54f22aa061c0318329259d001e003803d8006005413e4007a09a0d6c00a914f212e11042a783b50a5e028405f80b102ee048c1d6803d06660cd41c4804d01d2010c05b84ed09c6020c06484e9073e115c02a8a39027a001c71280c3043e051a003c083027a05ac3bc877b0f5a016c52e800714dd016e09e86d30e921f0450d4055944a28ec53b821b14d9010e1da8042809b00541da81990352413400a807d212e02c405f835b0a5e05dc1d68389066a0ccc8a7854f007a048c1da844109da138c06484e9073e1dbc5f68305027a4efc026816b062e0aa438086f90ef23a0471b87ad03b60b3a026ce4b043e1a4435f8e271ca204f48c280c303d23862021c015035100f63568579030900be2e585f31fee1bd40174039a012406c0f58e7280673d4c0ae8e72805f08a406e88648017002c0f081fd1cbd002e800821d1cd1001e010815a800700e4001800b000e063c57040078006001c01c8c3c8037020c0c040139c1607c470340119ea208747a4400982ba3d5a001c02f061a00bc00d818f0016000c00884e904b202ec20e800908b2004c0018011083a002c57440138e92004c568861314fd006e008801b005e002c101402f802209640038b77000614bc02e805b0a8e05b40088489000e30ec249802f00660bb405e80c518862edc292821523e2105495740338176001c00880030a5e017461d802f09262c9c61681f30a4600cc01e8bb710fa02840218c430696184c10884ed0f2600840264043800621f4084848923d60acc1e282ad01f60ac4038403d8022001c01e801b188500ce00380bb164e000c29791db24ae310c01e8bb6805f048c0949257176d004600880330c3601540178069000613b405d80330c36015431f8011027613040058007011a063c06d887d0d6604ac0868043201239cc7a981eb00e6406a034c0030066042443e402f831e00ba02ac0c500670044001818f09d200cc0038bb68067001c0088055006601a400191f1001200ba02ac4c100a901a60038c3a8067063c62140118066004400584c115ce015656791dd20fa47ac8ed8401078a0434084861721261bec02b40118e2600cc00580bb00b601a402a806d0e560da43a480770022149c186828c80ef2f4c19d8c8a80db02ec0058713006601a402a805b00da2f4c8f8807680db002c05d875300da29e4269807780ba2b7a036c7530016000c02e8adf0a4a134c0988aad094a2a72034c009000500ce00580070176000c30d8033159229ec621860d0a5e031419b80db025e21f41a5863f157e04340849187159a040c2a2846b0bb22abc54683110392025a019c61b0016000c019806904f2129403680590c36002c05d8003018a496406d835710fa015456f81230142124c292935710e621d44008795095612a435082b5035e083c53e84ed004101b60058ae680d300cc30d84c1001602ec0a8806915720314181813d00aa18fc79f40698982002c0a8861b0176000c29780c524b221f402a863f15be04340848525230e171402c8175051900ce019800703520c4417c861b001602ec00184e90df22b7c06e85250b8a016414680c500a900ce005861b0176000c57f80c510fa015456d810d021213b4019405f8e9a2c0a02ec4e9000500262408293017a002202dc00b000e2b02028cf491e9e07ac70e404fa05e087473d404b8432088473940479cda0884801400b8006002c064404381e630b2019c41b01e6088c0418e73243639c2017c0070176310c027802f165d00c6018816302ae387a018c2411df100be30681dd19150026295856101f2465c3d58049001100ae0158487090a02d4016402b890e121413e40298e023852013c30b0195007600683c28023004400380a70b3a00740138307178d009e001828d0a4a13a4643401da4b20c34009c28d0a4a063c56f40118cce001c11781a88017000c297854f021a041c26e4007a35a02ec00382610006411c2718b4b09d213b400e825506a23dc481c91b3181a02ac28b819d014203fc08481230136002c5e9827105fe009a005d1b30a5e10a481c8351062a0e943b480770662173c01882b11c4d001e008800b002a001c00e82610006095405d8013021e120431f805b0052159407381c510ca0df425284cb265206e42084029802a10cc09090491d0a009418981691fe9004e001801302123e02012cabb0e8a2ae2009c00309d203e42718015000e13b413082550176004c31f8033017200ba009c00301f2138c0088015000e13b400e826104aa02ec009805d00b6009402b80ad2112048408e8043206d00960e28701086604840cd845e80270054009804507b1004e27484e3002a13b41df83c3038215cc88f85a50242))) (q (q (ReplayFast.packedGroup 6 0x9c020831700d22b7c02680210271013600f86ff23d60054013803f00b641346068675001210dc2e6808480973d3c70c82211e8901162618051040207a470b403b804200ec55f403d80060e7a01dc13915b601b43a48adc803f000c00f801a8073000c01c403180623862007c00f1e9e077c7a64039804e023a00fc087003e0de43b4401f80ea009c03480010006023c073801f08bd00d609d804c806338740f88e1a805f00fc0174013802600f478881fd1e2900be020802f0062012c032802f22ea013c06b80310072000c020800b05be0c4437f804b10d201141db80730012469407080830076082c01a80130e2a03dc5368129146100e6020804f005e00c401c800310d2014c02285ad078615dc2b98575023e21ec24a82eb0af5014e020802f0062012c032404f808200bc018804b000601dc0358065209a0edc349826c809721a40a08357015d00f6009809b03be3c3a01cc06d006100ce01c90331d0207f48124031807e00cc03c8030806700bc020804305aa0efa018c031005e010416a8100806300bc02080451db20f0c2bb811f007a00fc21d805d02a100be00190cf273a015a008c08b002208840ef8f46801f07f41008f508017003c04b800b03fa3a0a007d0352042080473c400b83e2025a004c02f0012003c00580411f1a010c94e8045232e0162017c00f001200bc7348e7303e239ea017c02f03be07f4811402fa05e080480d402580aa018c3b784b9088610d40178090801f020c0078e7b0e0200940078e7b1ca6057c70f8e8907263a1437a80a500e21cb40438c44804b003c73d86850049003e00485e1012a00cc02d876f0062010402a8063077e0ef400785770aea196420c8090806700242f0809500aa018c6828003091a110c21a843f0a320194017c04902364172004c02f014200cc001806300aa002473d8d05273a209403780a5009e012c02d803f0082005a027c055054e422400c800d00c2134404c905c80973a2400180811d0a08143968a65031a2c02004d39d04420022019c0a1005e012c027402f8066017c84e807f013e3f340d0805300f6104407688690b6649dc0308f191d720f3c7b28491211242442da8f571dd6022405282c7022a024c017409f813e01fa050c03f0b9d027e2d285cf2152003403083c2806700cc02fce5f007e027a019c1df00fe00cc2c4805f003a12e478b8159273a3d4a019c1df09aa028402f803281431dbc018409f8082007685183cf0ae6007202fc05500c610d402f8091099a027685183cf003248b203fd39d00fd025604a900d1cbe08048004095812a08840f48e6880ff3d2c0ae8e5e8027004c7044047806e027c01c807f008e07a41008e60807300e473681df203d01fe0208003085a029404e8e6d205a01fc0b1867514ca3c4c02d876e813b02cc04e804900c9027621680a504023a3c33a8663077e3a348d2805b0139027e81280371d0207ac0fe900f206601540ae81631eb23c6c25c8049022e02cc82e409d8e2a330a04dc20103e2382204bd02703be39ba02fc05f00c612c40484095a04607ac73d408d811a409c80282211cdd023604681e90402398a048c519002b0cbc00a408d9d0607ac808408b9c36385c10c8e1c80df019c0c3806f09220e148af84d081133f347758231207d00be28d8783038d00960178024810f06740124085834a0092040c1d5004901f6056802480f303e401240778a2e009203ac429004901ce04a802480e308a4012406d894a0092035d039004901a69c28024800b00140124067a2aa0092032c8710049018e2ae802480c3137c012405f8a52009202ec54f0049016e23f802480b3158401240558abe0092021c52b004901062748024807f138c012403983e2080473b401f803e1cc201bc003011d009e2768024802b009419a801506da009c244801a804f009428581770256138c01b84ed0006009a01bc0250a220cd4220818725a6054a013c0670e161c3401c4015804a13a401284ed004a142c0bb861709c6428c28581790166019c288833502ee01040019117030e185c8c190c9073e009c84c839b0e0201d400a80010eca299402886751ab9009e013803f02ba1b5c0f38050804f0cd419c86f50e020bc40138036807f33fc68181e919f500f60308024807306f40c68028806f365467b81eb1b2500b68b4802480571d940cc84f4805300a40818acc8053016402f8164804b0094001802c804b44740cc803e802b063401e80b50072000401580eb073e10a403e8015011e46cc0ce803700aa010c0268025060a00a2021c701008500de02d8e25044600da02dc04d004a088c5808305032100960128c0c80ab3a0c70e804d827a009401b40439c4a057c72b403d89da02d201cc4e3016900ae0758001225a473429d83510e4a1bfc3b4401f831a073200dc01b003e063c521401f800e27e200dd125000f00f40038003019211fc00f4007807a000c00d851506ae3dc4003805509c61af200fc015003d009e18680268037000c01e82d70035002e00580388037006c276803c8037001c01e8055008600ac00d803d000e00542fa80c88087001c01e80550a5e153c89384dd088205dc93a931d267e054c26f90c88037016c003803d00aa010c29780e300d600ac9aa804d0035016e003803d00aa005402d802a80ab14bc2a78090809b00ac01e8003000e) (ReplayFast.packedGroup 3 0x1e0038027007e428c020800d003201540318015002e0274048843920b9001e0018027011e006c0038041004e02cc03240078006006c02a8063003e1bfc37c8701004e00fc020806b007a17fc032802d0656011c00380210046432c048811f047a4c7402d826c80430114127804b02ae381a00dc01f0df21c04013803f004a011c001839f0042011400d804a8043007c01f80410042001c91f40218c2e001c890401b807e007c37f91eb0e02009c012808d00060e7c020815d0276399c72c801b062601b4003802915be016c01d401b803e1c040138025011a000c010831500350086001803f003e0e7c09e813b026e)) (q (ReplayFast.packedGroup 2 0x3402490a3000b004c0ab800e8003009c01b8027003e001c3808057002e00440018027007e214400f86ff008201f4851849100ce006418a8313000a000430b839f006a075a00cc01f0df200fc020839f00560c440b886170059005e003801f0e02015c013939c802b001c00f8701004e00ba007c00f0061) (q (ReplayFast.packedGroup 1 0xe01c8001004e001c00f86ff0df21c0401f80410086016402e8015000600348c791a5001200741cf800b0066003c0ae813b098639ac38a8ae6801b) (ReplayFast.packedGroup 0 0x2001c00f8701004e00fc0208039000616043af80150009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28993 : (runProg 6 (evenMask 217) (s28993,get4 s28993 0) p28993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [12] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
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
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h39 h76 h78 h80 h84 h88 h103 h108 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s28993 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3710,Z7736,(R u1 Z4 1)⟩,⟨(R u93 Z1083 93),Z4783,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1855 108),Z5671,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2720 113),Z6748,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u20 Z160 20),Z3883,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u93 Z1293 93),Z5216,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2071,Z5784,Z2071,Z2071⟩,⟨Z2867,Z6872,Z2867,Z2867⟩⟩,⟨⟨Z383,Z4336,Z383,Z383⟩,⟨(R u20 Z1418 20),Z5309,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2308 45),Z6000,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7206,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z768,Z4584,Z768,Z768⟩,⟨(R u93 Z1591 93),Z5546,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2513 113),Z6412,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3498,Z7522,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3759,(R Z7775 u128 128),(R u65 Z29 65)⟩,⟨(R u88 Z1134 88),(R (R Z4818 u39 39) u103 103),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1937,(R (R Z5709 u39 39) u103 103),Z1937,Z1937⟩,⟨Z2763,Z6775,Z2763,Z2763⟩⟩,⟨⟨Z247,(R (R Z4018 u39 39) u103 103),Z247,Z247⟩,⟨Z1341,Z5238,Z1341,Z1341⟩,⟨Z2133,Z5807,Z2133,Z2133⟩,⟨Z2946,Z6950,Z2946,Z2946⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4392 u39 39) u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1474 29),(R (R Z5446 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2332 45),Z6080,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3205 u128 128),Z7307,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4627 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5577,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),Z6528,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3563,(R Z7545 u128 128),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3814,Z7835,(R u65 Z66 65)⟩,⟨(R u88 Z1179 88),Z4850,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1962,(R (R Z5728 u39 39) u103 103),Z1962,Z1962⟩,⟨Z2785,Z6810,Z2785,Z2785⟩⟩,⟨⟨(R u78 Z291 78),Z4198,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1369,(R (R Z5260 u39 39) u103 103),Z1369,Z1369⟩,⟨Z2189,(R (R Z5831 u39 39) u103 103),Z2189,Z2189⟩,⟨(R u124 Z2984 124),Z7039,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z538,Z4446,Z538,Z538⟩,⟨(R u29 Z1501 29),Z5474,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2385 45),Z6204,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3261 u128 128),Z7349,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z936,Z4667,Z936,Z936⟩,⟨Z1761,Z5607,Z1761,Z1761⟩,⟨(R u49 Z2587 49),Z6592,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3595,Z7586,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1247 88),(R (R Z4877 u39 39) u103 103),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2045,Z5752,Z2045,Z2045⟩,⟨(R Z2837 u103 103),Z6846,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z348 u103 103),Z4228,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1395,(R (R Z5286 u39 39) u103 103),Z1395,Z1395⟩,⟨(R u124 (R u108 Z2271 108) 124),Z5864,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3030 124),Z7101,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4524 u39 39) u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1553,Z5512,Z1553,Z1553⟩,⟨(R (R Z2485 u80 80) u128 128),Z6284,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3325,Z7490,Z3325,Z3325⟩⟩,⟨⟨(R u20 Z999 20),Z4719,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1824,Z5646,Z1824,Z1824⟩,⟨Z2628,Z6684,Z2628,Z2628⟩,⟨Z3649,Z7692,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3716,Z7743,(R u1 Z14 1)⟩,⟨Z1114,Z4802,Z1114,Z1114⟩,⟨Z1860,(R (R Z5680 u39 39) u103 103),Z1860,Z1860⟩,⟨Z2743,Z6756,Z2743,Z2743⟩⟩,⟨⟨(R Z189 u76 76),Z3891,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1311,Z5221,Z1311,Z1311⟩,⟨Z2076,(R (R Z5791 u39 39) u103 103),Z2076,Z2076⟩,⟨(R u88 Z2876 88),(R Z6877 u128 128),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u88 Z391 88),Z4342,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u12 Z1425 12),(R (R Z5423 u39 39) u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2315 109),Z6020,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7248,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z4592 u39 39) u103 103),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1595 93),Z5557,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2517 113),Z6432,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3509,Z7527,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,Z7789,(R u65 Z34 65)⟩,⟨Z1138,Z4827,Z1138,Z1138⟩,⟨Z1945,Z5715,Z1945,Z1945⟩,⟨Z2771,Z6795,Z2771,Z2771⟩⟩,⟨⟨Z270,Z4023,Z270,Z270⟩,⟨Z1347,Z5243,Z1347,Z1347⟩,⟨(R Z2158 u44 44),Z5813,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2964,Z6956,Z2964,Z2964⟩⟩,⟨⟨(R u12 Z475 12),Z4419,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1484 93),Z5457,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),Z6120,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3209,Z7312,Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4634 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5583,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),Z6540,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3569,Z7555,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R Z7845 u128 128),(R u65 Z70 65)⟩,⟨Z1190,Z4858,Z1190,Z1190⟩,⟨Z1969,Z5733,Z1969,Z1969⟩,⟨Z2794,(R Z6817 u128 128),Z2794,Z2794⟩⟩,⟨⟨Z308,Z4207,Z308,Z308⟩,⟨Z1381,Z5264,Z1381,Z1381⟩,⟨(R Z2212 u44 44),Z5838,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z2988 124),Z7084,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z556,Z4479,Z556,Z556⟩,⟨(R u29 Z1507 29),(R (R Z5483 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2398 45),Z6224,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3268,Z7356,Z3268,Z3268⟩⟩,⟨⟨Z979,Z4687,Z979,Z979⟩,⟨(R Z1788 u39 39),Z5620,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),Z6612,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3617,Z7607,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1251 88),(R (R Z4882 u39 39) u103 103),(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2049,Z5760,Z2049,Z2049⟩,⟨Z2841,Z6851,Z2841,Z2841⟩⟩,⟨⟨(R Z352 u103 103),Z4246,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1403,(R (R Z5291 u39 39) u103 103),Z1403,Z1403⟩,⟨(R u124 (R u108 Z2280 108) 124),Z5922,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 Z3034 124),Z7148,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z4534,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u29 Z1557 29),Z5520,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2496 49),Z6351,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3335,Z7495,Z3335,Z3335⟩⟩,⟨⟨(R u20 Z1009 20),Z4732,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1831,Z5653,Z1831,Z1831⟩,⟨(R u124 Z2659 124),(R Z6700 u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3656,Z7706,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R Z7758 u128 128),(R u65 Z21 65)⟩,⟨(R Z1119 u24 24),Z4809,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u108 Z1864 108),(R (R Z5686 u39 39) u103 103),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2752,Z6765,Z2752,Z2752⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3992,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1323,(R (R Z5227 u39 39) u103 103),Z1323,Z1323⟩,⟨(R Z2081 u103 103),Z5796,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u88 Z2885 88),Z6887,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z401 u80 80),Z4354,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u124 Z1443 124),Z5432,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2320 109),Z6036,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7259,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z4602,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u16 Z1616 16),(R (R Z5564 u39 39) u103 103),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2522,(R Z6448 u128 128),Z2522,Z2522⟩,⟨Z3528,Z7534,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,Z7804,(R u1 Z40 1)⟩,⟨Z1167,Z4836,Z1167,Z1167⟩,⟨Z1949,Z5719,Z1949,Z1949⟩,⟨Z2775,Z6800,Z2775,Z2775⟩⟩,⟨⟨(R u78 Z281 78),Z4042,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1353,Z5249,Z1353,Z1353⟩,⟨(R u108 Z2164 108),(R (R Z5819 u39 39) u103 103),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2969 u60 60),(R Z6970 u128 128),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u78 Z503 78),Z4431,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 Z1489 93),Z5463,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),Z6140,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3229,(R Z7319 u128 128),Z3229,Z3229⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4643 u39 39) u103 103),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1733,(R (R Z5590 u39 39) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2557 113),Z6560,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3575,Z7559,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1230 88),Z4866,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1974,Z5739,Z1974,Z1974⟩,⟨Z2815,Z6833,Z2815,Z2815⟩⟩,⟨⟨(R Z323 u39 39),Z4218,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1385,(R (R Z5277 u39 39) u103 103),Z1385,Z1385⟩,⟨(R u108 Z2220 108),Z5849,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3011,Z7089,Z3011,Z3011⟩⟩,⟨⟨(R Z561 u76 76),Z4507,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5488,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u109 Z2420 109),Z6241,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3278,Z7371,Z3278,Z3278⟩⟩,⟨⟨(R Z985 u84 84),Z4703,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1813 u103 103),(R (R Z5627 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2605 113),(R Z6628 u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3633,Z7621,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1255 29),Z4896,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2053 u39 39),(R (R Z5766 u39 39) u103 103),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2846,Z6857,Z2846,Z2846⟩⟩,⟨⟨Z357,Z4251,Z357,Z357⟩,⟨Z1409,Z5298,Z1409,Z1409⟩,⟨(R u45 Z2297 45),Z5968,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z7169 u128 128),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u78 Z714 78),Z4548,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u29 Z1567 29),Z5528,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),Z6380,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3375,Z7512,Z3375,Z3375⟩⟩,⟨⟨Z1042,Z4772,Z1042,Z1042⟩,⟨(R Z1844 u44 44),Z5657,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u124 Z2671 124),Z6717,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3675,Z7718,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,Z7770,(R u65 Z25 65)⟩,⟨(R u88 Z1125 88),Z4814,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1920 u103 103),Z5698,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2757,Z6770,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z227 65),Z4010,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1330,Z5233,Z1330,Z1330⟩,⟨(R u109 Z2116 109),Z5802,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2928 113),Z6921,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4364,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1469 29),Z5441,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6060,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3180,Z7278,Z3180,Z3180⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z4615,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨(R u88 Z1643 88),Z5570,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2527 49),Z6512,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3536,Z7541,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3795,Z7810,(R u65 Z62 65)⟩,⟨(R Z1172 u24 24),(R (R Z4841 u39 39) u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1954,Z5724,Z1954,Z1954⟩,⟨Z2781,(R Z6805 u128 128),Z2781,Z2781⟩⟩,⟨⟨Z286,Z4048,Z286,Z286⟩,⟨Z1357,Z5256,Z1357,Z1357⟩,⟨(R u108 Z2177 108),(R (R Z5826 u39 39) u103 103),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z2975 124),Z7022,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4439 u39 39) u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1495 93),Z5468,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6160,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3237,Z7328,Z3237,Z3237⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4647 u39 39) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1749,Z5602,Z1749,Z1749⟩,⟨(R u49 Z2577 49),Z6572,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3589,(R Z7566 u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3847,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1237 88),Z4872,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z2041,Z5745,Z2041,Z2041⟩,⟨Z2831,Z6839,Z2831,Z2831⟩⟩,⟨⟨Z334,(R (R Z4223 u39 39) u103 103),Z334,Z334⟩,⟨Z1390,Z5281,Z1390,Z1390⟩,⟨Z2233,Z5856,Z2233,Z2233⟩,⟨(R Z3023 u60 60),Z7093,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u12 Z567 12),Z4519,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1533 93),Z5501,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u16 Z2455 16),Z6264,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R Z3285 u60 60),Z7386,(R Z3285 u60 60),(R Z3285 u60 60)⟩⟩,⟨⟨(R u20 Z992 20),Z4714,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1818,Z5633,Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z6668,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3642,(R Z7626 u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨(R u93 Z1281 93),Z5209,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2067,Z5777,Z2067,Z2067⟩,⟨Z2854,(R Z6862 u128 128),Z2854,Z2854⟩⟩,⟨⟨Z366,Z4327,Z366,Z366⟩,⟨Z1413,Z5303,Z1413,Z1413⟩,⟨(R u45 Z2302 45),Z5989,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7183,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4556,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u93 Z1581 93),Z5536,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2509 113),Z6387,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3432,Z7517,Z3432,Z3432⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4776 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1851,Z5665,Z1851,Z1851⟩,⟨(R u113 Z2708 113),Z6735,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3691,(R Z7726 u128 128),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,Z7739,(R u1 Z6 1)⟩,⟨Z1091,Z4799,Z1091,Z1091⟩,⟨Z1857,Z5674,Z1857,Z1857⟩,⟨Z2731,Z6753,Z2731,Z2731⟩⟩,⟨⟨(R u20 (R u12 Z161 12) 20),Z3884,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u93 Z1299 93),Z5217,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2072,Z5785,Z2072,Z2072⟩,⟨(R u88 Z2870 88),(R Z6873 u128 128),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4338 u39 39) u103 103),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u12 Z1419 12),Z5312,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2312 45),Z6008,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7207,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4587,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1592 93),(R (R Z5551 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2514 113),Z6416,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3500,Z7523,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3760,Z7782,(R u65 Z30 65)⟩,⟨(R u88 Z1135 88),Z4822,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1940,Z5710,Z1940,Z1940⟩,⟨Z2764,Z6777,Z2764,Z2764⟩⟩,⟨⟨Z263,(R (R Z4019 u39 39) u103 103),Z263,Z263⟩,⟨Z1343,(R (R Z5239 u39 39) u103 103),Z1343,Z1343⟩,⟨Z2136,Z5809,Z2136,Z2136⟩,⟨Z2952,Z6951,Z2952,Z2952⟩⟩,⟨⟨Z459,Z4406,Z459,Z459⟩,⟨(R u29 Z1477 29),Z5449,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z6084,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3206 u128 128),Z7309,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4630 u39 39) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5579,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),(R Z6532 u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3564,Z7552,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R Z7836 u128 128),(R u65 Z67 65)⟩,⟨(R u88 Z1180 88),(R (R Z4851 u39 39) u103 103),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1963,(R (R Z5730 u39 39) u103 103),Z1963,Z1963⟩,⟨Z2786,Z6812,Z2786,Z2786⟩⟩,⟨⟨(R u78 Z293 78),Z4202,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1370,Z5261,Z1370,Z1370⟩,⟨Z2209,(R (R Z5833 u39 39) u103 103),Z2209,Z2209⟩,⟨(R u124 Z2985 124),Z7054,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z550,Z4463,Z550,Z550⟩,⟨(R u29 Z1502 29),Z5476,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),Z6212,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3263,Z7351,Z3263,Z3263⟩⟩,⟨⟨(R u20 Z941 20),Z4668,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1762,(R (R Z5609 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u49 Z2588 49),Z6596,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3613,(R Z7587 u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3855,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R Z1248 u84 84) 88),(R (R Z4878 u39 39) u103 103),(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨Z2046,(R (R Z5753 u39 39) u103 103),Z2046,Z2046⟩,⟨(R Z2838 u103 103),(R Z6847 u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z349 u103 103),Z4230,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1396,(R (R Z5287 u39 39) u103 103),Z1396,Z1396⟩,⟨(R u124 (R u108 Z2274 108) 124),Z5865,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 Z3031 124),(R Z7106 u128 128),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4527,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u29 Z1554 29),(R (R Z5513 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),Z6288,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3326,Z7491,Z3326,Z3326⟩⟩,⟨⟨(R u20 Z1003 20),Z4720,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1825,Z5648,Z1825,Z1825⟩,⟨(R u20 Z2644 20),(R Z6688 u128 128),(R u20 Z2644 20),(R u20 Z2644 20)⟩,⟨Z3651,(R Z7696 u128 128),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R Z7747 u128 128),(R u1 Z18 1)⟩,⟨(R Z1116 u24 24),Z4804,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u108 Z1861 108),(R (R Z5682 u39 39) u103 103),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2748,Z6758,Z2748,Z2748⟩⟩,⟨⟨(R Z190 u84 84),Z3983,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1316,Z5223,Z1316,Z1316⟩,⟨(R Z2077 u103 103),(R (R Z5792 u39 39) u103 103),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2878,(R Z6880 u128 128),Z2878,Z2878⟩⟩,⟨⟨Z392,Z4343,Z392,Z392⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5426,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u109 Z2316 109),Z6024,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7249,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z776 u77 77),Z4594,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1604,(R (R Z5559 u39 39) u103 103),Z1604,Z1604⟩,⟨(R u113 Z2518 113),Z6436,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3510,(R Z7530 u128 128),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z35,Z3767,(R Z7793 u128 128),Z35⟩,⟨Z1140,Z4828,Z1140,Z1140⟩,⟨Z1946,Z5716,Z1946,Z1946⟩,⟨Z2772,Z6796,Z2772,Z2772⟩⟩,⟨⟨(R u78 Z275 78),Z4026,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1348,Z5245,Z1348,Z1348⟩,⟨(R Z2159 u44 44),Z5816,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2965,Z6957,Z2965,Z2965⟩⟩,⟨⟨(R u78 Z491 78),Z4422,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1485 93),Z5458,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),Z6128,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3211,Z7314,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4635 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5586,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),Z6548,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3570,(R Z7556 u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R (R Z4860 u39 39) u103 103),Z1193,Z1193⟩,⟨Z1971,Z5734,Z1971,Z1971⟩,⟨Z2796,Z6829,Z2796,Z2796⟩⟩,⟨⟨Z314,Z4211,Z314,Z314⟩,⟨Z1382,Z5266,Z1382,Z1382⟩,⟨Z2215,Z5843,Z2215,Z2215⟩,⟨Z2990,Z7085,Z2990,Z2990⟩⟩,⟨⟨Z557,(R (R Z4483 u39 39) u103 103),Z557,Z557⟩,⟨(R u29 Z1509 29),(R (R Z5484 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2409 109),Z6228,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3272,Z7357,Z3272,Z3272⟩⟩,⟨⟨Z980,Z4694,Z980,Z980⟩,⟨Z1789,Z5624,Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z6616,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3619,(R Z7611 u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 (R Z1252 u84 84) 88),Z4885,(R u88 (R Z1252 u84 84) 88),(R u88 (R Z1252 u84 84) 88)⟩,⟨Z2050,(R (R Z5762 u39 39) u103 103),Z2050,Z2050⟩,⟨Z2842,Z6853,Z2842,Z2842⟩⟩,⟨⟨Z353,Z4247,Z353,Z353⟩,⟨Z1406,Z5292,Z1406,Z1406⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5956,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 Z3035 124),Z7158,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),Z4538,(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨(R u29 Z1564 29),Z5523,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2499 49),Z6357,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3339,Z7496,Z3339,Z3339⟩⟩,⟨⟨(R (R u20 Z1010 20) u24 24),Z4769,(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨Z1834,Z5654,Z1834,Z1834⟩,⟨Z2660,Z6704,Z2660,Z2660⟩,⟨Z3671,Z7707,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3724,Z7761,(R u65 Z22 65)⟩,⟨(R Z1121 u24 24),Z4811,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1867,Z5688,Z1867,Z1867⟩,⟨Z2754,Z6766,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z195 1),Z3998,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,Z5228,Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z5797,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2887 u128 128),(R Z6900 u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z406,Z4355,Z406,Z406⟩,⟨(R u124 Z1446 124),Z5434,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2322 109),Z6040,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,Z7263,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z785 16),Z4606,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u16 Z1625 16),(R (R Z5565 u39 39) u103 103),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2523 49),Z6496,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3530,Z7535,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,Z7806,(R u1 Z41 1)⟩,⟨(R Z1169 u24 24),Z4837,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1950,Z5720,Z1950,Z1950⟩,⟨Z2777,Z6801,Z2777,Z2777⟩⟩,⟨⟨(R u78 Z282 78),Z4043,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1354,(R (R Z5250 u39 39) u103 103),Z1354,Z1354⟩,⟨(R u108 Z2166 108),(R (R Z5822 u39 39) u103 103),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2970 u60 60),Z6987,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u78 Z504 78),Z4432,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 Z1490 93),Z5464,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),Z6148,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3233,Z7321,Z3233,Z3233⟩⟩,⟨⟨(R u20 Z896 20),(R (R Z4644 u39 39) u103 103),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1734,Z5593,Z1734,Z1734⟩,⟨(R u113 Z2558 113),Z6564,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3577,(R Z7560 u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1231 88),Z4867,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1975,Z5741,Z1975,Z1975⟩,⟨Z2818,Z6834,Z2818,Z2818⟩⟩,⟨⟨(R Z325 u39 39),Z4219,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1386,Z5278,Z1386,Z1386⟩,⟨(R u108 Z2223 108),Z5852,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3018,Z7090,Z3018,Z3018⟩⟩,⟨⟨(R Z562 u76 76),Z4510,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1530 93),Z5489,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2421 109),Z6244,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3279,Z7372,Z3279,Z3279⟩⟩,⟨⟨(R Z986 u84 84),Z4704,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1814 u103 103),(R (R Z5628 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2612 113),Z6656,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3635,(R Z7622 u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1261 29),Z4899,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2054 u39 39),(R (R Z5767 u39 39) u103 103),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2848,Z6858,Z2848,Z2848⟩⟩,⟨⟨(R u16 Z358 16),Z4252,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1410,Z5299,Z1410,Z1410⟩,⟨(R u45 Z2298 45),Z5977,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3082 124),Z7174,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4550,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u29 Z1568 29),Z5531,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2506 113),Z6381,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3382,Z7513,Z3382,Z3382⟩⟩,⟨⟨(R u29 Z1044 29),Z4773,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1845,Z5658,Z1845,Z1845⟩,⟨(R Z2677 u84 84),Z6720,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3677,(R Z7722 u128 128),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,Z7771,(R u65 Z26 65)⟩,⟨Z1131,Z4815,Z1131,Z1131⟩,⟨Z1924,Z5700,Z1924,Z1924⟩,⟨Z2758,Z6771,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z232 65),Z4012,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1333,Z5234,Z1333,Z1333⟩,⟨(R u109 Z2121 109),Z5803,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),Z6946,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4367,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1470 29),Z5443,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,Z6064,Z2329,Z2329⟩,⟨Z3181,Z7281,Z3181,Z3181⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4616,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5571,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2528 49),Z6516,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3538,Z7542,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R Z7811 u128 128),(R u65 Z63 65)⟩,⟨(R Z1173 u24 24),Z4847,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1957,(R (R Z5725 u39 39) u103 103),Z1957,Z1957⟩,⟨Z2782,Z6807,Z2782,Z2782⟩⟩,⟨⟨(R u78 Z287 78),Z4194,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1359,Z5257,Z1359,Z1359⟩,⟨(R u108 Z2178 108),(R (R Z5827 u39 39) u103 103),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z2976 124),(R Z7026 u128 128),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u12 Z519 12),Z4442,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1497 93),Z5471,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6184,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R Z3258 u128 128),Z7344,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4648 u39 39) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1751,Z5603,Z1751,Z1751⟩,⟨(R u49 Z2578 49),Z6580,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3591,Z7580,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3848,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1241 88),Z4874,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2042,Z5746,Z2042,Z2042⟩,⟨(R Z2834 u103 103),Z6840,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z340,(R (R Z4224 u39 39) u103 103),Z340,Z340⟩,⟨Z1391,Z5283,Z1391,Z1391⟩,⟨Z2235,Z5858,Z2235,Z2235⟩,⟨(R u124 Z3026 124),(R Z7094 u128 128),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u12 Z568 12),Z4520,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5502,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R Z2456 u44 44),Z6272,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3318,(R Z7387 u128 128),Z3318,Z3318⟩⟩,⟨⟨(R u20 Z993 20),Z4715,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1819,Z5638,Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R Z6672 u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3644,(R Z7629 u128 128),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3880,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u93 Z1286 93),Z5211,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2068,Z5779,Z2068,Z2068⟩,⟨Z2857,Z6869,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z368 16),Z4328,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1414,Z5305,Z1414,Z1414⟩,⟨(R u45 Z2303 45),Z5992,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z7187 u128 128),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4559 u39 39) u103 103),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1582 93),Z5537,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2510 113),(R Z6400 u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3433,Z7518,Z3433,Z3433⟩⟩,⟨⟨(R u93 Z1076 93),Z4777,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1852 108),Z5666,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2713 113),Z6737,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3694,(R Z7729 u128 128),Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3713,(R Z7740 u128 128),(R u1 Z10 1)⟩,⟨Z1095,Z4800,Z1095,Z1095⟩,⟨(R u108 Z1858 108),Z5675,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2734,Z6754,Z2734,Z2734⟩⟩,⟨⟨Z180,Z3885,Z180,Z180⟩,⟨Z1304,Z5218,Z1304,Z1304⟩,⟨Z2073,Z5788,Z2073,Z2073⟩,⟨Z2872,Z6874,Z2872,Z2872⟩⟩,⟨⟨Z386,(R (R Z4339 u39 39) u103 103),Z386,Z386⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5419,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u109 Z2313 109),Z6012,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3105,Z7209,Z3105,Z3105⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4588,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),Z5552,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),Z6420,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3503,Z7525,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,Z7785,(R u65 Z31 65)⟩,⟨(R u88 Z1136 88),Z4824,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1941,Z5712,Z1941,Z1941⟩,⟨Z2768,(R Z6778 u128 128),Z2768,Z2768⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4020 u39 39) u103 103),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1344,Z5241,Z1344,Z1344⟩,⟨Z2156,Z5810,Z2156,Z2156⟩,⟨Z2953,Z6953,Z2953,Z2953⟩⟩,⟨⟨(R u12 Z462 12),Z4414,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1478 29),Z5455,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2335 45),Z6088,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3207 u128 128),Z7310,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4631 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5580,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),Z6533,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3566,Z7553,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R Z7839 u128 128),(R u65 Z68 65)⟩,⟨(R u88 Z1181 88),Z4852,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1966,(R (R Z5731 u39 39) u103 103),Z1966,Z1966⟩,⟨Z2787,Z6813,Z2787,Z2787⟩⟩,⟨⟨Z296,Z4203,Z296,Z296⟩,⟨Z1375,Z5262,Z1375,Z1375⟩,⟨(R Z2210 u44 44),(R (R Z5834 u39 39) u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z2986 124),Z7057,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z551,Z4466,Z551,Z551⟩,⟨(R u29 Z1504 29),Z5480,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2394 45),Z6216,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3266,Z7353,Z3266,Z3266⟩⟩,⟨⟨(R u20 Z943 20),Z4670,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1763,Z5612,Z1763,Z1763⟩,⟨(R u49 Z2589 49),(R Z6600 u128 128),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3614,Z7599,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3856,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R Z1249 u84 84) 88),(R (R Z4879 u39 39) u103 103),(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨Z2047,Z5756,Z2047,Z2047⟩,⟨(R Z2839 u103 103),Z6848,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z350 u103 103),Z4238,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1400,(R (R Z5288 u39 39) u103 103),Z1400,Z1400⟩,⟨(R u124 (R u108 Z2276 108) 124),Z5868,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 Z3032 124),Z7122,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z4528,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u29 Z1555 29),Z5516,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2491 49),(R Z6292 u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3327,Z7492,Z3327,Z3327⟩⟩,⟨⟨(R u20 Z1004 20),Z4730,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1828,Z5649,Z1828,Z1828⟩,⟨(R u20 Z2647 20),Z6692,(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3653,Z7699,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,Z7754,(R u65 Z19 65)⟩,⟨(R Z1117 u24 24),(R (R Z4805 u39 39) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u108 Z1862 108),(R (R Z5683 u39 39) u103 103),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2749,Z6759,Z2749,Z2749⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3984,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1321,Z5224,Z1321,Z1321⟩,⟨(R Z2079 u103 103),(R (R Z5794 u39 39) u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u88 Z2879 88),Z6881,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u88 Z395 88),Z4346,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5427,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u109 Z2318 109),(R Z6028 u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7251,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),Z4595,(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨Z1606,(R (R Z5560 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2519 113),Z6440,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3512,Z7531,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3769,(R Z7796 u128 128),(R u1 Z36 1)⟩,⟨Z1146,Z4829,Z1146,Z1146⟩,⟨Z1947,(R (R Z5717 u39 39) u103 103),Z1947,Z1947⟩,⟨Z2773,Z6797,Z2773,Z2773⟩⟩,⟨⟨Z276,Z4030,Z276,Z276⟩,⟨Z1349,Z5246,Z1349,Z1349⟩,⟨(R Z2160 u44 44),(R (R Z5817 u39 39) u103 103),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z2967 u60 60),(R Z6958 u128 128),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u78 Z492 78),Z4427,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 Z1486 93),Z5459,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),Z6132,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3216,Z7315,Z3216,Z3216⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4636 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,Z5587,Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z6552,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3572,Z7557,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3827,Z88,Z88⟩,⟨Z1200,Z4861,Z1200,Z1200⟩,⟨Z1972,Z5737,Z1972,Z1972⟩,⟨Z2809,Z6830,Z2809,Z2809⟩⟩,⟨⟨Z317,Z4212,Z317,Z317⟩,⟨Z1383,Z5267,Z1383,Z1383⟩,⟨(R u108 Z2217 108),Z5845,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2997,Z7086,Z2997,Z2997⟩⟩,⟨⟨(R Z559 u76 76),Z4486,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1527 93),(R (R Z5486 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2411 109),(R Z6232 u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3273,Z7362,Z3273,Z3273⟩⟩,⟨⟨(R Z983 u84 84),Z4696,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1791 u39 39),(R (R Z5625 u39 39) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2603 113),Z6620,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3620,Z7618,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R Z1253 u84 84) 88),Z4887,(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨(R Z2051 u39 39),(R (R Z5763 u39 39) u103 103),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2843,Z6854,Z2843,Z2843⟩⟩,⟨⟨Z354,Z4248,Z354,Z354⟩,⟨Z1407,Z5293,Z1407,Z1407⟩,⟨(R u124 (R u108 Z2285 108) 124),Z5960,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3044,Z7165,Z3044,Z3044⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4546,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1565 29),(R (R Z5524 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2500 49),Z6365,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3372,Z7498,Z3372,Z3372⟩⟩,⟨⟨(R (R u20 Z1011 20) u24 24),Z4770,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1837,(R (R Z5655 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u124 Z2662 124),(R Z6708 u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3672,Z7708,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R Z7762 u128 128),(R u65 Z23 65)⟩,⟨(R u88 Z1122 88),Z4812,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1871,Z5693,Z1871,Z1871⟩,⟨Z2755,Z6768,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z221 65),Z4007,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1328,Z5230,Z1328,Z1328⟩,⟨(R u109 Z2110 109),Z5800,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2895 49),Z6903,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4356,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 Z1452 124),(R (R Z5435 u39 39) u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2323 109),Z6049,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3169,Z7266,Z3169,Z3169⟩⟩,⟨⟨(R u16 Z786 16),Z4608,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R Z1628 u24 24),Z5567,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2524 49),Z6500,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3531,(R Z7538 u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R Z7807 u128 128),(R u1 Z42 1)⟩,⟨(R Z1170 u24 24),Z4838,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1951,Z5721,Z1951,Z1951⟩,⟨Z2778,Z6803,Z2778,Z2778⟩⟩,⟨⟨(R u78 Z284 78),Z4044,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1355,Z5253,Z1355,Z1355⟩,⟨Z2171,(R (R Z5823 u39 39) u103 103),Z2171,Z2171⟩,⟨(R Z2972 u60 60),(R Z6991 u128 128),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z509 u76 76),Z4434,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z5465 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6152,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3234,Z7324,Z3234,Z3234⟩⟩,⟨⟨Z928,(R (R Z4645 u39 39) u103 103),Z928,Z928⟩,⟨Z1735,Z5599,Z1735,Z1735⟩,⟨Z2575,(R Z6565 u128 128),Z2575,Z2575⟩,⟨Z3578,(R Z7563 u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3843,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1235 88),(R (R Z4868 u39 39) u103 103),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1976,Z5742,Z1976,Z1976⟩,⟨Z2822,Z6835,Z2822,Z2822⟩⟩,⟨⟨Z328,Z4220,Z328,Z328⟩,⟨Z1388,Z5279,Z1388,Z1388⟩,⟨(R u108 Z2224 108),Z5853,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3020 u60 60),Z7091,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z563 u76 76),Z4516,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1531 93),Z5494,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2424 109),Z6252,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3280,Z7373,Z3280,Z3280⟩⟩,⟨⟨Z988,Z4706,Z988,Z988⟩,⟨Z1815,(R (R Z5630 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u113 Z2613 113),Z6660,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3637,Z7623,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3877,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1266 29),Z4900,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2055 u39 39),Z5770,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2851,Z6859,Z2851,Z2851⟩⟩,⟨⟨Z360,Z4318,Z360,Z360⟩,⟨Z1411,Z5301,Z1411,Z1411⟩,⟨(R u45 Z2299 45),Z5980,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7177,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4551,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u29 Z1569 29),Z5533,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2507 113),Z6383,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3385,Z7514,Z3385,Z3385⟩⟩,⟨⟨(R u29 Z1050 29),Z4774,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u108 Z1846 108),Z5659,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2681,Z6725,Z2681,Z2681⟩,⟨Z3689,Z7723,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,Z7772,(R u65 Z27 65)⟩,⟨(R u88 Z1132 88),Z4816,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1930,Z5701,Z1930,Z1930⟩,⟨Z2760,Z6773,Z2760,Z2760⟩⟩,⟨⟨(R u65 Z233 65),Z4015,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1335,Z5235,Z1335,Z1335⟩,⟨(R u109 Z2122 109),Z5805,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),Z6948,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4390 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1471 29),Z5444,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2330 45),Z6068,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3182,Z7285,Z3182,Z3182⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4619,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5572,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2530 49),Z6520,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3539,Z7543,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3811,(R Z7814 u128 128),(R u65 Z64 65)⟩,⟨(R u88 Z1175 88),Z4848,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1960,(R (R Z5726 u39 39) u103 103),Z1960,Z1960⟩,⟨Z2783,Z6808,Z2783,Z2783⟩⟩,⟨⟨(R u78 Z288 78),Z4195,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1360,Z5258,Z1360,Z1360⟩,⟨Z2182,(R (R Z5828 u39 39) u103 103),Z2182,Z2182⟩,⟨Z2979,Z7029,Z2979,Z2979⟩⟩,⟨⟨(R u12 Z522 12),Z4443,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5472,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2382,Z6196,Z2382,Z2382⟩,⟨(R Z3259 u128 128),Z7347,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z933 u84 84),Z4650,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1759,Z5604,Z1759,Z1759⟩,⟨(R u49 Z2579 49),Z6584,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3593,Z7582,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3850,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1242 88),Z4875,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2043,Z5748,Z2043,Z2043⟩,⟨Z2835,Z6842,Z2835,Z2835⟩⟩,⟨⟨Z343,Z4226,Z343,Z343⟩,⟨Z1393,Z5284,Z1393,Z1393⟩,⟨Z2241,Z5859,Z2241,Z2241⟩,⟨(R u124 Z3028 124),Z7096,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R (R Z4522 u39 39) u103 103),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u93 Z1535 93),Z5505,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u108 Z2466 108),Z6276,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3319,Z7390,Z3319,Z3319⟩⟩,⟨⟨(R u20 Z997 20),Z4716,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1821,Z5643,Z1821,Z1821⟩,⟨(R u113 Z2617 113),Z6676,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3645,Z7688,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3881,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u93 Z1287 93),Z5213,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2069,Z5781,Z2069,Z2069⟩,⟨(R Z2862 u24 24),Z6870,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨Z380,Z4332,Z380,Z380⟩,⟨(R u20 Z1415 20),Z5306,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2305 45),Z5993,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3093 124),Z7204,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z724,(R (R Z4560 u39 39) u103 103),Z724,Z724⟩,⟨(R u93 Z1583 93),Z5541,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2511 113),Z6408,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3434,Z7520,Z3434,Z3434⟩⟩,⟨⟨(R u93 Z1077 93),Z4780,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u108 Z1853 108),Z5667,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2714 113),Z6742,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3707,Z7733,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3715,Z7742,(R u1 Z12 1)⟩,⟨Z1105,Z4801,Z1105,Z1105⟩,⟨(R u108 Z1859 108),Z5679,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2742,Z6755,Z2742,Z2742⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3886,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1307,Z5220,Z1307,Z1307⟩,⟨Z2075,(R (R Z5789 u39 39) u103 103),Z2075,Z2075⟩,⟨(R u88 Z2873 88),Z6876,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u88 Z389 88),(R (R Z4340 u39 39) u103 103),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u20 Z1424 20),Z5422,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2314 109),Z6016,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7243,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z4591 u39 39) u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1594 93),Z5554,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2516 113),Z6428,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3506,Z7526,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R Z7786 u128 128),(R u65 Z32 65)⟩,⟨(R u88 Z1137 88),Z4825,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1943,Z5713,Z1943,Z1943⟩,⟨Z2769,Z6793,Z2769,Z2769⟩⟩,⟨⟨(R Z269 u14 14),Z4022,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1345,Z5242,Z1345,Z1345⟩,⟨(R Z2157 u44 44),Z5812,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2963,Z6955,Z2963,Z2963⟩⟩,⟨⟨(R u12 Z473 12),Z4418,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1483 29),(R (R Z5456 u39 39) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),(R Z6100 u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3208 u128 128),Z7311,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4632 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5582,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),Z6536,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3568,Z7554,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,Z7844,(R u65 Z69 65)⟩,⟨(R u88 Z1184 88),Z4857,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1968,Z5732,Z1968,Z1968⟩,⟨Z2791,Z6815,Z2791,Z2791⟩⟩,⟨⟨Z300,Z4206,Z300,Z300⟩,⟨Z1380,Z5263,Z1380,Z1380⟩,⟨(R Z2211 u44 44),(R (R Z5837 u39 39) u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z2987 124),Z7082,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z555,Z4467,Z555,Z555⟩,⟨(R u29 Z1505 29),(R (R Z5482 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2395 45),Z6220,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3267,Z7354,Z3267,Z3267⟩⟩,⟨⟨Z962,Z4671,Z962,Z962⟩,⟨Z1765,(R (R Z5617 u39 39) u103 103),Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z6608,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3615,Z7606,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R Z1250 u84 84) 88),(R (R Z4881 u39 39) u103 103),(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,⟨Z2048,Z5759,Z2048,Z2048⟩,⟨Z2840,Z6850,Z2840,Z2840⟩⟩,⟨⟨(R Z351 u103 103),Z4239,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1402,(R (R Z5290 u39 39) u103 103),Z1402,Z1402⟩,⟨(R u108 Z2279 108),Z5871,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u124 Z3033 124),Z7123,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u12 Z579 12),Z4532,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1556 29),Z5517,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2492 49),Z6349,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3333,Z7493,Z3333,Z3333⟩⟩,⟨⟨(R u20 Z1005 20),Z4731,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1830,Z5652,Z1830,Z1830⟩,⟨(R Z2649 u60 60),Z6696,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3654,Z7700,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3721,Z7757,(R u65 Z20 65)⟩,⟨(R Z1118 u24 24),Z4806,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1863,(R (R Z5685 u39 39) u103 103),Z1863,Z1863⟩,⟨Z2750,(R Z6763 u128 128),Z2750,Z2750⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3990,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1322,Z5226,Z1322,Z1322⟩,⟨(R Z2080 u103 103),(R (R Z5795 u39 39) u103 103),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u88 Z2882 88),(R Z6883 u128 128),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u88 Z398 88),Z4350,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1440,Z5430,Z1440,Z1440⟩,⟨(R u109 Z2319 109),Z6032,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7257,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z4599,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u16 Z1612 16),(R (R Z5561 u39 39) u103 103),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2521 113),Z6444,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3527,Z7533,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3771,Z7803,(R u1 Z39 1)⟩,⟨Z1148,(R (R Z4830 u39 39) u103 103),Z1148,Z1148⟩,⟨Z1948,Z5718,Z1948,Z1948⟩,⟨Z2774,Z6798,Z2774,Z2774⟩⟩,⟨⟨Z277,Z4034,Z277,Z277⟩,⟨Z1350,Z5247,Z1350,Z1350⟩,⟨(R Z2162 u44 44),(R (R Z5818 u39 39) u103 103),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2968 u60 60),Z6960,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u78 Z502 78),Z4430,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1488 93),Z5460,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6136,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3228,Z7316,Z3228,Z3228⟩⟩,⟨⟨Z883,(R (R Z4642 u39 39) u103 103),Z883,Z883⟩,⟨Z1723,Z5588,Z1723,Z1723⟩,⟨(R u113 Z2556 113),Z6556,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3574,Z7558,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1229 88),Z4863,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1973,Z5738,Z1973,Z1973⟩,⟨(R Z2810 u39 39),Z6831,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z322 u39 39),Z4215,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1384,(R (R Z5269 u39 39) u103 103),Z1384,Z1384⟩,⟨(R u108 Z2219 108),Z5846,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2999,Z7087,Z2999,Z2999⟩⟩,⟨⟨(R Z560 u76 76),Z4487,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1528 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2412 109),Z6240,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3274,Z7364,Z3274,Z3274⟩⟩,⟨⟨(R Z984 u84 84),Z4702,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1812 u103 103),(R (R Z5626 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2604 113),Z6624,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3632,Z7620,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,Z4888,Z1254,Z1254⟩,⟨(R Z2052 u39 39),(R (R Z5764 u39 39) u103 103),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2845,(R Z6855 u128 128),Z2845,Z2845⟩⟩,⟨⟨(R u16 Z355 16),Z4250,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1408,Z5294,Z1408,Z1408⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5964,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3051,(R Z7166 u128 128),Z3051,Z3051⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4547,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1566 29),Z5527,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2502 49),Z6372,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3373,(R Z7500 u128 128),Z3373,Z3373⟩⟩,⟨⟨(R (R u20 Z1015 20) u24 24),Z4771,(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨(R Z1840 u44 44),Z5656,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u124 Z2665 124),(R Z6712 u128 128),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3674,(R Z7711 u128 128),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R Z7765 u128 128),(R u65 Z24 65)⟩,⟨(R u88 Z1124 88),Z4813,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 Z1906 109),Z5697,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2756,Z6769,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z226 65),Z4008,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1329,Z5231,Z1329,Z1329⟩,⟨(R u109 Z2115 109),Z5801,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),Z6918,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4362,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1460 u76 76) u84 84),Z5438,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2325 109),Z6052,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3176,Z7267,Z3176,Z3176⟩⟩,⟨⟨(R u16 Z787 16),Z4614,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u88 Z1637 88),Z5568,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2525 49),Z6504,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3533,Z7540,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,Z7808,(R u1 Z44 1)⟩,⟨(R Z1171 u24 24),Z4840,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1953,Z5723,Z1953,Z1953⟩,⟨Z2780,Z6804,Z2780,Z2780⟩⟩,⟨⟨Z285,Z4047,Z285,Z285⟩,⟨Z1356,Z5254,Z1356,Z1356⟩,⟨(R u108 Z2176 108),(R (R Z5824 u39 39) u103 103),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z2973 124),Z7011,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z512,(R (R Z4438 u39 39) u103 103),Z512,Z512⟩,⟨(R u93 Z1493 93),Z5467,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),Z6156,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3235,Z7327,Z3235,Z3235⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4646 u39 39) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1736,(R (R Z5600 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u49 Z2576 49),(R Z6568 u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3579,(R Z7565 u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3845,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1236 88),Z4869,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2030,Z5743,Z2030,Z2030⟩,⟨Z2828,(R Z6838 u128 128),Z2828,Z2828⟩⟩,⟨⟨Z331,(R (R Z4222 u39 39) u103 103),Z331,Z331⟩,⟨Z1389,Z5280,Z1389,Z1389⟩,⟨(R u108 Z2225 108),Z5855,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3021 u60 60),Z7092,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4518,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5499,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2435,Z6256,Z2435,Z2435⟩,⟨Z3284,Z7383,Z3284,Z3284⟩⟩,⟨⟨(R u20 Z991 20),Z4708,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1817 u103 103),(R (R Z5631 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2614 113),Z6664,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3639,Z7625,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z139,Z3878,Z139,Z139⟩,⟨(R u29 Z1267 29),Z4903,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2056,Z5775,Z2056,Z2056⟩,⟨Z2852,Z6861,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z362 16),Z4326,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1412,Z5302,Z1412,Z1412⟩,⟨(R u45 Z2301 45),Z5988,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3087 124),Z7179,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4552,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2508 113),Z6385,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3427,Z7516,Z3427,Z3427⟩⟩,⟨⟨(R u29 Z1051 29),Z4775,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u108 Z1849 108),(R (R Z5664 u39 39) u103 103),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2682 49),Z6734,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3690,Z7725,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,Z7774,(R u65 Z28 65)⟩,⟨(R u88 Z1133 88),Z4817,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1936,Z5703,Z1936,Z1936⟩,⟨Z2762,Z6774,Z2762,Z2762⟩⟩,⟨⟨(R Z244 u77 77),Z4016,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1336,Z5236,Z1336,Z1336⟩,⟨(R u109 Z2128 109),Z5806,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,Z6949,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4391 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1473 29),Z5445,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),Z6072,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3183,(R Z7286 u128 128),Z3183,Z3183⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4623 u39 39) u103 103),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5573,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),Z6524,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3540,Z7544,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,Z7833,(R u65 Z65 65)⟩,⟨(R u88 Z1177 88),Z4849,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1961,(R (R Z5727 u39 39) u103 103),Z1961,Z1961⟩,⟨Z2784,Z6809,Z2784,Z2784⟩⟩,⟨⟨(R u78 Z290 78),Z4196,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1368,Z5259,Z1368,Z1368⟩,⟨Z2187,(R (R Z5830 u39 39) u103 103),Z2187,Z2187⟩,⟨(R u124 Z2983 124),(R Z7033 u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z531,Z4444,Z531,Z531⟩,⟨Z1500,(R (R Z5473 u39 39) u103 103),Z1500,Z1500⟩,⟨(R u45 Z2383 45),Z6200,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3260 u128 128),Z7348,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z934,Z4659,Z934,Z934⟩,⟨Z1760,Z5606,Z1760,Z1760⟩,⟨(R u49 Z2586 49),Z6588,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3594,Z7583,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3852,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1243 88),(R (R Z4876 u39 39) u103 103),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2044,Z5749,Z2044,Z2044⟩,⟨(R Z2836 u103 103),Z6843,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z347,Z4227,Z347,Z347⟩,⟨Z1394,(R (R Z5285 u39 39) u103 103),Z1394,Z1394⟩,⟨(R u108 Z2269 108),Z5862,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3029 124),Z7099,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R (R Z4523 u39 39) u103 103),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5508,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u108 Z2472 108),Z6280,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3320,(R Z7391 u128 128),Z3320,Z3320⟩⟩,⟨⟨(R u20 Z998 20),Z4718,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1822,Z5645,Z1822,Z1822⟩,⟨Z2626,Z6680,Z2626,Z2626⟩,⟨Z3647,Z7691,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3882,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u93 Z1292 93),(R (R Z5214 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2070,Z5782,Z2070,Z2070⟩,⟨(R Z2864 u24 24),Z6871,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u88 Z382 88),Z4334,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u12 Z1416 12),Z5308,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2306 45),Z5996,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7205,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4576,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1590 93),(R (R Z5543 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),Z6409,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3437,(R Z7521 u128 128),Z3437,Z3437⟩⟩,⟨⟨(R u93 Z1082 93),Z4782,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1854,Z5670,Z1854,Z1854⟩,⟨(R u113 Z2719 113),(R Z6747 u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3708,Z7735,Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28993 ok28993)
