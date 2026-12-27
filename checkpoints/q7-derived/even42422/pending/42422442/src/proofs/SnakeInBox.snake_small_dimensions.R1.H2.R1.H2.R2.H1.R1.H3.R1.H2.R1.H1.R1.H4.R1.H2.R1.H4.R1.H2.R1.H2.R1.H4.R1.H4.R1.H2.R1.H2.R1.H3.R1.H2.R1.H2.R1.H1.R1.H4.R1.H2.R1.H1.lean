import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s21300 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136352327729216) (lf 57349) (lf 57349)) (node (lf 134702322573477) (lf 82472499068936) (lf 134702322573477) (lf 134702322573477)) (lf 118211661586583) (lf 9298276040563618513108)) (node (node (lf 1006739467) (lf 9371909854331165917228) (lf 1006739467) (lf 1006739467)) (node (lf 1564827) (lf 91269531746326) (lf 1564827) (lf 1564827)) (lf 8523603999) (lf 139104664527037)) (node (node (lf 100615985488007) (lf 9298122893429356281928) (lf 100615985488007) (lf 100615985488007)) (node (lf 117111747289221) (lf 130855037943876) (lf 117111747289221) (lf 117111747289221)) (lf 15503777959) (lf 3178809)) (node (node (lf 1351817) (lf 16845553686) (lf 1351817) (lf 1351817)) (lf 114912724082829) (lf 69826438324271) (lf 3359103))) (node (node (node (lf 1409392645) (lf 1736788) (lf 1409392645) (lf 1409392645)) (node (lf 65424767508519) (lf 9002902895471056437256) (lf 65424767508519) (lf 65424767508519)) (lf 8120967255) (lf 140204444672215)) (node (node (lf 918828891447050372) (lf 7896107282434980642868) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8389107765) (lf 129752439291926) (lf 8389107765) (lf 8389107765)) (lf 1892581) (lf 3187075)) (node (node (lf 1269899) (lf 1130481580922486792) (lf 1269899) (lf 1269899)) (node (lf 1035945575462789254) (lf 134154378182736) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 136905372803301) (lf 3162439)) (node (node (lf 1417261) (lf 936849887965347896) (lf 1417261) (lf 1417261)) (lf 53331750395977) (lf 62129856946257) (lf 138549069316126))) (node (node (node (lf 1006706695) (lf 138555109113976) (lf 1006706695) (lf 1006706695)) (node (lf 66524279136309) (lf 8559955859918876213260) (lf 66524279136309) (lf 66524279136309)) (lf 1810587) (lf 9372063017957162926262)) (node (node (lf 14161191059) (lf 9150485880549023481910) (lf 14161191059) (lf 14161191059)) (node (lf 4228309023) (lf 107763280150566) (lf 4228309023) (lf 4228309023)) (lf 7852564517) (lf 3195149)) (node (node (lf 15033958558) (lf 16845438984) (lf 15033958558) (lf 15033958558)) (lf 7047028805) (lf 16040943787) (lf 3408225)) (node (node (lf 16040452239) (lf 1130533262130511942) (lf 16040452239) (lf 16040452239)) (lf 14430150867) (lf 1085498367919587536) (lf 105564793733166))) (node (node (node (lf 11208417415) (lf 136350046027806) (lf 11208417415) (lf 11208417415)) (node (lf 16711622837) (lf 82473304375316) (lf 16711622837) (lf 16711622837)) (lf 8389369933) (lf 136905641238713)) (node (node (lf 1237015) (lf 7822338327135587500096) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702584) (lf 9003056044246666379320) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047274567) (lf 3490079)) (node (node (lf 1324114369164140550) (lf 1130504671472320532) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 128107132035209) (lf 132507057823917) (lf 3178869)) (node (node (lf 3691421747) (lf 1130537662727225452) (lf 3691421747) (lf 3691421747)) (lf 134705007206597) (lf 139104933028083) (lf 138550545711156)))) (node (node (node (node (lf 1106053) (lf 1638472) (lf 1106053) (lf 1106053)) (node (lf 134702859460757) (lf 8707610875103090622472) (lf 134702859460757) (lf 134702859460757)) (lf 135804653068439) (lf 9298262528114529304756)) (node (node (lf 11476787339) (lf 7379562416274619760686) (lf 11476787339) (lf 11476787339)) (node (lf 2056371) (lf 7305793441184017317910) (lf 2056371) (lf 2056371)) (lf 17114587351) (lf 1139548160517701820)) (node (node (lf 1237141) (lf 136353133035596) (lf 1237141) (lf 1237141)) (node (lf 1026932878649892996) (lf 9002947965552190685254) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 108807751488355205487820872) (lf 3391803)) (node (node (lf 1908921) (lf 1130511269750145062) (lf 1908921) (lf 1908921)) (lf 130306155323589) (lf 140203907735783) (lf 3539327))) (node (node (node (lf 4630814725) (lf 2031736) (lf 4630814725) (lf 4630814725)) (node (lf 135802102669479) (lf 9002947931467330224136) (lf 135802102669479) (lf 135802102669479)) (lf 8120868937) (lf 136905775308983)) (node (node (lf 25840603750411) (lf 116560312827956) (lf 25840603750411) (lf 25840603750411)) (node (lf 12953559221) (lf 135249997512726) (lf 12953559221) (lf 12953559221)) (lf 1990887) (lf 3293443)) (node (node (lf 156136825651212) (lf 1130504670667014152) (lf 156136825651212) (lf 156136825651212)) (node (lf 4899528773) (lf 130857453863016) (lf 4899528773) (lf 4899528773)) (lf 16712016101) (lf 3293511)) (node (node (lf 11611185293) (lf 1130537659237564472) (lf 11611185293) (lf 11611185293)) (lf 1513262256791060552) (lf 1657386792662138960) (lf 100067101294636))) (node (node (node (lf 1543626759) (lf 8855211861385427648542) (lf 1543626759) (lf 1543626759)) (node (lf 1405189058732695606) (lf 90169349013516) (lf 1405189058732695606) (lf 1405189058732695606)) (lf 1728715) (lf 8121147509)) (node (node (lf 7748434236364146507923) (lf 116560447045686) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523341855) (lf 8707908129171172032550) (lf 8523341855) (lf 8523341855)) (lf 15638241477) (lf 3162391)) (node (node (lf 12148121765) (lf 1044920335097200652) (lf 12148121765) (lf 12148121765)) (lf 5436416009) (lf 68727060930637) (lf 3162467)) (node (node (lf 1433773) (lf 16845946950) (lf 1433773) (lf 1433773)) (lf 14430134419) (lf 16443662515) (lf 116559910174766))) (node (node (node (lf 1122313) (lf 9298113863140357341214) (lf 1122313) (lf 1122313)) (node (lf 2039993) (lf 8560172037099036901396) (lf 2039993) (lf 2039993)) (lf 15101305037) (lf 1121531563521933496)) (node (node (lf 10256777044238822162438) (lf 136352327729216) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1581241) (lf 130854232637496) (lf 1581241) (lf 1581241)) (lf 7986798663) (lf 3260709)) (node (node (lf 15503646887) (lf 1130534358286712852) (lf 15503646887) (lf 15503646887)) (lf 1044949476249747592) (lf 139104127590605) (lf 3252619)) (node (node (lf 12282388627) (lf 16846274670) (lf 12282388627) (lf 12282388627)) (lf 990909030104334484) (lf 139104664576181) (lf 112162400469046)))) (node (node (node (node (lf 1204359) (lf 138551887888456) (lf 1204359) (lf 1204359)) (node (lf 9002857885867424759956) (lf 7305793433487435923464) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1108007568553951382) (lf 69827109511223)) (node (node (lf 3020005387) (lf 139649654702126) (lf 3020005387) (lf 3020005387)) (node (lf 9224227824150015983770) (lf 7674737329858134196246) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1585320401457348688) (lf 14093884496544365527102)) (node (node (lf 1515671) (lf 139652339056726) (lf 1515671) (lf 1515671)) (node (lf 1468229559387750471) (lf 130855172161606) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 13282196226605860044872) (lf 3473729)) (node (node (lf 3154485291) (lf 1130533259983028262) (lf 3154485291) (lf 3154485291)) (lf 130305886822541) (lf 140203773452463) (lf 100066161770526))) (node (node (node (lf 10000375941) (lf 136353669906516) (lf 10000375941) (lf 10000375941)) (node (lf 7010591510958326464662) (lf 9003074032256896827400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1549304248285167688) (lf 140204310323415)) (node (node (lf 783713206178758790) (lf 139650057355316) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16980091053) (lf 8560181053094384680996) (lf 16980091053) (lf 16980091053)) (lf 7315726437) (lf 3547567)) (node (node (lf 10671546511) (lf 1044920334828765192) (lf 10671546511) (lf 10671546511)) (node (lf 57729796874311) (lf 135255768875116) (lf 57729796874311) (lf 57729796874311)) (lf 16175145161) (lf 3244369)) (node (node (lf 1433647) (lf 1130512371275055172) (lf 1433647) (lf 1433647)) (lf 132506252353741) (lf 16175194349) (lf 1409068))) (node (node (node (lf 4764917767) (lf 9150395795362336374814) (lf 4764917767) (lf 4764917767)) (node (lf 12416639157) (lf 114358605185036) (lf 12416639157) (lf 12416639157)) (lf 9224371956932425629850) (lf 8121147449)) (node (node (lf 10182981059645083369476) (lf 9150548930943806783542) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819292319) (lf 8560172056890246201400) (lf 12819292319) (lf 12819292319)) (lf 15906676901) (lf 3440925)) (node (node (lf 15369412773) (lf 1130537656284774412) (lf 15369412773) (lf 15369412773)) (lf 128106595147973) (lf 139104396091627) (lf 3211625)) (node (node (lf 1974447) (lf 16846028880) (lf 1974447) (lf 1974447)) (lf 7852433477) (lf 9224480056519836713138) (lf 139649654702126))) (node (node (node (lf 145140366778374) (lf 9297969755648862617644) (lf 145140366778374) (lf 145140366778374)) (node (lf 11585104751533025017898) (lf 114359142055956) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 16980353229) (lf 1040507)) (node (node (lf 10671546503) (lf 9298113881832055013440) (lf 10671546503) (lf 10671546503)) (node (lf 11953940565910847266820) (lf 8560181070686570725444) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16577798375) (lf 3309863)) (node (node (lf 1368229) (lf 1130504671606538262) (lf 1368229) (lf 1368229)) (lf 13758980235) (lf 9298240007368016167116) (lf 3187075)) (node (node (lf 29140480991253) (lf 16846340214) (lf 29140480991253) (lf 29140480991253)) (lf 1098999269653250196) (lf 139104933028021) (lf 136351656640566)))) (node (node (node (node (lf 872488965) (lf 131955086458956) (lf 872488965) (lf 872488965)) (node (lf 1499191) (lf 9002893888271801679880) (lf 1499191) (lf 1499191)) (lf 6510272597) (lf 140204444672243)) (node (node (lf 112711552835723) (lf 7379562419573154644020) (lf 112711552835723) (lf 112711552835723)) (node (lf 532541) (lf 8560226081394077073430) (lf 532541) (lf 532541)) (lf 843877) (lf 1148555360443547838)) (node (node (lf 1515657) (lf 9150666041026793046100) (lf 1515657) (lf 1515657)) (node (lf 118210990497927) (lf 8707908152260916215888) (lf 118210990497927) (lf 118210990497927)) (lf 16175145191) (lf 3195205)) (node (node (lf 11745452171) (lf 11141341222) (lf 11745452171) (lf 11745452171)) (lf 8707854109071898132620) (lf 1144046262788341934) (lf 1294366))) (node (node (node (lf 13221666949) (lf 136354475212896) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651826838) (lf 135249057988616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1827037) (lf 9372063017957968363734)) (node (node (lf 95668115988614) (lf 7379562420672666271798) (lf 95668115988614) (lf 95668115988614)) (node (lf 4362592303) (lf 127554355527716) (lf 4362592303) (lf 4362592303)) (lf 7852630117) (lf 3260681)) (node (node (lf 8191210140077751713934) (lf 1130537656016338952) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 57729259986953) (lf 16040960235) (lf 3277145)) (node (node (lf 11142112669538808283150) (lf 13154607172) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 131956429430988) (lf 132507057856721) (lf 138550008840236))) (node (node (node (lf 13355786375) (lf 109961766567966) (lf 13355786375) (lf 13355786375)) (node (lf 16711622839) (lf 101164599672846) (lf 16711622839) (lf 16711622839)) (lf 8389402717) (lf 8121032761)) (node (node (lf 12147925125) (lf 109964048269376) (lf 12147925125) (lf 12147925125)) (node (lf 17114325151) (lf 9076689898154307928120) (lf 17114325151) (lf 17114325151)) (lf 9003074085041038983332) (lf 3359007)) (node (node (lf 30239724199943) (lf 1130494775464869902) (lf 30239724199943) (lf 30239724199943)) (lf 128106595147913) (lf 139104127639725) (lf 3285391)) (node (node (lf 16174817453) (lf 1130538761970434152) (lf 16174817453) (lf 16174817453)) (lf 102762974726246480931749908) (lf 68727597867061) (lf 1474612))) (node (node (node (lf 1122437) (lf 105564659515436) (lf 1122437) (lf 1122437)) (node (lf 1548443) (lf 7305649325995941199894) (lf 1548443) (lf 1548443)) (lf 8523620447) (lf 2056427)) (node (node (lf 14429642887) (lf 139651399532616) (lf 14429642887) (lf 14429642887)) (node (lf 112713432342661) (lf 9002947964452679057476) (lf 112713432342661) (lf 112713432342661)) (lf 16040911047) (lf 3359023)) (node (node (lf 1908903) (lf 1130537656955863062) (lf 1908903) (lf 1908903)) (lf 59928820162573) (lf 9298226494919463764140) (lf 3416479)) (node (node (lf 64324987297813) (lf 81372987424776) (lf 64324987297813) (lf 64324987297813)) (lf 5839052823) (lf 139104664461525) (lf 112163071557696))))) (node (node (node (node (node (lf 155653) (lf 138551351017536) (lf 155653) (lf 155653)) (node (lf 134702591025301) (lf 8707601867903835865096) (lf 134702591025301) (lf 134702591025301)) (lf 135804116164759) (lf 9298276040563618513076)) (node (node (lf 9597722763) (lf 6715425586424339398702) (lf 9597722763) (lf 9597722763)) (node (lf 2056383) (lf 7305739397988488773654) (lf 2056383) (lf 2056383)) (lf 15101321431) (lf 1139548161054703836)) (node (node (lf 118208171532423) (lf 9298276015816687157320) (lf 118208171532423) (lf 118208171532423)) (node (lf 125908377182341) (lf 134153572876356) (lf 125908377182341) (lf 125908377182341)) (lf 9076870068535266164902) (lf 3211577)) (node (node (lf 1908901) (lf 11007123492) (lf 1908901) (lf 1908901)) (lf 130305886871749) (lf 69826438291503) (lf 3383707))) (node (node (node (lf 2483134469) (lf 1753174) (lf 2483134469) (lf 2483134469)) (node (lf 65424767508503) (lf 108860778528776) (lf 65424767508503) (lf 65424767508503)) (lf 8120885321) (lf 140204444672183)) (node (node (lf 112161729912970) (lf 9150485879449511854132) (lf 112161729912970) (lf 112161729912970)) (node (lf 499757) (lf 130851950936086) (lf 499757) (lf 499757)) (lf 1925349) (lf 3227907)) (node (node (lf 156134677839884) (lf 1130484879457419272) (lf 156134677839884) (lf 156134677839884)) (node (lf 126458200121478) (lf 135253889826896) (lf 126458200121478) (lf 126458200121478)) (lf 132506789388489) (lf 3211591)) (node (node (lf 59926403915789) (lf 1130531062167699512) (lf 59926403915789) (lf 59926403915789)) (lf 62127843418185) (lf 62129856913489) (lf 139648580960286))) (node (node (node (lf 1543577607) (lf 139654620758136) (lf 1543577607) (lf 1543577607)) (node (lf 66524816023607) (lf 8707529812508821061644) (lf 66524816023607) (lf 66524816023607)) (lf 1827027) (lf 9372058511608756486326)) (node (node (lf 12013723795) (lf 9298059833138968330294) (lf 12013723795) (lf 12013723795)) (node (lf 8523341879) (lf 8560181054193896308774) (lf 8523341879) (lf 8523341879)) (lf 6778560549) (lf 3244301)) (node (node (lf 1351717) (lf 1130484879725854732) (lf 1351717) (lf 1351717)) (lf 4899512329) (lf 9224444023324234301610) (lf 3490145)) (node (node (lf 131403384971407) (lf 1130534361642156102) (lf 131403384971407) (lf 131403384971407)) (lf 16309199059) (lf 7986913395) (lf 109962840309806))) (node (node (node (lf 13355901063) (lf 138549069316126) (lf 13355901063) (lf 13355901063)) (node (lf 16711622837) (lf 9002839851673342902292) (lf 16711622837) (lf 16711622837)) (lf 761933) (lf 136905708437736)) (node (node (lf 47830836371475) (lf 9150503900445091135552) (lf 47830836371475) (lf 47830836371475)) (node (lf 175926223028284) (lf 9076843020541638803512) (lf 175926223028284) (lf 175926223028284)) (lf 7047274535) (lf 3178789)) (node (node (lf 12282355879) (lf 1130517865612050452) (lf 12282355879) (lf 12282355879)) (lf 1044949476249747652) (lf 139104396091597) (lf 3195253)) (node (node (lf 12282405043) (lf 15838961772) (lf 12282405043) (lf 12282405043)) (lf 121510330671253) (lf 136905641320661) (lf 139650057355316)))) (node (node (node (node (lf 1138821) (lf 116561655005256) (lf 1138821) (lf 1138821)) (node (lf 134702322458773) (lf 91268592222216) (lf 134702322458773) (lf 134702322458773)) (lf 135804116066455) (lf 9298276040562678857908)) (node (node (lf 13624270987) (lf 9371810776238875213870) (lf 13624270987) (lf 13624270987)) (node (lf 1400987) (lf 7674728322658879438870) (lf 1400987) (lf 1400987)) (lf 14967038111) (lf 9335178535360133824700)) (node (node (lf 10134659209) (lf 9298113888429124780108) (lf 10134659209) (lf 10134659209)) (node (lf 1026937276696404100) (lf 114362497499206) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 13282196226605860044900) (lf 3350935)) (node (node (lf 1908873) (lf 1130512369261789222) (lf 1908873) (lf 1908873)) (lf 114912724033677) (lf 132507192058031) (lf 94568603549726))) (node (node (node (lf 9463472261) (lf 2064508) (lf 9463472261) (lf 9463472261)) (node (lf 135802102669463) (lf 114358336749576) (lf 135802102669463) (lf 135802102669463)) (lf 8120967241) (lf 140204310421719)) (node (node (lf 1215997189164187654) (lf 131953475846196) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 16980123837) (lf 91270471270436) (lf 16980123837) (lf 16980123837)) (lf 1990891) (lf 3416479)) (node (node (lf 1302559) (lf 1130511267736879112) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 9076897090125446414440) (lf 57729259987013) (lf 57729259987013)) (lf 15638241481) (lf 3342663)) (node (node (lf 15906218149) (lf 1130538758749208632) (lf 15906218149) (lf 15906218149)) (lf 12396716473473078755400) (lf 1657386792527921232) (lf 105564659515436))) (node (node (node (lf 2617368583) (lf 6641611579735509680158) (lf 2617368583) (lf 2617368583)) (node (lf 1405189058732695604) (lf 91268860657676) (lf 1405189058732695604) (lf 1405189058732695604)) (lf 2056403) (lf 66528440393785)) (node (node (lf 1220629) (lf 131953610063926) (lf 1220629) (lf 1220629)) (node (lf 12953575607) (lf 127554489745446) (lf 12953575607) (lf 12953575607)) (lf 15638241445) (lf 3277079)) (node (node (lf 11611185285) (lf 1130531059214909452) (lf 11611185285) (lf 11611185285)) (lf 57729796874249) (lf 68727060930605) (lf 3309923)) (node (node (lf 12953444525) (lf 1044949473161969744) (lf 12953444525) (lf 12953444525)) (lf 1089988771796639890) (lf 16577880275) (lf 131953073193006))) (node (node (node (lf 145136138895364) (lf 9298275992726942973982) (lf 145136138895364) (lf 145136138895364)) (node (lf 516157) (lf 107762072190996) (lf 516157) (lf 516157)) (lf 16980386013) (lf 136905708339384)) (node (node (lf 10671546515) (lf 138551351017536) (lf 10671546515) (lf 10671546515)) (node (lf 1613893) (lf 9076897063737167347768) (lf 1613893) (lf 1613893)) (lf 7986798631) (lf 3309861)) (node (node (lf 100617059360903) (lf 1130538756333289492) (lf 100617059360903) (lf 100617059360903)) (lf 1044949476249731208) (lf 139104127590573) (lf 3277175)) (node (node (lf 16308953267) (lf 1130538762775740532) (lf 16308953267) (lf 16308953267)) (lf 1098999269653364884) (lf 134706483601589) (lf 1490998)))) (node (node (node (node (lf 1204363) (lf 139651399532616) (lf 1204363) (lf 1204363)) (node (lf 9002839869819446395028) (lf 7674728314962298044424) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1108003719927611542) (lf 66528440148023)) (node (node (lf 3020005381) (lf 7084369478396991160372) (lf 3020005381) (lf 3020005381)) (node (lf 1548349) (lf 8560181045397803286550) (lf 1548349) (lf 1548349)) (lf 15101321425) (lf 115457101795695841518534718)) (node (node (lf 12416376969) (lf 131956428636256) (lf 12416376969) (lf 12416376969)) (node (lf 1468229558448218118) (lf 9076897071433748742214) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 13282196226605860028488) (lf 3506497)) (node (node (lf 11745468587) (lf 1130534359494672422) (lf 11745468587) (lf 11745468587)) (lf 8707854109071898132676) (lf 1144046262788374758) (lf 105563719991326))) (node (node (node (lf 11074117765) (lf 138552693194836) (lf 11074117765) (lf 11074117765)) (node (lf 9076653869361651925158) (lf 129751499767816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1549304248956272712) (lf 140204310323383)) (node (node (lf 86871016292486) (lf 9150539922645040398388) (lf 86871016292486) (lf 86871016292486)) (node (lf 1135012671898681516) (lf 9076689887159191650340) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 7852597349) (lf 3178761)) (node (node (lf 14966579351) (lf 1130531058946473992) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453641) (lf 134156391448686) (lf 44535120453641) (lf 44535120453641)) (lf 16712016073) (lf 3539285)) (node (node (lf 25841409253391) (lf 1130531062973005892) (lf 25841409253391) (lf 25841409253391)) (lf 132506252353737) (lf 132507192074449) (lf 116559775957036))) (node (node (node (lf 4765048839) (lf 9297969747952281223198) (lf 4765048839) (lf 4765048839)) (node (lf 136901614297269) (lf 127552744914956) (lf 136901614297269) (lf 136901614297269)) (lf 1810525) (lf 8121131113)) (node (node (lf 12147925139) (lf 9371909859828724056118) (lf 12147925139) (lf 12147925139)) (node (lf 17114325175) (lf 9002893914660080746552) (lf 17114325175) (lf 17114325175)) (lf 16443547845) (lf 3473693)) (node (node (lf 99517413499013) (lf 10403020812) (lf 99517413499013) (lf 99517413499013)) (lf 110514274869385) (lf 132507057873101) (lf 3260777)) (node (node (lf 16174817455) (lf 1130533264412213352) (lf 16174817455) (lf 16174817455)) (lf 5704818709) (lf 2007157) (lf 105565196386356))) (node (node (node (lf 145140366778372) (lf 7379517379178834346028) (lf 145140366778372) (lf 145140366778372)) (node (lf 1564861) (lf 8707908119275567382548) (lf 1564861) (lf 1564861)) (lf 1135030266232471756) (lf 2072827)) (node (node (lf 12282224791) (lf 9150548936441364922432) (lf 12282224791) (lf 12282224791)) (node (lf 11953940565911115702276) (lf 9002902928456405270596) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 15638257863) (lf 3326247)) (node (node (lf 11208532105) (lf 1130511268676403222) (lf 11208532105) (lf 11208532105)) (lf 15772246155) (lf 9298240007368016167084) (lf 3219847)) (node (node (lf 31339638464533) (lf 76974940848136) (lf 31339638464533) (lf 31339638464533)) (lf 1761367) (lf 136905641205973) (lf 138550679928886)))) (node (node (node (node (lf 1409359877) (lf 136353133035596) (lf 1409359877) (lf 1409359877)) (node (lf 31339772796967) (lf 107761266884616) (lf 31339772796967) (lf 31339772796967)) (lf 5839167561) (lf 136905775538391)) (node (node (lf 112711552835717) (lf 7822284277342989189172) (lf 112711552835717) (lf 112711552835717)) (node (lf 8389140541) (lf 114359276273686) (lf 8389140541) (lf 8389140541)) (lf 942181) (lf 1148555359906676926)) (node (node (lf 101165137297544) (lf 9298239993616737894484) (lf 101165137297544) (lf 101165137297544)) (node (lf 126458200129735) (lf 127557308317776) (lf 126458200129735) (lf 126458200129735)) (lf 136904835915977) (lf 3227973)) (node (node (lf 15772016811) (lf 16845684774) (lf 15772016811) (lf 15772016811)) (lf 8707854107422429315212) (lf 1144045712696983726) (lf 116558836432926))) (node (node (node (lf 13221798021) (lf 136355548954736) (lf 13221798021) (lf 13221798021)) (node (lf 9076653868811560468630) (lf 5460875833932270125068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810643) (lf 9372063017957968363702)) (node (node (lf 1543675923) (lf 9150449851752004452406) (lf 1543675923) (lf 1543675923)) (node (lf 4362592287) (lf 130852890460196) (lf 4362592287) (lf 4362592287)) (lf 7315693637) (lf 3293449)) (node (node (lf 1581215) (lf 1130538755527983112) (lf 1581215) (lf 1581215)) (lf 5436416069) (lf 15906726091) (lf 3490139)) (node (node (lf 11745452175) (lf 16845930564) (lf 11745452175) (lf 11745452175)) (lf 131956429430984) (lf 16175177961) (lf 139649520484396))) (node (node (node (lf 10134610055) (lf 112160789856286) (lf 10134610055) (lf 10134610055)) (node (lf 16711622839) (lf 107761669537806) (lf 16711622839) (lf 16711622839)) (lf 794717) (lf 136905775554793)) (node (node (lf 14295408773) (lf 7822320312737077985344) (lf 14295408773) (lf 14295408773)) (node (lf 1581121) (lf 108863999754296) (lf 1581121) (lf 1581121)) (lf 1892455) (lf 3408159)) (node (node (lf 56628540203047) (lf 1130531059349127182) (lf 56628540203047) (lf 56628540203047)) (lf 128107132035269) (lf 130307900154029) (lf 3375473)) (node (node (lf 1974465) (lf 15570526312) (lf 1974465) (lf 1974465)) (lf 134704470319301) (lf 66528305913909) (lf 116560312827956))) (node (node (node (lf 13490004101) (lf 9298023798844391161900) (lf 13490004101) (lf 13490004101)) (node (lf 2056381) (lf 9076536757075279380502) (lf 2056381) (lf 2056381)) (lf 6510338079) (lf 14020088513050675216444)) (node (node (lf 14429905047) (lf 7896161336625625464904) (lf 14429905047) (lf 14429905047)) (node (lf 125908377215173) (lf 114362363281476) (lf 125908377215173) (lf 125908377215173)) (lf 16040911015) (lf 3424565)) (node (node (lf 12416508041) (lf 1130538756467507222) (lf 12416508041) (lf 12416508041)) (lf 59928551661581) (lf 9298240007367613317292) (lf 3441021)) (node (node (lf 93091568025198314593337364) (lf 6124994647185017716744) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7986667543) (lf 139104664461493) (lf 1572928))))) (node (node (node (node (node (lf 155659) (lf 139650862661696) (lf 155659) (lf 155659)) (node (lf 103915996881045) (lf 90169080578056) (lf 103915996881045) (lf 103915996881045)) (lf 135804653068487) (lf 9298276040563618382004)) (node (node (lf 11476770955) (lf 7379508373079091216430) (lf 11476770955) (lf 11476770955)) (node (lf 1466539) (lf 9076626829067826954262) (lf 1466539) (lf 1466539)) (lf 17114603743) (lf 1139548161054703804)) (node (node (lf 118209782210711) (lf 9372062992111659581512) (lf 118209782210711) (lf 118209782210711)) (node (lf 1026937276964864197) (lf 135253084520516) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1908841) (lf 3277113)) (node (node (lf 15637717129) (lf 16845668388) (lf 15637717129) (lf 15637717129)) (lf 112713566560397) (lf 140203907735787) (lf 3408255))) (node (node (node (lf 2483200005) (lf 1835104) (lf 2483200005) (lf 2483200005)) (node (lf 65424633159703) (lf 8560226073697495678984) (lf 65424633159703) (lf 65424633159703)) (lf 6510256201) (lf 136905775440087)) (node (node (lf 112161729912964) (lf 9371846808334429126708) (lf 112161729912964) (lf 112161729912964)) (node (lf 8389107757) (lf 9076897045045469675542) (lf 8389107757) (lf 8389107757)) (lf 1990885) (lf 3260675)) (node (node (lf 156136825323532) (lf 1130485978969063432) (lf 156136825323532) (lf 156136825323532)) (node (lf 1646665) (lf 9003074085033454960744) (lf 1646665) (lf 1646665)) (lf 16175145189) (lf 3227975)) (node (node (lf 11068532865973856059428) (lf 1130533261190987832) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 62128917192781) (lf 62129722695761) (lf 95669054717996))) (node (node (node (lf 2617319431) (lf 139654889193596) (lf 2617319431) (lf 2617319431)) (node (lf 66524816023605) (lf 8781316788803793485836) (lf 66524816023605) (lf 66524816023605)) (lf 1827019) (lf 2039929)) (node (node (lf 14161207443) (lf 9371846809433940754486) (lf 14161207443) (lf 14161207443)) (node (lf 4228243487) (lf 108862791794726) (lf 4228243487) (lf 4228243487)) (lf 15906709733) (lf 3244303)) (node (node (lf 1315106069726666756) (lf 1130494775330652172) (lf 1315106069726666756) (lf 1315106069726666756)) (lf 57729259970569) (lf 1941613) (lf 3514795)) (node (node (lf 131403384938639) (lf 1130538759688732742) (lf 131403384938639) (lf 131403384938639)) (lf 14295916691) (lf 16577896691) (lf 112161863598126))) (node (node (node (lf 13356032135) (lf 139648580960286) (lf 13356032135) (lf 13356032135)) (node (lf 16711688377) (lf 101165002326036) (lf 16711688377) (lf 16711688377)) (lf 1024093) (lf 1121531563521933496)) (node (node (lf 47830836371463) (lf 116561118134336) (lf 47830836371463) (lf 47830836371463)) (node (lf 175926223028280) (lf 127555697705016) (lf 175926223028280) (lf 175926223028280)) (lf 7449927751) (lf 3195173)) (node (node (lf 11745419399) (lf 1130531059751780372) (lf 11745419399) (lf 11745419399)) (lf 936859236700815496) (lf 139104396091565) (lf 3277173)) (node (node (lf 12148170899) (lf 16846258284) (lf 12148170899) (lf 12148170899)) (lf 134704470204565) (lf 136905641320629) (lf 105565330604086)))) (node (node (node (node (lf 1204357) (lf 131954818023496) (lf 1204357) (lf 1204357)) (node (lf 6936804533563976614036) (lf 7231952413996934955016) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1108007568553951430) (lf 2023543)) (node (node (lf 7453250302387237781643) (lf 136351119769646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056363) (lf 8560172038198548529174) (lf 2056363) (lf 2056363)) (lf 17114587295) (lf 14093884496544902529118)) (node (node (lf 12416376981) (lf 131955623329876) (lf 12416376981) (lf 12416376981)) (node (lf 1026937276964839556) (lf 127556637229126) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 13282160193960349040712) (lf 3375425)) (node (node (lf 15637880969) (lf 1130517866820010022) (lf 15637880969) (lf 15637880969)) (lf 130306960629957) (lf 140203907735727) (lf 95668115193886))) (node (node (node (lf 11074084997) (lf 2080894) (lf 11074084997) (lf 11074084997)) (node (lf 135801968418967) (lf 8707908112678497615880) (lf 135801968418967) (lf 135801968418967)) (lf 1549291054145634376) (lf 140204310421687)) (node (node (lf 96217938911371) (lf 136351522422836) (lf 96217938911371) (lf 96217938911371)) (node (lf 12685058221) (lf 101166076067876) (lf 12685058221) (lf 12685058221)) (lf 133056612319460) (lf 3482023)) (node (node (lf 1288081174635470870) (lf 891797947497889800) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 40136939708425) (lf 134155988795496) (lf 40136939708425) (lf 40136939708425)) (lf 136905372803273) (lf 3178833)) (node (node (lf 15906218125) (lf 12349300792) (lf 15906218125) (lf 15906218125)) (lf 123709085556937) (lf 132507192107241) (lf 109962706092076))) (node (node (node (lf 4764852231) (lf 7379481342685233922078) (lf 4764852231) (lf 4764852231)) (node (lf 106115288719541) (lf 101164465455116) (lf 106115288719541) (lf 106115288719541)) (lf 2056395) (lf 8121147497)) (node (node (lf 5704425491) (lf 136351656640566) (lf 5704425491) (lf 5704425491)) (node (lf 17114341567) (lf 134151559610406) (lf 17114341567) (lf 17114341567)) (lf 16443613413) (lf 3375389)) (node (node (lf 15369347237) (lf 1130533258238197772) (lf 15369347237) (lf 15369347237)) (lf 7047028745) (lf 62129722466349) (lf 3342691)) (node (node (lf 16174669997) (lf 1130533262801600592) (lf 16174669997) (lf 16174669997)) (lf 1744981) (lf 16577880243) (lf 136351119769646))) (node (node (node (lf 1188989884648439812) (lf 6715425585324827770924) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 516147) (lf 8560181044298291658772) (lf 516147) (lf 516147)) (lf 14832804045) (lf 136905574121656)) (node (node (lf 12282159251) (lf 139650862661696) (lf 12282159251) (lf 12282159251)) (node (lf 11953868503918762827780) (lf 134152767569976) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 6912794663) (lf 3162407)) (node (node (lf 127005875364007) (lf 16845537300) (lf 127005875364007) (lf 127005875364007)) (lf 1663051) (lf 130307497500845) (lf 3342711)) (node (node (lf 1089971177462849682) (lf 16375832692) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1098995421161226388) (lf 139104933028069) (lf 116560447045686)))) (node (node (node (node (lf 80273610948740) (lf 1671244) (lf 80273610948740) (lf 80273610948740)) (node (lf 9002857884217955877012) (lf 8560172030501967134728) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1108007568553853078) (lf 69826975031351)) (node (node (lf 5167751181) (lf 7379517383576880857140) (lf 5167751181) (lf 5167751181)) (node (lf 4362575925) (lf 9002902903167637831702) (lf 4362575925) (lf 4362575925)) (lf 15101305041) (lf 1148555360443678942)) (node (node (lf 1220745) (lf 136355548954736) (lf 1220745) (lf 1220745)) (node (lf 12027736550504451858438) (lf 134153707094086) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 136905372803303) (lf 3522881)) (node (node (lf 11611234443) (lf 1130537658029604902) (lf 11611234443) (lf 11611234443)) (lf 8117504253868195217548) (lf 1080995317913796782) (lf 109961766567966))) (node (node (node (lf 13221601413) (lf 139652204838996) (lf 13221601413) (lf 13221601413)) (node (lf 9076653869361651925142) (lf 130851011411976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1549304248956256328) (lf 140204310192311)) (node (node (lf 95667109314694) (lf 9371900851529957670964) (lf 95667109314694) (lf 95667109314694)) (node (lf 1564735) (lf 108862657576996) (lf 1564735) (lf 1564735)) (lf 7047258181) (lf 3211529)) (node (node (lf 12819095695) (lf 1130533257969762312) (lf 12819095695) (lf 12819095695)) (node (lf 7047028807) (lf 135256305746036) (lf 7047028807) (lf 7047028807)) (lf 9150666052579048063176) (lf 3178841)) (node (node (lf 61026049810447) (lf 1130533261996294212) (lf 61026049810447) (lf 61026049810447)) (lf 123159329734856) (lf 16175194345) (lf 131952938975276))) (node (node (node (lf 9597689991) (lf 7527091324072197799966) (lf 9597689991) (lf 9597689991)) (node (lf 136902151184567) (lf 134149814779916) (lf 136902151184567) (lf 136902151184567)) (lf 6510321749) (lf 66528306077753)) (node (node (lf 14295408787) (lf 9298276005921082507318) (lf 14295408787) (lf 14295408787)) (node (lf 12819226783) (lf 107764488110136) (lf 12819226783) (lf 12819226783)) (lf 16443547813) (lf 3490077)) (node (node (lf 125906229502117) (lf 16845471756) (lf 125906229502117) (lf 125906229502117)) (lf 128107132035271) (lf 132507057873069) (lf 3309929)) (node (node (lf 1581229) (lf 1130534363923857512) (lf 1581229) (lf 1581229)) (lf 7852433429) (lf 68727597867123) (lf 109963242962996))) (node (node (node (lf 1122439) (lf 9150404810258172526636) (lf 1122439) (lf 1122439)) (node (lf 1548467) (lf 127553281785876) (lf 1548467) (lf 1548467)) (lf 1826911) (lf 2089211)) (node (node (lf 14429708439) (lf 9298276011418640646208) (lf 14429708439) (lf 14429708439)) (node (lf 117111747322053) (lf 108864805060676) (lf 117111747322053) (lf 117111747322053)) (lf 15638257831) (lf 3391789)) (node (node (lf 1515687) (lf 1130512368188047382) (lf 1515687) (lf 1515687)) (lf 128656552321162) (lf 8855504637150434525356) (lf 3375485)) (node (node (lf 64325255864357) (lf 78074452492296) (lf 64325255864357) (lf 64325255864357)) (lf 5839151127) (lf 136905641205941) (lf 139650191573046)))) (node (node (node (node (lf 2483101701) (lf 138552156323916) (lf 2483101701) (lf 2483101701)) (node (lf 34638441930791) (lf 7674737322161552801800) (lf 34638441930791) (lf 34638441930791)) (lf 8120885333) (lf 136905775538359)) (node (node (lf 94567463469188) (lf 9150449850652492824628) (lf 94567463469188) (lf 94567463469188)) (node (lf 4094074925) (lf 8707908120375079010326) (lf 4094074925) (lf 4094074925)) (lf 942183) (lf 9408965512754617893054)) (node (node (lf 1302683) (lf 9372062998708729348180) (lf 1302683) (lf 1302683)) (node (lf 117661167575174) (lf 129756331606096) (lf 117661167575174) (lf 117661167575174)) (lf 16712016103) (lf 3293509)) (node (node (lf 15771984011) (lf 1130511270958104632) (lf 15771984011) (lf 15771984011)) (lf 8707854109071898083468) (lf 1974385) (lf 131951999451166))) (node (node (node (lf 7231862348606289805445) (lf 138554572243056) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1515577) (lf 6124985642184786214924) (lf 1515577) (lf 1515577)) (lf 1810635) (lf 9372063017957968232630)) (node (node (lf 3422724115) (lf 109963377180726) (lf 3422724115) (lf 3422724115)) (node (lf 8523358271) (lf 134151425392676) (lf 8523358271) (lf 8523358271)) (lf 7315693605) (lf 3326217)) (node (node (lf 1843359) (lf 10402988040) (lf 1843359) (lf 1843359)) (lf 57729796874309) (lf 15906726059) (lf 3318163)) (node (node (lf 11745419407) (lf 1044943975603830854) (lf 11745419407) (lf 11745419407)) (lf 1080987069898653896) (lf 16175177937) (lf 98967723868206))) (node (node (node (lf 11208351879) (lf 116558836432926) (lf 11208351879) (lf 11208351879)) (node (lf 12953526453) (lf 114358739402766) (lf 12953526453) (lf 12953526453)) (lf 8389369941) (lf 136905775554745)) (node (node (lf 14295670933) (lf 7896107289032050409536) (lf 14295670933) (lf 14295670933)) (node (lf 1441187619047702584) (lf 8560226100085774745656) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449944167) (lf 3440927)) (node (node (lf 1324114369164197927) (lf 16845488142) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 114912455598217) (lf 139104396091621) (lf 3457393)) (node (node (lf 131954281660588) (lf 16846225512) (lf 131954281660588) (lf 131954281660588)) (lf 117112149942421) (lf 68727329169461) (lf 131953475846196))) (node (node (node (lf 1646729) (lf 9298113870836938735660) (lf 1646729) (lf 1646729)) (node (lf 1564851) (lf 90170020102166) (lf 1564851) (lf 1564851)) (lf 8523604055) (lf 14020088513050138345532)) (node (node (lf 100615985488019) (lf 9371900862525073948744) (lf 100615985488019) (lf 100615985488019)) (node (lf 117111478853765) (lf 127556503011396) (lf 117111478853765) (lf 117111478853765)) (lf 16577781959) (lf 3408183)) (node (node (lf 15637733513) (lf 10403102742) (lf 15637733513) (lf 15637733513)) (lf 114912724082885) (lf 1957999) (lf 3506557)) (node (node (lf 134702591025331) (lf 7305586267904576503816) (lf 134702591025331) (lf 134702591025331)) (lf 65426780905495) (lf 139104664330421) (lf 116561118134336))))) (node (node (node (node (node (lf 1161938600137375748) (lf 112163608428616) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 134702859460773) (lf 7305658325498614562824) (lf 134702859460773) (lf 134702859460773)) (lf 122609976533143) (lf 9150688575524852891828)) (node (node (lf 13624254603) (lf 7896026214343152943150) (lf 13624254603) (lf 13624254603)) (node (lf 1466523) (lf 101165136543766) (lf 1466523) (lf 1466523)) (lf 15101321375) (lf 1139548161054572732)) (node (node (lf 7896026205551422750854) (lf 131955086458956) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 954875284611965060) (lf 8560226107782356140102) (lf 954875284611965060) (lf 954875284611965060)) (lf 66528037642313) (lf 3359035)) (node (node (lf 1515657) (lf 1130504672680280102) (lf 1515657) (lf 1515657)) (lf 121510062301381) (lf 132507192090799) (lf 3506559))) (node (node (node (lf 4630683653) (lf 1966192) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730989123407855638) (lf 8707800026287440527368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8120967253) (lf 136905775440055)) (node (node (lf 1171471) (lf 7822338320538517733428) (lf 1171471) (lf 1171471)) (node (lf 1024061) (lf 134150485868566) (lf 1024061) (lf 1024061)) (lf 1925351) (lf 3285391)) (node (node (lf 156136825651220) (lf 1130494775062216712) (lf 156136825651220) (lf 156136825651220)) (node (lf 44535120453701) (lf 129757942218856) (lf 44535120453701) (lf 44535120453701)) (lf 136904835899593) (lf 3260743)) (node (node (lf 11068532865973856059404) (lf 1130534360702631992) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 62128917192777) (lf 1657386792662171728) (lf 98967589650476))) (node (node (node (lf 4764803079) (lf 94568603549726) (lf 4764803079) (lf 4764803079)) (node (lf 1405189058262908980) (lf 82472767504396) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 2056415) (lf 66528440393833)) (node (node (lf 14161436819) (lf 7822338321638029361206) (lf 14161436819) (lf 14161436819)) (node (lf 8523341871) (lf 114360350015526) (lf 8523341871) (lf 8523341871)) (lf 16443580645) (lf 3277077)) (node (node (lf 1315106070263537668) (lf 891797947766325260) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 7047094345) (lf 68726792478765) (lf 3539297)) (node (node (lf 8781505959233624260750) (lf 13288824902) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16309215443) (lf 16443662547) (lf 1425454))) (node (node (node (lf 7305658333200028598407) (lf 9150539910550412492830) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16711688377) (lf 7305793440084505690132) (lf 16711688377) (lf 16711688377)) (lf 15101305045) (lf 136905708437688)) (node (node (lf 47832447049751) (lf 131954281152576) (lf 47832447049751) (lf 47832447049751)) (node (lf 175926223011896) (lf 129754720993336) (lf 175926223011896) (lf 175926223011896)) (lf 7449927719) (lf 3227941)) (node (node (lf 15503581351) (lf 1130533258775068692) (lf 15503581351) (lf 15503581351)) (lf 1044945627757707400) (lf 132507057627309) (lf 3162487)) (node (node (lf 16308936883) (lf 1130538762373087342) (lf 16308936883) (lf 16308936883)) (lf 1098999269653364932) (lf 139104664576213) (lf 109963377180726)))) (node (node (node (node (lf 1138823) (lf 136352864600136) (lf 1138823) (lf 1138823)) (node (lf 9002857885867424759972) (lf 101164197019656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 999917328870719638) (lf 69827109511255)) (node (node (lf 1155085) (lf 138550143057966) (lf 1155085) (lf 1155085)) (node (lf 2056347) (lf 107762206408726) (lf 2056347) (lf 2056347)) (lf 1843297) (lf 14093884496544902398014)) (node (node (lf 1237129) (lf 136353669906516) (lf 1237129) (lf 1237129)) (node (lf 1630279) (lf 129755660517446) (lf 1630279) (lf 1630279)) (lf 13282196222757368004680) (lf 3408193)) (node (node (lf 1044936279761125512) (lf 1130531060959739942) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 121509793800333) (lf 140203773485231) (lf 98966650126366))) (node (node (node (lf 13221568645) (lf 131955623329876) (lf 13221568645) (lf 13221568645)) (node (lf 135801968320663) (lf 127552476479496) (lf 135801968320663) (lf 135801968320663)) (lf 1549304248956272724) (lf 135805995245751)) (node (node (lf 96217938911367) (lf 138550545711156) (lf 96217938911367) (lf 96217938911367)) (node (lf 16980091061) (lf 107763145932836) (lf 16980091061) (lf 16980091061)) (lf 1876069) (lf 3514795)) (node (node (lf 1288081174635470862) (lf 1130512367248523272) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 5436416071) (lf 135255500439656) (lf 5436416071) (lf 5436416071)) (lf 16712081641) (lf 3211601)) (node (node (lf 8707709974640019669132) (lf 16845832248) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 132505178579145) (lf 132507192107217) (lf 112161729380396))) (node (node (node (lf 2617434119) (lf 7822230222052832739358) (lf 2617434119) (lf 2617434119)) (node (lf 12416639157) (lf 108861046964236) (lf 12416639157) (lf 12416639157)) (lf 1663131) (lf 66528440295481)) (node (node (lf 5704687637) (lf 139650191573046) (lf 5704687637) (lf 5704687637)) (node (lf 12819292335) (lf 7674728341350577111096) (lf 12819292335) (lf 12819292335)) (lf 15906676933) (lf 3391773)) (node (node (lf 12148056197) (lf 1071933685383413772) (lf 12148056197) (lf 12148056197)) (lf 114912455614661) (lf 68726792233005) (lf 3178857)) (node (node (lf 1581231) (lf 13959913552) (lf 1581231) (lf 1581231)) (lf 6241820741) (lf 16309182643) (lf 138550143057966))) (node (node (node (lf 1188989884648439812) (lf 7084360466799689891884) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 516139) (lf 108861583835156) (lf 516139) (lf 516139)) (lf 16980353237) (lf 1024123)) (node (node (lf 14429642899) (lf 9150539929242110165056) (lf 14429642899) (lf 14429642899)) (node (lf 11953940561512800755716) (lf 7674737355146901635140) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16040927463) (lf 3260711)) (node (node (lf 1035927981531652230) (lf 1130494776001740822) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 15772262603) (lf 139104127393965) (lf 3449251)) (node (node (lf 1482805) (lf 16846323828) (lf 1482805) (lf 1482805)) (lf 9003002017000365523092) (lf 139104933028053) (lf 131953610063926)))) (node (node (node (node (lf 1089541) (lf 116561923440716) (lf 1089541) (lf 1089541)) (node (lf 9002857885867424645268) (lf 8707745983091911983112) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 9076798001593970114710) (lf 113038991888536552793096246)) (node (node (lf 9887797121270128132100) (lf 7527091336166825705524) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362575917) (lf 108861718052886) (lf 4362575917) (lf 4362575917)) (lf 123709958095056) (lf 1148555360443678910)) (node (node (lf 1515669) (lf 138555109113976) (lf 1515669) (lf 1515669)) (node (lf 127008023060679) (lf 135253218738246) (lf 127008023060679) (lf 127008023060679)) (lf 132506789404873) (lf 3547567)) (node (node (lf 15772000427) (lf 1130538757541249062) (lf 15772000427) (lf 15772000427)) (lf 8707800064226900869260) (lf 1144046262788374702) (lf 112160789856286))) (node (node (node (lf 11074183301) (lf 136353804124246) (lf 11074183301) (lf 11074183301)) (node (lf 9076626847213796245654) (lf 134149546344456) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 12765696389844770111562) (lf 135805189939383)) (node (node (lf 95668115988618) (lf 9372062981116543303732) (lf 95668115988618) (lf 95668115988618)) (node (lf 4362592311) (lf 114360215797796) (lf 4362592311) (lf 4362592311)) (lf 7047258149) (lf 3227913)) (node (node (lf 122606218043535) (lf 1130534357481406472) (lf 122606218043535) (lf 122606218043535)) (lf 4899528713) (lf 7449976939) (lf 3211609)) (node (node (lf 61026049777679) (lf 1130538759554515012) (lf 61026049777679) (lf 61026049777679)) (lf 131955422757064) (lf 16175194321) (lf 136350985551916))) (node (node (node (lf 10134560903) (lf 9371765731446508404766) (lf 10134560903) (lf 10134560903)) (node (lf 1515703) (lf 82472901722126) (lf 1515703) (lf 1515703)) (lf 6510321741) (lf 8121131065)) (node (node (lf 117110136283283) (lf 7527172407557188288576) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114325167) (lf 8560181064089500958776) (lf 17114325167) (lf 17114325167)) (lf 15369543845) (lf 3522845)) (node (node (lf 1026919682631049348) (lf 1130484879860072462) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 114912455614601) (lf 139104127639757) (lf 3342697)) (node (node (lf 1974445) (lf 1130537662458789992) (lf 1974445) (lf 1974445)) (lf 64327135043605) (lf 68727597867093) (lf 112162266251316))) (node (node (node (lf 13490004103) (lf 7379562415175108132908) (lf 13490004103) (lf 13490004103)) (node (lf 1548459) (lf 134150351650836) (lf 1548459) (lf 1548459)) (lf 6510338135) (lf 2056435)) (node (node (lf 12282159239) (lf 7822338331533634011208) (lf 12282159239) (lf 12282159239)) (node (lf 125907840344261) (lf 8560226106682844512324) (lf 125907840344261) (lf 125907840344261)) (lf 16577847527) (lf 3457325)) (node (node (lf 1368201) (lf 1130531059885998102) (lf 1368201) (lf 1368201)) (lf 1679437) (lf 9298240007368015970476) (lf 3391869)) (node (node (lf 64325255864341) (lf 8707529810309797806088) (lf 64325255864341) (lf 64325255864341)) (lf 7986667591) (lf 136905641074869) (lf 109964048269376)))) (node (node (node (node (lf 4630585349) (lf 139651667968076) (lf 4630585349) (lf 4630585349)) (node (lf 31339772698647) (lf 8560181037701221892104) (lf 31339772698647) (lf 31339772698647)) (lf 6510272585) (lf 140204444672231)) (node (node (lf 112159649513604) (lf 9298023803242437673012) (lf 112159649513604) (lf 112159649513604)) (node (lf 499765) (lf 127553416003606) (lf 499765) (lf 499765)) (lf 1594336947366314084) (lf 3162371)) (node (node (lf 1269907) (lf 9298276037806919712880) (lf 1269907) (lf 1269907)) (node (lf 126457260597382) (lf 130855843250256) (lf 126457260597382) (lf 126457260597382)) (lf 15638257865) (lf 3342661)) (node (node (lf 1053937981860438154) (lf 1130512370469748792) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1712209) (lf 62129856946281) (lf 136350046027806))) (node (node (node (lf 1105927) (lf 139654083887216) (lf 1105927) (lf 1105927)) (node (lf 35737953558581) (lf 7231790286609372577804) (lf 35737953558581) (lf 35737953558581)) (lf 2056413) (lf 9150697582724241866934)) (node (node (lf 10134659219) (lf 7896107283534492270646) (lf 10134659219) (lf 10134659219)) (node (lf 4228309039) (lf 101166210285606) (lf 4228309039) (lf 4228309039)) (lf 7852564549) (lf 3178765)) (node (node (lf 1843393) (lf 9127813128) (lf 1843393) (lf 1843393)) (lf 44535120437257) (lf 16040943819) (lf 3375457)) (node (node (lf 16040452263) (lf 1130531063107223622) (lf 16040452263) (lf 16040452263)) (lf 1728595) (lf 16175145169) (lf 100067235512366))) (node (node (node (lf 13355835527) (lf 131951999451166) (lf 13355835527) (lf 13355835527)) (node (lf 1515701) (lf 130851414065166) (lf 1515701) (lf 1515701)) (lf 761941) (lf 136905775456441)) (node (node (lf 954862087049461892) (lf 9150485886046581620800) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1441187619047702584) (lf 114361557975096) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7986815079) (lf 3473695)) (node (node (lf 1324114368627269638) (lf 1130494775867523092) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 128106595131529) (lf 132507057823949) (lf 3482023)) (node (node (lf 1466419) (lf 1130534364192292972) (lf 1466419) (lf 1466419)) (lf 134704470319253) (lf 112434528969722038816768052) (lf 136351522422836))) (node (node (node (lf 1138699) (lf 9371900847131911159852) (lf 1138699) (lf 1138699)) (node (lf 1564843) (lf 7305658333195195957270) (lf 1564843) (lf 1564843)) (lf 6376054815) (lf 114852565098911132447113276)) (node (node (lf 118208171532435) (lf 9150548940839411433544) (lf 118208171532435) (lf 118208171532435)) (node (lf 125908377247941) (lf 129755526299716) (lf 125908377247941) (lf 125908377247941)) (lf 16577781927) (lf 3424567)) (node (node (lf 1515685) (lf 10067337238) (lf 1515685) (lf 1515685)) (lf 130306155323595) (lf 69826572574767) (lf 3539325)) (node (node (lf 99517816152213) (lf 8707538817509052563464) (lf 99517816152213) (lf 99517816152213)) (lf 135804116164807) (lf 134705544077493) (lf 131954281152576))))))
set_option maxRecDepth 524288 in
private def p21300 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf2a611c0c108a10f8e1f18c22992306dc0af4c4b89c631c20b7cc63036e312a030c061045e05ba647c4b30ca6309a646c01b00dd2e360328b8c8eaf1d5c35e43ff880a0ffa645c06308160c8259fc04f167d322623683ea979311e45e4478384421bb403947078f061c1c1384c878b8a18e2392c72518c531ee1fc8c7a990b131429c85ad0ae9320e255859498f713b463d8c81843e313263fc4f306b20c7a3b6c6170eda1bca1f8c629046d0fb61f6843b07e131be0298c6e98fb18a42094c7b988a0c52392c0ab0d8a1c9263cc4a30b2931de224844508192e5e1fc83148d931dc436440b1972e02c263ac3fb0c2d31ce24c8c71843e0582632c03518c931be2748c4500e51cde023872b8e5601ba38cc71907a61dcc39b843498db02ec0744c6b844a0ff46268c45988a1ca2634c04500dd319e38c87730d6a01ba632c39106110e3e1c7838508a10ffe1ff845098c713941894c618c3212b262fc04709d11db6385876c8ecf1dc43b34c5d810602d2605c04500e713ac605407180e200040394c5b803e0bc262cc5390b29315e2d684ef0b2931562d68b9a98a7066c1484bf997f21c62628c01f0829313e275822502c13136276816098971ca4622815e8e571af4385872b181113a627483f70629312601c811a988f2df43914c458e7a1bc2621c44507253106258850e987f30ec2874c3d862630ee5f9874e882b12fc1e882f08827104c2218414973301945cc4c398782104261bc5c509a612b261ac3d305e1000e02180e9000601ba619c22518510ff627483fd062930c661380470eaa01bc35dc73d0d7508e627e8059064108de11b827d047130be30081e70af530b6110816117ee1442362c7690d8930ae0af8c01980201ba614c4e3009e05825dec5c50cba18fa59fc0bb043e058407488718dde1b2e3ac86ca842f017c18f4213842e09d4109486f967e04b23afc0f509161042305c60b113e0a94437460b85360a5414b88708c0b188c5de457b8c16129430245778af6128c2bb46f78ebe1bda478c5d90bb623c2613c4e10a1d309626b815698470f742284c218106027260fc5c50c0530762e284d30c05306e16782308eaf1c2c3ab4c198046068c0a240a18106028260bc2910c8317340f6463d8c7a12a4320416f89fe05ba60ac0b5032a020c0d7476f88ce11a418646ff8ede1bfa609c63b0c7208bc2074c11878617423b1c7730ec5303e04180b2981b065400a4c0b84420582604c4ed06252bae329865915d5301e02983148ecb1ba43ac8764980b078c1484c0389f612b2600c5970d652ffe13c845097fb2ff43f085d70fb52ff62ec8bfb8bb620ca372c6e517f31dcc35a4bf78b2e1d3a396cbf30e591c8639087710d652fd625686770b9611425f9c7710e412fc627785348b8f19dc2e34bef896a0cf417745c78b8e11425f6c1f3096e00940a34beb896a0d0428746ed848e1bb43b8870097d317f43434be781ea122c09c40a5891a0b6434d40a38146002c0524be588da0bd41ca4be38cea122431a8698976f0ae45db4be18bf2179c2564bdf854a153c33e4bdd89222f6e17187430e8a1c4a5ecc53917a12f5e339846f0bde1a2a5eac675059a1a6a5e9c3d5024d1a26238868897a319cc34386890b8a13342564bcf80720c1a5e6c53f06e92e3e0318b8e979719d430c8699088617425e4c4910d222f1e59e873e971f102c5c74bc585ae1a725e1c4c906092f0625b8144977f096c3354bbd85a61a5a1f0c659150d0f6e1ed83e108a12eee2478140977311b41cc4bb785360b8a39ccba90e051a9e353873908612ed60d081dc8d3b19d434e47058eb21c120e9c1d302812ece1e0845097630d445d24baf899e0e341864bad8b7a0eda5d5c4d700760c2238ec73d0e392ea63b986e4974f0d545d2c4f3063d0236090808c97471d6439c4ba1811602ca459c1f711652e7e0e78140973b080426a85c90c112e5e00981068db32e5c36c4b9b8a72164a5ccc501063d2e5e3c1873e972b035406d8014972712ac3014b9188da0fa25c7c4fd06452de65bc8490971b14041914b8b8a0205ba5c4c469075a0e52361c7690d851b1e3ac86c6970f17143004b8588d20e525c1c46b17030abc5bfc6730d112df63b9871896f72d7c3a046f58ef21bd25bcc7770e811bee299836a8da31c643b987368d9f1bec3b786d08d571aac367812684cb0994299866a8d2f19d434b4b778e321dcc3a84b758bb20a8433d4b738a7215ca3bdc6fb0ede1dea5b8c4f10a692dbe250863a96db12a4255859296d7128425185928f030b9c3be475d89ee18ea3adc7810f061d6a356c6ad0eb92d661518b5896d32cf43ba4b6784760a140e34b6586e211425b1c673056215bc3454b518cde2d425b0c70f16bf1de43674b5d96a60b7a5adc0cb0ba60faa5acc4650a9619f25abc193055a0a425aac465024d2d4e3bb870e96a3119433d4b4f89a60c2a2ccc6e30b2f1dc437640b98b2e129c2cc40b7816e003c05c47498f121c5616f86b18d621c52350c6a10e92127a37cc7830df12d361e083ea9697053c0c747778ef21dda5a4c05501652d1e15d82e3025e2d163868b438f061b625a0c12f167f1e1c370c7450dc12cf63c187808dab0b8c357c7810f061c32173c6af0da90b963db8095103509ae173826b05c92cee22d8299024d2ce648a83a512112cde2a1828b08a1) (ReplayFast.packedGroup 6 0x181a6bcc36b06ca13cc1914d15858634525bdcb7b092135de2248445082135d619f833d145d35ce57d8a1b06962bf26b8c53b06e935be14b8d4e9adb13540ab4d6b8a5e19aa6b4c2d71acf188424486989acb058c11b4d578b1a3582460c6351aad225646088a304862252460c245047e23026b1c4851ac30b5c34d4d5f8d5e1a3a37cc46b16fd06e637c81b89abb0aac5bf4d5b887610426acc57f1aa9355e07d82349aab0b2424086909a47032c6914d5388c219f26a8c6230d31345623c8d149a9f06440d3474588c21d126a6c5dd0dfd1aa62f8868682d705ac60d46a58d521a926a5c5610aaa12b2695c47d1a5535262e98b509a8f0af43474d458542177433d4d4388d60ac424282d316fe1a6434d85591a5934861588d209a8305241064d3f8afe1a4269ec1e3042134ee22283989a731834070823685bf0b7c69bcb530cf934d622483989a670ac4698c46b0d0d1dee06e83ea8dff0a843bd867a8dbb1bfc36e4d2188d63482697c4d3061134b627b8bd081930f140644d2b8c1e1a3a694c149041d349e35685a89a4b0f042074d238ba60842690c56516fd2d061648b410d1d347e27e831a8ef71dec0fd4d1d87820f9a68dc45d0bae19ea68ccb690cf5345e30a868e9a2b18443474d1389fa32ba5f8c37508a129fe1f3803917e115c62668603095615c2503c0e10c1a08d2424c095109127f6031831c93f729fc4fe805300a227ea4feca7f140e013c4fe4a7f808601140238a7e8e43011419b84ed00de1c8418a4be986b22fa239ccceb03ea1ce2688c4ed02bd343e0d8821907e6343609880b180b602c2685c4850d31342602f8ca89937007c633841497f3006c6468bf91935341e09881069a0b1acc604cbf31811340e271865917d5320e2548c82986b006c1a18c349a031c1c38682e299f3135c67c46e58dca051a67fc035060d101e203832299fb135c01d830c8a8315040cf4cfb803a01ba060c0c1079533e601d830a99ef2fcc5cb4cf586fa114237ec6fd028d31760de8c5c99e70d3c61f4c9d8352308226ec4dd0b463272678c4c906b630fa650c039194130fe01a8c3e99bb132466e4bb180ca2ec2675c1f519d533be0318ba499db130c1774cdf89e6337a675c4c1028d33a606e821099cf0dbc2a14ce583c608d239cc739048d1bf637e80d099c71c845cb4ce180b63172615c4e7008a06dc6154cdf86aa085a66ec35106111afe34f86bf012d327664e831299b7009c0f9814698e3013c6384cd98872104266bc4a1063d335606e8b4c99a703bc0644c7f80b231fa353cb9707f21a9c393483980b22e9237ec6c70dd10afe0e08c5c83e31ad43598ba90b2e051c0a2815f02c20a740f88191057e09c437e8226873b01146464397872e10f41ce42ed804e0bb241bc8371072334620c883094f70fe453d4ccf85a208d261ec4e118792e5e0288b96999b17842564ccb83c60832664c1eb18212ace1f2830c810b02140cf4a79956629e2284c71716ee14225b6c4f716d9331e210882285db0f4c1764cc585a60a42661c46b0d0533065af8b3a997f13e41914c4b809e312a38cc7190e2d144603e8510997b119c1f446a388d20e4a06bc0d7019102ae35180aa997713241844a7b87ee29ea65cc4f10cb6321a65bc7d9105209143fd46c583d20322351c6c50d4532b62368c2d87d211241ca4ab387f20fec559471b8e121c6a289c25b046d144661688088933144c24c851099430f945a74c8f80b20c725bac64f16e92fa602c8be898f7123409c4c2d83162adc63d8059185932061b8808c96cf0b3c5b34c7b956e0c746164c73896a1432622cc45189931ae33685c50cd52fc6267830896db2db431c4b6b96d62fc2618c6c7000d30b61a3832f1561304e280832097d313cc1904bd388b62f4a5efc4ff18252dd62718c2c96b301146154b37867230c23bcc4e3194105be272816e8ee701143c1477180a631ea3b5c679166d1da619a8c8e8eb3013c639474d80a631aa3a5c05319011d163378bde8e8719cc5f4467f8cde19fa349c6710d251a3e338868e8d1b19c4346473d8cde2d6239dc66f16e919ee337867a8cfb19bc33e46918ce21a4238bc34119591b5e38b86d6886f1d1421b470b8e8a1d0a35ec70b0d791aa639e86a88e531cf439442718ef209c2398c7590ed51c263b487308d831dcc360469f8ee21a7a24fc74d093d1a963a5849e886f1cec21b42718e1209c2003c6a5000d1a8e35180068d3f1a7c00346a98d52001a65ac4f90635318e0268c62989b014c6264c5f866e317a608c6771821306625e8c189813014c6044be7823a2f9a344c6730d11032608f80c88ba319dc2e846958cea1a5234cc6750d311a6e33a869a8a8719e42a146878ce61a1a342c6730d091a0e33986828273047409c468b8ce61a2a5a8c2a716a1322e27e8c8a97c70b4c5f140a58cea02925c5c06517152d8e2388b62987f0e2c184431189c230fc1884cb387821032658c0eb0029328e1a08ca2993f138c64f816098530d4c18f4871809e31b44388c2899370d0464d4caf80b20c7a656c027193532ae02c8ca989f20c7a632c4cf18c91bce38586f2994f2fdc2864ca585b6092a651c02717d62ddc64d4ca18c9e01cc64fcbf70a1d327661d850c993712d461a4c99803e01ba64bc12b028132565b082dc977b13fc1148bbc9927171c22880c5818a)) (q (ReplayFast.packedGroup 6 0x37b60f18dec9c7319dc71c4ed1806200cc1094ecf855e1aa25d9c46d1765150604485409d9b11c434485571a593b2e2e28b6f0c013b2614b82e2940f12041648b43167a281a6a8c2d31aa1324e10684d5042104ce0998c929c33078c70c4ec788c2152433f4ec588e2158c3454e85967a37aa0d3c6d3034d1a9606c8e8482b70af4171415982b605643524ec3891604e2760c52d0cd93afe297866c9d7b2d4c5a84ebb8916041409c4eb989fa18ea75bc4ff0c753abe36b8eae833f067c14845538b0a154a756c4ef1d5903de07b816a9a5b37c469680a49cff18340708e7e9d6b08346a4ceb50dae1dfc6a44eb581963ace1538b549d630f1c30d85e51c9921be164848110de355202bc1e30461015602b80549d4f023c7534e77854e119473b4eaf8efe19fa756c4f10d393aae278863a9d5311fc1648d1701ce21ba0ffc1ff05213a9e1738d449d4b078c31182329d470c942874ea18c4637c274fc2d516ad3a7623083790cf93a6e3b285de9d330a6c33d4e978c6a1a7274ac2af1d053a4e2b28de88d571aac38745538aa6339a748c5f71d1f03741094e8d89ee190a704c2ad1c120832745c52d06d13a262c88bc49d0f17d40a8821298f702942c28c7a968f11fc5a34e85829e084a6f6c1631bd9380614c8e009d07158c3444e8181f20c642094e7f90de37aa503cdeb140e04b273ec43b08920e6a734c0dd03ca39a273dc2bb1cb939e6087838d028139de33e87811a8939d621c8d3a9ce719e40cb82909ce30ab40aa85f5041d39be2968668996303c46584e6d8e1e0b8a735c5f50a4219b2734c0eb0191399e16e8b45025939960ef87069cc7047c0f28b569adf11941538d6f024d395e0578e569adf1e045a846f79ade1b4e37b86d29cc301f41b441b985722edc0c881b90e19397e30082109cbb2d841714e5b85ea0e5a63cc4a118f1348e0f18d229cb305241094e57815a005272ac1090421394e1b4838906cd39462e98e4f8a6619b2726c1e70ba1392e29986689c9319f470dce1b0efd391e0f280149c8b349c3884e4388da0bd470983e69c830a94230854f0cfa1df41738d909c7f022c04183949c4b18cc7124e3d9c620024017832306d138ee0cc81c69c73079c1484e37894a128431f42159c12085271ac035061938ce2e584ac80ab01541c64e3186d60d8c02c83229c5f0bd41c9419f8112067a716cdf11b920292715c48d05b21a72714c5910959389e2fb8e0a9c4b18b42564e23832e339a710c2b716b9387e23f812e9c3b163c6734e1b8d620b8a70cc2d10521385e0738e1588fe04b2709c4490725354e2a48d529c230bd4707c0dd07d938360f180f30469382e17a83ec9c130a140d74e0783fe06ba313c61d0c4e12b2667c1df0421162e0f18cce8b0f161c2c584ac979319c45e44e0588e238126f1c32b1bc5034601280d09bb30cc46ec4dbf89c636fa16fc29b05bd367e19b8d9e97f30d045fc4725809a1c9226ec33109b91c661a087189a7f0b1c69f4ddd896637726edc4c11bb5230616988c09b33006c6cc4b4189022d02694c2ad1a510e761a6839c9bfb0a8c6c84deb890237f268bc2c31a2d37a61578dea9a8b0a9c6f44c5d80ba3172676c02919d934460298d1098a311746a24407868631421fec4f9080d014602883fc95d719345754ab389a62aca37cc2ab0df1304e0328c12984b00ec6124e058ce60e241be8bff16fd380e22b83a5092136462318d909c03118c1708b611b2137fe3bf86b1176d37f6164868e9a470a9c2328b5f0eee049c6918b509bf7058c60d4d1788fa345a6fcc48505a61a626fbc4690762125a6fac29705b937ce2408b43167a04b4111868e8b1b16340524c31810200846184bc7978e1a3a6f8c48d05b21a626f7c43908861dee2fb877a9bdb03cc16882309bd717c43424d1b8536346a6f4c4650251379e31086669bcb15bc3444c618c3e318263dc2d9091a029434c858918c10e3616c8c7a87070e0c1c684509b5713346d54de3803e12d4270806f166e1ad43598b7d17e60bc420e8dac9bc3007425b8b3681a30f540fc80d0956700e4559483986be20e26efc4f90b25377626f86470a1d376e0fc81469bb3014c26e4dd780120c7a6eac2f506d5329e653815e9ba7087c64f4dd18bde1a1a6e7c10f082105be029816e99b7130c66d4da9869e36a26e6c34f1b992de65bc867c9b9b0e245d54dcb8b6213ec0df8c5898db01246364dc989ee165237ec4c103f21bf26e3c59902893716018809c9b870c940364dc1890204ba6dfc4b10a1936f623282a70cf936ee08e8140986330c40684db987f21c826d0c4cf005e0d746d04c578a72315a6dbc11f024200bc00a4db5900e02543d64db38bc217425c9cb930ae535fe01b8d7e9b6302543d24daf895615e26d6c047062936ae29c8c029b53133c6d04da789be19342874da5823e368e09080149b430e241844d9f808e01ba6cec4a70af1366e1fb87209b33010c0354d9786f60d141774c6798ce0bba6cac04318d9364e15d82e08e8711bc15787429b2302540944d8f81ba097c08d4d8d884a109c4074d8b905e109c41d455f8aa6157c2564d89899e13341f342df88b20b7a6c3c48b0c5204142084d858cf2360e29f845082070ebc17c836a81ff03fc08180149b030f041f44d7f841635b26bec55d0aa212b22fdc5e90bf612b26bdc4a90942) (q (ReplayFast.packedGroup 6 0x196c57685290c8a05e455f8c070e4e2e8c21885331a0901b632f86bd00d21c7c5438c4919ba0ddc0218529070a2b7c6798da919be29345738a590032020403686b50d82025c0d18f32870b13c432d865f0a521af438f835100d2312466e839f1faa0c2c4d689af07ba0e147ed83e287bb1af429483510cb6197c034871f18920c2c2788cdd1faa0f7423689ad135e3f641c18fdb880a0c6a7ecc52909e20e6468f836f1faf186c2564fd580d23124185846d1f9f2d3418d4d05879a0f54185803914c91c7e35e865f0e3e2b6c1a88c8a8e3f197c0bc8abf0cbe34140238c8d0212299235ec65f15aa196c576818b141e101c38f86bd003e3f3c0bc8c69157d301e2768c069fa7043c5434fcf8cbe2b5427883251f9d31c657d8329161512762ef849d18e11d963b281469fa301645d34b3b9cba2cea6afc2bd08fa357c7c24f6796be3aca6a3c4791ece351a7e7c3290686283c6578ada9f9b09cc13a8c8b182608c27e5cac506522b027e4c449087a0f9a7e3c4831a493f1622184969f8720341d088189f831bac1e8871d05e52f1e23c8bc69f7f11b41f34fbd874e201a7ddcab7164207d456f4fb988d2310c24b4fb7956a0ca45574fb588ce2d3210ac2ad029208527d9c2671d8133a60f1825119d134de14d854b1a6e3b227d8c5631d753c6e75d8df10aae3c6a7d7c2ab1d053eb616b86969f5713cc18d4749852a09143a44fa9859234aa791c2951e453e9e358826a9d4b094c7524f5b84d2393a6f1c0471bc5367e00e8d9e90f70a6443d4f0785623d6a70ec2571e0d1a9612f86a48337066c70e4ddb804a376a1fec06307f907c601281f096f311645bc4c95853232527d2cdff0e893e8e152867a9f430a8c0944c7d81f631f243dc2a310f53e7e27e86429d23098c7484c95992a04a2669c0d319a53e262648f889f3b134c1864f9b88f211ec3d14f99801e002404e46d98db212427cbc501095938d61c88e34833b06742a14f9585322f72190c4a106413e4e224843d07d53e46157868a9ecf3d9c3c34bc7978e12427c7c4791a8d3e3613e8273041d3e2e23c82bd17b921ee153887a81af0f1406b4e19823a38627c4c03506153e1e14c81289f0b0a6c0ad4ed19da20282669c3c919a53e0e07d80569f032eac1828bcf09a6084a479c8f3101d3dfe264830a9efb0af470d4f7b855e17ec3454daf894a36ba7bcc2991b2523ce1d0881a91bb053c01e41e591ba10ac47940d783ca035a669c1e519a536762508d9c9eef0aec1714f75805e0c227b9c27d18213dc622c845710393dbe5af8dfc9edb133c1824e35899e38d236cc6d90259331633a81e319893dae098811a9ed303d4207405d80b6017402b4e479c8e0a427b3c70b092136366c688310856202a7b2c4a90942180270dc29b1c363a625aecd1b05362d7272fc4e7167d324e6498e5e9ddb0a5c14d87b88023004400480de8bc7178c7764f639bfa2d847644749857a1d246954ebb88de3aea369c0950a9a1b4a60bc11d182e04e27b0c46f17c21a1a0fdc5db03f53d7e5b4867c9ebb042411b4b73898a2dca743c4d50c05305e06182908387070c60b422d84c23a1a061c22d018536460058d909c6738cc2284f5b8ad617b43424f5986ce0eea7abce571b91030e0618640844f0b041134f0781da3c1a7aac5f719d13d4e0f081fa9ea30aac6e84f4d8c363d327a7c61b0c4a352a7a6c6250abd3d2e27e8bf484e3064414e82709cff1ddc6a94dfb859e058c16484811bf639fc1194de5856237927a4c2b10bc21a1a5a2cb451dc13be6158829096ab3be45aa4f4784d219b279fc46d07363cfc1cc41fb853e07ec7794f4581160dd27a1c013002202d27a0c62118713cfe17a83ba9e7b30741f54f3b88da11441c283ee9e7318d461c4f25852a3c9279bc29905c53cd62f78b629e132d545a880cb1e113cce0c18aac9e632d7c7794f2f9de61e046284f2d854e1e143c487158dba1c52795c6290cd53ca60c0811a9ba311bc6e841fb819e07ea793c4e302c13c9615e8f23848a0b82790c5630d053c7e2458c389e3b01e408d4f1b9e26318278cc33709da2d62789c4711e253c5e2f786669e2b171431d4f138ad217b43414e9785a63a5a666c4710d121a1c2ab856919993c4627984ac9bab14c46ea4f0f8bde19b275dc5ef0d05364600480b49a9f0b4475d46d39a9e1b4c6c84f0d8b8a35ec31d4f0b82c62d9a784c5d316991b7615386dc9e0f07a46fd4df5857237d2782c1c103b915061e283c303d9070e0e185409e07060c3364b93899a2e4a72dc3af1cb53c062dd866a9dff3b642248be49dfb174c333402d805a046a77dc4c70c113be60fc8b509def17cc3364ef58b6a0292779c29f08be033c0934d4d88ca033c6a64e178582385a778c4a10c053bbe27886428dbb2d7c3bb8b5503ee2d42113c0e708fe089c36e812c9d7b131c30146cf85360b7675e82dc83f71b3c0fd4eed8be612b2757c465054e3abc6a24e859d0a1c320d2c297034938a62c78e289bdb097c6f64eeb842200dc1074ee989020b240964df3859237ca6e0c2c91b813b9e08a8ee58302084a676c32519d938ee27b8e3b00293b8e18b83689dc30adc16e4edf8996131c1094edd8956129c31f4edb87823b6617a8b909daf13342b94ed589121a72769c4d10ae5314e33c8c5282030f0423682f507cd03f608080fd0029) (ReplayFast.packedGroup 6 0x193c271850b093631d23a5c6790ce616742cf89350d4f06ac76945939866165c3a784e3030219e433b86750dda24ac25a850b0b3a12b426889350b3e164c49b450383060a241418231030219dc33a85030d4e24cc49389251276138c62584fd0b2e1bb431d874f125619145f546a78cf211341478447087e1a9c4c7896f132e010c27e8f4b0dda13544c489950e961c7a353c6a709fa27644bd8c4b110f1bc441cc6bb069a01c238fc34519311a9e02286790cee19d437684ad095e13543538839110e1c7c321488792f627ac32a8dd28e3f138c0228677088e19d422584110c7619146e9850f12e625e438f875090731a9c4d98c9b13ad1d2e35a871f96fa101a353c34d068626ca281c18305120a0c11881810a061bb438f89fb0cee19d4353874b1266249c49d892b043e18ec25a8645193d1d2e353874b10711a9e33b867512ee25ec4ba89730dd2190c31d83f30c8a0c5461d86a68e97087c443874b189626fa443c6770cea1bbc37886cb0d76000c03783f3003e190c4db48398cee19d44c7898b132e262431d84b5003e191459b45038302060c26d8503131e249c4b7898b0672338c19c80708ec733dc3a745038302060c28184f713b224ec4bd89c50672312c37887598d7601c2281c18113f6060c14482830462140c3ac821f13011d66223844b081e136c0b085970e9e1bbc38284a10306060433c86730cea18f432289c90eb206c40e481d10ae61d8c41c8933126e24d43b8c4b10b3e142a3b1c4db03021d8c4998c4112691d8e25084db16b21d8c12347598cea18f432284db02c2165c3a786f10d761bbc38286cb0942060c0c089810eb216740eb877110720cd4499483983020ce412386e703de30923b8c181093224cc123806f0ec707bc00b81568eb31d6419287708eb319d431e86450ce61d643b1893713aa0ce400182491186357c46247638cea1d8c1fc88d28ec715fc465475987f2221a393c98712e2267c3a689aa8e3f1c7c495833713611c7e1948343125d1c0e326865913551c0627e840b0c851bb633c867709ae12b2374c4e109c6262a373c9bf13660cb449946c799f20eb467e46c389a63ed2360c3a50a922de2354c6a9107a153c40c46a98a9a152c40e46a7896a0cac613449d87a212fc2ef443189c6143a204c65b183d10162718ca687bb15fc5e443bd857611ec5ee4387854a152c5bc42f3855e11ac354421b96be1ddc5e98b5081a3090c77040b1855a2d5c7398594800b01b432d8645064a14bc00280b101a2086c0c2817d158e2b045668aab097e0f447e5802919d62fa437486eb07e62e8c38e842f05e6123c1bb83bc84370014068821b02f20d0c505428787ba1a9c511424b9732282a10dc17915810346322865b00da001419280d11606062c0c183dd14362abc57a801d19161ce410f8a8e81a30c941a1832901a2322c0c58a2281a3086c0c180d08437196c00280b106520d0c58a8b211fa228da068c64500da001419483d101a23edc54b813783ea0872068c64500da0f441a180d103ea08740c58a0081a30c942788caf140902c61cf818b0861001600280b101a20cbc09b871f02fa2b1209bc83906922ec450540d1958e05f45d8871e81630014058818b0e3d02c6002865b0496034405889cf13060d240c2893c8163196c00280b1049603441928c8b043601b429484f10c8a0a1c1a48ab719f22eac1e6821d03ee04dc5384287816220e432d8005049603441928c8b043601b429484f10c8a281467c8bab079a08740fb89f9026f0c6c30d8405026e12b210ec21f048e1c0410e85970eb1092e5908349107228da068c06d000a0c94645821b043e14a432281f50982034418583cd048e087638187010ec6165c24e421b95360d2441c8a0083670a1c1408230826f0dbc1f140d1802e1ce2058c52909e2025a002c52909e2001404bc6770cf212b2002c0b1000a0c94645806d0cb6191404b89ed12fa2ec44cc80d1031624f2068c21f00321ce40c18982812f0c940028097000a0c942788dd68163001467880b11762292a058ccf100da0c940028c8b148e254c32d8a5512aa191410f8097002e00ec39c8a48812f008c294865b09e20c2c184838706fa0f8c7e74023880a347a002c18b000a33c404b81790046196c393806d0032011403580190d6a2ea467581830d81025e19b8a4e80470cdc56240058cb61c9c322852900da14bc0bc8cf1064a27cc5058a2303061b040fa84c100461bb40a382190436087410f86e30dce1ba450085970d861b1c3828d1104960edc49f800503660a646804005871228cc0d1837d06ee06c449e894113ea00144fc803906160f8c20481370161001601180d1000a025a52ccf6b01611bb63768c4c935b08646264727946e0cdc58a471f8e3e0cdc1a48b0a8e3f28ac1978a228d83281419b8ab4870b0e14585833b15e91af60f981f514ed1a9e1a18af4886310c450d833b145510c61a4834315f50f76194833714350e16187832f18e101b603683250d7a197c32d8aed0a520e1401c803b005e29945568a0f1bb60cdc3758adb0d76322c6cc8a86870b062c5078349066e2b7c56d8cf31b52337c5268ae714b20064020806b0d6a2ea460c8f3280db197c0368a0f1fa6197c35e806d141e20e456d85290cb62bb41af8d050c8a05f455f84ed0d4d01b632f86bd0e3e2a1c0368adb07f2)))) (q (q (ReplayFast.packedGroup 6 0xce4eb84bf029a09ec14481a91caa15144eb82eb089a10fc2258157006e00cc4b283ef12960e6c0fb83d706f6229a0d4c01f008a06a44a5837b18cd053602281810cee19d425084d509ae26cc00f8223137e1b9c276814d02c2086432183f30e41088e7ad8c8a829b007c6004017830601cc00089af000619e433b8675002e088c25684af09a213540a689d313ae091c2058638848f263c1418673051208cc4ec84eb0442302c32585c30de6235443a8547093d088e0c18001002e1bb44c78181137e1b9c11180718cee19d431c863b07e60864050401780e600040c1898f008a19d426d822309fa13dc4df89d5002e18f410c81610de21aec19b8070802f0fcc19b872102de005c00c895b193a252a111c0010306263c4d78283051208cc4ec82210ca223320aec8951172226412088de814331146034073800206040c1893280a319e433b8f10800326bc001818105060a241118051124e24ac27184b5014224bc0398001009624845c782331276193c110815d0862142c192874b1a1224da0aec181127612d427186770ce61d443a78b7d0b2e1d9c0ae81b11a1a0fcc30b85c30682328c49c82f11246135426e40738302028449784e30cee19d4681874f0b2e01cc0b0893b04321c02050cd030656014c61e4051844612cc02880a1003e12d459b40a18672138405082470931028619c8047187901462598223135e000c0288989008a028460585970e9e0d342718b75048f31042ce86a7136902864d886770cea26dc123840b09fa322c2578643064a086464f4051896626bc00184b5068a01441a580a116fa1d4428784310dd22e3c4cb40a1935e12cc0288345096a0f9435d8755086202821f2c9af096601441f280a086970d1425a84df0a1e1d443a78b7d0b2e302c050c407132901461a284b5003e19e433b867309aa0d2c26f850f0ea21d3c3aa8b7d0b2e1aec62d82ef18160f341bb8609029e05242bc899100a201bc4a28041014225621a5c4d5068a12d433c844d0cee0a3c223843f069612b47a584db0a1e1d5435d849a89bb0f34105860886970d1425a801f131610c43aa86bb069512ce32c89ae8937265c1f2c0450e3d091e33c844d051e111c21f89b71e9626c2111c9af0cb226bc123849b07ca140c19c84dd044600642c984b1096627843938c688b27006459b43e58a060f94364422384461bb433984b1096625444f081a907223672111c9af048e126c28184dd0672088c21844dd8672011c3768593003225140d48c251afe265425987690e9e2fcc62f899709ee264c63184dd12b226341c58ed08b27164c59b81ab096635fc4ca45038672011c281895f0cb2006c64685930e4f1aec35387550b3a1262281c339008e0c3c376850503021c9c1b4872b0672006c281896318ca31bc4b3896b096213dc6ec89688e4f0ce4376803b0e4e006c28181a9071631bc050896b12ae13dc0b789688e4f0ce439b46c98672011c18786ed09b6135c01d8505030219dc339830d19f218043048369075e19140f7814904160e2c1c485030b2601bc5ac86b903621c1465281dc8b2726442588b368a07006400d89428937091c0c089af0006249c02981810dda136c19a865918de24ec27b89370e9605bc24c89210e9e165c5f98c4d02be343c18a4247830225044e4849b135e091c26b8679089a0a3c223843f1e96140c0d58c2503de1c0c4cd877313e1140e4c888871661126e24d844709ae10fc33c844d051e3d2c37684db069a1c0c62087590ea9126e4d782471316126c41c875489370d346df42478dda167435382471316270402284b10b3e270c27b849b1389091e37684d70cf211341478447087e3d2c27c824713ce167c59842478dda13e412389df132612c4022849b869a1de2123c4d705d6167c2d18247139a302c67986f1129a1aec00c834b869a31a2111cc090e9d000e0c08283051208c40c180031252261c4d18971008a138c1a589ab0936140c4ce8593096a19dc33a8c730a1e167432286a70eba088c4d245938eaa1aec38f4503830224a40c189a30936138c33c844d051e111c21f84d71e96267c3b18447087e19e4226828f09ae3d2c4cf81811252060c4d1849b09c619dc33987691352140c0a481ab1d0e26943228c408a07111c21f8679089a0a3c26b8f4b133e35fc4b0801b1b71126e1a28339133a267c27e86ec869706040018929130e01144b88183134630cc37885970d761d3c1a5834d1bba26a46bf8c8d12c10d2e0c180031346060449481d7035626941a684b1130e25c461985970e9e183427187270a1a164c111c59f134d014600c84b11b2d000e0c189dd0a06126c02882230d4e0d2c4c884b10b3e0d34001434b8e9a126a111c64f09be126c2ce81d704461264285834b068a0ce4258824713761b246124247931a26244c58dcd1321088e327874f0ea61d542cb87050d76302c4b780430446091c38f81ef184a2622028c5030936266c0288887808a0d345ba46c983de1dca001c4df0c9e142c00180450ef1000e3aa86bb0e9e1b244b7822307f6000a028c64f09be1674353874d132225bc4c984b11186143c3a78bf300a2221a461c339110f164c4c546a78cf219cc353474d808a221c03945938cf219d46ef449b830606044998927124a193c2c9849b0e9624dc27c892f066a1d3224dcc330b2e1d3c37787310442) (q (ReplayFast.packedGroup 6 0x10e138870e806f13c431c4005800a27740c48036800b010c4e48001130a12dc19a800513e20fdc3268310800b010c4e48335006e19d40298073133601c425080050c7a0864115816f0141001602189c9000a27a419a8001130a138401b844708960fcc2078c07022601bc00e894080a70cd42708001130a12dc322865d0a1e27bc3a8874f17522fcc6ed8b9712da04344c040058086272419a84e1006e19dc2238675089600144cd84fb00a62f7c114817b0cba190c4a089ef07e636b461d876880a719dc33c8043139200144cd8c0309f60cd42828037047a111c339844b13e210341fb864d120223fc33185f50ba6178c26988a111f626ec1e783d30dfe078412c88be800b0cd40008985096e014c00289f11b4e30ec274400580a600044c2833509c212dc27b80710c8a10c464f874f04322fcc002406f8002261433c86730e461ca45d4875517820bb40d0859d0b3e15cc4f24043808627c422382830512112c03789bb0216260420883fb1826266c11d8225117e0d041a189dd17d22502085c06f008627c40858cef13b9042e4dd803709be1934651810d12d901be021806f0a0213cc4ee810b029a0d340878940829b010c037850109e6042c4cd815f029a2502085c9f113ba19344cd844705060a242258981082208ec1fd822511a221c4124866280df010c4f88001130a111c225806f13ba12dc0858da70e9e165c0ba8981082230cc609899a82eb010c037810b006e05344a0815f02ea266a0afc001130a27c44ee84b71b4e00743aa86bb18d1053608980368217010c4f8806f13ba193426f8037069a0d1c4a089d100b232a46d0821713d227944ae877102f61d3c4cd8597036e012c0af406f8cf219dc26484ac808700dc11e804313ba01b412b875c808713f40218caf1281010e6458981006e00044c2801d00860d3403786b30b2e042c32280730066266c10c8f268217322c4c08001130a00741a6804300de1aec3aa84b708622e644cd40378002261401b89dd03560534085894105e22e646f089c885e300dc000810b031d0926650896c806f06ac0a689af00022614085894104f60a2412489f105e227bc107866703ea170c451877306720cdc4cd89bb1392132401b42f1849227c408589410002261400e86790cee131c256805109ea27246cd899a849306ac33c867709e21d74117c529095905364d78645029a1d7432889f08357101c0a6810b1282101c4ee88a7045e272401b8001130a26bc00e8219035627bc26989bb068a304c1f982830ce619d414480fb130208d417886290d72241448187051746092421984591ef9101e453822f139200dc4d78001130a042c4a0801d098e13244f789bb19d61bac38e8406845f229c117817913b908be18788a70002261408589410cee111c14186750512112c11782351bc219145ef422f800226140858941114e08bc3818de0914f08640008985021625041418289133608cc1188c8b1392313437886bb1b3d1d7633b86751d55001627b86770cea1d7432183f3062a0cd400289dc821726bc0008985114e22e40bb899b0316277427180750cb20cd41a089c9137632a46d089e913ca042c3b848b9918622e40c589dc917322e44d748c5894218e2453c9af114e062c4ee88b9118705dc4cd48b98002261425b84e30cb2143c085c7510e9e2ea42cb8bed189625b40858980914f27440c5834713b9225672e8128910f0b3476a472581021c9243ac2bd1d9120e666087408e5718a43954779890a1a521f7c29907dd0b4e169869a849b0b2c126476788f234fa1eec2c707b909361268ce48ecb14b4335476388b612423b0c32d16151d667af8d548e9b35d46b946d385461b4a3a5c2bb1e6d1ce614d8d528e6f08fc14a8b451c2d1cae12c8d648e4f39fc38747219f860e947de47019ede1d02379c2b905c51bb61588b7e8dd3090c13546e785b2359a36cc2d11c191b5e2df83ba8d93091413546a796a6364a113c1e10482184c113465588de0fa2327c2611cb1192e1698ea48c2f17dc707459980fa0d922c9c46b0af3121424b450996d2346a281c6090cd91376241840e89b711ac259c483092d127e19b834d06862bc224ec48908a1126e1948335142912661a08a1e858311ec16086d8889b1664675441583c60ab46a0440b84a23e0a1f7c2bd05c10f961538b5f0eee3a746a243d789163da21cac08f1ced0d4e26f8341096a1934284434b8942129c2ba4339898200a43b2849c85e3010c67d42ed896e1432147c5fd19d1091e152854b08b219f2111c3e91a5e0faa0d5c6550e7106a627e8c3682df0fe44c0414d935e19644ee412586a6323a05fc40f0c79005e20a8b77002d01ce33b867509fe08a431d405b8d421d8201bc6790cee3e5a000c17102fe0002019c6770cea3ae200bc65317d5000e36b81248003000c4d7800100e6060c4c780170cd6111c0a6843f0cf211341478f4b137e0cdc01989b30dda13dc4ea8447029a10fc33c844d051e3d2c4df86250c4e060401b816f12b6016c05f8d06806f05bc4ad896500363c640d88a58806705340c082eb003e00dc0198c690d6a2df40d589d3097606a461a8d7f12c906ae33c8673035615e46bf837705da2592019c18105d600dc00f814d0cf2113421f86730066274c0d586a70b6215e40e885bd13aa0e546158ce112b500de1928c8b0dcd) (ReplayFast.packedGroup 6 0xc041f646658a5e199234fc69f0dc50f2e1e5830a949f065407e4a4b876615e2524c36309fa38c236ec7410e8e1b747d34a15811e3cfa085ce39021527ee7398c171e8607b24f9c39f0729265e15086c08cf7265c33d4085810a0a424f8c5450ded27be15883ce879700341e548a3855a05240f188a293db0af436a8d3e93d73cc43a049e98092279e05486bf96be1ddc35f49e58e1a1dd4170865711a51afe15384651d6604a46a980bb00421afa2a4c5491f091c063808e02849b1b6c3c28deb1dd21834070824c85f30be46bc49d189fa27424f0c6cd0e7e1dd46a28e9d0921277e244827304f21a6c6c282cc93bb12241e0846f0ce61a0c5bf85f904e609e41668d830d352766269830493af052474849d588de2f8434149d186462e3c02f838c83d707ac6d945d19d6237a42f882631afa189433341ab9d9e37a415785f1087610e42ae855105e2318413e85d103561a524e7c95b0aba15444e6c6251fad272629d8b7e8483078412081fa8e3f161438f468b8ad61a2a4e2c3c1091a10424e1c0f50e9d04e6324867a81ff122c07f81389383065c0ca8bf08eb70bd43ad41639d92058c38649bf8b9a0b3421f82d709f216524ddc38d1322017c0458e5701691c162c48704936f162405040d1853603424b1c2d917cd058e0b1896290e3089443849b386de12b2174c2e9031d26c6756853491971ddc5af8eb311962d424d7c483187126ae5ca801506020fa22fec5fd16c5161e2f08586806b00d45a749a987f637aa4d3c31b063a12840048308934b0c244a649a389fa085a4cfc307060a002466b4321860e0c140048320933b0a0413c83ce93170bf46c048c183c60944460439585ea262c2e98e431f9215141ca8be49337090c5ae49978ba619f42a28e428ee311a43b849958e1a1d2a4c9c371172926462458d24931f0aa4602405989fa01620b0c22502c1263672b8138931711b46b78b5101961df47538c2c9313155c256475b8a5a0ebc1b545a98b521d6c6aa49879f1a015a4c2c5b916e1260e1c48f6c92f70af414d845905c2194432b8d191f1d25e615c8bdc92ef0a5c7c545a187f60fdc54145498e261c2c3868b3d057a11e422c85a1124911862a4846092e72a0c1fb8a8483f307e44b949758b86192463a49739d36051a4b8c4cd0a7612b24b7c04f189d25b633b84491db11bf61ea80250df925ae14a8f8a92d3120c1914607855e181a160c45705811bde04a86f71bf91d366b9874d16360d14515446188c2143a4b3c4831bed259623383b3092d258e59e8b43090204b469c8dea92c30b54499495f85563332372c4710d1502ae024808101550076260801d1b3e07d437246fd81761bf24aec61d03d608d24adc46f0bde3aec2ae85510d0e198c13a8515182212b24acc5291ded255623784c7098a1a0a453c34319351c8e24489548c0b181412d86230b0a16242f18666836f1c8c2f781b68cef11b4453414d8cee05324abc11d1d3d126e19b849a92ab03ec79c44b388ce12ca4a8c5ad16e51d462378750929b119c68e428f855e0a3a204c4c70811252e2ad8e22928b0d5c655494389fe38ea4a0c29f16a924fe1318f549277096c79542cd8912173434c422b89120aac166822a927307ac2e8422b84562f5249bc2cd1acd03b60f480ed183524ce3398ef884e3130c138492f88c63252495c299019e2cea494c2991675249e08b83e889f7117c067824509f5249622c850e92470a64231812692430ab410643f184b60fc2465c5d3119524166ad8496888f119414c82e3088e386a481c5bd035d240616d81dc91ff166c2e044478ba61c3c223821291f712146fb48d5890a355a39dc23f0536388433d46a785360914353873a91a7116474c48d188e23c82465c0cb1f69230e22c8e1a917f1c3476448b9854a152c1d38b78914f0ebc71748a39d6a083a2d0c6910b421242450c23f04d51ebe0f08d4c8ee709647254771875a125a3aec46b1bee0ec42b18d3a8eab29ec53c43f181f60fc23a8c5ef16991d3e2448f408e5309cc11847238c3e18646be8eba8e3f154438f869b087211145bf82770a851c7e139827f16fe1c7621e85428e0b18c421f4703847e3d4a37fc5fd19a91bae40483a7104d1aa635487af0f6a15243dc46ab8936284234bc00f0012027a32ec61717563a420b5c1e302d518fe0f18251042118ae15d82990da9177e2638b86845708ac34c45cd8c6218ac25643ef8d5e0fba287c29b1c9113ee14c86ab07dd13a65af87771e11111e0658f66887f122434a443188d6120c24b8ebb0bde3ed468e8d25007236a2203cb5f0eee3acc5ad867a880b0abc34343cf890a11ac34c822b0d35058600e80451b8e058219cc4f10b9a12b2188c07b00ee0052178c6870872318434c42ed896a011438f8757086109c600f833f008a319a124c2b11e923c1c5bf823b8ab212b2115c4f717b22dfa114c6231bf1086629c84f9095901ae020801900d506de6e88ebb04ea09cc5e58697035716246be417b8c462efa0bac29b1eed05be3c2878716be1b84097815f9d6630c46a2414d851219cc13d8001041a1822089c4831965042e31f8cc50c7102fe18f84a706e9028624486210d29016e02d85de80b301646144073805e0c1a038c6b1047e3b82019c4470cea112c01980be80df19dc21f86730896180c2bd84d307d1014e0db804b0809))) (q (ReplayFast.packedGroup 6 0x195218bc31709e2104a44ec4391885215e1e38382907312945b747618c6e08da3afc3c70c751d3e31784ac81ff0f1c07f471380c2103a37fcb991a2608da2b6c43b08722efc689840e81ff18bc49c4013802600347a180fe8aab19b41b18369005e3e722a9ccef0819148e0ad869080bb075402e450398d6140a225c9cd0cd50fbe2e38efa84371c7c2e684ad0b1210fa10ac5e30e2507f63a68a2b15f614d4279876082b70a9c0ad405d80ba1fea0e0c3a507b906f624580f51319056e10d878482ab11bc37f414b8876384a09ac0dd1db502c615b82b90f7d0176247814100ba0b540ad8be703260ab407a8cd3091626340a981c1013606f42058dbb1c7206bc5ad856d0ab6215c0588631139a154c6c640b182b603d4669848b131a00243af841308960c5c5d289571b1a198c0fe866a80bb075c0e080b1042a123c0ad8857028203d42458dbb0172252c2918d8d07de103c1e385530c6e2d6c12886370172252c669814b026a01740aa45538c1a116c31d8bc11a8e0e7c03e8a70829703d46a7814b1d6e01dc03343ef891e056c0e088570162085405c894b0a4636346f2860d1b76050427e831902aa15b45ad8b8703ce0fbc11e8d2882ab334c156814b026a364460a8c0d02aa38e4256414b97ce2cec04d814a8a47098c4e685f50a5219b210ac48f02b6215c0a080f502b6334c156875f08260f1c10a80b91296363418b8e8116b612b40aa82f7182a304c73e42158ebe0f1c07a841304c6199c33585f509e612b405c894a8163123c0ad81c110ae05044b180b10aa6155410a874f0a4617322a9c1970aa5148e1d782ad02aa0bdc2918c1500aa0daa3a7c6e71b1908562aa80f5113a2efc6bb8e81075e0e6404c80b48163123c0ad81c10282215c10a88c105b219d46dd8df10c62379405288390162128c617825f0292084c0658bd9056e24a210ac215028107060e0848f0e9d0fbe5e083ef1f1d07060e08be494e313f427883688383075c247815b04c6050407a8cd309160fcc59b82d5131a2f9c1dc8beb01b207040de8adf153629c458f8e5f158d2cde24783b9091e2cdc5f580b9163e2d165f4882c966f1b9c0a04a7f8b9a10fa2ffc5ff168924be1e0840d00c630e242bc46d0782050408e848b16aa0f0406e80f50ebe2e4464481a9132120e64b18df1014a3d0c6c88f568e9f1d3c0a0473b87821cea3a7c3c102b61cee07a875f1322363c03e8d128e271884331852d18110f5e15e82b710ad0b7e2798412842b258c3108e2b05b219d408e82ad01ea2fb42098e8109f202d40588c5901062da410a820118290b762388f7a83f7175c70d415b8ff6123c0a081fb196e20a43ec815b0782116c08e848b05ba0f5c41542dd852a176439d82dd0ebe1fac15e8635105907ee3ec815b03f623c43cc82df0e2637943a88565102a032c41388391c051c4e41682bb052a20ac796868f0c1a2f240708bbf09d239b216fc2bb052a1c8c3a787eb01c208fc73341fb8fb229fc0ad83c108b604ac59b8d870e2620ac3f58c29056e08fc40a892f06f20b7a0adc7d910420a547798b5f0e1e22843f581fb1832056c41641fb8fb23bcc5af870f105232dc0fd8f2287af19cc158846f08a20f5c3af84fd139327245e84c298202352476d4c198912354259bc2b101ea2cda53fc7fb184e30643ec845b14fe22841f887ea94ff0a543878b5f1f0e3bcc4108a7f0eee20ac41084e91d3a11b440a4c19891e325c60c8c27905210ac4044c198fb2306453f8809084a208260cc45b0e271e644158f2f10420f046c387eb11421c4c38589c3092211e44164c1790c210ac42c4a7f878211bc15885ef0ea22f5c5b18a7e98130f0424486210e9e302421f4c1381362cea605c4111813103407c8ca8980f3c7c5a6c6251699236e18f80110235226646d8ef31131268e07a848b0ebe268c207415d82ba09aa4b0c19312c1300e400842b0fed2ff65fe8b768acb159475d4c018fa61ff4797880291fb23f441a4bf185fa0d9a5bbcb77106123f63f18f2f1089052e139827f029606ba345c2b10bda1a2a452c8a5019e23f25f6c62111392cee59d809900292fae41383a5102923d614a897891e311ec3cc48ef8f3e2d743d0489f822219aa44ec4131c5634241c648678a7e3d12428c85110cd226e6e4869a8ac3158444e88f50bba23ba2b0c8f1113e175c44d455585b215542b082cc97d3209c2bf87c697cb20845efc42710512f663f884270fd90fc663e8b9907e12f2615e847905363ba473386db047a1ddc77e88d29783210c2138834977f10ec66c4b97900a21144218d1b10692dde42085dd0fbd2dd62a184ac96e71e6c213879e96d30a147034b5b8ada156c2564b3b967600525acc5f116c5080e33182030cd507fe00081fe8a4f146c29384ac931b0b544c64b57878e104259bcf1f166e2f5a5aacd8512952d361e085e3139a2d1617f8fbe967730346404b378ad615644e64aed832e06ba136c0f904d92b9e1ba84ab094e18ea3bdc3c108da1dea428c5dd0bae2142136c0ef002907ee13681fa957f0ac46e84aaf9e0e3182556ce5b0cee25b47cc8992912b0a6444a40e99e0e09247a48e290c3e3eb2003c0e90d96001a555c6191c5103162e580c4847715ac11d4a85852a27b2374ce850dd101c614a8070950713fc3214a7b8c5637aa53cc29f025129962a28e7c94b3) (q (ReplayFast.packedGroup 6 0x36f40478a6483cb0794210841f11bd111e09d87fa87cb184c3fa405b8276016a1bcc4191041016e02d87fa85e304c406b42478c1e18543f841ff8b2a13e420641b988e215bc5c04195811a32c20acc29908b62254287837917b902f60ca8c8080b71f1c3ec80bd00b605620d5c05d10460696210882882b320a421084271046055441041438842334207ec8410f6e2fa440d40bd80b620ac15c80bd0c3a01740a140bd90560a6c22d82db05720b8c461870f0ba61ddc414813903f61754210882301ea03f41c688c1014e0a6c15c82e30e1e2d7c38688c3124a12e42e9866f12523e1c0658021034a1ecc3f681910a8e02440dc8707017a05620d2c3c1191221ea0a1c4770536116c24782e311862f7438785d30842107c41b880f07ca384440d40fd972e30bc06e83c11912207a02dc05b028618740d287bd1d262d6407e82f108b61f1405887bf0fa230c40ff41a580b6050c3ec8e930be22d64178845b0532187423b81a512f227b449c41a58c3a106441780dd0c9d050e02d81ab0f8e0ae40a187a717a21c3459e87670fc61b9c41184191ec61f6c78d87d68287098c22d85f1055e0ae414c892905c6032c386870f0426084459e8b5f0dea050c0f387671f0e06940528df11bd2187c29c84d1095906963dd898b0322207c60681a48357016c0d587cb0f7a17443a1882308321f220d5c05b0fb217c41578263057206ac3da8191048e3b346f489f11031091e14c883f1d9224a4338870d0196333c38341ab8532083c0d585d10e86208c15c858283ff18545e3405b80b607fc123861d08ee1f843de845905361b044bc87d7083e10641cf87d5072a1f6a123c05b03fe1e9c3f087bd048e2d4c5e841ff84c61b640ff882b0162111a36cc59d1201016e02d87c683ff0ab4131811d05a2078c36c8e711ce6189a02dc7d900b60ae413181ff107a111e0a484468d23098c2fb893f19d219b433381e71ddd07fe02d82630c3a311434881ff13ae1b5620c883483ff116c15c82630c3a386c6af841f0ba6183430a81ff1cde1f9a348c61d0572211414c86910daa3e3a348c60d0c2a1b643f9405b8fb2016c413458385c61c342c0c419167a20d468b87ec80b7098c621845b1dda0ae432282e30e1a2cf45e987b90f76386c492892908f21a447c784b907aa160c2c085c300b52f4e41582b9124a151c22d8e1b09723bb41718645105a1c3c5af870d167a0ae423c86911f1e160c2e18bd300b531161318c439cd631ea178c2d905e12ee62388ece8c5b399450341078c6618b42af8106935711b44d549e985762edc386870f168604bc4f4812c949f0aec52749b384b6046a083c39717720bfc4d9400d801a00240834c4185660a42512c5b1014928765128335143930f601c830893ab38f47ce4609990631e43044991822e3cf449347298c7a3c5427e899083d309d439440c983d2035406444f78e3e37c405284f713a930362a286e485bb0b746f840cd872e0e6418083710029001e0668006980b163c2c88f60979717845e542dd8aae15a471242cd8ad20b72102c015172a081210dc71f0a9a086c16685cd0bce3dca382c705181922562318894955f104c5df821916fd034e06980d9002903a616b80e90872358434c858f155d15361e0854c97db0a9c2ee8ef30f023b1a527c4651a6d054e0a980148a130af42848d2a8eb315fc3ac49e588ce0faa203c2a7080d07866be8b7e80870ae411f81e1008637d24bdc4631f0d1ba630886e88d57127c35544ff9b5613fc3bc48779dd22fb46e0415f8176057a399c5d9048a1b3a332c6210ef1130607089ae83f313040fc425384a6348a2c5cdfd10ed069e153854f0322069a113c2270fd5083e2f88de904a615742a886270cc907fe156811d05a2094c0f18d3d1dd6083c7398e7103fe189c2c5400380061cca4adc24f00ad0bc615685f11bd23c1c2ac82f09267066460240fd83c60b4408e8933032a0ab473980fc92230a1413b82108b17293c2c540fd84a617c47388eeb0c4e03f467248559d76256c2ae85510c4d1cae23b891082730a6c15e897b13ca1c3c59e877702723e3a15bc2b7057621522a6c46f1b122772137c54d04dd0a5e14b82950f4d0416082872a84df0a5c7b1826f034d30ee1e38db2980b0b3c6024c35812a1e2a5b7cb6f105530ce4318e41108d2786153845713c10e961d2885e98630e943e541a79bfa02540d343a1874220223a2c83d0e8a1ed2617c8450e8a1eea616c47910c91c4e389840c985737f43da4c199bfa1ec24c5c0950f750816237898a83ff08140ff4c1581b629624c7c2cb131d2616262898487af0aec1eb461d80ba208a0f5c61d03d5177e32d85de89d30a9c2744c138576399a00bc341002d303638f82af181217ec21d86850aba35f42e68e4c842b085405048799bfa21e2604c2af0bf61a1a10ac9b70b0a08525f6c0bb01552fa615c854f12492f4615c8ec8939f273c75d4bc99032207c2bf87c496df39043d8487b902a153c3d846359d6217d4256419d86e60672305c29f0c150d1643d812885db0d1417641c589123a5c31a81c496d30a9c3604241905220843f582410fb12d6e017830c8383115c0e04b37874e0f724abc83d0f423564422416189d6058249cc83f074a207a3afc75f082509b6084810f007a09b20e2c1c5046d21a62ed8868893b19d424e46558782) (ReplayFast.packedGroup 6 0xe34084810b1c5616442c785fb0422084c0f386d882170e3408482af1c6e3b7409c810b0d4a17442fd410b81e203ac16a811d1962250c0cc810a82730abc24682d51d5a0ce4108413384be00b46f8807b02a238dc04e838d021204cc0528e290bd6172c352891119123e4c65880a3011904ce04e838d021203c46f8807b02a238dc5c386a5042632c40e880a5197e060c247813306161bac1dd8b1b15f62c2c6f18a2a82670d9c1b48cfd0716093204ec0ad015e034c7b5407b83c603cc12880f7071a3dac05680d2805b37b412f807b022a3b9409d815b005a116c03d810f00fa01e406c809d00ea0c74411848f076a17d42fb8b5b070a160204ec823091e0ed431e875f105a1fec415813911e501ee12f802d091e01ec35280d9013a19b43338f5b0a5e347c32e83b51f022fac5858b2115f628ac02388a6813b1a9406c882304be00b40b6407b84be00b4051815b091e065404e85f50bca17dc4118473029e059c2998cb90a3a12b4099852f076a042403d413384be3e040d8848f1ed6046c0a6813303a233bc5f583b9050e14fc1d2414f84be053a0cac25f005a0544411816d83a208020a8c0f50b0a036203dcbeb0ebd00b603d826302a23b9c0168263091e3d6c33686670a5e01b468f86eb07762c845158b0b003a060c55b415180f6098c0ad85e50bee0274411841f0832202c03e853302ce053e0a7815082cf1bd40c7415185aa04740008207173a082c355409d84c61d6203dc25f02b6123c03d86a501b21cac3428e6901ba382c74782f102a2116c04e816703a205963758490813b32c404e8015131a01d40b28067088a0c6c0e884a70e89036666981bc80f7056c06c872b02da39a406e845b032a0bc4142816703a212441cf807b0dd50a167348cb1002a01d46c74167849a023c0b3419582b6116c06e872b001201e418088dd011e07440b38491073e0be4375416788b6059a0b6c15b01b21a120b3c74116be17fa06cc25f05aa122c07a8be719a61cec0de8ecb1eca036403c814f02ce085c20b843b08920f1c30084cd09a63b7c1cd8c5d031d01ee17a8ed91dfe110c7cc8d79021e01ec4c6416780f6046a0adc673055e056c0f180f304a203dc70c8c1b033205b4069821082b7059c2f886a5055e0b0c0518195091e0b0c0b38285077217c4352802d1046098c0ad841f0b03106440542858be2098c75f415b80fa14cc37d866902b60c320cace691bde037449f82f1131a3e4c14281948587059c2f886a5027600b44118263055e3b1437287670b020e7c41686eb00fa14cc1b48669171e046c06584190fda1ff416189288b03116c0b385f10d4a0abc3728767005a208c23b84910b021cfa3b3ce691bde185c178898d07220934658402d84c6122c07a8cd3131a0364016821282cf07440b3475985aa122c07a8be719a6263406c80791ed51a16411848f084220da166c8790ff108862de868482cf1d64411825f02ce080631e848f17d60ee45918221171a0fdc5854167855e11c434385e9059a1a242ab84ad02ce097c3a1867305aa0474247876704421bac03e851f1696063c10582010d570a440cc8cb10235088631e8b23158e2b7c11086aa8ecf17a41668557095a059c238825f0ce60eec1bf807d0a3e04cc0c7820b02351d7e54d83fb16451d6624580f519a6263406c825f1e391aae21088cc893f0e9c40842538552094a24dc3a709210b3625084a305991266355849f09361262395c4790e550bc61788e568e8b15cc79f47258bea38a4052471395360fe45854705887634d237aca830cd51b660a88e288da70a8c22d81268a3f147c29584ac8267047409946c196be116c2ff421185aa047462985fb042117fe6a28fa10f7117460b38b4a8a731d7c207452380c614e21d2cb0b14ba29443928b1e849b0664640415b894a12843214155904604d62e7813502aa016c0ad805d16dd056e02e815b04ba1d0c2e8870506ee028c5e08615012a37f452686cd16be37cc1268bd882b7017461987430ba22dca0aac7c7026a055402e882703821b4c3dd4155826a056c23d85cf02aa01740ff87411c061d143c08c2a83ff0ddc3548b5f0eee37f46de87b882ab24dc0aa805d1b16380c3a08b5f1831056e09a805b00ba0ddc051848f074a0ee452888490f1623c43804135826a076c2e74135902a1f1c2e7852303fe17fc0ad877b026a309a0adc821104e20b40ad882a8bff2ee40aa8be483ff122449b867504ba123c5f283c108da037409a83eb0bfe07fc5c886eb0776129c1b783db0a6a26844e5868d8cb220a20ffc3c1091217fc2e681ff110d148e2e787c700b6148a327cce70959148e360885b0a461dec22d8bb900ba0974431885d108e193c21288588c9f24dc6168fb30a5a0ebc3b285d30c1a3d347d185c10eea15f459e868d10c9148e3bd8bb9126e1e843278c2d10ba1e8c16385228c9f193c43246c190b62184213885d026a305a327c57f10bd187e5c587128c2b1ecc21387b68a971ec469b882a82b7056c6ac42a58a960a943ac458b8b16235a129c2530499184e0f1893e8c1f24dc2eac4191045161606c811a82bf098c4db8de70142161431a40918092057c093400785463e8404881270042001a2e7c05b1775160e2548ef083db173c0f645478cea0474716819713f514e64e88cbf1c55143e20c88e489a3108447444b99a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x3d0c6c881430185021601680cf00b20b64246867501e604440828edd144a0212061c0c31842041a066c02d019e0164038802b032a1634064c39f0dd60bd452480a508122544721408588da047407980f101d6036c0668541010900ae22d882308ee065401580c882870b6433a811d0c0a070c052410592b231ea064c05b00b212443a386b10ff60414311819081873b74320819e805701640ca89d100e2208c2c6802d0566182c22d847700b20b642468675019e123c015838d015a02bc5ca84910e821d1c5af87770d821ac4047812701860eec17a8e0b1db239f420483c50622394a061c02d028601641c680af019e02b45ca848d195a30941808ab7131a25040f980c910063b843f9402b88da047407880eb0186036c6298291089206645ca8cb106020fb42048ed71e7e0e4c0158f58832b37c402c407180b2033c0cd8071073e1bac17a8df113a21662098c0f1021e35e2038c0cf00b23c6c22d882308ee00b4038813109221d1c35881950349066e2b184f6832b0e3424680af015a2e540ca80c905ba18cc4c6819b17c229620cac47708b612440bdc7470d621fec3ec88a10fd504c602c882300e227440678f1b08b611dc0798edd1c6e04c402d84910e8e1ac42108195100104c607580f11e3611b416c848d0cea0474098810f01b6112471981c51d5a2fc44a1407180b2033c78d845b08ee12443a386b102f601c40d2c05b0ff60646364819480e30164715838d019e02bc0568b9500e105ee02c8e2b019e3c6c22d847701e6042403884d1020b00b414b80b117b9036e236845106e226aa038c5910b1e30145f0827507da304417f8e2880b304ec03880cf02f6208c02c845b005a182c24580f518721834416882b0ff63e3c3c2877710f619f202cc0cf02f6208c038802d00b2273c3a880db01aa06f40ee4071827601c2080c105034a0f0424580f5081e268c02f80b5037604041b8808317263cfa038c0cf02f6208c082805b091603d461c860d032220b423c81dd03763b0c6a782b50e521a3c0808789180601c43f541bb820a0f0424580f5081e11b44d1805f016a0bd41d78e3e820b0f0424580f5081e0b545f389a300be02b408241a58782122c07a840f187213f408e867317660dbc5f081011f7e268c1c18ec304e61b9202cc48b01ea30e41e0840f023a19cc23783ff00b2353c06489a300be022c1024059891603d461c83c1081e11bc39483eb07ce036c06a8c2500b2263466e861f022e063a0c8c82308da047424580f50782103c61c8c070cf20dbc1ff417b8f6220b40bd81bb019e20540d28e411bfa1b3459e8d17105621543f5417b8f6206ec067813b105a081c0bd81c7032205ec41487490ff5064606780f305a205ec1cf813b04b608441ca81d10ff60a7433882bd1e5a3e3c45f860d046a077c3838191083e1f0a108c0cf1f6220aa0e3c211038e1fc43a487e484230e7c7d88211072a1fac0a7841f0fed0846401814f0fe5081e416813b08b625dc3fd42019316207a0ddc1a5019e11dc09d882d104e1fec22d82bd1252152c7ca80cb0bde06ea0e3c4211086053c40041c58842107c4074105972a3b62067c821019e175409d8105084e1b9c47441058baa033c14c810500b61b9c7798b5f0e1e109c379888c832b1f340adc2b917a23c8c3db41058baa033c4b18d6901ea05ec7798b5f0e1e2284135823d048a07143f840cf9042111c082805b019e056c15e892882b7016c7798b5f0e1e0a643798890820b056c0ca8419104604145e0415b82b6065615e892b02f700b43ec415b805a056c5af870f02f62284467417b805a22c20adcef30fc5053e68b86af1141050e3f087dd0e7a1e9a016c14f03de050c131802d02aa016c20c820710b9053e22d81ef005a173c0a781ef005a055420f8419032a07bc01687c7058a050c131815508ee0a8c0ad81c716a21cf42e9866d02f6060c748417b90163ecc417415b84c620cc40885f71c9d053e0a1814f02b6192c0bc817a82b707bc016814f0b9e078c0ca81ef028600b40aa83f3055224fc20c815b04a621f20a7c20103de00b402d848f0282050c13182db029e081e2fb8f031d2108060f7802d02aa1eec75487a8832b07bc01685cf03de050c131802d02aa0fcc767844108722ee46f485f10ce6199c3368529190a2f542dd834b0aea12ac29e898f0c85050e0a181ef005a055402d81e68287116c0f7802d02aa107c21082010f8e050c06e820703de00b40ca8154840f0b141e684770546210440781c70cfa390439e8545103625b441d42018e86050e0f7802d028605520f3c4210f3d071e3ba877d16860b9c09680919686024409741bb97d6382c375419588421eda0b6c7770fe61cf43f7402d805a123c5cf416797d61d8a0adc87f083222020a8c5270cd1053e3d986150c1e1eaa0a6ce17104504e61eb82e281573ba40558dc081b3039c609409d96863ba203dc1e301ee034c02ac121126500b6016805504c601ec06c80ad015e034c109818100aa098c016809d01b301ec13182d5071a04241098911045a05c40c181c7155619a203dc5e50e490156016807b00aa0b5433a813b023a123c73c80ad01b20abc03c81bb1c8d036603d813900f2036209cc02d00f6015405680d31be204646f680791c6e0a145c38ee482670e84085c421103501ee016813304be0abc03d8151013a) (ReplayFast.packedGroup 6 0x54a046c08d0fb104c6210883a81d311ec4f484211081024e046805b02c9023605581d702ca024c22d80ab0c3a11dc07484191042057404686ea81d307bc0ad80ab01d220aa049c12f015605940ad81ef01d204c414f845b11ce0664055861d08ee123c0bd846d01262de40ca849082f702ac30e847702f50666055850f0c3904c609781ef02b602ac47580e985b23a8415880e91be2186409841958e8215145af840714f2112450a4191900605ee4cb87f882db10840994165825e2eea02ec05d0155057636e849082ab11dc22c815482b706ac0554155892227cc0e2414d815601742688822828711dc2108b39092104ce30e80aa826312342a3412f83aa02aa03bc75b0cee25b403b8992821b0f9442140eb84b6189c33540a19ace09f407582730c4202845578bbf0bda1a1a085c55f1ce9041e5a18b3d0c5a04bc0da8d54820b0ab449f4101853e1d0438a874681fb188460580a0811302244d5407b84a201ea07ac4a909fd02b615d80ac81e304744b040eb8c3630ea009c1a10025031e0f78154817b031c0f64099813202f206ac43d1391033e22e81fa804b00940fc40af872a0bd41cf84910e822d7c3bb80d481571ec4009c0af01d611ec078801303b60a8c22d8beb09221aa43a0877703fe19f440e4013819e03ac07880f5015e02ac2378d5d1052108400982ab0d0e179c6be85170146208c115882d102a306404a86cd14a62cf43268dea81eb03c4075845b08f62fac248874116be37f440a40f1819e004c05780f11f5e0ebc1ca882a81e303c405580cf002603d448a883d1852331a07ac0f10026033c075847b105602341c340f181d60a8c22d80cf002602bc07880f5105a10844118edb0196042409386cd16862cf46e08deb1aaa3454053860d0afa2d1478587ea81eb11b41158cc681e320a4055c0cf002603ac23d80af04ce116c0558fb30eca174c30680f11c823e8c3ba877d16862cf4173870b1bd63e84248839f072a08043028937029a1fa2078c0cf015e3d4441540d58972101a055c0eb019e004c0578f51105611ec0468387104d02361cf839517d5004e404801301d6033c05781db08f622e4720881901e211b422d84e90e820592009c0d5002602342158840811b033c057846f011a08ac0e28822811b03ac215845b1076210c59b847b08b620ec05588428027033c0578f5101ea03ac22d847b107a127c248873f167a004c4228957011903d649b80f1883e208a075c0130f31033e3d880cf1041036e63f8412819f00b406780d98fb23cbc41540cf819e03560ed80ae819f2f7c06780af005a004c3cc826701aa1064411847b08aa27ac248839f01b201f413285330df60da43148c2517160ba206cc1cf015d035623d82ab0fba1c043eb895f1e261a242ab851b08961752067c42510110336266860281930fec5a040c3915a314448740b5804e1a7c66d40ad85920b144454093873e02b404940af80262eea056c39511d502ae046849a81270e9c46c408d8e7e2d0c774874116be116c3698fa1012602ec5a180aa8113048406d408596862cf44d48ee880bf08fc06c4059857a219201ec08f14f100ae06f811f1845004e09d803d00b20b642468675019e0474016802b12c603d439183c1081e004c6c889c500be26ec32080b5093a02242378c40805700f40158059019e00b44118085056602345f587fb015a3d0c061842101fa1f32056c02b011a2fac1cf80591046033c2478e79071a0444291810502663bd41b4408d805601644118085005a0acc01e805b019e02340578f43015a030e0a18df0815f0164411808d0056021401e805b019e0e340888105015b11dc22d84910e8e1ac43a08b5f02160b340ad8db10689023601e81dc810b00f40158059091a19d4067811d08de02145f5871f09ee02946f88d2d0d0215742c48e3310ce3e4c084838c810b028c0ee81b709ee02942d78a5108420b92038cc1f1eea0fb201ec1d1007a016478280a4807b01642c68059091e258c4118477071a0424079802b007a116c01682b301460b6433a80cf023a0ee45f584910e821d1c358841f00e2030c17e82fb196202940cc8e29011a0a442e48f9280e32d7c01687d50b1622840b68872807b00ac0518059019e123c237858d077200f403882fd010a03340524085891a021416c89631cf20e342918cb106d20664756808d1f260dcc5f04071819e01642c68071015a0f044d140ad80b2033c015846f007a163424783b917d6032403880cd1c5602bc0568b9501aa00bc72b83091c3a38da06ac82308ee01c40158f6b047a059c3a386b104d60792066c48d0cea04744338451078a0f0c72b83031c5101c60158059005a258c1c6882301e611dc0bd8166807b00ac24780590b1a0ee4067846f007a030c05680af172a19541f480711af1030e4b18131071900f6067802b08de028c06180ad015e2e541f483c51cae01e47b5817f0079030e06780590056123c2c683b917d6032401689631cf20e3441180f3021211dc1f681670bf2179c3a087471c522d7c35880c31c55032616c89c30bde37444118275014a37c475d8bcb1c52274426789590e2604341f640c39c6e07f40ae858a805704ec0678059005a123c01589c30202258a042c0d502122632038c3c5062100ae02c82d90cea033c08e802d00e20acc015839f032a03240668085071a)) (q (ReplayFast.packedGroup 6 0x5b40e341cb910621b444b86f71125071e54c8a8b06562a42072c5ed0b0d0206527847f05760a6c5a382e30e1a1c3c5a18b5f025a351407280810d7d071618486c3060d070e3f287fd10061ebc3e941c1969e134c61b83db06de0c220dcc8ab0372247c2ee8918837b0ebc03e8dd482db05b419e8331151106ee25288c4837317642ed891a836f0ecc29683630cd631ac7cf41b5834a26920d5c4e7192106964a680391f690686519859f1469067e0cf8a67068229b20cfc335065229a20cdc45f11ed04361e9810c833315a44c44197805e31220cacbcf060e00bc08d419383262b3c1a38ad083270d0419d8adc8323093c20a417b82f60d241a3832f143d059e14d816682f728741a68337160d05d66c289be82df168456c416d95322a4c1938a8c82cf1c9c0ba4165856215645764163851627020aec8cb0e1d03f607e843b0af1056e21881090ea10566242827f0326065c44d8d0a82ab0c6c68f84f90ef1054e235840482a30984335414d88062b9c2284143875a035a07bc651165d02ae32c80f680bf02ac02f413b8512000410641359e9e2d5c6a5413386be00bc18541318cb2004a086c3410e2e1b44086412f878211ac3398483133a27742a684510a76277c2e68f610ef213e4659401380261c62093c01307510436009842c820f004c2174105802610ca080c013075503de009843481e30b2424088cb0f0a1b6c6f5812d0c1a1302074c7df1062206c41d8bed1081038e3188e8881af11ac24b40c38186031a064c46b0491031e16b8d0a81872aac6b140bd8c4e031a057c013122500d62b188d1113a00d473a40ab8156213c2eb88528157176443440a985760b8c049c70f0eee030c48b408d811a2bac5708651165502362e9864915d6195c571407b871633fa03bc0131049017e428886a80bb117469b405b84d23afa01ec2bd02c500b6123810c802700f401681c9002500f63ec805b007a0174099841f083202ac00981cb0156004c415805f0a92073441780771019017e0cc80770fed01760558013039602ac00981cd00b600f4415813308ee017415e810102cd01760c887fe807b017401e8133083e01ec02f88f900ef11b422d813308ee02ba02fc15d0265017602d805c807b016c099847700ba02ac01e808c80bb01ec422405b825e016c02e805f0266053c3f5405f829a017402d829f08b611e400980ab026607340cc846f0bde3cd402f80f1017a0fac065812717d62dea02fc7e51d521e4a02dc45b0026017405582b100b6096c0e6805f00ee11bc79a8bd70bde1a2c2ac862719920544390896a80ef0de4099405f8156096c158819908de2f5c2f7868b0ab2189c66486690a3a08ea02dc133084202ac02e8013029a37940e682bd08b611e459c8f94807b0734009c7c7007a1fec009805b00ba0b1c23c80ab0c3a116c049805f08322084080841f09220e7c1ca880880bf004c02d805d012602ac30e874908f20a544f680a90ace017c20f88291f6201dc408405f8c3a379402f409388b602ac30e82c708f2024c20c849110422fac06485651056056440a40c9815618743a48828818f03cc28940a98c3a20f441d84191e6a20ba049c295058e2f6a02fc419106500f609d8013802602ac24781d90281004e009807b0f463e6c3ce878d038234fc3cb87870e1600f43c7802d018e10643cd85fd0f42055420f861705ea1e5201ec13300f63e6c009879d0f1a1e8c69f87850eee07043cb84190f3600f43d0845905420f741cf83a70cf61e5201ec01300f61e743c687a308321e6c0e0879701563cd40f34013807a004c063802d00f620fc75487ef03c610644178105026100f600987c7058a07bc09a80c7005a11ec01e83cd01ba017c75481c11a7e15fc3c3886f0dc21c2c07080e501c6370406b80a7012602a404c845b07ba10841d380c904ba046c188816f1021032601681a1055a01ec34880e9100102a60168093055a3dc43f486130285024e14785fd0fd1017e01e80dd018e11ec03d805f108a024c210841f1086389c409409380f62da440f405f805a01ec14785fd0fea207c49c80e7058100f601681a1018e1f1c23d805f038234fc2bf87850f0e21bc37080e51b8210640548817007a1afc419405f82ba031a01ec1b90059004e3e387d902660174009803d1056209c22c847b1a7e15fc15280c8807b209c22d847b1a7e1e1c2bf886f0f0a2d7c33883dd073e0fd421b836d015611c42b7803d0731017603d882c80271f1c23d8093011a0174411807b0026017c40c8bc91a7e03264378785019203944f3405f80ba208c04982c5084203dc02f826708f60234754866f03821f743f782a10596041c4f0408d80f6207c3f18997107d017e02e8823084203dc22c847b011a0a6c0a987d913da017c1de8dff0fde1c84469825b1ca1024e02e882308f601ec04987d10f961f1470180850e7d024e0b6805d1046024c07b815b011a3d440b2817b0382106440b417b80ba208c20c882e82cb3d440aec07b0da9056e23d807b02b6207c3eb8a851031056e05582b100ba208c23d845702a6070475487dd052a10641de882f0e422f5c2f785590fde15ac313877282a701ec3f1893911e903de03d88431076070440d409380f6211441e81c11039023603d88050ffe1fe40e087c080f7023404981c900590156156825100aa01ec0f18ccb01ee) (q (ReplayFast.packedGroup 6 0xbc18484a1195d09de04e84dc84771d5c11d426d92de08943b6426b8e5a049a124c0bd0e1905be4b983f902dd075612481d484cf04fc03b41a7903e1eec3e881a71089099640d87b70a9e210202ac2cf00a9098e3b7857884c3045c4ac425d8ad213543414259805e071212ac2d31c6d094e21d8bbf1a261372127c02f04460c1a126c24d03f207ac57c424d95e6057c584422388ce088a072c48301ca3492124c3f907ee2a92123cb1703d62c1211fcacd154e089459a423b864a1432093c325024d0416192810482030c940804235864a0bba119c325062908b6192831284570d0c40442218682202210ac4291011084619f8808841f0cf4404420786922022102c4231011080e20d880883ff0cdc40441fd866a20220fdc333101107e6197880883e70cb440441ed865620220f5c3291011079e193880883cb0d3440441df868e20220e3c5071011061e0c381c682c70a340b1415581420552055c34d015506ae02581aa8383067c60440c58806031209dc27b027504ce264813282a7054c03b40e38912038a0bac19f1f21044e1798076800f117c00340fd899230f2072c467090626bc1e08fb509fa0fa418f80090381028603b8d67050209cc6b4866501fa1224310811302ea125c05084ef18ae16cc2ca8b7f0a7e09a407240a18c4219ac08880fd022601dc3108663091205d424b8d690cca02842db860882eb01dc33284890c4210ec5df840d00c632a4299889e822701dc6b382811ad219942448621042a119c08983c118f205d20afc33b101103f607e807682a330e41e0855281fb122431081df040614cc07e862103be057c3328d69126e0e7c17980cb0afa09840a886670a0a174c41387fb03ca35bc44741e5905639145db41df9ace09cc13e862104c205440c1820c81df2dfc303868281130f044978c3901de02220ecc61b16ad07565898a9508260fec41141cf8e0a39d41cc841106de1d3a0e6c50100ca25a20e5c3c118ee11420dbc74d06d620220d4c3a31011067e2358076800300045d58cf906fa2eca0c9c193123a177445b41938bae176445a402d805a208a0bdc5311cc105c642b855e82db0da40bd880882bb371479d412989060f042598e050ca9048e0ae8f7881f3093c45140e781ce2cb43268b3481cf194c3248b2e81cb199c1f7866a817b12041648b43167a3ba43478fa901c218344d7882281670b3c00280559cc60152048c29b057a0b84386848118261c3c5af8b5d08ca1ccc048409d88763f12029c483120900d613480530a2a148403b846b006a16fc24b84450b76330c5bf85e104ee2dd2029c59d017a01dc09f812308d604f469082f3006a3c3c635866d0cd617b407283b101460c140c980e701c20424645810f093236d40b68823139a03e42a8819d16fe02cc136829302e204a402986cd10b20274452416d87e62a0c00681b681cf02f403b866b0cda17b40c981231e1e03941d8830509263484635813f027a0bcc32281a91046347c54181cb0b7a01dc2358d2116fe0a4c0e6819f0f32106c0b680e71191073645e8db502521b345a18e170f29072e08a8d7f031d06a6091807708d60bcc01a89cd0c4a15445bf82770a8611242078caf11b5064e38f8c6082db05b45468329152505b60098335151103ce61a879681cb02f403b866d0bda19ac6358f0f027e048c09e8d2105e600d426d80e50b82164c5418d1f060a15140e681a9036203cc0b68193030212620c9c1931046063c08a8511033e07cc0e580e70f1d03ce0d880f2839b003408781b79ada063a0d4c0770cda34840d48d7f1e5106a601a85c10a8a048c05e80770cda17b478780e5060a19ac26d8d1f18d6164c541813f104604f469082f3031e04540e88511035222f442688890e6e22120d4c19f032605b40f981cb01ce212a091c0bd00ee11ac01a83b30a5a292c26d80e50b8215441348f0f0cda19ac2aa81a9036d014e0518db5147e29145208a3d1476290c25d805281cb00d42b180e50b8102f609185510aba03ac05e846b024616e428a8d7d1f8a07aa079c7f70f5a201c37b87c2817b02f412a81230aba15443138f00817b0504091825b0aa2157416880f3017a25740b48d7c8247048c01a81cd1e263a0c13a827304ee339c0ea84ac839b07340e785ed0a5e03aa0eac62704b605a411941cf806a14bc2e08cc304b63b041da41cd806a14bc2e081cd04421a0c13b871c839b00d40e6846b08760674253852f0b823aec10781db039d073601a819d094e14bc2e08ebb041e2dfc6ae82770a8611240e681cf876a073c0a0811501e61b1418841cf876a073c0ea814101e626ca0eac01112760c8a0e7c3671f3a050412d80f3032d073601a8b7f094614bc2e08ebb07660c1412c8d6b0c523f340e3819b89322022094c899025225ec0cd41c784e609d40bb810f0461048e2f081eb08761a0a072c5150a4200d44688e830bc209dc32740ad93aa38c201ac0770b6216d42db846b092e164c26d8cc316fe178413a8273006a09a403e8e8b0cd62e341fe82311d1900d62358b7f052609cc13a8cc301ca178437c85b50b6e3aec24b848708ea164c26d8d2105e600d465a857d104609a4335860d1d1a0734070810f02f636d442c80ad1c2a071c37086cd0f0e048c34988a4839b15f4118817702f6046c6da80cb02461b3442c81c7967a02b4349882c82db) (ReplayFast.packedGroup 6 0xb663bc807685ab15e403b42d1935e01da165c96500ed0b1e46a8076858b23ec03b42c3896601da114c22900ed0b063ae807685730f3c03b42b38b2601da157cfb500ed0ab67dc807685571b1c03b42a19bee01da14ecd3300ed0a3e69080768517350c03b42898ede01da141c48300ed09fe233807684d7121403b4259890e01da09ec13d00ed094e1d88076846f0eb403b4231892e01da105c49500ed06ce2498076834b11a403b419b91c60854470419989ca02e20b5c2d703a50506250830a821701dc6fb83b1021504fe29783b682530d9c0cd4127950e0fe456d40ff814a14d206ac6b70e12049a05cc26b0459020e0458083171102be1e484dc80af2b4c570810d14c5007612b801101f601dc00e827700ae31fc25980530bbe0d445f180b9027a02dc0bc8183168a02bc52f8b0116660104453401d802201dc09e8be301f602dc05c805706c20d6c1aa8fc70826177c06a817903062d140578b1116662aec00e8ae881ab062402bcbe3127602e412b8b4516521a345744011802201dc0a0805707e203ec4d78fc7034a253431b8b9901aa0c7c0d9800f01fe0df4002828681ff25347da81a509060014094401197c6050402b80ff07e203ec03b813d090604fc00881190556045437f84130c1a18dc0cc8df701de07a4104865303fa2b6c0b58a6e84132b941458a7483d32c540fe8b2c83330edc12c81990326078658a81eb1605064e5bb805f0ac2078453d819283c32fec457401181f6004412b81e1051a09340cbc1971efd07865cc8761063d00460a0805701f600240f08117002207a40ca828d0d8e2e644c341e99efe0a8412641e181f6095c08d41999afa330a0cac28f03ca08ac57e414181f6099c03b84830966014c13b84970c6e344c2348195063e05040048011038a06da0c3c20703f2057c508416b87aa22ca094cbcf06120a741f140ef814a2dc202bc07707e203ec241818700ae119c2598c391a4a18bc31b8b99063e002406a811b01ba07a40778e871d7a063a077cb7f03c206641db40d58782120c07d8c3908ce09444c881170252088a02bc257030e120c1f880fb023604fc65080ef033606dc5cc8495046e18bc31b831f001e0044104820b00ae05ac13f828105060ffc06a8971170e128c1ba82891bee06bc0ee40ef81de08c4209898504ed08c62638b99174a13cc11b80110a6a18bc15685de81df120c0778b99174a08dc0088b830bbd03be2638413081e18bc2ef843b01dd061e15780fb02321bfc20986370c5e094c0c3819916fe09d413981770461061e15780fb02321bfc20986370c5e120c1298497076e061c0f042af81f6046437f84130c5e3f1c08a83f10af6078c0c38c92855b0abc0f042ab84a2045431f821304e605cc205429f8e6e208a136ca9707f62c5a0c6caf504422c34126818d014a2b6c5b88651048d09260e980a505ae2dc4136869483e7092479241d3814a26c2079c12b027a03ca095c04311aa04ac0e941e188d60782021c0430afa01dc242869b04e60ec440a81d704ce1fec3e381f30f623e9441541f380ee11ac5bf85450dee1ec2021c077090a010c2db82d2808701dc1d88267102a075c051829b0b6e253c3e387fb0fd61ec47d280430dee20ac0f987d882470284414899b0486048c410429b812a1ec20f6cae515aa07b456d426d89de31e429a40c187be030210bc37d00720f8c7bf41ab83d62ad2057c9f50536282a052c0af04da13242958077014a05f45cc8174814b09b40c480af0a4a14ac29484cb156e132426384a1095e2bec5638fbb0052051c3718597042e029463c81b11a222c2c65782a2814b358c0528b1f016e06ac52e42178b2e131c59084c5163a12842578b6b163e139c29b81ab0d4229742e1821716462c2c4d6883884db062c0bc852b099209340c485290a561b5c26284c71986132c2648fab19de2534136829117fa3e344ad829f04560f44507865710610a7e5608ad50cae087c3f84291852228da14dca0f146a28dc50d8a05035600a4226429184562c0a136ca8f04562802126c29103fe08ac57a41e7981e2e841cd41a989d609b20bac29f142607fc577415d87fe347a057c52502ba02bc26484c70a5614a4250891502ea0c6c4a68215121905d60ba8529099214940ae852b122a131c1cf81890316079c1038657141905d6295815e82bb14ac0d4881502ba0e7c26484c5072e099c3fd829b011e01dc09e87991cf635120aec0770a5606a4002839f0a521314263815d198620720aec4c9098a131c250889d02961a8c1cb844f06e220ac4148b6302ea3e640ae87d9063e20842ed824c855301046e142a5987a0f8c250829d001e0c7a12ec56905fe09742fc895509b107ce2a28b8283cf079c5848a2903e62be2108ccb51a3e1a720fdccfd06a2063a0f3c1e715e607ec50c41e78422079a14ec4a305fe0dd20a0c2a50876119c14e8140854b2f0c151c2a315f6081c50d42a382be08ac515429d9346353a0cac43b01f610e403b841108d209442338195081e067c24a829d036e177c07d825105432e640c18986853b01dc07d8252851b0a340ff829c853f28ac0f98b0a853b288c0f28b0c852f3bcc5b08874852b0ecc03b4291943607ac511428f945e088450d428d945e07f4511428b87aa195c4594289810e0a220f3ca2103ce28a2144c38106e90a1e2418bb2850b)))) (q (q (ReplayFast.packedGroup 6 0x27fa0a0c4d313b20c240058009134e02fc188402583be289c49a89e3004a2cc4011c023026a04e209fc20b07fd04e627e8d1f01e60c7c00481c4826b06941be815c804b077c513893513c6170c01281a506fa2e64504812107e60a0c228840101ee27fa090c82313fa0fec4ff40258ca624d44f18bab1406267c1e6802513ee269c14180f281ef191c06f40f3854a2f3a076c4ef098a316403f8b9a81d303a410381ff161503a651181f91455037e2e181a881b7128429480fe817713bc07f40b598c20b62057c67307b61a0a054c001191d024e0c3817480ff09ac061816a80f3012c3c1405f859e03b420580de80af07d4456404f809e077c0e1404f809e07e40af8af0809f080457b4029854e07ac1108b0c8003043c08a807d009e0ddc03f800100ae104c02f8645002606140be865b00da078405784bf03561af40148fc1028d004e15381eb14de004c586405f85be0a9c0f58a6f161a0634009405780ea01e403e800100ae02d40278115043201fc008810f023204f4133894518fe344c33582d900be379409a405f863e129c250805f015215ca02fcc7f1a2619ac18f8f65060e251416c8b99034a079c59d81810426182c02f80930271017e2b0823f1175000603e807500f2043c0008d13063e0b440a0400180ea01e403e8257016a013c1418db70002368403f81a5021e046408a813d04ce0bfc0998b4f0d06017c054cb3b039202da02fc66d0426182c0f4805f0ac206e40cd80a8811b0a0c118407f85f6013a02bc053009e01f408782830296015c207404f80fa01d403c810f023204540e28257011a036c336866b0c4a02d400a8193009e18d42de85b70339013e3358d13006a01fc33682190a0613540bb804e816b043c07b404f854e07ac1108ad7152629b45618ab10176013c05a40db811a095c03e813e815f19140368a6b151e2b041ea80a583ee0872046c25700fa004403a8079021e0a0c04680a505be14642dc85b3063e02bc29c8015033a29fa046c0db04ae082c08a807d00f2071410c801100ea043c08c80e90ce6064c14780a31052085407981c702420c7c6bd808c838f104c78685bd0d05064e03e83b704ad03a606d811500fa01e40e282190af6064c5bb81c701d216746898b3516062cb41a98a76838f15ec0f44193822a01f403c81c50432036c2bd82570022043c08c813d04ce02343068033024207a402f819b037204ac0c9419b838e0822090c20b00fa01d403c81210336368c1ff419b8892015a090c3c900ad03de1e48057015d036e12b811500fa01e40e2821900ea043c08c8cd3002a066c121830301b620a407b8ad50cb22bf207bc1210276082c150837b042a028c04381d703d606341ff822101ee2b92153caf503fa2bf2150cb2704422bfa121c25700fa0edc2de8256842b293432c8a52833701e412b811500fa00440878119027a099c5d681c504320c0c06d819b1211036e0c282130bbe036a0cdc3030336085415b88c71216090c367865315c909960eb826484ef18ac6aa425780fa0a0c118810f0ad908060f58b06838707f41108aee826b04d43cc400388be000c1ec41578206075c0ab41358f62209c41688290ff6120414c86e913da1fac01e87c6824706940908b6480a70a0c18d82670ff60076174801d00a6205441383171059014e02982b3102a033415d8463105220ac35381230fb223043f540cd827a1e6202bc2831a26373a029c28301ae04f4133854500a50086010887680a7028441582a71b7a1dfc35887fb1f0a3ddc3d1401d803a099c2a2828305d2033408785bb04620a84029827708a613f402b80a1026a19b42e9881503860a9c33f877d0efe0b9c3588eaf059a3e1410041c390061ee437b81d10f9d015e066810f00a6060408a81c304320ba400e813d04ce095c10980570fbe1f6c3c787e10fa60aec0674057819a04540c0801d05d2070c10c810f00a6095c10985bb07e62ff402b86bd1579095e2668b8684330f0417e41c3819a0a0c01784cf02e30a2411840cd8b7605b4066801d05060b0c11882a1062633f408d80fb0207063c0e88b8a819b16ec0db401d803a16ec08c8111063a0c5400e8283036e05b42678319012e03340818da502e1033612f8119063a09a40888315003a045c11e826704ae075c0db84cf02da0ba41418daf0432033415783250d360ad40e1432585d236bc31d8052838720543d88e0103850c7600e8119063a0b0c0db828305423db218ec5bb003b0a0c00e831b834a08c2120c25f04810076134801c862f0af4230882a803b0a0c06b801c862b0c5c77142df81fe03bc16f401d84be15dc0e481170ae20abc00e8240862700e45d7431185060f6a183c4fd1eca0232041c37b120d01de0418076815f02bc03b41f383e601da079c0f300ed048e091807686072e0c03b4301998601da17fcfc700ed09de13b807684c7098c03b4223844601da127c24f00ed0bf665e8076850f0a1c03b40c7818e01da0e6c1cd00ed03960728076817b02f403b42fb92ce01da17ccb8500ed0bce4f2807685e334c403b42ef8ee201da04ec09d00ed07160e2807685d3136c03b41b5836a01da029c05300ed05560aa807682b7056c03b412f825e01da0a1c14300ed05660ac807681af035c03b40c3818601da078c0f100ed0326064807681eb03d403b42e193de01da16ec99d00ed) (q (ReplayFast.packedGroup 6 0x26f203ec1e5125901de22282ee80e701dc5a4407187ee09b2037c365012501860058827102a1ecc13787fc80bf138c0228ea30eae370a02dc3fb01ed015e1358c86809f002c042404384ea09f415c403781de02ec16c403589e603fa017c00b076d004e0ca800d9f560932005c00d0016208a006c01304ce00bc03e8531006a010c0068037102a013c13582c70596075c3d880a30536015c4008fa50f99015e0098295036e002c048818d02e9013e01a8037102a010c72081d70f7500de0178043001a004c16281bd015a210a006c0130a620a5403e81b7006e002c02d8269027a19ac63581d714e20744006810b1f320c8a006c4d31566069c08d8229001a098a021c035002614c4133804304d219ac3068176808700d41338043027a20a402782c91f522cf420e87fd117e025a027c7930f3e14243cd4043802614c414a807d036e0bd440a80351c82025a01ac82b005f002c0098035051e00bc160856311a23a547cc8aad1af60c8c01bc013052a05ea017c01304ce0a5409e82b3005e20b40468798805f00d44144013808616fc005804304a6004c64789a70329004e0058823051a00bc08a8205002500be02b828d009e002c0218253005e2eac18484d30376043c08a811901ce1d540ea8213006d015e02b800b009e010c2db82d904d60b4c71b869b056a09cc13e88290b7a076c14682530416045408c8b7f03da20ac0c087fb041a033c12280711151015e021826b051a013c129800b005e0c242db825505b1013e005804f04d219ac68f828c809f046402182530cda013c0178d2e809f002c6478645022a004a021c00b0086015c0ae811900be013c11c866a80bf14bc02140578016015c7d580e880af010c005816d1a3e014e134866a8087002c008c011104500de02b816e806705ac01b4011840a20a2005c2fb01a6014c07d82c300160b1c021400b80a6001400587b1102a0254029800b01460f0401980d300be00441418061020630e40a88111042900ce029805f01a600cc09e82c300161e7c05182e50b6e04ac03080bf00dd00ce03989d91eda00941808264801709fc16183c101a6014c5d5805f00220a0c0b1800b05e606d408484a1081e30e4019831f02721a5c13c890280170a0c1e0827f02c60b0c5d58ca109a6088c61f800b120609e413d89df0282072c0a680e4817f034c0298ca10782017c0088283017e040c0198111027502fe1e0805301a63284111800900160a0c61c8cb3022202fc09d895307b501be069805319420f0402f8011050601bc07e81031966254c0a041039942088c0058f15094e13f4278837507b6251c0fe894881fb034c02f821b183a10fa030c0010782034c0298bab00220a0c17980fd0212045c081840e80bf014c00882fb023e09fc32e83c10002048c030821907ce249c02f4123806a0bec141852102a210240da406180a60bec08f81230506018418f8625113e30e2091c3c10012088c130830880c3047c00082fb00a60bfc0888060823f0bec02980d301f701cc5e1828d00a60bec4cf80d380a6034c000819481a716fc029800105450186297866b171e04a45d5818f03a2018202fc12903ae35fc081405384ce1fec02f805317c60b1c1628815047a02c4700809783ae1ec202fc267052a014c161823d027a0ba402f825b04a223f460082bd012e23bc42e409785922ff43678841106613ec3f0405f80a609a412080538a62000414a816d036e014c08d80fb012e017c01d8102812f0a540b681b709ae040a02fc283052a05c2029c295013a000414a81b7007204240b683191dc6014c141805f034a0bdc04b8123002a034c08f838f039e055a02fc001052a06dc16180391dc60c34251819317c6017c0cd81bf0b35066e14a80530b81017e5f1805300be23fa0c9c001052a06dc1618cfd020605b20c6c4d3052a29c461b85c5170e1c7c174863882eb29543298a52815b107441a4091812205b40db83210c8a039c056825f1af502460b68b8d036e07ec190408d8ff6205432286e90fd6023441580911c8232dc07c87b0811b20543fd82c9051e3d8c3d84085873e05d409e82b3105a1e641cf817504ce1fec0cf808d10461d2c042870c82eb099c0ba418784ce1fea0bac7fb027a059e40a88270f32059c415415d84ce04640ae817505f6208c01a81a505aa14bc335860d105620b40bbcd5f0ff505d60ae80010232208c41381a5027a0b5441687990ff611f414c8ea913da1fac3e381c9007b1fec01e87b082d70f0c2e282f282bb00bc0398cbb061217cc08c866c8297137c2858bf712dd04d654d820f153d04862778c5481e706dc11b8194804b009451981ff161d014610b80fc804b00941158a32804b03cc012805102422bfc0a58b99159206944f1820716320df409a8b3102ba27f441183fb1539057627589e307e60a0c2288401153a08944b786ef0d961cc46ca897514e63284592414b95fe03cc012805113c63eac5d280091efe0a1c1be82c2828f0a0c0ec836f045d03ce012805113c62bfc4d3828301e607140058009063e02fc250830507b606d2028c9d3136a13240284121804a285c51684c909e604846eb830882430694264893513c63eac5d2828300120c2c143837d046100964f181e5142e24d40ef8a27004a28c465089f7028206941be813517322cc4504812107e60a0c228840110e2) (ReplayFast.packedGroup 6 0x3c12c8798801f006c135800f00160062011cb4504ed00665a28d550f121ac400c401f857623b2007c00f003709ac416400f801e1c3400cc74b0ff5003e14188231d520b2423a8b43167a387c0968d551bd6029c07087eb0afa18345b38b8d001e0fe4136401780160edc00b80c30bda3d6a00bc267001b002c0ee4009821e000e001800d001202a40144009800631fc001817d001a000c0008823002e002c077865b03c2061408c8008802f00340388246801b000c007800d022a057404e8001049e208c0d28231191e09ac1fc801704da00cc09940179616077c586400d8006082c00088230366046408a802f06fa323c00682ab02e60f34002800f040a0fe409389c714de2b1404680a5162900360018001005e323c1be820b104606cc08c8115000a003c006817d07f200244e3808d1629003600283f9138e2ad4537808d0dfa07a2004c00f040608141fc8127158a04dc55a4003800603a4151803100122c6c1038a2e801307940ef8a2a8007000c004828d001a06540028022801b24f40f289da8013000c0ca800f002e0fec4118283082630e4155898300f600940068b4f00122e646548019145e282c0d084b10c9a052a00cc1e51572294c56584bd03460582006c01707f6039c006401794720794597400d973200340f28acb01be2cb2006ca2f146e016c505400380060c3c126800b001e0fe441182df08260bfc32f81968007002c0078003001a093401c803b14de2ad400c882304da005c0774019801e0b7c20980178cb61bf458a400d800600245d34003802e000c115800d05060fcc1268cdf13ea002c01a8005001e0064330865b187235dc5df824b1472283c322807909d607bc59f802b13f10066115800d0016093401a83f3127a19142798005001e0a441e881070e6a165c1db8b99034a051c50583ff12de28e200bc00b002e00d416f80ef04da208a00bcf7f079a00140078645002e271c17f882304da196c0368b1502f2060c0d98ac5156a014435e821c802f32ec26482891efe0e241be850500160e7c0028bb11f560554141815107820a1c5a6806d0c5204744cc876b043e209c2be87f50b521e42001c00b076e002c12680350c8a337c52d800f143613cc4dc8005034a2e647d58ac107e60a0c0a383ff08a22c141df896f044a06a437786f10b861b2c5d186bb18da041c0358002801f26044be80171536002c007823700322a7c00d8a9709e62e9c01a8c7f1f5600245008283028e2ecc1158f7f151d006e00b8a9b001e08dc00d81ff1401006e00c818b153d006600b8a9b001e08dc11081fd03ca2a3c54b8a0100020492007c01914c2003c500801f153e005c54d802706ba2a3c0988119150d006600781151401003e034803f001e29f40bf811a801f007c54f8017153601a4007803f0032183408d823d14c2006c54b804709c2009c4bf84b71bc2370c32986b303e22a9c5f98a8104660fcc5de403f803e2a7c00b8a9b00d2003c54b812915662a9c329803f1bc229f201fc01f153e005c54d8069001e04a45598aa7152e1da400f8a9f002e2a6c034800f02520aac1e68753174602ac0bf8a86804f007c54f822103fa07945478a97050a280200fc0171536002c00f8361076d007e50080171536002c1db8267003d006600c8a96803f005c54d835b151e007c1aa8a97008e002c0bc81831b862a0453e86b51e32130c5d481b1176a051200ccaa908260fdc41140178016021400c801703f22a5a00bc0270032005c547839f00632e947d5800905863dfa013c01903be2a7a00cc377002e2a3c04982ef04d609640138a9f003228040928a9709c200c441183f70f322d044164031809a02e200cc3770126005c54782f5004e2a7c1cf806902da2e3454080450062291c00c80d51b8500c62718069002e2a3c71a80311542298425885a504760e72013c017151e0bd41bb813306a2280454b8047004e06645514027802e2a3c177826b01260d4454b882307ee2aa4005853316d9005e0af80271402013c1bb801705d60e7c177806f039a2a04138818314f9009e0278377002e0bac1cf835905de0ab454b826b04b2048403981851546295c53e84e5009a33b4623822c802f013c01f8027002d00fe1cf813505d601dc17c4027953e168c55185a515420e7c09a81ad01460ddc0498f991b9632fc15f8a81152e295c276804b0171005e027803f153e12d41cf813506ee04043978b7d046a009c00b403f873e04d454f8a01009e007c1bb8bef0e36040200bc11514c1003e50081e504160d3c547800f07e6005c5238031021a298200bc00f130225f40328aa907fe0fcc500834f151e007c11b80830116295c0208bf90552298435c8ba3022e0f84082400f80ca2aa427e8a01069e2a3c00f82370a0a25f44c08b8d06462a04007803f09c6005c5fc8aa714c2171401880c1148e017c041864500ae1142018c097012a2a045c68a0103ca08dc0328aa9006225f44c0809f010e04fa04bc00b0a0a06dc54d808507222a842d28826812b28040f28a01069e2a3c1768659022e2a1a032c355153e19341ab834f151e137c25a8ea30ea62e8c0328a81171a0fcc082406594021934176405f953e2a3c25a801f00ca017c540408380162f346b88aa31542167c041409385060bba048c37d011b171c269845107b60f2a03ec08d03fa01f2046c93103fe))) (q (ReplayFast.packedGroup 5 0x16aa000c007027a061c00480050f620b6c0008039001e069416e82b3001a0e241be80ae801b00340978010801b009c00980150062003200ac00b001e04a40ee82d70421004e00580a1006e03ca000c00100450046647818b005100060048005030e0b6c00089fd021e0044063800c8023003c33a81a5018a005400580ef0a52030c0ee40018002002c007818705b6001400480a1002219d40d2801301de100c00ac03502d9004e00580050142004c05d828c8027003c00581870012001416d8bc503b900460058063063e038c0ee4009800a001c0048023171e018c65482d88013002c0088007000a19d40d2801305aa02840ac8009003e14a400a80c3003613bc64184ad06de09340078cf91f120f2c5ff81ae803f003c0d280291e8e01f40484009800e002200dc94b01690056294855b005602d2009c00f0016001c0028249007900460088189001e002c00980051bca004400380ff030e0b6c00f80bb1c56074c13e801b0b06054441181c90f3211fc05b809909ea3eac14c8c1500660bcc1e2801500ea046c0708cb7182500ce0848b95022a019a00dc14901ba2482009c00f0022001c00f8151000a19d40d2826905b2031c6f886990cce00ac27780b70502178c04c836f16aa0f6c00d83c50136005403a80128023007c0298005000e007c008800f0cea022200fc00b000e001401d839f006600f428280ef003e08a40508c610186208c4a5857d030e02c401180e1019a002c4138e151a4e1b7a019c0071a3e2e3c019403d800e0024146403b801e0c6a003c00f05dd001609e8005030e20b43cc803d000e20a405e81f30e1a1f6443a803a807b002c4138799105603c40408822807717f43d84023801e0bbc0014007801e06946e88ebb0bde3c4c06b82790aae3d1c134837f1e2e13c45fa4005905a0014003818710421f6414b87b0800f00fc4104005827a1e64005882d104e001409e8481030e0a644f687c707e607240c387b110ea008c386870f10421e644158b43167a2d7c0898dc11dd237ac41480490c22001a011c00b057a209c410805d0f61001609e8799105a00144108187104600ec0118ea9030e1fac167825103c6281c4ca403b801e1f647978143105500164168187000a04f441187991042008c01d8fa91a2e20a43f58269030e0b6c01e8055007f379406c403b8f32208c3c287870f122d7c37086b11de621d470b87d90f6202cc3f540238016008a01cc00b104e20ac5278798806b04a403e8cf48067024c00140219ab20082018c2c700fd00ae2d680ec804f09fc12e4025833e1bb200fc00b01b5006e0d2839a80330064164801e803301643c9400f84ce) (q (ReplayFast.packedGroup 4 0x28414f87ec8003002c0028009053204f442e82db0002209c240806113da07243e440098016001c001813d000220544138dd102b62afc13a829310460024006847d029e27b4137878b0f521e9412d8dfa801b003c0038003157e035c000801710590026003800302261f62001c0031051001600780070006000441480d7022600bc3ec800501923c1c14e84a70a36174c07587030fd5001600588270002001440a4007827a002c0008166800704f4001400584de1ec2001c29905b6000c00c8001102a2254171870d0e1e2d7c4918799105a002c59e8b430042209a001c00b104e000440a826f05321ec400282b105160b8415982b505e200941cf84cd0a8a156400182e30e221ab42d3857d14fe208c3ec82270f31000e005800500022054413826f0f62000c3cc40059056002c0008815104e09bc3d884630e721dfc35880d1176e00140e4800b104e000440a87390efe1ac45db878d0d4e1ef2002c0f903921efa001c2bb00022054001808f1129000e12f814902ca00140218153124200940e080f5021217a408a818f0a3e000a002c14904be19140008815000e1834004802d0e961c3c3888b5f0d5a248c0658e090c9a0012004c14902ca097c0f181911a5217ec0b48f5c800f1d2c3868b3d1bd620b2002c00b0002209c2a2801d073e) (ReplayFast.packedGroup 0 0x4ce1fec00180070226001409e800910ba1f6c00088350452))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21300 : (runProg 6 (evenMask 217) (s21300,get4 s21300 0) p21300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h39 h44 h64 h72 h76 h80 h84 h88 h103 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4017 u8 8) u39 39) u72 72) u103 103)
  have u81 := (R (R (R (R Z4018 u8 8) u39 39) u72 72) u103 103)
  have u33 := (R (R (R (R Z4019 u8 8) u39 39) u72 72) u103 103)
  have u97 := (R (R (R (R Z4020 u8 8) u39 39) u72 72) u103 103)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s21300 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4856 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1342,(R (R Z6778 u64 64) u128 128),Z1342,Z1342⟩,Z2230,Z2993⟩,⟨⟨(R u1 Z195 1),Z5498,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1491 93),(R (R Z7331 u64 64) u128 128),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u45 Z2398 45),Z3202⟩,⟨⟨Z555,Z5777,Z555,Z555⟩,⟨Z1756,(R (R Z7765 u64 64) u128 128),Z1756,Z1756⟩,(R u113 Z2617 113),Z3581⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R Z6292 u64 64) u128 128),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,Z1954,Z2802,Z3880⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4876 u8 8) u39 39) u72 72) u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1369,Z6853,Z1369,Z1369⟩,(R u44 Z2248 44),Z3031⟩,⟨⟨(R Z296 u72 72),Z5611,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u29 Z1507 29),(R (R Z7391 u64 64) u128 128),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2506 113),Z3318⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5960,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1815 u97 97),(R (R Z7816 u64 64) u128 128),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2665,Z3642⟩,⟨⟨Z1095,Z6502,Z1095,Z1095⟩,Z2041,Z2843,(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4901 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1417,Z6911,Z1417,Z1417⟩,(R u109 Z2317 109),Z3050⟩,⟨⟨(R u65 Z441 65),Z5669,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1565 29),(R (R Z7596 u64 64) u128 128),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2531 49),Z3373⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z6028 u64 64) u128 128),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,(R u44 Z1832 44),(R u113 Z2720 113),Z3759⟩,⟨⟨(R u88 Z1184 88),Z6584,(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u109 Z2110 109),(R Z2887 u128 128),(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5289 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1454 84),(R (R Z7187 u64 64) u128 128),(R u84 Z1454 84),(R u84 Z1454 84)⟩,(R u45 Z2337 45),Z3093⟩,⟨⟨Z512,Z5718,Z512,Z512⟩,⟨(R (R Z1629 u16 16) u64 64),Z7720,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2578 49),Z3465⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6192,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,Z1863,Z2773,Z3842⟩,⟨⟨(R u29 Z1255 29),Z6680,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2179,Z2973,(R (R Z4836 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z4860 u8 8) u39 39) u72 72) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1352,Z6813,Z1352,Z1352⟩,Z2234,Z2997⟩,⟨⟨(R u65 Z232 65),Z5532,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1495 93),Z7353,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2420 109),(R Z3208 u128 128)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z5793 u39 39) u103 103),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1761 u97 97),Z7773,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2649,Z3591⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z6412,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,Z1962,Z2818,Z3886⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z4880 u8 8) u39 39) u72 72) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1395,Z6860,Z1395,Z1395⟩,(R u44 Z2256 44),Z3035⟩,⟨⟨Z314,(R (R Z5625 u39 39) u103 103),Z314,Z314⟩,⟨(R u93 Z1527 93),(R (R Z7397 u64 64) u128 128),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2512 113),Z3325⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5988,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u44 Z1820 44),(R (R Z7839 u64 64) u128 128),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R u84 Z2669 84),Z3649⟩,⟨⟨(R u88 Z1133 88),Z6524,(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R (R Z2052 u8 8) u39 39),(R (R Z2865 u24 24) u64 64),(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5218,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z6958 u64 64) u128 128),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,(R u109 Z2322 109),(R u44 Z3055 44)⟩,⟨⟨Z455,(R (R Z5680 u39 39) u103 103),Z455,Z455⟩,⟨(R u29 Z1569 29),Z7618,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2551 113),Z3422⟩,⟨⟨(R u84 Z920 84),Z6078,(R u84 Z920 84),(R u84 Z920 84)⟩,(R u44 Z1836 44),Z2748,Z3765⟩,⟨⟨(R u88 (R u84 Z1228 84) 88),(R (R Z6600 u64 64) u128 128),(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,(R u109 Z2122 109),(R u113 Z2928 113),(R (R Z4819 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5296,Z141,Z141⟩,⟨(R u84 (R u76 Z1459 76) 84),Z7251,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,(R u109 Z2357 109),(R Z3102 u108 108)⟩,⟨⟨(R Z536 u12 12),(R (R Z5729 u39 39) u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z7729 u64 64) u128 128),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,(R u49 Z2589 49),Z3493⟩,⟨⟨(R u84 Z971 84),Z6220,(R u84 Z971 84),(R u84 Z971 84)⟩,(R Z1869 u108 108),Z2777,Z3854⟩,⟨⟨(R u93 Z1292 93),(R (R Z6700 u64 64) u128 128),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R Z2184 u108 108),Z2979,(R (R Z4840 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4866 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1356,Z6839,Z1356,Z1356⟩,(R Z2238 u108 108),Z3006⟩,⟨⟨(R u14 Z255 14),(R (R Z5565 u39 39) u103 103),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1499 93),Z7362,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R (R Z2459 u16 16) u64 64),(R Z3235 u64 64)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5827 u39 39) u103 103),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z7793 u64 64) u128 128),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R Z2653 u20 20),Z3617⟩,⟨⟨(R u29 Z1044 29),Z6432,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1969,Z2831,(R (R Z4772 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4886 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1407,Z6875,Z1407,Z1407⟩,(R u44 (R Z2266 u12 12) 44),Z3042⟩,⟨⟨(R Z347 u72 72),(R (R Z5631 u39 39) u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1535 93),Z7533,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2523 49),Z3339⟩,⟨⟨(R u80 Z755 80),Z6006,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1824,(R (R Z7848 u64 64) u128 128),Z1824,Z1824⟩,(R u84 Z2673 84),Z3691⟩,⟨⟨Z1148,Z6536,Z1148,Z1148⟩,Z2070,(R u88 Z2870 88),(R (R (R (R Z4805 u8 8) u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5244,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u76 Z1442 76),(R (R Z7015 u64 64) u128 128),(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u109 Z2328 109),(R u44 Z3062 44)⟩,⟨⟨(R Z483 u12 12),Z5695,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1591 93),Z7691,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2555 113),Z3454⟩,⟨⟨(R u84 Z924 84),Z6092,(R u84 Z924 84),(R u84 Z924 84)⟩,Z1847,Z2762,Z3794⟩,⟨⟨(R u88 (R u84 Z1234 84) 88),(R (R Z6628 u64 64) u128 128),(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,(R u44 Z2150 44),Z2942,(R (R Z4825 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z5441,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z7271 u64 64) u128 128),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u109 Z2363 109),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u76 Z543 76),Z5736,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R Z1736 u33 33),Z7735,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2603 113),Z3505⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z6252,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,(R u109 Z1906 109),Z2781,Z3866⟩,⟨⟨Z1315,(R (R Z6712 u64 64) u128 128),Z1315,Z1315⟩,(R Z2188 u108 108),Z2985,(R (R Z4846 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4872 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1360,Z6845,Z1360,Z1360⟩,(R u44 Z2243 44),Z3026⟩,⟨⟨Z283,Z5598,Z283,Z283⟩,⟨(R u29 (R u14 Z1503 14) 29),Z7371,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u49 Z2490 49),(R Z3260 u128 128)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z5847,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1800,Z7803,Z1800,Z1800⟩,(R u84 Z2661 84),Z3633⟩,⟨⟨(R u93 Z1082 93),(R (R Z6446 u64 64) u128 128),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1974,(R Z2838 u103 103),(R (R (R (R Z4776 u8 8) u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4895 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1411,(R (R Z6883 u64 64) u128 128),Z1411,Z1411⟩,(R u109 Z2313 109),Z3046⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5653,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1555 29),(R (R Z7556 u64 64) u128 128),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2527 49),Z3355⟩,⟨⟨Z776,Z6020,Z776,Z776⟩,Z1828,(R u113 Z2708 113),Z3729⟩,⟨⟨(R Z1169 u24 24),(R (R Z6566 u64 64) u128 128),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R (R Z2080 u72 72) u103 103),Z2878,(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5269 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1448 84),(R (R Z7127 u64 64) u128 128),(R u84 Z1448 84),(R u84 Z1448 84)⟩,(R u45 Z2332 45),(R u44 Z3072 44)⟩,⟨⟨(R u76 Z499 76),(R (R Z5709 u39 39) u103 103),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1595 93),Z7703,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2574,Z3460⟩,⟨⟨Z953,Z6120,Z953,Z953⟩,Z1854,Z2769,Z3823⟩,⟨⟨(R u88 Z1242 88),Z6668,(R u88 Z1242 88),(R u88 Z1242 88)⟩,Z2161,Z2959,(R (R (R (R Z4830 u8 8) u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z5456 u39 39) u103 103),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u93 Z1487 93),Z7311,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 Z2385 45),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u76 Z547 76),(R (R Z5767 u39 39) u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1751,Z7745,Z1751,Z1751⟩,(R u113 Z2613 113),Z3536⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z6284,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,Z1940,Z2785,Z3875⟩,⟨⟨Z1327,(R (R Z6763 u64 64) u128 128),Z1327,Z1327⟩,(R u44 Z2198 44),Z2989,(R (R Z4850 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4857 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1349,Z6801,Z1349,Z1349⟩,Z2231,Z2994⟩,⟨⟨(R u65 Z221 65),Z5509,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1492 93),Z7344,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2409 109),(R Z3205 u128 128)⟩,⟨⟨Z556,Z5786,Z556,Z556⟩,⟨Z1758,(R (R Z7767 u64 64) u128 128),Z1758,Z1758⟩,Z2626,Z3582⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R Z6398 u64 64) u128 128),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,Z1956,Z2805,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z4877 u8 8) u39 39) u72 72) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1370,(R (R Z6855 u64 64) u128 128),Z1370,Z1370⟩,(R u44 Z2250 44),Z3032⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z5614,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z7394 u64 64) u128 128),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u113 Z2507 113),Z3321⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z5964,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7817 u64 64) u128 128),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2666,Z3644⟩,⟨⟨Z1114,Z6512,Z1114,Z1114⟩,Z2042,Z2846,(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4902 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1420,Z6912,Z1420,Z1420⟩,(R u109 Z2318 109),Z3051⟩,⟨⟨(R u65 Z446 65),Z5670,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1566 29),Z7599,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2532 49),Z3375⟩,⟨⟨Z883,Z6036,Z883,Z883⟩,(R u44 Z1833 44),Z2731,Z3762⟩,⟨⟨Z1190,Z6588,Z1190,Z1190⟩,(R u109 Z2115 109),(R u49 Z2895 49),(R (R Z4816 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5290 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u76 Z1455 76),Z7245,(R u76 Z1455 76),(R u76 Z1455 76)⟩,(R u45 (R u14 Z2338 14) 45),(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z525,Z5722,Z525,Z525⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z7721,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2579 49),Z3488⟩,⟨⟨(R u84 Z967 84),Z6204,(R u84 Z967 84),(R u84 Z967 84)⟩,(R Z1865 u108 108),Z2774,Z3843⟩,⟨⟨(R u93 Z1281 93),(R (R Z6686 u64 64) u128 128),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2180,Z2975,(R (R Z4837 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4861 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1353,(R (R Z6817 u64 64) u128 128),Z1353,Z1353⟩,Z2235,Z2998⟩,⟨⟨(R u65 Z233 65),Z5541,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1496 93),Z7354,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u109 Z2421 109),Z3209⟩,⟨⟨(R u76 Z593 76),Z5800,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1762 u97 97),(R (R Z7775 u64 64) u128 128),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R Z2650 u20 20),Z3613⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z6416,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,Z1963,Z2820,(R (R Z4769 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4881 u8 8) u39 39) u72 72) u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1396,(R (R Z6862 u64 64) u128 128),Z1396,Z1396⟩,(R u44 Z2259 44),Z3037⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5628 u39 39) u103 103),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1530 93),(R (R Z7500 u64 64) u128 128),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2515 113),Z3331⟩,⟨⟨Z724,Z5992,Z724,Z724⟩,⟨Z1821,Z7840,Z1821,Z1821⟩,(R u84 Z2670 84),Z3651⟩,⟨⟨(R u88 Z1134 88),Z6528,(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R Z2056 u8 8),(R (R Z2866 u24 24) u64 64),(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5222,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z6970 u64 64) u128 128),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,(R u109 Z2323 109),Z3056⟩,⟨⟨Z459,(R (R Z5683 u39 39) u103 103),Z459,Z459⟩,⟨(R u93 Z1580 93),(R (R Z7622 u64 64) u128 128),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2552 113),Z3427⟩,⟨⟨(R u84 Z921 84),Z6080,(R u84 Z921 84),(R u84 Z921 84)⟩,Z1837,Z2749,Z3773⟩,⟨⟨(R u88 Z1229 88),Z6606,(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R Z2133 u97 97),(R u113 Z2933 113),(R (R Z4822 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z5310,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u29 Z1468 29),(R (R Z7256 u64 64) u128 128),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2358 109),(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u76 Z539 76),(R (R Z5730 u39 39) u103 103),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1712,Z7730,Z1712,Z1712⟩,(R u49 Z2590 49),Z3495⟩,⟨⟨Z979,Z6228,Z979,Z979⟩,(R Z1870 u108 108),Z2778,Z3855⟩,⟨⟨(R u93 Z1293 93),Z6704,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2185 u108 108),Z2982,(R (R (R (R Z4841 u8 8) u39 39) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4867 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1357,Z6840,Z1357,Z1357⟩,(R Z2239 u108 108),Z3009⟩,⟨⟨(R u14 Z264 14),Z5587,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1500,Z7364,Z1500,Z1500⟩,(R u80 Z2470 80),Z3237⟩,⟨⟨(R u76 Z599 76),(R (R Z5828 u39 39) u103 103),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R Z1788 u33 33) u39 39),Z7794,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R Z2654 u20 20),Z3618⟩,⟨⟨(R u93 Z1070 93),Z6436,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1971,(R Z2834 u103 103),(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4887 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1408,(R (R Z6877 u64 64) u128 128),Z1408,Z1408⟩,(R u44 (R Z2267 u12 12) 44),Z3043⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5635,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1552 u78 78),Z7537,(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u49 Z2524 49),Z3351⟩,⟨⟨(R u80 Z757 80),Z6008,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1825,(R (R Z7850 u64 64) u128 128),Z1825,Z1825⟩,(R u84 Z2674 84),Z3715⟩,⟨⟨Z1160,Z6548,Z1160,Z1160⟩,Z2073,Z2872,(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5245,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1443,(R (R Z7026 u64 64) u128 128),Z1443,Z1443⟩,Z2329,(R u44 Z3066 44)⟩,⟨⟨(R u76 Z488 76),Z5697,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1592 93),Z7694,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2556 113),Z3455⟩,⟨⟨Z926,(R (R Z6098 u64 64) u128 128),Z926,Z926⟩,Z1848,Z2763,Z3797⟩,⟨⟨(R u88 Z1236 88),Z6656,(R u88 Z1236 88),(R u88 Z1236 88)⟩,(R u44 Z2151 44),Z2946,(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z5444,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u93 Z1484 93),Z7278,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2381 u78 78),(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u76 Z544 76),Z5740,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R Z1737 u33 33),Z7738,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2604 113),Z3506⟩,⟨⟨(R u84 Z1018 84),Z6256,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u109 Z1917 109),Z2782,Z3868⟩,⟨⟨Z1321,(R (R Z6730 u64 64) u128 128),Z1321,Z1321⟩,Z2189,Z2986,(R (R Z4847 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4873 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1362,(R (R Z6847 u64 64) u128 128),Z1362,Z1362⟩,(R u44 Z2244 44),Z3028⟩,⟨⟨Z292,Z5601,Z292,Z292⟩,⟨(R u29 Z1504 29),(R (R Z7376 u64 64) u128 128),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2492 49),(R Z3261 u128 128)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z5848,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7807 u64 64) u128 128),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2662,Z3635⟩,⟨⟨(R u93 Z1083 93),(R (R Z6448 u64 64) u128 128),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1975,(R Z2839 u103 103),(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4898 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1412,Z6884,Z1412,Z1412⟩,(R u109 Z2314 109),Z3047⟩,⟨⟨(R u1 Z408 1),Z5660,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1556 29),(R (R Z7563 u64 64) u128 128),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2528 49),Z3357⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z6024,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,(R u44 Z1829 44),(R u113 Z2713 113),Z3739⟩,⟨⟨(R u88 Z1177 88),(R (R Z6568 u64 64) u128 128),(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R (R Z2081 u72 72) u103 103),(R u88 Z2879 88),(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5277 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u76 Z1449 76),(R (R Z7136 u64 64) u128 128),(R u76 Z1449 76),(R u76 Z1449 76)⟩,(R u45 (R u14 Z2333 14) 45),Z3080⟩,⟨⟨(R u76 Z500 76),Z5710,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1606,(R (R Z7704 u64 64) u128 128),Z1606,Z1606⟩,Z2575,Z3462⟩,⟨⟨Z954,Z6148,Z954,Z954⟩,Z1856,Z2770,Z3826⟩,⟨⟨(R u88 (R u84 Z1245 84) 88),(R (R Z6670 u64 64) u128 128),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,Z2170,Z2962,(R (R Z4831 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5462,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u93 Z1488 93),Z7318,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 Z2386 45),(R Z3181 u64 64)⟩,⟨⟨(R u76 Z548 76),Z5768,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1752,(R (R Z7747 u64 64) u128 128),Z1752,Z1752⟩,(R u113 Z2614 113),Z3566⟩,⟨⟨(R u84 Z1023 84),Z6288,(R u84 Z1023 84),(R u84 Z1023 84)⟩,Z1943,Z2786,Z3876⟩,⟨⟨Z1330,Z6766,Z1330,Z1330⟩,(R u44 Z2199 44),Z2990,(R (R (R (R Z4851 u8 8) u39 39) u72 72) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4858 u8 8) u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1350,(R (R Z6805 u64 64) u128 128),Z1350,Z1350⟩,Z2232,Z2995⟩,⟨⟨(R u65 Z226 65),Z5511,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1493 93),Z7351,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2411 109),(R Z3206 u128 128)⟩,⟨⟨Z557,Z5787,Z557,Z557⟩,⟨(R Z1759 u97 97),(R (R Z7768 u64 64) u128 128),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2628,Z3585⟩,⟨⟨(R u84 Z1031 84),(R (R Z6400 u64 64) u128 128),(R u84 Z1031 84),(R u84 Z1031 84)⟩,Z1957,Z2815,Z3882⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z4878 u8 8) u39 39) u72 72) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1380,Z6857,Z1380,Z1380⟩,(R u44 Z2253 44),Z3033⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z5616,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u29 Z1509 29),Z7395,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2508 113),Z3323⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5968,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1818,Z7834,Z1818,Z1818⟩,(R u84 Z2667 84),Z3645⟩,⟨⟨(R Z1117 u24 24),Z6516,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2044,Z2852,(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4903 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1426,Z6913,Z1426,Z1426⟩,(R u109 Z2319 109),Z3052⟩,⟨⟨(R u65 Z447 65),Z5671,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1567 29),(R (R Z7604 u64 64) u128 128),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2549 113),Z3385⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z6052,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,Z1834,Z2734,Z3763⟩,⟨⟨Z1193,Z6596,Z1193,Z1193⟩,(R u109 Z2116 109),(R u113 Z2921 113),(R (R Z4817 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5291 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1457 84),(R (R Z7247 u64 64) u128 128),(R u84 Z1457 84),(R u84 Z1457 84)⟩,(R u45 (R u14 Z2339 14) 45),(R Z3100 u128 128)⟩,⟨⟨Z530,(R (R Z5725 u39 39) u103 103),Z530,Z530⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7722 u64 64) u128 128),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u49 Z2587 49),Z3489⟩,⟨⟨(R u84 Z968 84),Z6212,(R u84 Z968 84),(R u84 Z968 84)⟩,(R Z1866 u108 108),Z2775,Z3847⟩,⟨⟨(R u93 Z1286 93),(R (R Z6688 u64 64) u128 128),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2182,Z2976,(R (R Z4838 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4864 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1354,Z6829,Z1354,Z1354⟩,(R Z2236 u108 108),Z2999⟩,⟨⟨Z244,(R (R Z5563 u39 39) u103 103),Z244,Z244⟩,⟨(R u93 Z1497 93),Z7356,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u109 Z2424 109),(R Z3232 u64 64)⟩,⟨⟨(R u76 Z594 76),(R (R Z5819 u39 39) u103 103),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1763 u97 97),(R (R Z7786 u64 64) u128 128),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R Z2651 u20 20),Z3614⟩,⟨⟨(R u84 Z1035 84),Z6420,(R u84 Z1035 84),(R u84 Z1035 84)⟩,Z1967,Z2822,(R (R Z4770 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z4882 u8 8) u39 39) u72 72) u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1402,Z6869,Z1402,Z1402⟩,(R u44 (R Z2264 u12 12) 44),Z3038⟩,⟨⟨Z340,(R (R Z5629 u39 39) u103 103),Z340,Z340⟩,⟨(R u93 Z1531 93),(R (R Z7521 u64 64) u128 128),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3335⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5994,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1822,(R (R Z7841 u64 64) u128 128),Z1822,Z1822⟩,Z2671,Z3689⟩,⟨⟨(R u88 Z1137 88),(R (R Z6530 u64 64) u128 128),(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z2067,Z2867,(R (R Z4803 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5225,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1440,(R (R Z6991 u64 64) u128 128),Z1440,Z1440⟩,(R u109 Z2325 109),(R u44 Z3060 44)⟩,⟨⟨(R u14 Z466 14),(R (R Z5684 u39 39) u103 103),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1583 93),(R (R Z7631 u64 64) u128 128),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2553 113),Z3451⟩,⟨⟨(R u84 Z922 84),Z6084,(R u84 Z922 84),(R u84 Z922 84)⟩,(R u44 Z1838 44),Z2750,Z3774⟩,⟨⟨(R u88 Z1231 88),Z6612,(R u88 Z1231 88),(R u88 Z1231 88)⟩,Z2136,(R u113 Z2934 113),(R (R Z4823 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z5431,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u29 Z1473 29),Z7259,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2360 109),(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R u76 Z541 76),(R (R Z5731 u39 39) u103 103),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1734 u33 33),(R (R Z7731 u64 64) u128 128),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u49 Z2591 49),Z3498⟩,⟨⟨Z980,(R (R Z6232 u64 64) u128 128),Z980,Z980⟩,Z1871,Z2779,Z3857⟩,⟨⟨(R Z1304 u81 81),(R (R Z6706 u64 64) u128 128),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R Z2186 u108 108),Z2983,(R (R Z4842 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R (R Z4868 u8 8) u39 39) u72 72) u103 103),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1358,Z6842,Z1358,Z1358⟩,(R Z2240 u108 108),Z3018⟩,⟨⟨(R u14 Z267 14),Z5588,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 Z1501 29),Z7367,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u80 Z2476 80),(R Z3258 u128 128)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5832 u39 39) u103 103),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1789 u33 33),(R (R Z7795 u64 64) u128 128),(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2659,Z3619⟩,⟨⟨(R u93 Z1076 93),Z6440,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1972,(R Z2836 u103 103),(R (R Z4774 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4888 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1409,(R (R Z6880 u64 64) u128 128),Z1409,Z1409⟩,(R u44 (R Z2268 u12 12) 44),Z3044⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5637,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1553,(R (R Z7538 u64 64) u128 128),Z1553,Z1553⟩,(R u49 Z2525 49),Z3352⟩,⟨⟨(R u80 Z758 80),Z6012,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u44 Z1826 44),(R (R Z7852 u64 64) u128 128),(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2675,Z3725⟩,⟨⟨Z1164,Z6552,Z1164,Z1164⟩,(R (R Z2078 u72 72) u103 103),(R u88 Z2873 88),(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5249,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1446,(R (R Z7035 u64 64) u128 128),Z1446,Z1446⟩,(R u45 Z2330 45),Z3067⟩,⟨⟨(R u76 Z489 76),Z5705,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1593 93),(R (R Z7696 u64 64) u128 128),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2557 113),Z3456⟩,⟨⟨Z927,(R (R Z6100 u64 64) u128 128),Z927,Z927⟩,Z1850,Z2764,Z3799⟩,⟨⟨(R u88 (R u84 Z1238 84) 88),Z6660,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,(R u44 Z2152 44),Z2947,(R (R Z4828 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z5451,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u93 Z1485 93),(R (R Z7282 u64 64) u128 128),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2382,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u76 Z545 76),Z5750,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1749,(R (R Z7740 u64 64) u128 128),Z1749,Z1749⟩,(R u113 Z2605 113),Z3528⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z6260,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,(R (R Z1920 u97 97) u103 103),Z2783,Z3873⟩,⟨⟨Z1322,(R (R Z6747 u64 64) u128 128),Z1322,Z1322⟩,(R u44 Z2193 44),Z2987,(R (R Z4848 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4874 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1365,Z6848,Z1365,Z1365⟩,(R u44 Z2245 44),Z3029⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5605,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1505 29),Z7383,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2496 49),Z3263⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5851,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7811 u64 64) u128 128),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u84 Z2663 84),Z3639⟩,⟨⟨(R u93 Z1088 93),Z6496,(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z1976,Z2840,(R (R Z4780 u8 8) u72 72)⟩⟩,⟨⟨⟨Z87,(R (R Z4899 u8 8) u72 72),Z87,Z87⟩,⟨Z1413,Z6904,Z1413,Z1413⟩,(R u109 Z2315 109),Z3048⟩,⟨⟨(R u1 Z414 1),(R (R Z5664 u39 39) u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1557 29),(R (R Z7565 u64 64) u128 128),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2529 49),Z3359⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z6026 u64 64) u128 128),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,Z1830,(R u113 Z2714 113),Z3756⟩,⟨⟨(R u88 Z1180 88),Z6578,(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R Z2082 u72 72),(R u88 Z2882 88),(R (R Z4813 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5285 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u76 Z1451 76),(R (R Z7151 u64 64) u128 128),(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R u45 Z2335 45),Z3082⟩,⟨⟨(R u76 Z501 76),Z5711,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R Z1627 u16 16) u24 24),Z7706,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2576 49),Z3463⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R Z6168 u64 64) u128 128),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,Z1857,Z2771,Z3829⟩,⟨⟨(R u88 (R Z1251 u72 72) 88),(R (R Z6672 u64 64) u128 128),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,Z2171,Z2965,(R (R Z4834 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z5492,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u93 Z1489 93),(R (R Z7319 u64 64) u128 128),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2394 45),(R Z3182 u64 64)⟩,⟨⟨Z550,Z5773,Z550,Z550⟩,⟨Z1753,(R (R Z7758 u64 64) u128 128),Z1753,Z1753⟩,(R u113 Z2615 113),Z3574⟩,⟨⟨(R u84 Z1025 84),(R (R Z6290 u64 64) u128 128),(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z1951,Z2787,Z3878⟩,⟨⟨Z1337,Z6770,Z1337,Z1337⟩,Z2209,Z2991,(R (R Z4852 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4859 u8 8) u72 72),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1351,Z6809,Z1351,Z1351⟩,Z2233,Z2996⟩,⟨⟨(R u65 Z227 65),Z5526,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1494 93),(R (R Z7352 u64 64) u128 128),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2412 109),(R Z3207 u128 128)⟩,⟨⟨Z564,(R (R Z5792 u39 39) u103 103),Z564,Z564⟩,⟨(R Z1760 u97 97),Z7770,(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2645,Z3589⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z6408,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,Z1961,Z2817,Z3885⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z4879 u8 8) u39 39) u72 72) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1383,Z6858,Z1383,Z1383⟩,(R u44 Z2254 44),Z3034⟩,⟨⟨Z300,Z5618,Z300,Z300⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z7396 u64 64) u128 128),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R u113 Z2511 113),Z3324⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5980,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1819,(R (R Z7836 u64 64) u128 128),Z1819,Z1819⟩,Z2668,Z3647⟩,⟨⟨(R Z1119 u24 24),Z6520,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2047,(R (R Z2864 u24 24) u64 64),(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5214 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z6931 u64 64) u128 128),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,(R u109 Z2320 109),Z3054⟩,⟨⟨(R u65 Z452 65),Z5673,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1568 29),(R (R Z7611 u64 64) u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2550 113),Z3417⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6066,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,(R u44 Z1835 44),Z2743,Z3764⟩,⟨⟨Z1200,(R (R Z6598 u64 64) u128 128),Z1200,Z1200⟩,(R u109 Z2121 109),(R u113 Z2927 113),(R (R (R (R Z4818 u8 8) u39 39) u72 72) u103 103)⟩⟩,⟨⟨⟨Z139,Z5295,Z139,Z139⟩,⟨(R u76 Z1458 76),Z7248,(R u76 Z1458 76),(R u76 Z1458 76)⟩,(R u109 Z2356 109),(R (R Z3101 u108 108) u128 128)⟩,⟨⟨Z531,(R (R Z5728 u39 39) u103 103),Z531,Z531⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7726 u64 64) u128 128),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u49 Z2588 49),Z3491⟩,⟨⟨(R u84 Z969 84),Z6216,(R u84 Z969 84),(R u84 Z969 84)⟩,(R Z1868 u108 108),Z2776,Z3850⟩,⟨⟨(R u93 Z1287 93),Z6696,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2183 u108 108),Z2978,(R (R Z4839 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4865 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1355,(R (R Z6838 u64 64) u128 128),Z1355,Z1355⟩,(R Z2237 u108 108),Z3005⟩,⟨⟨Z247,(R (R Z5564 u39 39) u103 103),Z247,Z247⟩,⟨(R u93 Z1498 93),(R (R Z7361 u64 64) u128 128),(R u93 Z1498 93),(R u93 Z1498 93)⟩,Z2435,(R Z3234 u64 64)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5820 u39 39) u103 103),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1765,(R (R Z7790 u64 64) u128 128),Z1765,Z1765⟩,(R Z2652 u20 20),Z3615⟩,⟨⟨(R u84 Z1039 84),Z6428,(R u84 Z1039 84),(R u84 Z1039 84)⟩,Z1968,Z2828,(R (R Z4771 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4885 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1406,(R (R Z6873 u64 64) u128 128),Z1406,Z1406⟩,(R u44 (R Z2265 u12 12) 44),Z3041⟩,⟨⟨Z343,(R (R Z5630 u39 39) u103 103),Z343,Z343⟩,⟨(R u93 Z1533 93),(R (R Z7530 u64 64) u128 128),(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2522,Z3337⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5996,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u44 Z1823 44),(R (R Z7842 u64 64) u128 128),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u84 Z2672 84),Z3690⟩,⟨⟨Z1146,(R (R Z6532 u64 64) u128 128),Z1146,Z1146⟩,Z2068,Z2869,(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5240,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1441 84),(R (R Z7008 u64 64) u128 128),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2326 109),Z3061⟩,⟨⟨(R u14 Z478 14),(R (R Z5686 u39 39) u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1590 93),Z7689,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2554 113),Z3452⟩,⟨⟨(R u84 Z923 84),Z6087,(R u84 Z923 84),(R u84 Z923 84)⟩,Z1845,Z2754,Z3793⟩,⟨⟨(R u88 (R u84 Z1232 84) 88),(R (R Z6626 u64 64) u128 128),(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,(R u44 Z2147 44),(R u113 Z2939 113),(R (R Z4824 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z5432,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u29 Z1474 29),(R (R Z7264 u64 64) u128 128),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2361 109),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u76 Z542 76),Z5735,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R Z1735 u33 33),Z7733,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2602 113),Z3503⟩,⟨⟨(R Z988 u81 81),Z6244,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u109 Z1905 109),Z2780,Z3861⟩,⟨⟨Z1307,(R (R Z6708 u64 64) u128 128),Z1307,Z1307⟩,Z2187,Z2984,(R (R Z4845 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4869 u8 8) u72 72),Z35,Z35⟩,⟨Z1359,Z6843,Z1359,Z1359⟩,Z2241,Z3023⟩,⟨⟨(R Z270 u8 8),Z5589,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1502 29),(R (R Z7369 u64 64) u128 128),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2482 u108 108) u128 128),(R Z3259 u128 128)⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5835 u39 39) u103 103),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1799,(R (R Z7796 u64 64) u128 128),Z1799,Z1799⟩,Z2660,Z3620⟩,⟨⟨(R u93 Z1077 93),Z6444,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1973,(R Z2837 u103 103),(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4891 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1410,(R (R Z6882 u64 64) u128 128),Z1410,Z1410⟩,(R u45 (R Z2312 u13 13) 45),Z3045⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5651,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1554 29),(R (R Z7545 u64 64) u128 128),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2526 49),Z3353⟩,⟨⟨Z768,Z6016,Z768,Z768⟩,(R u44 Z1827 44),(R u49 Z2682 49),Z3726⟩,⟨⟨Z1167,Z6564,Z1167,Z1167⟩,(R (R Z2079 u72 72) u103 103),(R u88 Z2876 88),(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5257,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R (R Z7067 u64 64) u128 128),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,(R u45 Z2331 45),(R u44 Z3068 44)⟩,⟨⟨Z495,Z5708,Z495,Z495⟩,⟨(R u93 Z1594 93),Z7699,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2558 113),Z3458⟩,⟨⟨(R Z934 u81 81),Z6104,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1851,Z2768,Z3800⟩,⟨⟨(R u88 (R u84 Z1240 84) 88),Z6664,(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,Z2156,Z2958,(R (R Z4829 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5454,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1486 93),(R (R Z7291 u64 64) u128 128),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2383 45),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u76 Z546 76),Z5754,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1750,Z7742,Z1750,Z1750⟩,(R u113 Z2612 113),Z3531⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z6272,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,Z1924,Z2784,Z3874⟩,⟨⟨Z1323,Z6759,Z1323,Z1323⟩,(R u44 Z2197 44),Z2988,(R (R Z4849 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4875 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1368,Z6850,Z1368,Z1368⟩,(R u44 Z2247 44),Z3030⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z5606,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z7387 u64 64) u128 128),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3317⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5869,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7814 u64 64) u128 128),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u84 Z2664 84),Z3641⟩,⟨⟨(R Z1091 u81 81),Z6500,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z2030,Z2841,(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z4900 u8 8) u72 72),Z88,Z88⟩,⟨Z1414,Z6907,Z1414,Z1414⟩,(R u109 Z2316 109),Z3049⟩,⟨⟨(R u65 Z434 65),Z5666,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1564 29),(R (R Z7587 u64 64) u128 128),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2530 49),Z3372⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z6027 u64 64) u128 128),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,Z1831,(R u113 Z2719 113),Z3758⟩,⟨⟨(R u88 Z1181 88),Z6580,(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2083,(R u88 Z2885 88),(R (R Z4814 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5288 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R (R Z7169 u64 64) u128 128),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,(R u45 (R u14 Z2336 14) 45),Z3087⟩,⟨⟨(R Z510 u78 78),Z5714,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7711 u64 64) u128 128),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2577 49),Z3464⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6184,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,Z1860,Z2772,Z3830⟩,⟨⟨Z1254,Z6676,Z1254,Z1254⟩,Z2172,Z2970,(R (R Z4835 u8 8) u72 72)⟩⟩,⟨⟨⟨Z194,Z5493,Z194,Z194⟩,⟨(R u93 Z1490 93),Z7323,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2395 45),Z3183⟩,⟨⟨Z551,Z5776,Z551,Z551⟩,⟨Z1755,(R (R Z7762 u64 64) u128 128),Z1755,Z1755⟩,(R u113 Z2616 113),Z3575⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R (R Z6291 u64 64) u128 128),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,Z1953,Z2796,Z3879⟩,⟨⟨Z1341,Z6774,Z1341,Z1341⟩,Z2229,Z2992,(R (R Z4855 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21300 ok21300)
